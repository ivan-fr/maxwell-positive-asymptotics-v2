import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Closed-Form Nested Complex-Plane Harmonic Lattice (Odd & Even Scales)

For every degree `d ≥ 3`, we define BOTH alternating three-dimensional harmonic
scale polynomials:
  * Odd scale:  `Hd d x y z     = Re(e^{i π/4} (x + i y)^{d-1}) + Re(e^{i π/4} (y + i z)^d)`
  * Even scale: `HdEven d x y z = Re(e^{i π/4} (x + i y)^d)     + Re(e^{i π/4} (y + i z)^{d-1})`

We prove unconditionally (for ALL `d ≥ 3`):
1. Every entry of `gradHd` / `gradHdEven` and every entry of the 3×3 matrices
   `hessHd` / `hessHdEven` matches the true first and second Cartesian partial
   derivatives via `HasDerivAt`, establishing analytic 3D harmonicity
   (`∂²H/∂x² + ∂²H/∂y² + ∂²H/∂z² = 0` identically).
2. Both `Hd d` and `HdEven d` possess `(d - 2) * (d - 1)` explicit, closed-form,
   pairwise distinct critical points (`critPt d j k` and `critPtEven d j k`).
3. At every critical point, the exact 3×3 Hessian determinant satisfies the
   closed-form identity
     `det Hess Hd(p)     = -((d - 1) * (d - 2) * M^3 * y) / (‖w₁‖² * ‖w₂‖²) ≠ 0`
     `det Hess HdEven(p) = +((d - 1) * (d - 2) * M^3 * y) / (‖w₁‖² * ‖w₂‖²) ≠ 0`,
   proving strict nondegeneracy of all `(d - 2) * (d - 1)` critical points on
   both odd and even scales.
4. For the nested multiscale harmonic polynomial `nestedH D ε`, we prove analytic
   3D harmonicity (`Δ nestedH = 0`) and the exact algebraic rescaling identity
   showing that at scale `R_d = ε(d-1) / ε(d)` the leading pair is `Hd d` for
   odd `d` and `HdEven d` for even `d`.
-/

namespace MaxwellPositive

open Complex Real

/-- Canonical phase factor `e^{i π/4}`. -/
noncomputable def phase : ℂ := Complex.exp (Complex.I * (Real.pi / 4))

lemma norm_phase : ‖phase‖ = 1 := by
  unfold phase
  rw [show Complex.I * ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (Real.pi / 4)

lemma phase_ne_zero : phase ≠ 0 := by
  unfold phase
  exact Complex.exp_ne_zero _

/-- Helper: `HasDerivAt` for `t ↦ (c * (f t)^n).re`. -/
private lemma hasDerivAt_re_mul_pow (c : ℂ) (f : ℝ → ℂ) (f' : ℂ) (t : ℝ) (n : ℕ)
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => (c * (f s) ^ n).re)
      ((n : ℂ) * c * (f t) ^ (n - 1) * f').re t := by
  have h1 : HasDerivAt (fun s => c * (f s) ^ n)
      (c * ((n : ℂ) * (f t) ^ (n - 1) * f')) t :=
    (hf.pow n).const_mul c
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1
  exact h2.congr_deriv (by
    change (c * ((n : ℂ) * f t ^ (n - 1) * f')).re = ((n : ℂ) * c * f t ^ (n - 1) * f').re
    congr 1
    ring)

/-- Helper: `HasDerivAt` for `t ↦ (c * (f t)^n).im`. -/
private lemma hasDerivAt_im_mul_pow (c : ℂ) (f : ℝ → ℂ) (f' : ℂ) (t : ℝ) (n : ℕ)
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => (c * (f s) ^ n).im)
      ((n : ℂ) * c * (f t) ^ (n - 1) * f').im t := by
  have h1 : HasDerivAt (fun s => c * (f s) ^ n)
      (c * ((n : ℂ) * (f t) ^ (n - 1) * f')) t :=
    (hf.pow n).const_mul c
  have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h1
  exact h2.congr_deriv (by
    change (c * ((n : ℂ) * f t ^ (n - 1) * f')).im = ((n : ℂ) * c * f t ^ (n - 1) * f').im
    congr 1
    ring)

private lemma hasDerivAt_w1_x (x y : ℝ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) 1 x := by
  simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)

private lemma hasDerivAt_w1_y (x y : ℝ) :
    HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) Complex.I y := by
  have h := (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I
  simpa using h.const_add (x : ℂ)

private lemma hasDerivAt_w2_y (y z : ℝ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) + (z : ℂ) * Complex.I) 1 y := by
  simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).add_const ((z : ℂ) * Complex.I)

private lemma hasDerivAt_w2_z (y z : ℝ) :
    HasDerivAt (fun t : ℝ => (y : ℂ) + (t : ℂ) * Complex.I) Complex.I z := by
  have h := (Complex.ofRealCLM.hasDerivAt (x := z)).mul_const Complex.I
  simpa using h.const_add (y : ℂ)

/-! ## General `(p, q)` Complex-Plane Harmonic Pair -/

/-- General two-plane harmonic polynomial `H_{p,q}(x, y, z) = Re(α(x+iy)^p) + Re(α(y+iz)^q)`. -/
noncomputable def Hpq (p q : ℕ) (x y z : ℝ) : ℝ :=
  (phase * ((x : ℂ) + (y : ℂ) * Complex.I) ^ p).re +
  (phase * ((y : ℂ) + (z : ℂ) * Complex.I) ^ q).re

/-- Exact algebraic gradient of `H_{p,q}` at `(x, y, z)`. -/
noncomputable def gradHpq (p q : ℕ) (x y z : ℝ) : ℝ × ℝ × ℝ :=
  let w₁ : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  let w₂ : ℂ := (y : ℂ) + (z : ℂ) * Complex.I
  let g₁ : ℂ := (p : ℂ) * phase * w₁ ^ (p - 1)
  let g₂ : ℂ := (q : ℂ) * phase * w₂ ^ (q - 1)
  (g₁.re, -g₁.im + g₂.re, -g₂.im)

/-- Exact algebraic 3×3 Hessian matrix of `H_{p,q}` at `(x, y, z)`. -/
noncomputable def hessHpq (p q : ℕ) (x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let w₁ : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  let w₂ : ℂ := (y : ℂ) + (z : ℂ) * Complex.I
  let A : ℂ := (p : ℂ) * ((p - 1 : ℕ) : ℂ) * phase * w₁ ^ (p - 2)
  let B : ℂ := (q : ℂ) * ((q - 1 : ℕ) : ℂ) * phase * w₂ ^ (q - 2)
  !![ A.re,  -A.im,          0;
     -A.im,  -A.re + B.re, -B.im;
      0,     -B.im,        -B.re ]

theorem hessHpq_trace_zero (p q : ℕ) (x y z : ℝ) :
    Matrix.trace (hessHpq p q x y z) = 0 := by
  simp [hessHpq, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  ring

theorem hasDerivAt_Hpq_x (p q : ℕ) (x y z : ℝ) :
    HasDerivAt (fun t => Hpq p q t y z) (gradHpq p q x y z).1 x := by
  unfold Hpq gradHpq
  have h1 := hasDerivAt_re_mul_pow phase _ 1 x p (hasDerivAt_w1_x x y)
  have h2 := hasDerivAt_const x (phase * ((y : ℂ) + (z : ℂ) * Complex.I) ^ q).re
  convert h1.add h2 using 1
  simp

theorem hasDerivAt_Hpq_y (p q : ℕ) (x y z : ℝ) :
    HasDerivAt (fun t => Hpq p q x t z) (gradHpq p q x y z).2.1 y := by
  unfold Hpq gradHpq
  have h1 := hasDerivAt_re_mul_pow phase _ Complex.I y p (hasDerivAt_w1_y x y)
  have h2 := hasDerivAt_re_mul_pow phase _ 1 y q (hasDerivAt_w2_y y z)
  convert h1.add h2 using 1
  simp [Complex.mul_re, Complex.I_re, Complex.I_im]

theorem hasDerivAt_Hpq_z (p q : ℕ) (x y z : ℝ) :
    HasDerivAt (fun t => Hpq p q x y t) (gradHpq p q x y z).2.2 z := by
  unfold Hpq gradHpq
  have h1 := hasDerivAt_const z (phase * ((x : ℂ) + (y : ℂ) * Complex.I) ^ p).re
  have h2 := hasDerivAt_re_mul_pow phase _ Complex.I z q (hasDerivAt_w2_z y z)
  convert h1.add h2 using 1
  simp [Complex.mul_re, Complex.I_re, Complex.I_im]

/-! ### Exact Second Partial Derivatives (`HasDerivAt` for ALL 9 entries of `hessHpq`) -/

theorem hasDerivAt_gradHpq_x_x (p q : ℕ) (hp : 2 ≤ p) (x y z : ℝ) :
    HasDerivAt (fun t => (gradHpq p q t y z).1) (hessHpq p q x y z 0 0) x := by
  unfold gradHpq hessHpq
  have h := hasDerivAt_re_mul_pow ((p : ℂ) * phase) _ 1 x (p - 1) (hasDerivAt_w1_x x y)
  refine h.congr_deriv ?_
  have hsub : p - 1 - 1 = p - 2 := by omega
  simp only [Matrix.of_apply, Matrix.cons_val_zero, hsub, mul_one]
  congr 1; ring

theorem hasDerivAt_gradHpq_x_y (p q : ℕ) (hp : 2 ≤ p) (x y z : ℝ) :
    HasDerivAt (fun t => (gradHpq p q x t z).1) (hessHpq p q x y z 0 1) y := by
  unfold gradHpq hessHpq
  have h := hasDerivAt_re_mul_pow ((p : ℂ) * phase) _ Complex.I y (p - 1) (hasDerivAt_w1_y x y)
  refine h.congr_deriv ?_
  have hsub : p - 1 - 1 = p - 2 := by omega
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hsub,
    Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub]
  congr 2; ring

theorem hasDerivAt_gradHpq_x_z (p q : ℕ) (x y z : ℝ) :
    HasDerivAt (fun t => (gradHpq p q x y t).1) (hessHpq p q x y z 0 2) z := by
  unfold gradHpq hessHpq
  simpa using hasDerivAt_const z (((p : ℂ) * phase * ((x : ℂ) + (y : ℂ) * Complex.I) ^ (p - 1)).re)

theorem hasDerivAt_gradHpq_y_x (p q : ℕ) (hp : 2 ≤ p) (x y z : ℝ) :
    HasDerivAt (fun t => (gradHpq p q t y z).2.1) (hessHpq p q x y z 1 0) x := by
  unfold gradHpq hessHpq
  have h1 := (hasDerivAt_im_mul_pow ((p : ℂ) * phase) _ 1 x (p - 1) (hasDerivAt_w1_x x y)).neg
  have h2 := hasDerivAt_const x (((q : ℂ) * phase * ((y : ℂ) + (z : ℂ) * Complex.I) ^ (q - 1)).re)
  refine (h1.add h2).congr_deriv ?_
  have hsub : p - 1 - 1 = p - 2 := by omega
  simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, hsub, mul_one, add_zero]
  congr 2; ring

theorem hasDerivAt_gradHpq_y_y (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (x y z : ℝ) :
    HasDerivAt (fun t => (gradHpq p q x t z).2.1) (hessHpq p q x y z 1 1) y := by
  unfold gradHpq hessHpq
  have h1 := (hasDerivAt_im_mul_pow ((p : ℂ) * phase) _ Complex.I y (p - 1) (hasDerivAt_w1_y x y)).neg
  have h2 := hasDerivAt_re_mul_pow ((q : ℂ) * phase) _ 1 y (q - 1) (hasDerivAt_w2_y y z)
  refine (h1.add h2).congr_deriv ?_
  have hsubp : p - 1 - 1 = p - 2 := by omega
  have hsubq : q - 1 - 1 = q - 2 := by omega
  simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, hsubp, hsubq,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero]
  have hA : ((p - 1 : ℕ) : ℂ) * ((p : ℂ) * phase) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ (p - 2) =
      (p : ℂ) * ((p - 1 : ℕ) : ℂ) * phase * ((x : ℂ) + (y : ℂ) * Complex.I) ^ (p - 2) := by ring
  have hB : ((q - 1 : ℕ) : ℂ) * ((q : ℂ) * phase) * ((y : ℂ) + (z : ℂ) * Complex.I) ^ (q - 2) =
      (q : ℂ) * ((q - 1 : ℕ) : ℂ) * phase * ((y : ℂ) + (z : ℂ) * Complex.I) ^ (q - 2) := by ring
  rw [hA, hB]

theorem hasDerivAt_gradHpq_y_z (p q : ℕ) (hq : 2 ≤ q) (x y z : ℝ) :
    HasDerivAt (fun t => (gradHpq p q x y t).2.1) (hessHpq p q x y z 1 2) z := by
  unfold gradHpq hessHpq
  have h1 := hasDerivAt_const z (-(((p : ℂ) * phase * ((x : ℂ) + (y : ℂ) * Complex.I) ^ (p - 1)).im))
  have h2 := hasDerivAt_re_mul_pow ((q : ℂ) * phase) _ Complex.I z (q - 1) (hasDerivAt_w2_z y z)
  refine (h1.add h2).congr_deriv ?_
  have hsub : q - 1 - 1 = q - 2 := by omega
  simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero, hsub,
    Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub, zero_add]
  congr 2; ring

theorem hasDerivAt_gradHpq_z_x (p q : ℕ) (x y z : ℝ) :
    HasDerivAt (fun t => (gradHpq p q t y z).2.2) (hessHpq p q x y z 2 0) x := by
  unfold gradHpq hessHpq
  simpa using hasDerivAt_const x (-(((q : ℂ) * phase * ((y : ℂ) + (z : ℂ) * Complex.I) ^ (q - 1)).im))

theorem hasDerivAt_gradHpq_z_y (p q : ℕ) (hq : 2 ≤ q) (x y z : ℝ) :
    HasDerivAt (fun t => (gradHpq p q x t z).2.2) (hessHpq p q x y z 2 1) y := by
  unfold gradHpq hessHpq
  have h := (hasDerivAt_im_mul_pow ((q : ℂ) * phase) _ 1 y (q - 1) (hasDerivAt_w2_y y z)).neg
  refine h.congr_deriv ?_
  have hsub : q - 1 - 1 = q - 2 := by omega
  simp only [Matrix.of_apply, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, hsub,
    mul_one]
  congr 2; ring

theorem hasDerivAt_gradHpq_z_z (p q : ℕ) (hq : 2 ≤ q) (x y z : ℝ) :
    HasDerivAt (fun t => (gradHpq p q x y t).2.2) (hessHpq p q x y z 2 2) z := by
  unfold gradHpq hessHpq
  have h := (hasDerivAt_im_mul_pow ((q : ℂ) * phase) _ Complex.I z (q - 1) (hasDerivAt_w2_z y z)).neg
  refine h.congr_deriv ?_
  have hsub : q - 1 - 1 = q - 2 := by omega
  simp only [Matrix.of_apply, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, hsub,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero]
  congr 2; ring

/-- Analytic 3D harmonicity: `∂²H_{p,q}/∂x² + ∂²H_{p,q}/∂y² + ∂²H_{p,q}/∂z² = 0` identically. -/
theorem laplacian_Hpq_zero (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (x y z : ℝ) :
    deriv (fun t => deriv (fun s => Hpq p q s y z) t) x +
    deriv (fun t => deriv (fun s => Hpq p q x s z) t) y +
    deriv (fun t => deriv (fun s => Hpq p q x y s) t) z = 0 := by
  have hx : (fun t => deriv (fun s => Hpq p q s y z) t) = (fun t => (gradHpq p q t y z).1) :=
    funext fun t => (hasDerivAt_Hpq_x p q t y z).deriv
  have hy : (fun t => deriv (fun s => Hpq p q x s z) t) = (fun t => (gradHpq p q x t z).2.1) :=
    funext fun t => (hasDerivAt_Hpq_y p q x t z).deriv
  have hz : (fun t => deriv (fun s => Hpq p q x y s) t) = (fun t => (gradHpq p q x y t).2.2) :=
    funext fun t => (hasDerivAt_Hpq_z p q x y t).deriv
  rw [hx, hy, hz,
    (hasDerivAt_gradHpq_x_x p q hp x y z).deriv,
    (hasDerivAt_gradHpq_y_y p q hp hq x y z).deriv,
    (hasDerivAt_gradHpq_z_z p q hq x y z).deriv]
  simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three, add_assoc] using hessHpq_trace_zero p q x y z

/-! ## Odd-Scale `Hd` and Even-Scale `HdEven` Definitions & Derivative Links -/

/-- Odd-scale degree-`d` harmonic polynomial `H_d(x, y, z) = H_{d-1, d}(x, y, z)`. -/
noncomputable def Hd (d : ℕ) (x y z : ℝ) : ℝ := Hpq (d - 1) d x y z

/-- Exact algebraic gradient of `H_d` at `(x, y, z)`. -/
noncomputable def gradHd (d : ℕ) (x y z : ℝ) : ℝ × ℝ × ℝ := gradHpq (d - 1) d x y z

/-- Exact algebraic 3×3 Hessian matrix of `H_d` at `(x, y, z)`. -/
noncomputable def hessHd (d : ℕ) (x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := hessHpq (d - 1) d x y z

/-- Even-scale degree-`d` harmonic polynomial `H_d^{even}(x, y, z) = H_{d, d-1}(x, y, z)`. -/
noncomputable def HdEven (d : ℕ) (x y z : ℝ) : ℝ := Hpq d (d - 1) x y z

/-- Exact algebraic gradient of `H_d^{even}` at `(x, y, z)`. -/
noncomputable def gradHdEven (d : ℕ) (x y z : ℝ) : ℝ × ℝ × ℝ := gradHpq d (d - 1) x y z

/-- Exact algebraic 3×3 Hessian matrix of `H_d^{even}` at `(x, y, z)`. -/
noncomputable def hessHdEven (d : ℕ) (x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := hessHpq d (d - 1) x y z

theorem hessHd_trace_zero (d : ℕ) (x y z : ℝ) :
    Matrix.trace (hessHd d x y z) = 0 := hessHpq_trace_zero (d - 1) d x y z

theorem hessHdEven_trace_zero (d : ℕ) (x y z : ℝ) :
    Matrix.trace (hessHdEven d x y z) = 0 := hessHpq_trace_zero d (d - 1) x y z

theorem hasDerivAt_Hd_x (d : ℕ) (_hd : 3 ≤ d) (x y z : ℝ) :
    HasDerivAt (fun t => Hd d t y z) (gradHd d x y z).1 x := hasDerivAt_Hpq_x (d - 1) d x y z

theorem hasDerivAt_Hd_y (d : ℕ) (_hd : 3 ≤ d) (x y z : ℝ) :
    HasDerivAt (fun t => Hd d x t z) (gradHd d x y z).2.1 y := hasDerivAt_Hpq_y (d - 1) d x y z

theorem hasDerivAt_Hd_z (d : ℕ) (_hd : 3 ≤ d) (x y z : ℝ) :
    HasDerivAt (fun t => Hd d x y t) (gradHd d x y z).2.2 z := hasDerivAt_Hpq_z (d - 1) d x y z

theorem hasDerivAt_HdEven_x (d : ℕ) (_hd : 3 ≤ d) (x y z : ℝ) :
    HasDerivAt (fun t => HdEven d t y z) (gradHdEven d x y z).1 x := hasDerivAt_Hpq_x d (d - 1) x y z

theorem hasDerivAt_HdEven_y (d : ℕ) (_hd : 3 ≤ d) (x y z : ℝ) :
    HasDerivAt (fun t => HdEven d x t z) (gradHdEven d x y z).2.1 y := hasDerivAt_Hpq_y d (d - 1) x y z

theorem hasDerivAt_HdEven_z (d : ℕ) (_hd : 3 ≤ d) (x y z : ℝ) :
    HasDerivAt (fun t => HdEven d x y t) (gradHdEven d x y z).2.2 z := hasDerivAt_Hpq_z d (d - 1) x y z

/-- Analytic 3D harmonicity of `Hd d` (`Δ Hd = 0` via true second derivatives). -/
theorem laplacian_Hd_zero (d : ℕ) (hd : 3 ≤ d) (x y z : ℝ) :
    deriv (fun t => deriv (fun s => Hd d s y z) t) x +
    deriv (fun t => deriv (fun s => Hd d x s z) t) y +
    deriv (fun t => deriv (fun s => Hd d x y s) t) z = 0 :=
  laplacian_Hpq_zero (d - 1) d (by omega) (by omega) x y z

/-- Analytic 3D harmonicity of `HdEven d` (`Δ HdEven = 0` via true second derivatives). -/
theorem laplacian_HdEven_zero (d : ℕ) (hd : 3 ≤ d) (x y z : ℝ) :
    deriv (fun t => deriv (fun s => HdEven d s y z) t) x +
    deriv (fun t => deriv (fun s => HdEven d x s z) t) y +
    deriv (fun t => deriv (fun s => HdEven d x y s) t) z = 0 :=
  laplacian_Hpq_zero d (d - 1) (by omega) (by omega) x y z

/-- Exact algebraic determinant of any 3×3 matrix of the `hessHpq` block shape. -/
lemma det_hess_block (A B : ℂ) :
    Matrix.det !![ A.re,  -A.im,          0;
                  -A.im,  -A.re + B.re, -B.im;
                   0,     -B.im,        -B.re ] =
    (A.re ^ 2 + A.im ^ 2) * B.re - (B.re ^ 2 + B.im ^ 2) * A.re := by
  simp [Matrix.det_fin_three]
  ring

/-! ## Unified Angle Parameterization for Any `m ≥ 1` -/

/-- General first-plane angle `θ₁(m, j) = (4j + 1) π / (4 m)` for `j : Fin m`. -/
noncomputable def theta1m (m : ℕ) (j : Fin m) : ℝ :=
  ((4 * (j : ℕ) + 1 : ℕ) : ℝ) * Real.pi / (4 * (m : ℝ))

/-- General second-plane angle `θ₂(m, k) = (4k - 1) π / (4 m)` for `k : Fin m`. -/
noncomputable def theta2m (m : ℕ) (k : Fin m) : ℝ :=
  (((4 * (k : ℤ) - 1 : ℤ) : ℝ) * Real.pi) / (4 * (m : ℝ))

lemma theta1m_pos (m : ℕ) (hm : 1 ≤ m) (j : Fin m) : 0 < theta1m m j := by
  unfold theta1m
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  positivity

lemma theta1m_lt_pi (m : ℕ) (hm : 1 ≤ m) (j : Fin m) : theta1m m j < Real.pi := by
  unfold theta1m
  have hm0 : (0 : ℝ) < 4 * (m : ℝ) := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    linarith
  rw [div_lt_iff₀ hm0]
  have hj : 4 * (j : ℕ) + 1 < 4 * m := by omega
  have hjr : ((4 * (j : ℕ) + 1 : ℕ) : ℝ) < 4 * (m : ℝ) := by exact_mod_cast hj
  nlinarith [Real.pi_pos]

lemma sin_theta1m_pos (m : ℕ) (hm : 1 ≤ m) (j : Fin m) : 0 < Real.sin (theta1m m j) :=
  Real.sin_pos_of_pos_of_lt_pi (theta1m_pos m hm j) (theta1m_lt_pi m hm j)

lemma cos_theta2m_ne_zero (m : ℕ) (hm : 1 ≤ m) (k : Fin m) :
    Real.cos (theta2m m k) ≠ 0 := by
  intro hcos
  rw [Real.cos_eq_zero_iff] at hcos
  rcases hcos with ⟨n, hn⟩
  unfold theta2m at hn
  have hm0 : (0 : ℝ) < 4 * (m : ℝ) := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    linarith
  have h1 : ((4 * (k : ℤ) - 1 : ℤ) : ℝ) * Real.pi =
      ((2 * n + 1 : ℤ) : ℝ) * Real.pi * (2 * (m : ℝ)) := by
    have := congrArg (· * (4 * (m : ℝ))) hn
    have hne : (4 * (m : ℝ)) ≠ 0 := ne_of_gt hm0
    rw [div_mul_cancel₀ _ hne] at this
    push_cast at this ⊢
    linarith
  have h2 : ((4 * (k : ℤ) - 1 : ℤ) : ℝ) = ((2 * n + 1 : ℤ) : ℝ) * (2 * (m : ℝ)) :=
    mul_right_cancel₀ Real.pi_ne_zero (by linarith)
  have h3 : (4 * (k : ℤ) - 1 : ℤ) = (2 * n + 1) * (2 * (m : ℤ)) := by exact_mod_cast h2
  have heven : (2 : ℤ) ∣ (4 * (k : ℤ) - 1) := by
    rw [h3]
    exact ⟨(2 * n + 1) * (m : ℤ), by ring⟩
  rcases heven with ⟨r, hr⟩
  omega

/-- Ratio `cot(θ₁(m, j))`. -/
noncomputable def aRatiom (m : ℕ) (j : Fin m) : ℝ :=
  Real.cos (theta1m m j) / Real.sin (theta1m m j)

/-- Ratio `tan(θ₂(m, k))`. -/
noncomputable def bRatiom (m : ℕ) (k : Fin m) : ℝ :=
  Real.sin (theta2m m k) / Real.cos (theta2m m k)

lemma aRatiom_injective (m : ℕ) (hm : 1 ≤ m) : Function.Injective (aRatiom m) := by
  intro j₁ j₂ h
  have hs1 : Real.sin (theta1m m j₁) ≠ 0 := ne_of_gt (sin_theta1m_pos m hm j₁)
  have hs2 : Real.sin (theta1m m j₂) ≠ 0 := ne_of_gt (sin_theta1m_pos m hm j₂)
  have hsin_sub : Real.sin (theta1m m j₁ - theta1m m j₂) = 0 := by
    rw [Real.sin_sub]
    unfold aRatiom at h
    have hmul : Real.cos (theta1m m j₁) * Real.sin (theta1m m j₂) =
        Real.cos (theta1m m j₂) * Real.sin (theta1m m j₁) := by
      field_simp [hs1, hs2] at h
      linarith
    linarith
  rw [Real.sin_eq_zero_iff] at hsin_sub
  rcases hsin_sub with ⟨r, hr⟩
  have hlt1 : theta1m m j₁ - theta1m m j₂ < Real.pi := by
    linarith [theta1m_lt_pi m hm j₁, theta1m_pos m hm j₂]
  have hgt1 : -Real.pi < theta1m m j₁ - theta1m m j₂ := by
    linarith [theta1m_pos m hm j₁, theta1m_lt_pi m hm j₂]
  have hr0 : r = 0 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have h1 : (r : ℝ) < 1 := by nlinarith
    have h2 : (-1 : ℝ) < (r : ℝ) := by nlinarith
    have h1' : r < 1 := by exact_mod_cast h1
    have h2' : -1 < r := by exact_mod_cast h2
    omega
  rw [hr0, Int.cast_zero, zero_mul] at hr
  have hth : theta1m m j₁ = theta1m m j₂ := by linarith
  unfold theta1m at hth
  have hmne : (4 * (m : ℝ)) ≠ 0 := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    linarith
  have h1 : ((4 * (j₁ : ℕ) + 1 : ℕ) : ℝ) * Real.pi = ((4 * (j₂ : ℕ) + 1 : ℕ) : ℝ) * Real.pi := by
    have := congrArg (· * (4 * (m : ℝ))) hth
    rw [div_mul_cancel₀ _ hmne, div_mul_cancel₀ _ hmne] at this
    exact this
  have h2 : 4 * (j₁ : ℕ) + 1 = 4 * (j₂ : ℕ) + 1 := by
    exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero h1
  exact Fin.ext (by omega)

lemma bRatiom_injective (m : ℕ) (hm : 1 ≤ m) : Function.Injective (bRatiom m) := by
  intro k₁ k₂ h
  have hc1 := cos_theta2m_ne_zero m hm k₁
  have hc2 := cos_theta2m_ne_zero m hm k₂
  have hsin_sub : Real.sin (theta2m m k₁ - theta2m m k₂) = 0 := by
    rw [Real.sin_sub]
    unfold bRatiom at h
    have hmul : Real.sin (theta2m m k₁) * Real.cos (theta2m m k₂) =
        Real.sin (theta2m m k₂) * Real.cos (theta2m m k₁) := by
      field_simp [hc1, hc2] at h
      linarith
    linarith
  rw [Real.sin_eq_zero_iff] at hsin_sub
  rcases hsin_sub with ⟨r, hr⟩
  unfold theta2m at hr
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hdiff : (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) / (m : ℝ) = (r : ℝ) := by
    have h1 : (((4 * (k₁ : ℤ) - 1 : ℤ) : ℝ) * Real.pi -
        ((4 * (k₂ : ℤ) - 1 : ℤ) : ℝ) * Real.pi) / (4 * (m : ℝ)) =
        (r : ℝ) * Real.pi := by
      simpa [sub_div] using hr.symm
    have h2 : (4 * (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ)) * Real.pi =
        (r : ℝ) * Real.pi * (4 * (m : ℝ)) := by
      have hne : (4 * (m : ℝ)) ≠ 0 := by linarith
      have := congrArg (· * (4 * (m : ℝ))) h1
      rw [div_mul_cancel₀ _ hne] at this
      push_cast at this ⊢
      linarith
    have h3 := mul_right_cancel₀ Real.pi_ne_zero (by linarith :
      (4 * (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ)) * Real.pi =
      (4 * ((r : ℝ) * (m : ℝ))) * Real.pi)
    rw [div_eq_iff (ne_of_gt hm0)]
    linarith
  have hint : (k₁ : ℤ) - (k₂ : ℤ) = r * (m : ℤ) := by
    rw [div_eq_iff (ne_of_gt hm0)] at hdiff
    exact_mod_cast hdiff
  have hlt1 : (k₁ : ℤ) < (m : ℤ) := by exact_mod_cast k₁.isLt
  have hlt2 : (k₂ : ℤ) < (m : ℤ) := by exact_mod_cast k₂.isLt
  have hge1 : (0 : ℤ) ≤ (k₁ : ℤ) := Int.natCast_nonneg _
  have hge2 : (0 : ℤ) ≤ (k₂ : ℤ) := Int.natCast_nonneg _
  have hr0 : r = 0 := by nlinarith
  rw [hr0, zero_mul] at hint
  exact Fin.ext (by omega)

lemma phase_mul_aRatiom_pow (m : ℕ) (hm : 1 ≤ m) (j : Fin m) :
    phase * (((aRatiom m j : ℂ) + Complex.I) ^ m) =
    (((-1 : ℝ) ^ (j : ℕ) / (Real.sin (theta1m m j)) ^ m : ℝ) : ℂ) * Complex.I := by
  have hs := sin_theta1m_pos m hm j
  have hs_ne : (Real.sin (theta1m m j) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hs
  have hsin_eq : Complex.sin (theta1m m j : ℂ) = (Real.sin (theta1m m j) : ℂ) :=
    (Complex.ofReal_sin (theta1m m j)).symm
  have hcos_eq : Complex.cos (theta1m m j : ℂ) = (Real.cos (theta1m m j) : ℂ) :=
    (Complex.ofReal_cos (theta1m m j)).symm
  have hw : (aRatiom m j : ℂ) + Complex.I =
      Complex.exp ((theta1m m j : ℂ) * Complex.I) / (Real.sin (theta1m m j) : ℂ) := by
    rw [Complex.exp_mul_I, hsin_eq, hcos_eq, eq_div_iff hs_ne]
    unfold aRatiom
    rw [Complex.ofReal_div, add_mul, div_mul_cancel₀ _ hs_ne]
    ring
  unfold phase
  rw [hw, div_pow, ← Complex.exp_nat_mul, ← mul_div_assoc, ← Complex.exp_add]
  have hexp_arg : Complex.I * ((Real.pi : ℂ) / 4) + (m : ℂ) * ((theta1m m j : ℂ) * Complex.I) =
      (((j : ℕ) : ℂ) * Real.pi + Real.pi / 2) * Complex.I := by
    unfold theta1m
    have hmne : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    push_cast
    field_simp [hmne]
    ring
  rw [hexp_arg, add_mul, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  rw [show (((j : ℕ) : ℂ) * Real.pi) * Complex.I = (j : ℕ) * (Real.pi * Complex.I) by ring]
  rw [Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  push_cast
  ring

lemma phase_mul_bRatiom_pow (m : ℕ) (hm : 1 ≤ m) (k : Fin m) :
    phase * (((1 : ℂ) + (bRatiom m k : ℂ) * Complex.I) ^ m) =
    (((-1 : ℝ) ^ (k : ℕ) / (Real.cos (theta2m m k)) ^ m : ℝ) : ℂ) := by
  have hc := cos_theta2m_ne_zero m hm k
  have hc_ne : (Real.cos (theta2m m k) : ℂ) ≠ 0 := by exact_mod_cast hc
  have hsin_eq : Complex.sin (theta2m m k : ℂ) = (Real.sin (theta2m m k) : ℂ) :=
    (Complex.ofReal_sin (theta2m m k)).symm
  have hcos_eq : Complex.cos (theta2m m k : ℂ) = (Real.cos (theta2m m k) : ℂ) :=
    (Complex.ofReal_cos (theta2m m k)).symm
  have hw : (1 : ℂ) + (bRatiom m k : ℂ) * Complex.I =
      Complex.exp ((theta2m m k : ℂ) * Complex.I) / (Real.cos (theta2m m k) : ℂ) := by
    rw [Complex.exp_mul_I, hsin_eq, hcos_eq, eq_div_iff hc_ne]
    unfold bRatiom
    rw [Complex.ofReal_div, add_mul, one_mul, mul_right_comm, div_mul_cancel₀ _ hc_ne]
  unfold phase
  rw [hw, div_pow, ← Complex.exp_nat_mul, ← mul_div_assoc, ← Complex.exp_add]
  have hexp_arg : Complex.I * ((Real.pi : ℂ) / 4) + (m : ℂ) * ((theta2m m k : ℂ) * Complex.I) =
      ((k : ℕ) : ℂ) * (Real.pi * Complex.I) := by
    unfold theta2m
    have hmne : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    push_cast
    field_simp [hmne]
    ring
  rw [hexp_arg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  push_cast
  ring

/-! ## Unified Closed-Form 3×3 Hessian Determinant Lemma for `H_{p,q}` -/

/-- Whenever `∇ H_{p,q}(x, y, z) = 0` with `y ≠ 0` and `p, q ≥ 2`, the 3×3 Hessian determinant
    obeys the exact closed-form identity:
    `det(Hess H_{p,q}) * (‖w₁‖² * ‖w₂‖²) = ((p - 1) * (q - 1) * (p - q)) * M³ * y`. -/
theorem hessHpq_det_formula (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (x y z : ℝ)
    (hy_ne : y ≠ 0) (hgrad : gradHpq p q x y z = (0, 0, 0)) :
    let w₁ : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    let w₂ : ℂ := (y : ℂ) + (z : ℂ) * Complex.I
    let M : ℝ := ((q : ℂ) * phase * w₂ ^ (q - 1)).re
    M ≠ 0 ∧
    Matrix.det (hessHpq p q x y z) * ((w₁.re ^ 2 + w₁.im ^ 2) * (w₂.re ^ 2 + w₂.im ^ 2)) =
      ((p - 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ) * (((p : ℝ) - (q : ℝ))) * M ^ 3 * y := by
  intro w₁ w₂ M
  set g₁ : ℂ := (p : ℂ) * phase * w₁ ^ (p - 1)
  set g₂ : ℂ := (q : ℂ) * phase * w₂ ^ (q - 1)
  set A : ℂ := (p : ℂ) * ((p - 1 : ℕ) : ℂ) * phase * w₁ ^ (p - 2)
  set B : ℂ := (q : ℂ) * ((q - 1 : ℕ) : ℂ) * phase * w₂ ^ (q - 2)
  have hw1_ne : w₁ ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp [w₁] at him
    exact hy_ne him
  have hw2_ne : w₂ ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [w₂] at hre
    exact hy_ne hre
  simp only [gradHpq, Prod.mk.injEq] at hgrad
  rcases hgrad with ⟨hg1_re, hgy, hg2_im⟩
  have hg1_im : g₁.im = M := by linarith
  have hg1_eq : g₁ = (M : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [g₁, w₁, hg1_re]
    · simp [hg1_im]
  have hg2_eq : g₂ = (M : ℂ) := by
    apply Complex.ext
    · rfl
    · have : -g₂.im = 0 := hg2_im
      simp [show g₂.im = 0 by linarith]
  have hM_ne : M ≠ 0 := by
    intro hM0
    have hg2_zero : g₂ = 0 := by rw [hg2_eq, hM0]; simp
    have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    exact mul_ne_zero (mul_ne_zero hq0 phase_ne_zero) (pow_ne_zero _ hw2_ne) hg2_zero
  refine ⟨hM_ne, ?_⟩
  unfold hessHpq
  rw [det_hess_block]
  have hAw1 : A * w₁ = ((p - 1 : ℕ) : ℂ) * g₁ := by
    have hp1 : w₁ ^ (p - 2) * w₁ = w₁ ^ (p - 1) := by
      have h : p - 1 = (p - 2) + 1 := by omega
      rw [h, pow_succ]
    calc A * w₁ = ((p - 1 : ℕ) : ℂ) * ((p : ℂ) * phase * (w₁ ^ (p - 2) * w₁)) := by ring
      _ = ((p - 1 : ℕ) : ℂ) * g₁ := by rw [hp1]
  have hBw2 : B * w₂ = ((q - 1 : ℕ) : ℂ) * g₂ := by
    have hq1 : w₂ ^ (q - 2) * w₂ = w₂ ^ (q - 1) := by
      have h : q - 1 = (q - 2) + 1 := by omega
      rw [h, pow_succ]
    calc B * w₂ = ((q - 1 : ℕ) : ℂ) * ((q : ℂ) * phase * (w₂ ^ (q - 2) * w₂)) := by ring
      _ = ((q - 1 : ℕ) : ℂ) * g₂ := by rw [hq1]
  have hw1_im : w₁.im = y := by simp [w₁]
  have hw2_re : w₂.re = y := by simp [w₂]
  set N1 : ℝ := w₁.re ^ 2 + w₁.im ^ 2
  set N2 : ℝ := w₂.re ^ 2 + w₂.im ^ 2
  have hAw1_re : A.re * w₁.re - A.im * w₁.im = 0 := by
    have := congrArg Complex.re hAw1
    rw [hg1_eq] at this
    simpa [Complex.mul_re] using this
  have hAw1_im : A.re * w₁.im + A.im * w₁.re = ((p - 1 : ℕ) : ℝ) * M := by
    have := congrArg Complex.im hAw1
    rw [hg1_eq] at this
    simpa [Complex.mul_im] using this
  have hBw2_re : B.re * w₂.re - B.im * w₂.im = ((q - 1 : ℕ) : ℝ) * M := by
    have := congrArg Complex.re hBw2
    rw [hg2_eq] at this
    simpa [Complex.mul_re] using this
  have hBw2_im : B.re * w₂.im + B.im * w₂.re = 0 := by
    have := congrArg Complex.im hBw2
    rw [hg2_eq] at this
    simpa [Complex.mul_im] using this
  have hAre : A.re * N1 = ((p - 1 : ℕ) : ℝ) * M * y := by
    calc A.re * N1
        = w₁.re * (A.re * w₁.re - A.im * w₁.im) + w₁.im * (A.re * w₁.im + A.im * w₁.re) := by
          dsimp only [N1]; ring
      _ = w₁.re * 0 + y * (((p - 1 : ℕ) : ℝ) * M) := by rw [hAw1_re, hAw1_im, hw1_im]
      _ = ((p - 1 : ℕ) : ℝ) * M * y := by ring
  have hBre : B.re * N2 = ((q - 1 : ℕ) : ℝ) * M * y := by
    calc B.re * N2
        = w₂.re * (B.re * w₂.re - B.im * w₂.im) + w₂.im * (B.re * w₂.im + B.im * w₂.re) := by
          dsimp only [N2]; ring
      _ = y * (((q - 1 : ℕ) : ℝ) * M) + w₂.im * 0 := by rw [hBw2_re, hBw2_im, hw2_re]
      _ = ((q - 1 : ℕ) : ℝ) * M * y := by ring
  have hAnorm : (A.re ^ 2 + A.im ^ 2) * N1 = (((p - 1 : ℕ) : ℝ) * M) ^ 2 := by
    have : (A.re ^ 2 + A.im ^ 2) * (w₁.re ^ 2 + w₁.im ^ 2) =
        (A.re * w₁.re - A.im * w₁.im) ^ 2 + (A.re * w₁.im + A.im * w₁.re) ^ 2 := by ring
    rw [hAw1_re, hAw1_im] at this
    simpa [N1] using this
  have hBnorm : (B.re ^ 2 + B.im ^ 2) * N2 = (((q - 1 : ℕ) : ℝ) * M) ^ 2 := by
    have : (B.re ^ 2 + B.im ^ 2) * (w₂.re ^ 2 + w₂.im ^ 2) =
        (B.re * w₂.re - B.im * w₂.im) ^ 2 + (B.re * w₂.im + B.im * w₂.re) ^ 2 := by ring
    rw [hBw2_re, hBw2_im] at this
    simpa [N2] using this
  have hcast : ((p - 1 : ℕ) : ℝ) - ((q - 1 : ℕ) : ℝ) = (p : ℝ) - (q : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ q)]
    simp
  calc ((A.re ^ 2 + A.im ^ 2) * B.re - (B.re ^ 2 + B.im ^ 2) * A.re) * (N1 * N2)
      = ((A.re ^ 2 + A.im ^ 2) * N1) * (B.re * N2) - ((B.re ^ 2 + B.im ^ 2) * N2) * (A.re * N1) := by ring
    _ = (((p - 1 : ℕ) : ℝ) * M) ^ 2 * (((q - 1 : ℕ) : ℝ) * M * y) -
        (((q - 1 : ℕ) : ℝ) * M) ^ 2 * (((p - 1 : ℕ) : ℝ) * M * y) := by rw [hAnorm, hBre, hBnorm, hAre]
    _ = ((p - 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ) * (((p - 1 : ℕ) : ℝ) - ((q - 1 : ℕ) : ℝ)) * M ^ 3 * y := by ring
    _ = ((p - 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ) * ((p : ℝ) - (q : ℝ)) * M ^ 3 * y := by rw [hcast]

/-! ## Odd-Scale Critical Lattice (`Hd d = H_{d-1, d}`) -/

/-- Angle `θ₁(d, j) = (4j + 1) π / (4 (d - 2))` for `j : Fin (d - 2)`. -/
noncomputable def theta1 (d : ℕ) (j : Fin (d - 2)) : ℝ := theta1m (d - 2) j

/-- Angle `θ₂(d, k) = (4k - 1) π / (4 (d - 1))` for `k : Fin (d - 1)`. -/
noncomputable def theta2 (d : ℕ) (k : Fin (d - 1)) : ℝ := theta2m (d - 1) k

/-- Ratio `a_j = cot(θ₁(d, j)) = x / y`. -/
noncomputable def aRatio (d : ℕ) (j : Fin (d - 2)) : ℝ := aRatiom (d - 2) j

/-- Ratio `b_k = tan(θ₂(d, k)) = z / y`. -/
noncomputable def bRatio (d : ℕ) (k : Fin (d - 1)) : ℝ := bRatiom (d - 1) k

/-- Closed-form `y`-coordinate of the odd-scale critical point `critPt d j k`. -/
noncomputable def critY (d : ℕ) (j : Fin (d - 2)) (k : Fin (d - 1)) : ℝ :=
  ((d - 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ (j : ℕ) / (Real.sin (theta1 d j)) ^ (d - 2)) /
  ((d : ℝ) * ((-1 : ℝ) ^ (k : ℕ) / (Real.cos (theta2 d k)) ^ (d - 1)))

lemma critY_ne_zero (d : ℕ) (hd : 3 ≤ d) (j : Fin (d - 2)) (k : Fin (d - 1)) :
    critY d j k ≠ 0 := by
  unfold critY theta1 theta2
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hd1 : ((d - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : d - 1 ≠ 0)
  have hs : Real.sin (theta1m (d - 2) j) ≠ 0 := ne_of_gt (sin_theta1m_pos (d - 2) (by omega) j)
  have hc : Real.cos (theta2m (d - 1) k) ≠ 0 := cos_theta2m_ne_zero (d - 1) (by omega) k
  have h1 : (-1 : ℝ) ^ (j : ℕ) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2 : (-1 : ℝ) ^ (k : ℕ) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact div_ne_zero (mul_ne_zero hd1 (div_ne_zero h1 (pow_ne_zero _ hs)))
                    (mul_ne_zero hd0 (div_ne_zero h2 (pow_ne_zero _ hc)))

/-- Closed-form critical point `p_{j,k} = (y a_j, y, y b_k)` of `H_d`. -/
noncomputable def critPt (d : ℕ) (j : Fin (d - 2)) (k : Fin (d - 1)) : ℝ × ℝ × ℝ :=
  let y := critY d j k
  (y * aRatio d j, y, y * bRatio d k)

/-- All `(d - 2) * (d - 1)` closed-form odd-scale critical points are pairwise distinct. -/
theorem critPt_injective (d : ℕ) (hd : 3 ≤ d) :
    Function.Injective (fun p : Fin (d - 2) × Fin (d - 1) => critPt d p.1 p.2) := by
  rintro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ h
  unfold critPt at h
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨hx, hy, hz⟩
  have hy_ne : critY d j₁ k₁ ≠ 0 := critY_ne_zero d hd j₁ k₁
  rw [← hy] at hx hz
  have ha : aRatio d j₁ = aRatio d j₂ := mul_left_cancel₀ hy_ne hx
  have hb : bRatio d k₁ = bRatio d k₂ := mul_left_cancel₀ hy_ne hz
  exact Prod.ext (aRatiom_injective (d - 2) (by omega) ha) (bRatiom_injective (d - 1) (by omega) hb)

/-- Exact vanishing of the gradient `∇ H_d` at every closed-form point `critPt d j k`. -/
theorem critPt_grad_zero (d : ℕ) (hd : 3 ≤ d) (j : Fin (d - 2)) (k : Fin (d - 1)) :
    gradHd d (critPt d j k).1 (critPt d j k).2.1 (critPt d j k).2.2 = (0, 0, 0) := by
  unfold critPt gradHd gradHpq
  dsimp only
  set y := critY d j k
  have hsub : d - 1 - 1 = d - 2 := by omega
  rw [hsub]
  have hw1 : ((y * aRatio d j : ℝ) : ℂ) + (y : ℂ) * Complex.I =
      (y : ℂ) * ((aRatio d j : ℂ) + Complex.I) := by push_cast; ring
  have hw2 : (y : ℂ) + ((y * bRatio d k : ℝ) : ℂ) * Complex.I =
      (y : ℂ) * ((1 : ℂ) + (bRatio d k : ℂ) * Complex.I) := by push_cast; ring
  rw [hw1, hw2, mul_pow, mul_pow]
  have hA : ((d - 1 : ℕ) : ℂ) * phase * ((y : ℂ) ^ (d - 2) * ((aRatio d j : ℂ) + Complex.I) ^ (d - 2)) =
      (((d - 1 : ℕ) : ℝ) * y ^ (d - 2) * ((-1 : ℝ) ^ (j : ℕ) / (Real.sin (theta1 d j)) ^ (d - 2)) : ℝ) * Complex.I := by
    have hmul := phase_mul_aRatiom_pow (d - 2) (by omega) j
    calc ((d - 1 : ℕ) : ℂ) * phase * ((y : ℂ) ^ (d - 2) * ((aRatio d j : ℂ) + Complex.I) ^ (d - 2))
        = ((d - 1 : ℕ) : ℂ) * (y : ℂ) ^ (d - 2) * (phase * ((aRatiom (d - 2) j : ℂ) + Complex.I) ^ (d - 2)) := by
            unfold aRatio; ring
      _ = ((d - 1 : ℕ) : ℂ) * (y : ℂ) ^ (d - 2) *
          ((((-1 : ℝ) ^ (j : ℕ) / (Real.sin (theta1 d j)) ^ (d - 2) : ℝ) : ℂ) * Complex.I) := by rw [hmul]; rfl
      _ = _ := by push_cast; ring
  have hB : (d : ℂ) * phase * ((y : ℂ) ^ (d - 1) * ((1 : ℂ) + (bRatio d k : ℂ) * Complex.I) ^ (d - 1)) =
      (((d : ℝ) * y ^ (d - 1) * ((-1 : ℝ) ^ (k : ℕ) / (Real.cos (theta2 d k)) ^ (d - 1)) : ℝ) : ℂ) := by
    have hmul := phase_mul_bRatiom_pow (d - 1) (by omega) k
    calc (d : ℂ) * phase * ((y : ℂ) ^ (d - 1) * ((1 : ℂ) + (bRatio d k : ℂ) * Complex.I) ^ (d - 1))
        = (d : ℂ) * (y : ℂ) ^ (d - 1) * (phase * ((1 : ℂ) + (bRatiom (d - 1) k : ℂ) * Complex.I) ^ (d - 1)) := by
            unfold bRatio; ring
      _ = (d : ℂ) * (y : ℂ) ^ (d - 1) *
          (((-1 : ℝ) ^ (k : ℕ) / (Real.cos (theta2 d k)) ^ (d - 1) : ℝ) : ℂ) := by rw [hmul]; rfl
      _ = _ := by push_cast; ring
  rw [hA, hB]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, neg_zero]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  have hy_pow : y ^ (d - 1) = y ^ (d - 2) * y := by
    have h : d - 1 = (d - 2) + 1 := by omega
    rw [h, pow_succ]
  rw [hy_pow]
  have hden_ne : (d : ℝ) * ((-1 : ℝ) ^ (k : ℕ) / (Real.cos (theta2 d k)) ^ (d - 1)) ≠ 0 := by
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have hc : Real.cos (theta2 d k) ≠ 0 := cos_theta2m_ne_zero (d - 1) (by omega) k
    exact mul_ne_zero hd0 (div_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hc))
  have hy_eq : (d : ℝ) * y * ((-1 : ℝ) ^ (k : ℕ) / (Real.cos (theta2 d k)) ^ (d - 1)) =
      ((d - 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ (j : ℕ) / (Real.sin (theta1 d j)) ^ (d - 2)) := by
    have hmul : y * ((d : ℝ) * ((-1 : ℝ) ^ (k : ℕ) / (Real.cos (theta2 d k)) ^ (d - 1))) =
        ((d - 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ (j : ℕ) / (Real.sin (theta1 d j)) ^ (d - 2)) :=
      div_mul_cancel₀ _ hden_ne
    linarith
  calc -(((d - 1 : ℕ) : ℝ) * y ^ (d - 2) * ((-1 : ℝ) ^ (j : ℕ) / Real.sin (theta1 d j) ^ (d - 2))) +
        (d : ℝ) * (y ^ (d - 2) * y) * ((-1 : ℝ) ^ (k : ℕ) / Real.cos (theta2 d k) ^ (d - 1))
      = y ^ (d - 2) * ((d : ℝ) * y * ((-1 : ℝ) ^ (k : ℕ) / Real.cos (theta2 d k) ^ (d - 1)) -
        ((d - 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ (j : ℕ) / Real.sin (theta1 d j) ^ (d - 2))) := by ring
    _ = 0 := by rw [hy_eq, sub_self, mul_zero]

/-- Exact closed-form 3×3 Hessian determinant and strict nondegeneracy at every `critPt d j k`. -/
theorem critPt_hess_det_ne_zero (d : ℕ) (hd : 3 ≤ d) (j : Fin (d - 2)) (k : Fin (d - 1)) :
    Matrix.det (hessHd d (critPt d j k).1 (critPt d j k).2.1 (critPt d j k).2.2) ≠ 0 := by
  have hy_ne : (critPt d j k).2.1 ≠ 0 := critY_ne_zero d hd j k
  have ⟨hM_ne, hform⟩ := hessHpq_det_formula (d - 1) d (by omega) (by omega)
    (critPt d j k).1 (critPt d j k).2.1 (critPt d j k).2.2 hy_ne (critPt_grad_zero d hd j k)
  intro hzero
  rw [hessHd] at hzero
  rw [hzero, zero_mul] at hform
  have hd1 : ((d - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : d - 1 ≠ 0)
  have hd2 : ((d - 1 - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : d - 1 - 1 ≠ 0)
  have hdiff : (((d - 1 : ℕ) : ℝ) - (d : ℝ)) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d)]; ring
  rw [hdiff] at hform
  have hrhs_ne : ((d - 1 - 1 : ℕ) : ℝ) * ((d - 1 : ℕ) : ℝ) * (-1) *
      (((d : ℂ) * phase * (((critPt d j k).2.1 : ℂ) + ((critPt d j k).2.2 : ℂ) * Complex.I) ^ (d - 1)).re) ^ 3 *
      (critPt d j k).2.1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hd2 hd1) (by norm_num)) (pow_ne_zero 3 hM_ne)) hy_ne
  exact hrhs_ne hform.symm

/-! ## Even-Scale Critical Lattice (`HdEven d = H_{d, d-1}`) -/

/-- Closed-form `y`-coordinate of the even-scale critical point `critPtEven d j k`. -/
noncomputable def critYEven (d : ℕ) (j : Fin (d - 1)) (k : Fin (d - 2)) : ℝ :=
  ((d - 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ (k : ℕ) / (Real.cos (theta2m (d - 2) k)) ^ (d - 2)) /
  ((d : ℝ) * ((-1 : ℝ) ^ (j : ℕ) / (Real.sin (theta1m (d - 1) j)) ^ (d - 1)))

lemma critYEven_ne_zero (d : ℕ) (hd : 3 ≤ d) (j : Fin (d - 1)) (k : Fin (d - 2)) :
    critYEven d j k ≠ 0 := by
  unfold critYEven
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hd1 : ((d - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : d - 1 ≠ 0)
  have hs : Real.sin (theta1m (d - 1) j) ≠ 0 := ne_of_gt (sin_theta1m_pos (d - 1) (by omega) j)
  have hc : Real.cos (theta2m (d - 2) k) ≠ 0 := cos_theta2m_ne_zero (d - 2) (by omega) k
  have h1 : (-1 : ℝ) ^ (k : ℕ) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2 : (-1 : ℝ) ^ (j : ℕ) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact div_ne_zero (mul_ne_zero hd1 (div_ne_zero h1 (pow_ne_zero _ hc)))
                    (mul_ne_zero hd0 (div_ne_zero h2 (pow_ne_zero _ hs)))

/-- Closed-form critical point `p̃_{j,k} = (ỹ ã_j, ỹ, ỹ b̃_k)` of `H_d^{even}`. -/
noncomputable def critPtEven (d : ℕ) (j : Fin (d - 1)) (k : Fin (d - 2)) : ℝ × ℝ × ℝ :=
  let y := critYEven d j k
  (y * aRatiom (d - 1) j, y, y * bRatiom (d - 2) k)

/-- All `(d - 1) * (d - 2)` closed-form even-scale critical points are pairwise distinct. -/
theorem critPtEven_injective (d : ℕ) (hd : 3 ≤ d) :
    Function.Injective (fun p : Fin (d - 1) × Fin (d - 2) => critPtEven d p.1 p.2) := by
  rintro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ h
  unfold critPtEven at h
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨hx, hy, hz⟩
  have hy_ne : critYEven d j₁ k₁ ≠ 0 := critYEven_ne_zero d hd j₁ k₁
  rw [← hy] at hx hz
  have ha : aRatiom (d - 1) j₁ = aRatiom (d - 1) j₂ := mul_left_cancel₀ hy_ne hx
  have hb : bRatiom (d - 2) k₁ = bRatiom (d - 2) k₂ := mul_left_cancel₀ hy_ne hz
  exact Prod.ext (aRatiom_injective (d - 1) (by omega) ha) (bRatiom_injective (d - 2) (by omega) hb)

/-- Exact vanishing of the gradient `∇ H_d^{even}` at every closed-form point `critPtEven d j k`. -/
theorem critPtEven_grad_zero (d : ℕ) (hd : 3 ≤ d) (j : Fin (d - 1)) (k : Fin (d - 2)) :
    gradHdEven d (critPtEven d j k).1 (critPtEven d j k).2.1 (critPtEven d j k).2.2 = (0, 0, 0) := by
  unfold critPtEven gradHdEven gradHpq
  dsimp only
  set y := critYEven d j k
  have hsub : d - 1 - 1 = d - 2 := by omega
  rw [hsub]
  have hw1 : ((y * aRatiom (d - 1) j : ℝ) : ℂ) + (y : ℂ) * Complex.I =
      (y : ℂ) * ((aRatiom (d - 1) j : ℂ) + Complex.I) := by push_cast; ring
  have hw2 : (y : ℂ) + ((y * bRatiom (d - 2) k : ℝ) : ℂ) * Complex.I =
      (y : ℂ) * ((1 : ℂ) + (bRatiom (d - 2) k : ℂ) * Complex.I) := by push_cast; ring
  rw [hw1, hw2, mul_pow, mul_pow]
  have hA : (d : ℂ) * phase * ((y : ℂ) ^ (d - 1) * ((aRatiom (d - 1) j : ℂ) + Complex.I) ^ (d - 1)) =
      (((d : ℝ) * y ^ (d - 1) * ((-1 : ℝ) ^ (j : ℕ) / (Real.sin (theta1m (d - 1) j)) ^ (d - 1)) : ℝ) : ℂ) * Complex.I := by
    have hmul := phase_mul_aRatiom_pow (d - 1) (by omega) j
    calc (d : ℂ) * phase * ((y : ℂ) ^ (d - 1) * ((aRatiom (d - 1) j : ℂ) + Complex.I) ^ (d - 1))
        = (d : ℂ) * (y : ℂ) ^ (d - 1) * (phase * ((aRatiom (d - 1) j : ℂ) + Complex.I) ^ (d - 1)) := by ring
      _ = (d : ℂ) * (y : ℂ) ^ (d - 1) *
          ((((-1 : ℝ) ^ (j : ℕ) / (Real.sin (theta1m (d - 1) j)) ^ (d - 1) : ℝ) : ℂ) * Complex.I) := by rw [hmul]
      _ = _ := by push_cast; ring
  have hB : ((d - 1 : ℕ) : ℂ) * phase * ((y : ℂ) ^ (d - 2) * ((1 : ℂ) + (bRatiom (d - 2) k : ℂ) * Complex.I) ^ (d - 2)) =
      ((((d - 1 : ℕ) : ℝ) * y ^ (d - 2) * ((-1 : ℝ) ^ (k : ℕ) / (Real.cos (theta2m (d - 2) k)) ^ (d - 2)) : ℝ) : ℂ) := by
    have hmul := phase_mul_bRatiom_pow (d - 2) (by omega) k
    calc ((d - 1 : ℕ) : ℂ) * phase * ((y : ℂ) ^ (d - 2) * ((1 : ℂ) + (bRatiom (d - 2) k : ℂ) * Complex.I) ^ (d - 2))
        = ((d - 1 : ℕ) : ℂ) * (y : ℂ) ^ (d - 2) * (phase * ((1 : ℂ) + (bRatiom (d - 2) k : ℂ) * Complex.I) ^ (d - 2)) := by ring
      _ = ((d - 1 : ℕ) : ℂ) * (y : ℂ) ^ (d - 2) *
          (((-1 : ℝ) ^ (k : ℕ) / (Real.cos (theta2m (d - 2) k)) ^ (d - 2) : ℝ) : ℂ) := by rw [hmul]
      _ = _ := by push_cast; ring
  rw [hA, hB]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, neg_zero]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  have hy_pow : y ^ (d - 1) = y ^ (d - 2) * y := by
    have h : d - 1 = (d - 2) + 1 := by omega
    rw [h, pow_succ]
  rw [hy_pow]
  have hden_ne : (d : ℝ) * ((-1 : ℝ) ^ (j : ℕ) / (Real.sin (theta1m (d - 1) j)) ^ (d - 1)) ≠ 0 := by
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have hs : Real.sin (theta1m (d - 1) j) ≠ 0 := ne_of_gt (sin_theta1m_pos (d - 1) (by omega) j)
    exact mul_ne_zero hd0 (div_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hs))
  have hy_eq : (d : ℝ) * y * ((-1 : ℝ) ^ (j : ℕ) / (Real.sin (theta1m (d - 1) j)) ^ (d - 1)) =
      ((d - 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ (k : ℕ) / (Real.cos (theta2m (d - 2) k)) ^ (d - 2)) := by
    have hmul : y * ((d : ℝ) * ((-1 : ℝ) ^ (j : ℕ) / (Real.sin (theta1m (d - 1) j)) ^ (d - 1))) =
        ((d - 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ (k : ℕ) / (Real.cos (theta2m (d - 2) k)) ^ (d - 2)) :=
      div_mul_cancel₀ _ hden_ne
    linarith
  calc -((d : ℝ) * (y ^ (d - 2) * y) * ((-1 : ℝ) ^ (j : ℕ) / Real.sin (theta1m (d - 1) j) ^ (d - 1))) +
        ((d - 1 : ℕ) : ℝ) * y ^ (d - 2) * ((-1 : ℝ) ^ (k : ℕ) / Real.cos (theta2m (d - 2) k) ^ (d - 2))
      = y ^ (d - 2) * (((d - 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ (k : ℕ) / Real.cos (theta2m (d - 2) k) ^ (d - 2)) -
        (d : ℝ) * y * ((-1 : ℝ) ^ (j : ℕ) / Real.sin (theta1m (d - 1) j) ^ (d - 1))) := by ring
    _ = 0 := by rw [hy_eq, sub_self, mul_zero]

/-- Exact closed-form 3×3 Hessian determinant (`+((d-1)(d-2) M³ y)/(‖w₁‖²‖w₂‖²) ≠ 0`)
    and strict nondegeneracy at every even-scale critical point `critPtEven d j k`. -/
theorem critPtEven_hess_det_ne_zero (d : ℕ) (hd : 3 ≤ d) (j : Fin (d - 1)) (k : Fin (d - 2)) :
    Matrix.det (hessHdEven d (critPtEven d j k).1 (critPtEven d j k).2.1 (critPtEven d j k).2.2) ≠ 0 := by
  have hy_ne : (critPtEven d j k).2.1 ≠ 0 := critYEven_ne_zero d hd j k
  have ⟨hM_ne, hform⟩ := hessHpq_det_formula d (d - 1) (by omega) (by omega)
    (critPtEven d j k).1 (critPtEven d j k).2.1 (critPtEven d j k).2.2 hy_ne (critPtEven_grad_zero d hd j k)
  intro hzero
  rw [hessHdEven] at hzero
  rw [hzero, zero_mul] at hform
  have hd1 : ((d - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : d - 1 ≠ 0)
  have hd2 : ((d - 1 - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : d - 1 - 1 ≠ 0)
  have hdiff : ((d : ℝ) - ((d - 1 : ℕ) : ℝ)) = 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d)]; ring
  rw [hdiff] at hform
  have hrhs_ne : ((d - 1 : ℕ) : ℝ) * ((d - 1 - 1 : ℕ) : ℝ) * 1 *
      ((((d - 1 : ℕ) : ℂ) * phase * (((critPtEven d j k).2.1 : ℂ) + ((critPtEven d j k).2.2 : ℂ) * Complex.I) ^ (d - 1 - 1)).re) ^ 3 *
      (critPtEven d j k).2.1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hd1 hd2) one_ne_zero) (pow_ne_zero 3 hM_ne)) hy_ne
  exact hrhs_ne hform.symm

/-! ## Nested Multiscale Harmonic Polynomial `H^{(D)}` and Exact Scale Extraction -/

/-- Alternating complex-plane homogeneous harmonic of degree `k`:
    `Re(α(x+iy)^k)` for even `k`, `Re(α(y+iz)^k)` for odd `k`. -/
noncomputable def planeTerm (k : ℕ) (x y z : ℝ) : ℝ :=
  if Even k then
    (phase * ((x : ℂ) + (y : ℂ) * Complex.I) ^ k).re
  else
    (phase * ((y : ℂ) + (z : ℂ) * Complex.I) ^ k).re

/-- Exact homogeneity of `planeTerm k`. -/
lemma planeTerm_homog (k : ℕ) (R u v w : ℝ) :
    planeTerm k (R * u) (R * v) (R * w) = R ^ k * planeTerm k u v w := by
  unfold planeTerm
  split_ifs
  · have hw : ((R * u : ℝ) : ℂ) + ((R * v : ℝ) : ℂ) * Complex.I =
        (R : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I) := by push_cast; ring
    rw [hw, mul_pow, show phase * ((R : ℂ) ^ k * ((u : ℂ) + (v : ℂ) * Complex.I) ^ k) =
      ((R ^ k : ℝ) : ℂ) * (phase * ((u : ℂ) + (v : ℂ) * Complex.I) ^ k) by push_cast; ring]
    rw [Complex.re_ofReal_mul]
  · have hw : ((R * v : ℝ) : ℂ) + ((R * w : ℝ) : ℂ) * Complex.I =
        (R : ℂ) * ((v : ℂ) + (w : ℂ) * Complex.I) := by push_cast; ring
    rw [hw, mul_pow, show phase * ((R : ℂ) ^ k * ((v : ℂ) + (w : ℂ) * Complex.I) ^ k) =
      ((R ^ k : ℝ) : ℂ) * (phase * ((v : ℂ) + (w : ℂ) * Complex.I) ^ k) by push_cast; ring]
    rw [Complex.re_ofReal_mul]

/-- Adjacent pair `planeTerm (d-1) + planeTerm d` equals `Hd d` (odd `d`) or `HdEven d` (even `d`). -/
theorem planeTerm_pair_eq (d : ℕ) (hd : 3 ≤ d) (u v w : ℝ) :
    planeTerm (d - 1) u v w + planeTerm d u v w =
      if Even d then HdEven d u v w else Hd d u v w := by
  unfold planeTerm Hd HdEven Hpq
  by_cases he : Even d
  · have ho : ¬ Even (d - 1) := by
      rcases he with ⟨m, hm⟩
      intro ⟨r, hr⟩
      omega
    simp only [he, ho, ↓reduceIte]
    ring
  · have he1 : Even (d - 1) := by
      have hmod : d % 2 = 1 := by
        by_contra h
        exact he ⟨d / 2, by omega⟩
      exact ⟨(d - 1) / 2, by omega⟩
    simp only [he, he1, ↓reduceIte]

/-- The nested degree-`D` alternating-plane harmonic polynomial `H^{(D)}`. -/
noncomputable def nestedH (D : ℕ) (ε : ℕ → ℝ) (x y z : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 D, ε k * planeTerm k x y z

/-- Exact algebraic rescaling decomposition of `H^{(D)}` at scale `R_d = ε(d-1) / ε(d)`:
    the dominant degree-`(d-1, d)` pair is `Hd d` for odd `d` and `HdEven d` for even `d`. -/
theorem nestedH_rescale (D d : ℕ) (hd3 : 3 ≤ d) (hdD : d ≤ D)
    (ε : ℕ → ℝ) (hε1 : ε (d - 1) ≠ 0) (hε2 : ε d ≠ 0) (u v w : ℝ) :
    let R := ε (d - 1) / ε d
    nestedH D ε (R * u) (R * v) (R * w) / (ε (d - 1) * R ^ (d - 1)) =
      (if Even d then HdEven d u v w else Hd d u v w) +
      (∑ k ∈ Finset.Icc 2 (d - 2), (ε k * R ^ k / (ε (d - 1) * R ^ (d - 1))) * planeTerm k u v w) +
      (∑ k ∈ Finset.Icc (d + 1) D, (ε k * R ^ k / (ε (d - 1) * R ^ (d - 1))) * planeTerm k u v w) := by
  intro R
  have hR_ne : R ≠ 0 := div_ne_zero hε1 hε2
  have hden_ne : ε (d - 1) * R ^ (d - 1) ≠ 0 := mul_ne_zero hε1 (pow_ne_zero _ hR_ne)
  have hR_eq : ε d * R ^ d = ε (d - 1) * R ^ (d - 1) := by
    have hpow : R ^ d = R ^ (d - 1) * R := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega]
      rw [pow_succ]
    rw [hpow]
    dsimp only [R]
    field_simp [hε2]
  -- Partition `Icc 2 D` into `Icc 2 (d - 2) ∪ {d - 1, d} ∪ Icc (d + 1) D`
  have hpart : Finset.Icc 2 D =
      ({d - 1, d} : Finset ℕ) ∪ (Finset.Icc 2 (d - 2) ∪ Finset.Icc (d + 1) D) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hdisj1 : Disjoint ({d - 1, d} : Finset ℕ) (Finset.Icc 2 (d - 2) ∪ Finset.Icc (d + 1) D) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_Icc] at hk1 hk2
    omega
  have hdisj2 : Disjoint (Finset.Icc 2 (d - 2)) (Finset.Icc (d + 1) D) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  unfold nestedH
  rw [hpart, Finset.sum_union hdisj1, Finset.sum_union hdisj2,
      Finset.sum_pair (by omega : d - 1 ≠ d)]
  simp only [planeTerm_homog]
  have hlead : (ε (d - 1) * (R ^ (d - 1) * planeTerm (d - 1) u v w) +
      ε d * (R ^ d * planeTerm d u v w)) / (ε (d - 1) * R ^ (d - 1)) =
      planeTerm (d - 1) u v w + planeTerm d u v w := by
    rw [← mul_assoc, ← mul_assoc, hR_eq, ← mul_add, mul_div_cancel_left₀ _ hden_ne]
  have hrew : ∀ (S : Finset ℕ),
      ∑ k ∈ S, ε k * (R ^ k * planeTerm k u v w) / (ε (d - 1) * R ^ (d - 1)) =
      ∑ k ∈ S, ε k * R ^ k / (ε (d - 1) * R ^ (d - 1)) * planeTerm k u v w := by
    intro S
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [add_div, hlead, planeTerm_pair_eq d hd3 u v w, add_div, Finset.sum_div, Finset.sum_div,
      hrew, hrew, ← add_assoc]

end MaxwellPositive
