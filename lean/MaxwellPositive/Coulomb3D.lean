import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Literal 3D Coulomb Potential, Exact Derivatives, Kelvin Inversion, Multipole Remainder & Banach Persistence

This module formalizes the literal 3D electrostatic Coulomb potential
  `V(x) = ∑_{j=1}^n q_j / ‖x - a_j‖`
directly on `Fin 3 → ℝ`, without any surrogate model:
1. Exact first and second partial derivatives (`grad3D`, `hess3D`) proved via `HasDerivAt`,
   plus literal equilibrium (`IsCoulombEquilibrium`) and nondegeneracy (`IsNondegenerateCoulombEq`)
   predicates defined directly on `deriv` and `Matrix.det`.
2. Exact 3D Kelvin inversion identity on `S²`:
     `V(x) = ‖x‖⁻¹ · V(x / ‖x‖²)` whenever `‖a_j‖² = 1` and `x ≠ 0`.
3. Elementary ODE-based `C⁰`, `C¹`, `C²` Taylor remainder bounds for `(1 - s)^{-1/2}`:
   using the exact ODE `(1 - s) R_N'(s) - (1/2) R_N(s) = (N + 1/2) b_N s^N`, we obtain
   explicit uniform bounds on `|R_N(s)|`, `|R_N'(s)|`, `|R_N''(s)|` for `|s| ≤ 1/2`.
4. Self-contained 3D Banach contraction persistence theorem (`banach_persistence_3d`):
   any nondegenerate root `p₀` of a `C¹` map `G : (Fin 3 → ℝ) → (Fin 3 → ℝ)` persists as a
   nondegenerate root `x* ∈ closedBall p₀ ρ` of `G + E` under explicit `C¹` perturbation bounds.
-/

namespace MaxwellPositive

open scoped BigOperators
open Real Finset

/-! ## Section 1: Literal 3D Euclidean Geometry & Coulomb Potential -/

/-- Squared Euclidean norm `x₀² + x₁² + x₂²` in `ℝ³`. -/
def sqNorm3 (x : Fin 3 → ℝ) : ℝ :=
  x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

/-- Euclidean inner product `x · y` in `ℝ³`. -/
def dot3 (x y : Fin 3 → ℝ) : ℝ :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2

/-- Squared Euclidean distance `‖x - y‖²` in `ℝ³`. -/
def sqDist3 (x y : Fin 3 → ℝ) : ℝ :=
  (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2

/-- Euclidean distance `‖x - y‖ = √((x₀ - y₀)² + (x₁ - y₁)² + (x₂ - y₂)²)` in `ℝ³`. -/
noncomputable def dist3 (x y : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (sqDist3 x y)

/-- Fundamental 3D Coulomb kernel `1 / ‖x - a‖`. -/
noncomputable def coulombKernel (a x : Fin 3 → ℝ) : ℝ :=
  (dist3 x a)⁻¹

/-- Literal 3D Coulomb potential `V(x) = ∑_j q_j / ‖x - a_j‖` of `n` point charges. -/
noncomputable def coulombPotential {n : ℕ} (a : Fin n → Fin 3 → ℝ) (q : Fin n → ℝ)
    (x : Fin 3 → ℝ) : ℝ :=
  ∑ j : Fin n, q j * coulombKernel (a j) x

/-- Coordinate partial derivative `∂f/∂x_i` at `x ∈ ℝ³` via Mathlib's `deriv`. -/
noncomputable def grad3D (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  deriv (fun s => f (Function.update x i s)) (x i)

/-- Coordinate 3×3 Hessian matrix `(∂²f / ∂x_k ∂x_i)` at `x ∈ ℝ³` via Mathlib's `deriv`. -/
noncomputable def hess3D (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i k => deriv (fun s => grad3D f (Function.update x k s) i) (x k)

/-- `x ∈ ℝ³` is an electrostatic equilibrium of the literal 3D Coulomb potential `V`. -/
def IsCoulombEquilibrium {n : ℕ} (a : Fin n → Fin 3 → ℝ) (q : Fin n → ℝ)
    (x : Fin 3 → ℝ) : Prop :=
  (∀ j : Fin n, x ≠ a j) ∧ (∀ i : Fin 3, grad3D (coulombPotential a q) x i = 0)

/-- `x ∈ ℝ³` is an isolated electrostatic equilibrium of the literal 3D Coulomb potential `V`:
    `∇V(x) = 0`, `x` is away from all charges, and there exists an open ball `Metric.ball x r`
    (`r > 0`) containing no other equilibrium of `V`. -/
def IsIsolatedCoulombEq {n : ℕ} (a : Fin n → Fin 3 → ℝ) (q : Fin n → ℝ)
    (x : Fin 3 → ℝ) : Prop :=
  IsCoulombEquilibrium a q x ∧
  ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball x r, y ≠ x →
    ∃ i : Fin 3, grad3D (coulombPotential a q) y i ≠ 0

/-- `x ∈ ℝ³` is a strictly nondegenerate equilibrium (`∇V(x) = 0`, `det Hess V(x) ≠ 0`)
    of the literal 3D Coulomb potential `V`. -/
def IsNondegenerateCoulombEq {n : ℕ} (a : Fin n → Fin 3 → ℝ) (q : Fin n → ℝ)
    (x : Fin 3 → ℝ) : Prop :=
  IsCoulombEquilibrium a q x ∧ Matrix.det (hess3D (coulombPotential a q) x) ≠ 0

lemma sqNorm3_nonneg (x : Fin 3 → ℝ) : 0 ≤ sqNorm3 x := by
  unfold sqNorm3; positivity

lemma sqNorm3_pos_of_ne_zero {x : Fin 3 → ℝ} (hx : x ≠ 0) : 0 < sqNorm3 x := by
  unfold sqNorm3
  by_contra h
  push_neg at h
  have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  apply hx; ext i; fin_cases i <;> assumption

lemma sqDist3_nonneg (x y : Fin 3 → ℝ) : 0 ≤ sqDist3 x y := by
  unfold sqDist3; positivity

lemma sqDist3_pos_of_ne {x y : Fin 3 → ℝ} (h : x ≠ y) : 0 < sqDist3 x y := by
  unfold sqDist3
  by_contra hle
  push_neg at hle
  have h0 : x 0 = y 0 := by
    nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1), sq_nonneg (x 2 - y 2)]
  have h1 : x 1 = y 1 := by
    nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1), sq_nonneg (x 2 - y 2)]
  have h2 : x 2 = y 2 := by
    nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1), sq_nonneg (x 2 - y 2)]
  apply h; ext i; fin_cases i <;> assumption

lemma dist3_pos_of_ne {x y : Fin 3 → ℝ} (h : x ≠ y) : 0 < dist3 x y :=
  Real.sqrt_pos.mpr (sqDist3_pos_of_ne h)

lemma sqDist3_eq_one_sub {a : Fin 3 → ℝ} (ha : sqNorm3 a = 1) (x : Fin 3 → ℝ) :
    sqDist3 x a = 1 - (2 * dot3 x a - sqNorm3 x) := by
  unfold sqNorm3 at ha
  unfold sqDist3 dot3 sqNorm3
  linarith

lemma coulombKernel_eq_rpow {a : Fin 3 → ℝ} (ha : sqNorm3 a = 1) {x : Fin 3 → ℝ}
    (hs : 2 * dot3 x a - sqNorm3 x < 1) :
    coulombKernel a x = (1 - (2 * dot3 x a - sqNorm3 x)) ^ (-(1 / 2 : ℝ)) := by
  unfold coulombKernel dist3
  rw [sqDist3_eq_one_sub ha x]
  have hpos : 0 < 1 - (2 * dot3 x a - sqNorm3 x) := by linarith
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (le_of_lt hpos)]

/-! ## Section 2: Exact First & Second Derivatives of the 3D Coulomb Potential -/

/-- Exact gradient of `1 / ‖x - a‖`: `-(x_i - a_i) / ‖x - a‖³`. -/
noncomputable def coulombKernelGrad (a x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  -(x i - a i) / (dist3 x a) ^ 3

/-- Exact Hessian of `1 / ‖x - a‖`: `(3 (x_i - a_i)(x_k - a_k) - δ_{ik} ‖x - a‖²) / ‖x - a‖⁵`. -/
noncomputable def coulombKernelHess (a x : Fin 3 → ℝ) (i k : Fin 3) : ℝ :=
  (3 * (x i - a i) * (x k - a k) - (if i = k then sqDist3 x a else 0)) / (dist3 x a) ^ 5

/-- Exact gradient of `coulombPotential a q`. -/
noncomputable def coulombPotentialGrad {n : ℕ} (a : Fin n → Fin 3 → ℝ) (q : Fin n → ℝ)
    (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ∑ j : Fin n, q j * coulombKernelGrad (a j) x i

/-- Exact Hessian of `coulombPotential a q`. -/
noncomputable def coulombPotentialHess {n : ℕ} (a : Fin n → Fin 3 → ℝ) (q : Fin n → ℝ)
    (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i k => ∑ j : Fin n, q j * coulombKernelHess (a j) x i k

private lemma hasDerivAt_sub_sq (c t : ℝ) :
    HasDerivAt (fun s : ℝ => (s - c) ^ 2) (2 * (t - c)) t := by
  have h := ((hasDerivAt_id t).sub_const c).pow 2
  refine h.congr_deriv ?_
  simp only [id_eq, pow_one]; ring

lemma hasDerivAt_sqDist3_update (a x : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun s => sqDist3 (Function.update x i s) a) (2 * (x i - a i)) (x i) := by
  unfold sqDist3
  fin_cases i
  · change HasDerivAt (fun s => (Function.update x 0 s 0 - a 0) ^ 2 +
        (Function.update x 0 s 1 - a 1) ^ 2 + (Function.update x 0 s 2 - a 2) ^ 2)
      (2 * (x 0 - a 0)) (x 0)
    simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    exact (((hasDerivAt_sub_sq (a 0) (x 0)).add (hasDerivAt_const _ _)).add
      (hasDerivAt_const _ _)).congr_deriv (by ring)
  · change HasDerivAt (fun s => (Function.update x 1 s 0 - a 0) ^ 2 +
        (Function.update x 1 s 1 - a 1) ^ 2 + (Function.update x 1 s 2 - a 2) ^ 2)
      (2 * (x 1 - a 1)) (x 1)
    simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    exact (((hasDerivAt_const _ _).add (hasDerivAt_sub_sq (a 1) (x 1))).add
      (hasDerivAt_const _ _)).congr_deriv (by ring)
  · change HasDerivAt (fun s => (Function.update x 2 s 0 - a 0) ^ 2 +
        (Function.update x 2 s 1 - a 1) ^ 2 + (Function.update x 2 s 2 - a 2) ^ 2)
      (2 * (x 2 - a 2)) (x 2)
    simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    exact (((hasDerivAt_const _ _).add (hasDerivAt_const _ _)).add
      (hasDerivAt_sub_sq (a 2) (x 2))).congr_deriv (by ring)

lemma hasDerivAt_dist3_update {a x : Fin 3 → ℝ} (hne : x ≠ a) (i : Fin 3) :
    HasDerivAt (fun s => dist3 (Function.update x i s) a) ((x i - a i) / dist3 x a) (x i) := by
  have hpos : 0 < sqDist3 x a := sqDist3_pos_of_ne hne
  have hsq : HasDerivAt (fun s => sqDist3 (Function.update x i s) a) (2 * (x i - a i)) (x i) :=
    hasDerivAt_sqDist3_update a x i
  have hpow : HasDerivAt (fun s => (sqDist3 (Function.update x i s) a) ^ (1 / 2 : ℝ))
      ((1 / 2 : ℝ) * (sqDist3 x a) ^ ((1 / 2 : ℝ) - 1) * (2 * (x i - a i))) (x i) := by
    have h := hsq.rpow_const (p := (1 / 2 : ℝ)) (Or.inl (by rw [Function.update_eq_self]; exact ne_of_gt hpos))
    refine h.congr_deriv ?_
    rw [Function.update_eq_self]; ring
  have hfun : (fun s => dist3 (Function.update x i s) a) =
      (fun s => (sqDist3 (Function.update x i s) a) ^ (1 / 2 : ℝ)) := by
    ext s; unfold dist3; exact Real.sqrt_eq_rpow _
  rw [hfun]
  refine hpow.congr_deriv ?_
  have hs0 : Real.sqrt (sqDist3 x a) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  unfold dist3
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
    Real.rpow_neg (le_of_lt hpos), ← Real.sqrt_eq_rpow]
  field_simp [hs0]

/-- Exact first partial derivative of `coulombKernel a`. -/
theorem hasDerivAt_coulombKernel {a x : Fin 3 → ℝ} (hne : x ≠ a) (i : Fin 3) :
    HasDerivAt (fun s => coulombKernel a (Function.update x i s))
      (coulombKernelGrad a x i) (x i) := by
  unfold coulombKernel coulombKernelGrad
  have hd : dist3 x a ≠ 0 := ne_of_gt (dist3_pos_of_ne hne)
  have h := (hasDerivAt_dist3_update hne i).inv (by rw [Function.update_eq_self]; exact hd)
  refine h.congr_deriv ?_
  rw [Function.update_eq_self]
  field_simp [hd]

/-- Exact second partial derivative of `coulombKernel a`. -/
theorem hasDerivAt_coulombKernelGrad {a x : Fin 3 → ℝ} (hne : x ≠ a) (i k : Fin 3) :
    HasDerivAt (fun s => coulombKernelGrad a (Function.update x k s) i)
      (coulombKernelHess a x i k) (x k) := by
  unfold coulombKernelGrad coulombKernelHess
  have hd_pos : 0 < dist3 x a := dist3_pos_of_ne hne
  have hd0 : dist3 x a ≠ 0 := ne_of_gt hd_pos
  have hd2 : (dist3 x a) ^ 2 = sqDist3 x a := Real.sq_sqrt (sqDist3_nonneg x a)
  have hden : HasDerivAt (fun s => (dist3 (Function.update x k s) a) ^ 3)
      (3 * (dist3 x a) ^ 2 * ((x k - a k) / dist3 x a)) (x k) := by
    have h := (hasDerivAt_dist3_update hne k).pow 3
    refine h.congr_deriv ?_
    rw [Function.update_eq_self]
    ring
  have hnum : HasDerivAt (fun s => -(Function.update x k s i - a i))
      (if i = k then -1 else 0) (x k) := by
    by_cases hik : i = k
    · subst hik
      simp only [Function.update_self, ↓reduceIte]
      exact ((hasDerivAt_id (x i)).sub_const (a i)).neg.congr_deriv (by ring)
    · simp only [Function.update_of_ne hik, hik, ↓reduceIte]
      exact hasDerivAt_const _ _
  have hq := hnum.div hden (by rw [Function.update_eq_self]; exact pow_ne_zero 3 hd0)
  refine hq.congr_deriv ?_
  rw [Function.update_eq_self]
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte]
    field_simp [hd0]
    rw [← hd2]; ring
  · simp only [hik, ↓reduceIte]
    field_simp [hd0]
    ring

/-- The literal 3D Coulomb kernel is strictly harmonic (`Δ (1/‖x-a‖) = 0`) for `x ≠ a`. -/
theorem coulombKernel_harmonic {a x : Fin 3 → ℝ} (hne : x ≠ a) :
    ∑ i : Fin 3, coulombKernelHess a x i i = 0 := by
  unfold coulombKernelHess sqDist3
  simp only [Fin.sum_univ_three, ↓reduceIte]
  have hd0 : (dist3 x a) ^ 5 ≠ 0 := pow_ne_zero 5 (ne_of_gt (dist3_pos_of_ne hne))
  field_simp [hd0]
  ring

/-- Exact first partial derivatives of `coulombPotential a q`. -/
theorem hasDerivAt_coulombPotential {n : ℕ} (a : Fin n → Fin 3 → ℝ) (q : Fin n → ℝ)
    {x : Fin 3 → ℝ} (hne : ∀ j, x ≠ a j) (i : Fin 3) :
    HasDerivAt (fun s => coulombPotential a q (Function.update x i s))
      (coulombPotentialGrad a q x i) (x i) := by
  unfold coulombPotential coulombPotentialGrad
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun s => q j * coulombKernel (a j) (Function.update x i s))
        (q j * coulombKernelGrad (a j) x i) (x i) :=
    fun j _ => (hasDerivAt_coulombKernel (hne j) i).const_mul (q j)
  convert HasDerivAt.sum hterm using 1
  ext s; simp [Finset.sum_apply]

theorem grad3D_coulombPotential {n : ℕ} (a : Fin n → Fin 3 → ℝ) (q : Fin n → ℝ)
    {x : Fin 3 → ℝ} (hne : ∀ j, x ≠ a j) (i : Fin 3) :
    grad3D (coulombPotential a q) x i = coulombPotentialGrad a q x i :=
  (hasDerivAt_coulombPotential a q hne i).deriv

/-- Exact second partial derivatives of `coulombPotential a q`. -/
theorem hasDerivAt_coulombPotentialGrad {n : ℕ} (a : Fin n → Fin 3 → ℝ) (q : Fin n → ℝ)
    {x : Fin 3 → ℝ} (hne : ∀ j, x ≠ a j) (i k : Fin 3) :
    HasDerivAt (fun s => coulombPotentialGrad a q (Function.update x k s) i)
      (coulombPotentialHess a q x i k) (x k) := by
  unfold coulombPotentialGrad coulombPotentialHess
  simp only [Matrix.of_apply]
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun s => q j * coulombKernelGrad (a j) (Function.update x k s) i)
        (q j * coulombKernelHess (a j) x i k) (x k) :=
    fun j _ => (hasDerivAt_coulombKernelGrad (hne j) i k).const_mul (q j)
  convert HasDerivAt.sum hterm using 1
  ext s; simp [Finset.sum_apply]

private lemma continuous_update3 (x : Fin 3 → ℝ) (k : Fin 3) :
    Continuous (fun s : ℝ => Function.update x k s) := by
  apply continuous_pi; intro m
  by_cases hmk : m = k
  · subst hmk; simp only [Function.update_self]; exact continuous_id
  · simp only [Function.update_of_ne hmk]; exact continuous_const

theorem hess3D_coulombPotential {n : ℕ} (a : Fin n → Fin 3 → ℝ) (q : Fin n → ℝ)
    {x : Fin 3 → ℝ} (hne : ∀ j, x ≠ a j) :
    hess3D (coulombPotential a q) x = coulombPotentialHess a q x := by
  ext i k
  unfold hess3D
  simp only [Matrix.of_apply]
  have hev : (fun s => grad3D (coulombPotential a q) (Function.update x k s) i) =ᶠ[nhds (x k)]
      (fun s => coulombPotentialGrad a q (Function.update x k s) i) := by
    have hcont := continuous_update3 x k
    have hne_all : ∀ᶠ s in nhds (x k), ∀ j : Fin n, Function.update x k s ≠ a j := by
      rw [Filter.eventually_all]
      intro j
      exact hcont.continuousAt.eventually_ne (by rw [Function.update_eq_self]; exact hne j)
    filter_upwards [hne_all] with s hs
    exact grad3D_coulombPotential a q hs i
  rw [hev.deriv_eq]
  exact (hasDerivAt_coulombPotentialGrad a q hne i k).deriv

/-! ## Section 3: Exact 3D Kelvin Inversion on `S²` -/

/-- 3D Kelvin inversion `x ↦ x / ‖x‖²`. -/
noncomputable def kelvinInv (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => x i / sqNorm3 x

lemma sqNorm3_kelvinInv {x : Fin 3 → ℝ} (hx : sqNorm3 x ≠ 0) :
    sqNorm3 (kelvinInv x) = (sqNorm3 x)⁻¹ := by
  unfold sqNorm3 at hx
  unfold sqNorm3 kelvinInv
  simp only [sqNorm3]
  field_simp [hx]

lemma kelvinInv_involutive {x : Fin 3 → ℝ} (hx : sqNorm3 x ≠ 0) :
    kelvinInv (kelvinInv x) = x := by
  ext i
  change kelvinInv x i / sqNorm3 (kelvinInv x) = x i
  rw [sqNorm3_kelvinInv hx]
  unfold kelvinInv
  field_simp [hx]

/-- Exact squared-distance identity under Kelvin inversion for any point `a ∈ S²`. -/
theorem sqDist3_kelvinInv {a x : Fin 3 → ℝ} (ha : sqNorm3 a = 1) (hx : sqNorm3 x ≠ 0) :
    sqDist3 (kelvinInv x) a = sqDist3 x a / sqNorm3 x := by
  unfold sqNorm3 at ha hx
  unfold sqDist3 kelvinInv sqNorm3
  field_simp [hx]
  have h1 : (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) =
      x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by rw [ha, mul_one]
  nlinarith

/-- Exact 3D Kelvin inversion identity for the Coulomb kernel of a charge `a ∈ S²`. -/
theorem coulombKernel_kelvinInv {a x : Fin 3 → ℝ} (ha : sqNorm3 a = 1) (hx : 0 < sqNorm3 x) :
    coulombKernel a x = (Real.sqrt (sqNorm3 x))⁻¹ * coulombKernel a (kelvinInv x) := by
  unfold coulombKernel dist3
  rw [sqDist3_kelvinInv ha (ne_of_gt hx), Real.sqrt_div (sqDist3_nonneg x a), inv_div]
  have hs0 : Real.sqrt (sqNorm3 x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hx)
  field_simp [hs0]

/-- Exact 3D Kelvin inversion identity for ANY collection of charges supported on `S²`. -/
theorem coulombPotential_kelvinInv {n : ℕ} (a : Fin n → Fin 3 → ℝ) (q : Fin n → ℝ)
    (ha : ∀ j, sqNorm3 (a j) = 1) {x : Fin 3 → ℝ} (hx : 0 < sqNorm3 x) :
    coulombPotential a q x = (Real.sqrt (sqNorm3 x))⁻¹ * coulombPotential a q (kelvinInv x) := by
  unfold coulombPotential
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [coulombKernel_kelvinInv (ha j) hx]
  ring

/-! ## Section 4: ODE-Based `C⁰`, `C¹`, `C²` Taylor Remainder Bounds for `(1 - s)^{-1/2}` -/

/-- Binomial coefficient `b_m = C(2m, m) / 4^m` in `(1 - s)^{-1/2} = ∑_{m≥0} b_m s^m`. -/
noncomputable def binomHalf (m : ℕ) : ℝ :=
  (Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m

lemma binomHalf_zero : binomHalf 0 = 1 := by
  unfold binomHalf; norm_num

lemma choose_two_mul_succ (m : ℕ) :
    Nat.choose (2 * (m + 1)) (m + 1) * (m + 1) = 2 * (2 * m + 1) * Nat.choose (2 * m) m := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 2 * (m + 1) by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
  have hs1 : 2 * (m + 1) - (m + 1) = m + 1 := by omega
  have hs2 : 2 * m - m = m := by omega
  rw [hs1] at h1
  rw [hs2] at h2
  have hfac : (2 * (m + 1)).factorial = (2 * m + 2) * ((2 * m + 1) * (2 * m).factorial) := by
    have heq : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [heq, Nat.factorial_succ, Nat.factorial_succ]
  have hm1 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
  have hpos : 0 < m.factorial * m.factorial * (m + 1) := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc Nat.choose (2 * (m + 1)) (m + 1) * (m + 1) * (m.factorial * m.factorial * (m + 1))
      = Nat.choose (2 * (m + 1)) (m + 1) * ((m + 1) * m.factorial) * ((m + 1) * m.factorial) := by ring
    _ = Nat.choose (2 * (m + 1)) (m + 1) * (m + 1).factorial * (m + 1).factorial := by rw [← hm1]
    _ = (2 * (m + 1)).factorial := h1
    _ = (2 * m + 2) * ((2 * m + 1) * (2 * m).factorial) := hfac
    _ = (2 * m + 2) * ((2 * m + 1) * (Nat.choose (2 * m) m * m.factorial * m.factorial)) := by rw [← h2]
    _ = 2 * (2 * m + 1) * Nat.choose (2 * m) m * (m.factorial * m.factorial * (m + 1)) := by ring

lemma binomHalf_succ (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * binomHalf (m + 1) = ((m : ℝ) + 1 / 2) * binomHalf m := by
  unfold binomHalf
  have hnat : ((Nat.choose (2 * (m + 1)) (m + 1) * (m + 1) : ℕ) : ℝ) =
      ((2 * (2 * m + 1) * Nat.choose (2 * m) m : ℕ) : ℝ) := by
    exact_mod_cast choose_two_mul_succ m
  push_cast at hnat ⊢
  have h4 : (4 : ℝ) ^ (m + 1) = 4 * (4 : ℝ) ^ m := by rw [pow_succ]; ring
  rw [h4]
  have h40 : (4 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [h40]
  linarith

lemma binomHalf_pos (m : ℕ) : 0 < binomHalf m := by
  unfold binomHalf
  have hpos : 0 < Nat.choose (2 * m) m := Nat.choose_pos (by omega)
  positivity

lemma binomHalf_le_one (m : ℕ) : binomHalf m ≤ 1 := by
  induction m with
  | zero => rw [binomHalf_zero]
  | succ k ih =>
    have hrec := binomHalf_succ k
    have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hpos := binomHalf_pos k
    have hle : ((k : ℝ) + 1 / 2) * binomHalf k ≤ ((k + 1 : ℕ) : ℝ) := by
      push_cast; nlinarith
    nlinarith

/-- Degree-`N` binomial Taylor polynomial of `(1 - s)^{-1/2}`. -/
noncomputable def invSqrtPoly (N : ℕ) (s : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (N + 1), binomHalf m * s ^ m

/-- Exact first derivative of `invSqrtPoly N`. -/
noncomputable def invSqrtPolyDeriv (N : ℕ) (s : ℝ) : ℝ :=
  ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ) * binomHalf (m + 1) * s ^ m

/-- Exact second derivative of `invSqrtPoly N`. -/
noncomputable def invSqrtPolyDeriv2 (N : ℕ) (s : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (N - 1),
    ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * binomHalf (m + 2) * s ^ m

/-- Remainder `R_N(s) = (1 - s)^{-1/2} - P_N(s)`. -/
noncomputable def invSqrtRem (N : ℕ) (s : ℝ) : ℝ :=
  (1 - s) ^ (-(1 / 2 : ℝ)) - invSqrtPoly N s

/-- First derivative of `R_N(s)`. -/
noncomputable def invSqrtRemDeriv (N : ℕ) (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 - s) ^ (-(3 / 2 : ℝ)) - invSqrtPolyDeriv N s

/-- Second derivative of `R_N(s)`. -/
noncomputable def invSqrtRemDeriv2 (N : ℕ) (s : ℝ) : ℝ :=
  (3 / 4 : ℝ) * (1 - s) ^ (-(5 / 2 : ℝ)) - invSqrtPolyDeriv2 N s

lemma hasDerivAt_invSqrtPoly (N : ℕ) (s : ℝ) :
    HasDerivAt (invSqrtPoly N) (invSqrtPolyDeriv N s) s := by
  unfold invSqrtPoly invSqrtPolyDeriv
  have hsum : HasDerivAt (fun t => ∑ m ∈ Finset.range (N + 1), binomHalf m * t ^ m)
      (∑ m ∈ Finset.range (N + 1), binomHalf m * ((m : ℝ) * s ^ (m - 1))) s := by
    have hterm : ∀ m ∈ Finset.range (N + 1),
        HasDerivAt (fun t => binomHalf m * t ^ m) (binomHalf m * ((m : ℝ) * s ^ (m - 1))) s :=
      fun m _ => (hasDerivAt_pow m s).const_mul (binomHalf m)
    convert HasDerivAt.sum hterm using 1
    ext t; simp [Finset.sum_apply]
  refine hsum.congr_deriv ?_
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro m _
  ring

lemma hasDerivAt_invSqrtPolyDeriv (N : ℕ) (s : ℝ) :
    HasDerivAt (invSqrtPolyDeriv N) (invSqrtPolyDeriv2 N s) s := by
  unfold invSqrtPolyDeriv invSqrtPolyDeriv2
  cases N with
  | zero =>
    simpa using hasDerivAt_const s (0 : ℝ)
  | succ k =>
    have hsum : HasDerivAt
        (fun t => ∑ m ∈ Finset.range (k + 1), ((m + 1 : ℕ) : ℝ) * binomHalf (m + 1) * t ^ m)
        (∑ m ∈ Finset.range (k + 1), ((m + 1 : ℕ) : ℝ) * binomHalf (m + 1) * ((m : ℝ) * s ^ (m - 1))) s := by
      have hterm : ∀ m ∈ Finset.range (k + 1),
          HasDerivAt (fun t => ((m + 1 : ℕ) : ℝ) * binomHalf (m + 1) * t ^ m)
            (((m + 1 : ℕ) : ℝ) * binomHalf (m + 1) * ((m : ℝ) * s ^ (m - 1))) s :=
        fun m _ => (hasDerivAt_pow m s).const_mul _
      convert HasDerivAt.sum hterm using 1
      ext t; simp [Finset.sum_apply]
    refine hsum.congr_deriv ?_
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
    apply Finset.sum_congr rfl
    intro m _
    push_cast
    ring

lemma hasDerivAt_one_sub_rpow (p : ℝ) {s : ℝ} (hs : s < 1) :
    HasDerivAt (fun t => (1 - t) ^ p) (-p * (1 - s) ^ (p - 1)) s := by
  have hbase : HasDerivAt (fun t : ℝ => 1 - t) (-1) s :=
    ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_deriv (by ring)
  have hpos : 0 < 1 - s := by linarith
  have h := hbase.rpow_const (Or.inl (ne_of_gt hpos)) (p := p)
  exact h.congr_deriv (by ring)

lemma hasDerivAt_invSqrtRem (N : ℕ) {s : ℝ} (hs : s < 1) :
    HasDerivAt (invSqrtRem N) (invSqrtRemDeriv N s) s := by
  unfold invSqrtRem invSqrtRemDeriv
  have h1 := hasDerivAt_one_sub_rpow (-(1 / 2 : ℝ)) hs
  have h2 := hasDerivAt_invSqrtPoly N s
  refine (h1.sub h2).congr_deriv ?_
  have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
  rw [hexp]; ring

lemma hasDerivAt_invSqrtRemDeriv (N : ℕ) {s : ℝ} (hs : s < 1) :
    HasDerivAt (invSqrtRemDeriv N) (invSqrtRemDeriv2 N s) s := by
  unfold invSqrtRemDeriv invSqrtRemDeriv2
  have h1 := (hasDerivAt_one_sub_rpow (-(3 / 2 : ℝ)) hs).const_mul (1 / 2 : ℝ)
  have h2 := hasDerivAt_invSqrtPolyDeriv N s
  refine (h1.sub h2).congr_deriv ?_
  have hexp : -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) := by norm_num
  rw [hexp]; ring

/-- Exact polynomial ODE: `(1 - s) P_N'(s) - (1/2) P_N(s) = -(N + 1/2) b_N s^N`. -/
theorem invSqrtPoly_ode (N : ℕ) (s : ℝ) :
    (1 - s) * invSqrtPolyDeriv N s - (1 / 2 : ℝ) * invSqrtPoly N s =
      -((N : ℝ) + 1 / 2) * binomHalf N * s ^ N := by
  unfold invSqrtPoly invSqrtPolyDeriv
  have h1 : invSqrtPolyDeriv N s =
      ∑ m ∈ Finset.range N, ((m : ℝ) + 1 / 2) * binomHalf m * s ^ m := by
    unfold invSqrtPolyDeriv
    apply Finset.sum_congr rfl
    intro m _
    rw [binomHalf_succ]
  have h2 : s * (∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ) * binomHalf (m + 1) * s ^ m) =
      ∑ m ∈ Finset.range (N + 1), (m : ℝ) * binomHalf m * s ^ m := by
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, zero_mul, add_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [pow_succ]; ring
  have h3 : (1 / 2 : ℝ) * ∑ m ∈ Finset.range (N + 1), binomHalf m * s ^ m =
      ∑ m ∈ Finset.range (N + 1), (1 / 2 : ℝ) * binomHalf m * s ^ m := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
  have hsplit : ∑ m ∈ Finset.range (N + 1), ((m : ℝ) + 1 / 2) * binomHalf m * s ^ m =
      (∑ m ∈ Finset.range N, ((m : ℝ) + 1 / 2) * binomHalf m * s ^ m) +
      ((N : ℝ) + 1 / 2) * binomHalf N * s ^ N := Finset.sum_range_succ _ N
  have hcomb : (∑ m ∈ Finset.range (N + 1), (m : ℝ) * binomHalf m * s ^ m) +
      (∑ m ∈ Finset.range (N + 1), (1 / 2 : ℝ) * binomHalf m * s ^ m) =
      ∑ m ∈ Finset.range (N + 1), ((m : ℝ) + 1 / 2) * binomHalf m * s ^ m := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro m _; ring
  have hsub : (1 - s) * ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ) * binomHalf (m + 1) * s ^ m =
      (∑ m ∈ Finset.range N, ((m : ℝ) + 1 / 2) * binomHalf m * s ^ m) -
      (∑ m ∈ Finset.range (N + 1), (m : ℝ) * binomHalf m * s ^ m) := by
    have : (1 - s) * ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ) * binomHalf (m + 1) * s ^ m =
        (∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ) * binomHalf (m + 1) * s ^ m) -
        s * (∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ) * binomHalf (m + 1) * s ^ m) := by ring
    rw [this, ← h2]
    congr 1
  rw [hsub, h3]
  linarith

/-- Exact remainder ODE: `(1 - s) R_N'(s) - (1/2) R_N(s) = (N + 1/2) b_N s^N`. -/
theorem invSqrtRem_ode (N : ℕ) {s : ℝ} (hs : s < 1) :
    (1 - s) * invSqrtRemDeriv N s - (1 / 2 : ℝ) * invSqrtRem N s =
      ((N : ℝ) + 1 / 2) * binomHalf N * s ^ N := by
  unfold invSqrtRem invSqrtRemDeriv
  have hpos : 0 < 1 - s := by linarith
  have hpow : (1 - s) * (1 - s) ^ (-(3 / 2 : ℝ)) = (1 - s) ^ (-(1 / 2 : ℝ)) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (1 - s)]
    rw [← Real.rpow_add hpos]
    norm_num
  have hode := invSqrtPoly_ode N s
  calc (1 - s) * ((1 / 2 : ℝ) * (1 - s) ^ (-(3 / 2 : ℝ)) - invSqrtPolyDeriv N s) -
        (1 / 2 : ℝ) * ((1 - s) ^ (-(1 / 2 : ℝ)) - invSqrtPoly N s)
      = (1 / 2 : ℝ) * ((1 - s) * (1 - s) ^ (-(3 / 2 : ℝ))) -
        (1 / 2 : ℝ) * (1 - s) ^ (-(1 / 2 : ℝ)) -
        ((1 - s) * invSqrtPolyDeriv N s - (1 / 2 : ℝ) * invSqrtPoly N s) := by ring
    _ = ((N : ℝ) + 1 / 2) * binomHalf N * s ^ N := by rw [hpow, hode]; ring

/-- Differentiated remainder ODE:
    `(1 - s) R_N''(s) - (3/2) R_N'(s) = N (N + 1/2) b_N s^{N-1}` for `N ≥ 1`. -/
theorem invSqrtRemDeriv_ode (N : ℕ) (_hN : 1 ≤ N) {s : ℝ} (hs : s < 1) :
    (1 - s) * invSqrtRemDeriv2 N s - (3 / 2 : ℝ) * invSqrtRemDeriv N s =
      (N : ℝ) * ((N : ℝ) + 1 / 2) * binomHalf N * s ^ (N - 1) := by
  have hfun : (fun t => (1 - t) * invSqrtRemDeriv N t - (1 / 2 : ℝ) * invSqrtRem N t) =ᶠ[nhds s]
      (fun t => ((N : ℝ) + 1 / 2) * binomHalf N * t ^ N) := by
    filter_upwards [eventually_lt_nhds hs] with t ht
    exact invSqrtRem_ode N ht
  have h1 : HasDerivAt (fun t => (1 - t) * invSqrtRemDeriv N t - (1 / 2 : ℝ) * invSqrtRem N t)
      ((-1) * invSqrtRemDeriv N s + (1 - s) * invSqrtRemDeriv2 N s -
        (1 / 2 : ℝ) * invSqrtRemDeriv N s) s := by
    have ha : HasDerivAt (fun t : ℝ => 1 - t) (-1) s :=
      ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_deriv (by ring)
    exact (ha.mul (hasDerivAt_invSqrtRemDeriv N hs)).sub
      ((hasDerivAt_invSqrtRem N hs).const_mul (1 / 2 : ℝ))
  have h2 : HasDerivAt (fun t => ((N : ℝ) + 1 / 2) * binomHalf N * t ^ N)
      (((N : ℝ) + 1 / 2) * binomHalf N * ((N : ℝ) * s ^ (N - 1))) s :=
    (hasDerivAt_pow N s).const_mul _
  have heq := (h1.congr_of_eventuallyEq hfun.symm).unique h2
  linarith

/-- Elementary 1D MVT bound: if `g 0 = 0` and `|g'(t)| ≤ C |t|^N` between `0` and `s`,
    then `|g(s)| ≤ C |s|^{N+1}`. -/
lemma abs_le_of_hasDerivAt_pow {g g' : ℝ → ℝ} {C : ℝ} {N : ℕ} {s : ℝ}
    (hg0 : g 0 = 0)
    (hderiv : ∀ t ∈ Set.uIcc 0 s, HasDerivAt g (g' t) t)
    (hbound : ∀ t ∈ Set.uIcc 0 s, |g' t| ≤ C * |t| ^ N)
    (hC : 0 ≤ C) :
    |g s| ≤ C * |s| ^ (N + 1) := by
  by_cases hs0 : s = 0
  · subst hs0; simp [hg0]
  rcases lt_or_gt_of_ne hs0 with hlt | hgt
  · have hcont : ContinuousOn g (Set.Icc s 0) := fun t ht =>
      (hderiv t (by rw [Set.uIcc_of_ge (le_of_lt hlt)]; exact ht)).continuousAt.continuousWithinAt
    have hd : ∀ t ∈ Set.Ioo s 0, HasDerivAt g (g' t) t := fun t ht =>
      hderiv t (by rw [Set.uIcc_of_ge (le_of_lt hlt)]; exact Set.Ioo_subset_Icc_self ht)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt hcont hd
    have hc_mem : c ∈ Set.uIcc 0 s := by
      rw [Set.uIcc_of_ge (le_of_lt hlt)]; exact Set.Ioo_subset_Icc_self hc
    have hgs : g s = g' c * s := by
      rw [hg0] at hslope
      have hsne : 0 - s ≠ 0 := by linarith
      field_simp [hsne] at hslope
      linarith
    have hc_abs : |c| ≤ |s| := by
      rw [abs_of_neg hc.2, abs_of_neg hlt]; linarith [hc.1]
    calc |g s| = |g' c| * |s| := by rw [hgs, abs_mul]
      _ ≤ (C * |c| ^ N) * |s| := mul_le_mul_of_nonneg_right (hbound c hc_mem) (abs_nonneg s)
      _ ≤ (C * |s| ^ N) * |s| := by gcongr
      _ = C * |s| ^ (N + 1) := by rw [pow_succ]; ring
  · have hcont : ContinuousOn g (Set.Icc 0 s) := fun t ht =>
      (hderiv t (by rw [Set.uIcc_of_le (le_of_lt hgt)]; exact ht)).continuousAt.continuousWithinAt
    have hd : ∀ t ∈ Set.Ioo 0 s, HasDerivAt g (g' t) t := fun t ht =>
      hderiv t (by rw [Set.uIcc_of_le (le_of_lt hgt)]; exact Set.Ioo_subset_Icc_self ht)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hgt hcont hd
    have hc_mem : c ∈ Set.uIcc 0 s := by
      rw [Set.uIcc_of_le (le_of_lt hgt)]; exact Set.Ioo_subset_Icc_self hc
    have hgs : g s = g' c * s := by
      rw [hg0] at hslope
      have hsne : s - 0 ≠ 0 := by linarith
      field_simp [hsne] at hslope
      linarith
    have hc_abs : |c| ≤ |s| := by
      rw [abs_of_pos hc.1, abs_of_pos hgt]; linarith [hc.2]
    calc |g s| = |g' c| * |s| := by rw [hgs, abs_mul]
      _ ≤ (C * |c| ^ N) * |s| := mul_le_mul_of_nonneg_right (hbound c hc_mem) (abs_nonneg s)
      _ ≤ (C * |s| ^ N) * |s| := by gcongr
      _ = C * |s| ^ (N + 1) := by rw [pow_succ]; ring

/-- Explicit uniform `C⁰` remainder bound on `|s| ≤ 1/2`:
    `|R_N(s)| ≤ 4 (N + 1) |s|^{N + 1}`. -/
theorem abs_invSqrtRem_le (N : ℕ) {s : ℝ} (hs : |s| ≤ 1 / 2) :
    |invSqrtRem N s| ≤ 4 * ((N : ℝ) + 1) * |s| ^ (N + 1) := by
  let g : ℝ → ℝ := fun t => (1 - t) ^ (1 / 2 : ℝ) * invSqrtRem N t
  let g' : ℝ → ℝ := fun t => ((N : ℝ) + 1 / 2) * binomHalf N * t ^ N * (1 - t) ^ (-(1 / 2 : ℝ))
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    have hR0 : invSqrtRem N 0 = 0 := by
      unfold invSqrtRem invSqrtPoly
      rw [sub_zero, Real.one_rpow, Finset.sum_range_succ']
      simp [binomHalf_zero]
    rw [hR0, mul_zero]
  have hsub_le : ∀ t ∈ Set.uIcc 0 s, |t| ≤ 1 / 2 := by
    intro t ht
    rw [abs_le] at hs ⊢
    rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
  have hderiv : ∀ t ∈ Set.uIcc 0 s, HasDerivAt g (g' t) t := by
    intro t ht
    have htabs := hsub_le t ht
    have ht1 : t < 1 := by linarith [(abs_le.mp htabs).2]
    have hpos : 0 < 1 - t := by linarith
    have ha := hasDerivAt_one_sub_rpow (1 / 2 : ℝ) ht1
    have hb := hasDerivAt_invSqrtRem N ht1
    refine (ha.mul hb).congr_deriv ?_
    dsimp only [g']
    have h12 : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
    rw [h12]
    have hpow : (1 - t) ^ (1 / 2 : ℝ) = (1 - t) * (1 - t) ^ (-(1 / 2 : ℝ)) := by
      conv_rhs => arg 1; rw [← Real.rpow_one (1 - t)]
      rw [← Real.rpow_add hpos]
      norm_num
    have hode := invSqrtRem_ode N ht1
    calc -(1 / 2 : ℝ) * (1 - t) ^ (-(1 / 2 : ℝ)) * invSqrtRem N t +
          (1 - t) ^ (1 / 2 : ℝ) * invSqrtRemDeriv N t
        = (1 - t) ^ (-(1 / 2 : ℝ)) *
          ((1 - t) * invSqrtRemDeriv N t - (1 / 2 : ℝ) * invSqrtRem N t) := by
            rw [hpow]; ring
      _ = ((N : ℝ) + 1 / 2) * binomHalf N * t ^ N * (1 - t) ^ (-(1 / 2 : ℝ)) := by
            rw [hode]; ring
  have hbound : ∀ t ∈ Set.uIcc 0 s, |g' t| ≤ (2 * ((N : ℝ) + 1)) * |t| ^ N := by
    intro t ht
    have htabs := hsub_le t ht
    have h1t : (1 / 2 : ℝ) ≤ 1 - t := by linarith [(abs_le.mp htabs).2]
    have hpos : 0 < 1 - t := by linarith
    have hrpow_le : (1 - t) ^ (-(1 / 2 : ℝ)) ≤ 2 := by
      rw [Real.rpow_neg (le_of_lt hpos), ← Real.sqrt_eq_rpow]
      have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (1 - t) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact Real.sqrt_le_sqrt (by linarith)
      rw [inv_le_comm₀ (Real.sqrt_pos.mpr hpos) (by norm_num)]
      linarith
    dsimp only [g']
    rw [abs_mul, abs_mul, abs_mul, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1 / 2),
      abs_of_pos (binomHalf_pos N),
      abs_of_pos (Real.rpow_pos_of_pos hpos _)]
    have hb1 : binomHalf N ≤ 1 := binomHalf_le_one N
    have hc : ((N : ℝ) + 1 / 2) * binomHalf N * (1 - t) ^ (-(1 / 2 : ℝ)) ≤ 2 * ((N : ℝ) + 1) := by
      have h1 : ((N : ℝ) + 1 / 2) * binomHalf N ≤ (N : ℝ) + 1 := by nlinarith [binomHalf_pos N]
      nlinarith [Real.rpow_pos_of_pos hpos (-(1 / 2 : ℝ))]
    calc ((N : ℝ) + 1 / 2) * binomHalf N * |t| ^ N * (1 - t) ^ (-(1 / 2 : ℝ))
        = (((N : ℝ) + 1 / 2) * binomHalf N * (1 - t) ^ (-(1 / 2 : ℝ))) * |t| ^ N := by ring
      _ ≤ (2 * ((N : ℝ) + 1)) * |t| ^ N := mul_le_mul_of_nonneg_right hc (by positivity)
  have hg_le := abs_le_of_hasDerivAt_pow hg0 hderiv hbound (by positivity)
  have h1s : (1 / 2 : ℝ) ≤ 1 - s := by linarith [(abs_le.mp hs).2]
  have hpos : 0 < 1 - s := by linarith
  have hsq : (1 / 2 : ℝ) ≤ (1 - s) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have habsg : |g s| = (1 - s) ^ (1 / 2 : ℝ) * |invSqrtRem N s| := by
    dsimp only [g]
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
  rw [habsg] at hg_le
  have hhalf : (1 / 2 : ℝ) * |invSqrtRem N s| ≤ (1 - s) ^ (1 / 2 : ℝ) * |invSqrtRem N s| :=
    mul_le_mul_of_nonneg_right hsq (abs_nonneg _)
  linarith

/-- Explicit uniform `C¹` remainder bound on `|s| ≤ 1/2`:
    `|R_N'(s)| ≤ 6 (N + 1) |s|^N`. -/
theorem abs_invSqrtRemDeriv_le (N : ℕ) {s : ℝ} (hs : |s| ≤ 1 / 2) :
    |invSqrtRemDeriv N s| ≤ 6 * ((N : ℝ) + 1) * |s| ^ N := by
  have h1s : (1 / 2 : ℝ) ≤ 1 - s := by linarith [(abs_le.mp hs).2]
  have hs1 : s < 1 := by linarith
  have hode := invSqrtRem_ode N hs1
  have hR := abs_invSqrtRem_le N hs
  have hmul : (1 - s) * |invSqrtRemDeriv N s| ≤ 3 * ((N : ℝ) + 1) * |s| ^ N := by
    have heq : (1 - s) * invSqrtRemDeriv N s =
        (1 / 2 : ℝ) * invSqrtRem N s + ((N : ℝ) + 1 / 2) * binomHalf N * s ^ N := by linarith
    have habs : (1 - s) * |invSqrtRemDeriv N s| = |(1 - s) * invSqrtRemDeriv N s| := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - s)]
    rw [habs, heq]
    calc |(1 / 2 : ℝ) * invSqrtRem N s + ((N : ℝ) + 1 / 2) * binomHalf N * s ^ N|
        ≤ |(1 / 2 : ℝ) * invSqrtRem N s| + |((N : ℝ) + 1 / 2) * binomHalf N * s ^ N| := abs_add_le _ _
      _ = (1 / 2 : ℝ) * |invSqrtRem N s| + ((N : ℝ) + 1 / 2) * binomHalf N * |s| ^ N := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
              abs_mul, abs_mul, abs_pow,
              abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1 / 2),
              abs_of_pos (binomHalf_pos N)]
      _ ≤ (1 / 2 : ℝ) * (4 * ((N : ℝ) + 1) * |s| ^ (N + 1)) + ((N : ℝ) + 1) * 1 * |s| ^ N := by
            have hb1 := binomHalf_le_one N
            have h1 : ((N : ℝ) + 1 / 2) * binomHalf N ≤ (N : ℝ) + 1 := by nlinarith [binomHalf_pos N]
            have h2 : ((N : ℝ) + 1 / 2) * binomHalf N * |s| ^ N ≤ ((N : ℝ) + 1) * 1 * |s| ^ N := by
              nlinarith [pow_nonneg (abs_nonneg s) N]
            linarith
      _ ≤ (1 / 2 : ℝ) * (4 * ((N : ℝ) + 1) * (|s| ^ N * (1 / 2 : ℝ))) + ((N : ℝ) + 1) * |s| ^ N := by
            have hpow : |s| ^ (N + 1) ≤ |s| ^ N * (1 / 2 : ℝ) := by
              rw [pow_succ]; exact mul_le_mul_of_nonneg_left hs (by positivity)
            nlinarith
      _ = 2 * ((N : ℝ) + 1) * |s| ^ N := by ring
      _ ≤ 3 * ((N : ℝ) + 1) * |s| ^ N := by nlinarith [pow_nonneg (abs_nonneg s) N]
  have hhalf : (1 / 2 : ℝ) * |invSqrtRemDeriv N s| ≤ (1 - s) * |invSqrtRemDeriv N s| :=
    mul_le_mul_of_nonneg_right h1s (abs_nonneg _)
  linarith

/-- Explicit uniform `C²` remainder bound on `|s| ≤ 1/2` (`N ≥ 1`):
    `|R_N''(s)| ≤ 20 (N + 1)² |s|^{N - 1}`. -/
theorem abs_invSqrtRemDeriv2_le (N : ℕ) (hN : 1 ≤ N) {s : ℝ} (hs : |s| ≤ 1 / 2) :
    |invSqrtRemDeriv2 N s| ≤ 20 * ((N : ℝ) + 1) ^ 2 * |s| ^ (N - 1) := by
  have h1s : (1 / 2 : ℝ) ≤ 1 - s := by linarith [(abs_le.mp hs).2]
  have hs1 : s < 1 := by linarith
  have hode := invSqrtRemDeriv_ode N hN hs1
  have hR1 := abs_invSqrtRemDeriv_le N hs
  have hpow : |s| ^ N = |s| ^ (N - 1) * |s| := by
    conv_lhs => rw [show N = (N - 1) + 1 by omega]
    rw [pow_succ]
  have hmul : (1 - s) * |invSqrtRemDeriv2 N s| ≤ 10 * ((N : ℝ) + 1) ^ 2 * |s| ^ (N - 1) := by
    have heq : (1 - s) * invSqrtRemDeriv2 N s =
        (3 / 2 : ℝ) * invSqrtRemDeriv N s +
        (N : ℝ) * ((N : ℝ) + 1 / 2) * binomHalf N * s ^ (N - 1) := by linarith
    have habs : (1 - s) * |invSqrtRemDeriv2 N s| = |(1 - s) * invSqrtRemDeriv2 N s| := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - s)]
    rw [habs, heq]
    have hterm1 : |(3 / 2 : ℝ) * invSqrtRemDeriv N s| = (3 / 2 : ℝ) * |invSqrtRemDeriv N s| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    have hterm2 : |(N : ℝ) * ((N : ℝ) + 1 / 2) * binomHalf N * s ^ (N - 1)| =
        (N : ℝ) * ((N : ℝ) + 1 / 2) * binomHalf N * |s| ^ (N - 1) := by
      rw [abs_mul, abs_mul, abs_mul, abs_pow,
        abs_of_nonneg (Nat.cast_nonneg N),
        abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1 / 2),
        abs_of_pos (binomHalf_pos N)]
    calc |(3 / 2 : ℝ) * invSqrtRemDeriv N s +
            (N : ℝ) * ((N : ℝ) + 1 / 2) * binomHalf N * s ^ (N - 1)|
        ≤ |(3 / 2 : ℝ) * invSqrtRemDeriv N s| +
          |(N : ℝ) * ((N : ℝ) + 1 / 2) * binomHalf N * s ^ (N - 1)| := abs_add_le _ _
      _ = (3 / 2 : ℝ) * |invSqrtRemDeriv N s| +
          (N : ℝ) * ((N : ℝ) + 1 / 2) * binomHalf N * |s| ^ (N - 1) := by rw [hterm1, hterm2]
      _ ≤ (3 / 2 : ℝ) * (6 * ((N : ℝ) + 1) * (|s| ^ (N - 1) * (1 / 2 : ℝ))) +
          ((N : ℝ) + 1) ^ 2 * |s| ^ (N - 1) := by
            have h1 : |invSqrtRemDeriv N s| ≤ 6 * ((N : ℝ) + 1) * (|s| ^ (N - 1) * (1 / 2 : ℝ)) := by
              rw [hpow] at hR1
              have hle : |s| ^ (N - 1) * |s| ≤ |s| ^ (N - 1) * (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_left hs (by positivity)
              nlinarith
            have hb1 := binomHalf_le_one N
            have h2 : (N : ℝ) * ((N : ℝ) + 1 / 2) * binomHalf N ≤ ((N : ℝ) + 1) ^ 2 := by
              have hnn : 0 ≤ (N : ℝ) * ((N : ℝ) + 1 / 2) := by positivity
              have hle1 : (N : ℝ) * ((N : ℝ) + 1 / 2) * binomHalf N ≤ (N : ℝ) * ((N : ℝ) + 1 / 2) := by
                nlinarith
              nlinarith
            have h3 : (N : ℝ) * ((N : ℝ) + 1 / 2) * binomHalf N * |s| ^ (N - 1) ≤
                ((N : ℝ) + 1) ^ 2 * |s| ^ (N - 1) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
            linarith
      _ ≤ 10 * ((N : ℝ) + 1) ^ 2 * |s| ^ (N - 1) := by
            have hN1 : (N : ℝ) + 1 ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith
            nlinarith [pow_nonneg (abs_nonneg s) (N - 1)]
  have hhalf : (1 / 2 : ℝ) * |invSqrtRemDeriv2 N s| ≤ (1 - s) * |invSqrtRemDeriv2 N s| :=
    mul_le_mul_of_nonneg_right h1s (abs_nonneg _)
  linarith

/-! ## Section 5: 3D Kernel Multipole Remainder Composition Bounds -/

/-- Argument `s(a, x) = 2 (x · a) - ‖x‖²` for unit vector `a ∈ S²`. -/
def kernelArg (a x : Fin 3 → ℝ) : ℝ :=
  2 * dot3 x a - sqNorm3 x

lemma hasDerivAt_kernelArg (a x : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun t => kernelArg a (Function.update x i t)) (2 * (a i - x i)) (x i) := by
  unfold kernelArg dot3 sqNorm3
  fin_cases i
  · change HasDerivAt (fun t => 2 * (Function.update x 0 t 0 * a 0 + Function.update x 0 t 1 * a 1 +
        Function.update x 0 t 2 * a 2) - (Function.update x 0 t 0 ^ 2 +
        Function.update x 0 t 1 ^ 2 + Function.update x 0 t 2 ^ 2)) (2 * (a 0 - x 0)) (x 0)
    simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    have h1 : HasDerivAt (fun t : ℝ => 2 * (t * a 0 + x 1 * a 1 + x 2 * a 2)) (2 * a 0) (x 0) :=
      (((((hasDerivAt_id (x 0)).mul_const (a 0)).add (hasDerivAt_const _ _)).add
        (hasDerivAt_const _ _)).const_mul 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 + x 1 ^ 2 + x 2 ^ 2) (2 * x 0) (x 0) :=
      (((hasDerivAt_pow 2 (x 0)).add (hasDerivAt_const _ _)).add
        (hasDerivAt_const _ _)).congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by ring)
  · change HasDerivAt (fun t => 2 * (Function.update x 1 t 0 * a 0 + Function.update x 1 t 1 * a 1 +
        Function.update x 1 t 2 * a 2) - (Function.update x 1 t 0 ^ 2 +
        Function.update x 1 t 1 ^ 2 + Function.update x 1 t 2 ^ 2)) (2 * (a 1 - x 1)) (x 1)
    simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    have h1 : HasDerivAt (fun t : ℝ => 2 * (x 0 * a 0 + t * a 1 + x 2 * a 2)) (2 * a 1) (x 1) :=
      (((((hasDerivAt_const _ _).add ((hasDerivAt_id (x 1)).mul_const (a 1))).add
        (hasDerivAt_const _ _)).const_mul 2)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => x 0 ^ 2 + t ^ 2 + x 2 ^ 2) (2 * x 1) (x 1) :=
      (((hasDerivAt_const _ _).add (hasDerivAt_pow 2 (x 1))).add
        (hasDerivAt_const _ _)).congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by ring)
  · change HasDerivAt (fun t => 2 * (Function.update x 2 t 0 * a 0 + Function.update x 2 t 1 * a 1 +
        Function.update x 2 t 2 * a 2) - (Function.update x 2 t 0 ^ 2 +
        Function.update x 2 t 1 ^ 2 + Function.update x 2 t 2 ^ 2)) (2 * (a 2 - x 2)) (x 2)
    simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    have h1 : HasDerivAt (fun t : ℝ => 2 * (x 0 * a 0 + x 1 * a 1 + t * a 2)) (2 * a 2) (x 2) :=
      (((((hasDerivAt_const _ _).add (hasDerivAt_const _ _)).add
        ((hasDerivAt_id (x 2)).mul_const (a 2))).const_mul 2)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => x 0 ^ 2 + x 1 ^ 2 + t ^ 2) (2 * x 2) (x 2) :=
      (((hasDerivAt_const _ _).add (hasDerivAt_const _ _)).add
        (hasDerivAt_pow 2 (x 2))).congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by ring)

lemma abs_coord_le_one_of_sqNorm3_eq_one {a : Fin 3 → ℝ} (ha : sqNorm3 a = 1) (i : Fin 3) :
    |a i| ≤ 1 := by
  have hsq : a i ^ 2 ≤ 1 := by
    unfold sqNorm3 at ha
    fin_cases i
    · change a 0 ^ 2 ≤ 1; nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)]
    · change a 1 ^ 2 ≤ 1; nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)]
    · change a 2 ^ 2 ≤ 1; nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)]
  nlinarith [sq_abs (a i), abs_nonneg (a i)]

lemma abs_kernelArg_le {a x : Fin 3 → ℝ} (ha : sqNorm3 a = 1) {r : ℝ} (hr : 0 ≤ r)
    (hr1 : r ≤ 1 / 2) (hx : ∀ i : Fin 3, |x i| ≤ r) :
    |kernelArg a x| ≤ 8 * r := by
  unfold kernelArg dot3 sqNorm3
  have ha0 := abs_coord_le_one_of_sqNorm3_eq_one ha 0
  have ha1 := abs_coord_le_one_of_sqNorm3_eq_one ha 1
  have ha2 := abs_coord_le_one_of_sqNorm3_eq_one ha 2
  have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2
  have h0 : |x 0 * a 0| ≤ r := by rw [abs_mul]; nlinarith [abs_nonneg (x 0), abs_nonneg (a 0)]
  have h1 : |x 1 * a 1| ≤ r := by rw [abs_mul]; nlinarith [abs_nonneg (x 1), abs_nonneg (a 1)]
  have h2 : |x 2 * a 2| ≤ r := by rw [abs_mul]; nlinarith [abs_nonneg (x 2), abs_nonneg (a 2)]
  have hs0 : x 0 ^ 2 ≤ r ^ 2 := by nlinarith [sq_abs (x 0), abs_nonneg (x 0)]
  have hs1 : x 1 ^ 2 ≤ r ^ 2 := by nlinarith [sq_abs (x 1), abs_nonneg (x 1)]
  have hs2 : x 2 ^ 2 ≤ r ^ 2 := by nlinarith [sq_abs (x 2), abs_nonneg (x 2)]
  have hdot : |x 0 * a 0 + x 1 * a 1 + x 2 * a 2| ≤ 3 * r := by
    calc |x 0 * a 0 + x 1 * a 1 + x 2 * a 2|
        ≤ |x 0 * a 0 + x 1 * a 1| + |x 2 * a 2| := abs_add_le _ _
      _ ≤ |x 0 * a 0| + |x 1 * a 1| + |x 2 * a 2| := by linarith [abs_add_le (x 0 * a 0) (x 1 * a 1)]
      _ ≤ 3 * r := by linarith
  have hnorm : |x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2| ≤ 3 * r ^ 2 := by
    rw [abs_of_nonneg (by positivity)]; linarith
  calc |2 * (x 0 * a 0 + x 1 * a 1 + x 2 * a 2) - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)|
      ≤ |2 * (x 0 * a 0 + x 1 * a 1 + x 2 * a 2)| + |x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2| := abs_sub _ _
    _ = 2 * |x 0 * a 0 + x 1 * a 1 + x 2 * a 2| + |x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 2 * (3 * r) + 3 * r ^ 2 := by linarith
    _ ≤ 8 * r := by nlinarith

/-- Degree-`N` Coulomb kernel remainder `R_{N,a}(x) = 1/‖x - a‖ - invSqrtPoly N (kernelArg a x)`. -/
noncomputable def kernelRem3D (N : ℕ) (a x : Fin 3 → ℝ) : ℝ :=
  invSqrtRem N (kernelArg a x)

/-- Exact first partial derivative of `kernelRem3D N a`. -/
noncomputable def kernelRem3DGrad (N : ℕ) (a x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  invSqrtRemDeriv N (kernelArg a x) * (2 * (a i - x i))

/-- Exact second partial derivative of `kernelRem3D N a`. -/
noncomputable def kernelRem3DHess (N : ℕ) (a x : Fin 3 → ℝ) (i k : Fin 3) : ℝ :=
  invSqrtRemDeriv2 N (kernelArg a x) * (2 * (a k - x k)) * (2 * (a i - x i)) -
    (if i = k then 2 * invSqrtRemDeriv N (kernelArg a x) else 0)

lemma hasDerivAt_kernelRem3D (N : ℕ) {a x : Fin 3 → ℝ} (hs : kernelArg a x < 1) (i : Fin 3) :
    HasDerivAt (fun t => kernelRem3D N a (Function.update x i t))
      (kernelRem3DGrad N a x i) (x i) := by
  unfold kernelRem3D kernelRem3DGrad
  have h1 := hasDerivAt_invSqrtRem N hs
  have h2 := hasDerivAt_kernelArg a x i
  have h2' : HasDerivAt (fun t => kernelArg a (Function.update x i t))
      (2 * (a i - x i)) (x i) := h2
  have hcomp := HasDerivAt.comp (x i) (by rw [Function.update_eq_self]; exact h1) h2'
  exact hcomp

lemma hasDerivAt_kernelRem3DGrad (N : ℕ) {a x : Fin 3 → ℝ} (hs : kernelArg a x < 1) (i k : Fin 3) :
    HasDerivAt (fun t => kernelRem3DGrad N a (Function.update x k t) i)
      (kernelRem3DHess N a x i k) (x k) := by
  unfold kernelRem3DGrad kernelRem3DHess
  have h1 : HasDerivAt (fun t => invSqrtRemDeriv N (kernelArg a (Function.update x k t)))
      (invSqrtRemDeriv2 N (kernelArg a x) * (2 * (a k - x k))) (x k) := by
    have ha := hasDerivAt_invSqrtRemDeriv N hs
    have hb := hasDerivAt_kernelArg a x k
    exact HasDerivAt.comp (x k) (by rw [Function.update_eq_self]; exact ha) hb
  have h2 : HasDerivAt (fun t => 2 * (a i - Function.update x k t i))
      (if i = k then -2 else 0) (x k) := by
    by_cases hik : i = k
    · subst hik
      simp only [Function.update_self, ↓reduceIte]
      exact (((hasDerivAt_const (x i) (a i)).sub (hasDerivAt_id (x i))).const_mul 2).congr_deriv
        (by ring)
    · simp only [Function.update_of_ne hik, hik, ↓reduceIte]
      exact hasDerivAt_const _ _
  have hm := h1.mul h2
  refine hm.congr_deriv ?_
  rw [Function.update_eq_self]
  split_ifs <;> ring

/-- Uniform `C¹` and `C²` bounds on `kernelRem3D N a` for `a ∈ S²` and `|x_i| ≤ r ≤ 1/16`. -/
theorem kernelRem3D_c2_bounds (N : ℕ) (hN : 1 ≤ N) {a x : Fin 3 → ℝ} (ha : sqNorm3 a = 1)
    {r : ℝ} (hr : 0 ≤ r) (hr16 : r ≤ 1 / 16) (hx : ∀ i : Fin 3, |x i| ≤ r) :
    |kernelArg a x| ≤ 1 / 2 ∧
    (∀ i : Fin 3, |kernelRem3DGrad N a x i| ≤ 18 * ((N : ℝ) + 1) * (8 * r) ^ N) ∧
    (∀ i k : Fin 3, |kernelRem3DHess N a x i k| ≤ 200 * ((N : ℝ) + 1) ^ 2 * (8 * r) ^ (N - 1)) := by
  have hs_r : |kernelArg a x| ≤ 8 * r := abs_kernelArg_le ha hr (by linarith) hx
  have hs_half : |kernelArg a x| ≤ 1 / 2 := by linarith
  have hax : ∀ i : Fin 3, |2 * (a i - x i)| ≤ 3 := by
    intro i
    have hai := abs_coord_le_one_of_sqNorm3_eq_one ha i
    have hxi := hx i
    have hsub : |a i - x i| ≤ |a i| + |x i| := abs_sub _ _
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  refine ⟨hs_half, ?_, ?_⟩
  · intro i
    unfold kernelRem3DGrad
    rw [abs_mul]
    have h1 := abs_invSqrtRemDeriv_le N hs_half
    have hpow : |kernelArg a x| ^ N ≤ (8 * r) ^ N :=
      pow_le_pow_left₀ (abs_nonneg _) hs_r N
    have h2 : |invSqrtRemDeriv N (kernelArg a x)| ≤ 6 * ((N : ℝ) + 1) * (8 * r) ^ N := by
      have : 6 * ((N : ℝ) + 1) * |kernelArg a x| ^ N ≤ 6 * ((N : ℝ) + 1) * (8 * r) ^ N :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      linarith
    have h3 := hax i
    nlinarith [abs_nonneg (invSqrtRemDeriv N (kernelArg a x)), abs_nonneg (2 * (a i - x i))]
  · intro i k
    unfold kernelRem3DHess
    have h1 := abs_invSqrtRemDeriv2_le N hN hs_half
    have hpow1 : |kernelArg a x| ^ (N - 1) ≤ (8 * r) ^ (N - 1) :=
      pow_le_pow_left₀ (abs_nonneg _) hs_r (N - 1)
    have hd2 : |invSqrtRemDeriv2 N (kernelArg a x)| ≤
        20 * ((N : ℝ) + 1) ^ 2 * (8 * r) ^ (N - 1) := by
      have : 20 * ((N : ℝ) + 1) ^ 2 * |kernelArg a x| ^ (N - 1) ≤
          20 * ((N : ℝ) + 1) ^ 2 * (8 * r) ^ (N - 1) :=
        mul_le_mul_of_nonneg_left hpow1 (by positivity)
      linarith
    have h2 := abs_invSqrtRemDeriv_le N hs_half
    have hpow0 : |kernelArg a x| ^ N ≤ (8 * r) ^ (N - 1) := by
      have hle1 : |kernelArg a x| ≤ 1 := by linarith
      have hdecomp : |kernelArg a x| ^ N = |kernelArg a x| ^ (N - 1) * |kernelArg a x| := by
        conv_lhs => rw [show N = (N - 1) + 1 by omega]
        rw [pow_succ]
      rw [hdecomp]
      calc |kernelArg a x| ^ (N - 1) * |kernelArg a x|
          ≤ |kernelArg a x| ^ (N - 1) * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
        _ = |kernelArg a x| ^ (N - 1) := mul_one _
        _ ≤ (8 * r) ^ (N - 1) := hpow1
    have hd1 : |invSqrtRemDeriv N (kernelArg a x)| ≤ 6 * ((N : ℝ) + 1) * (8 * r) ^ (N - 1) := by
      have : 6 * ((N : ℝ) + 1) * |kernelArg a x| ^ N ≤ 6 * ((N : ℝ) + 1) * (8 * r) ^ (N - 1) :=
        mul_le_mul_of_nonneg_left hpow0 (by positivity)
      linarith
    have ha1 := hax k
    have ha2 := hax i
    have hprod : |invSqrtRemDeriv2 N (kernelArg a x) * (2 * (a k - x k)) * (2 * (a i - x i))| ≤
        180 * ((N : ℝ) + 1) ^ 2 * (8 * r) ^ (N - 1) := by
      rw [abs_mul, abs_mul]
      have h9 : |2 * (a k - x k)| * |2 * (a i - x i)| ≤ 9 := by
        nlinarith [abs_nonneg (2 * (a k - x k)), abs_nonneg (2 * (a i - x i))]
      have hmul : |invSqrtRemDeriv2 N (kernelArg a x)| *
            (|2 * (a k - x k)| * |2 * (a i - x i)|) ≤
          (20 * ((N : ℝ) + 1) ^ 2 * (8 * r) ^ (N - 1)) * 9 :=
        mul_le_mul hd2 h9 (by positivity) (by positivity)
      linarith [mul_assoc |invSqrtRemDeriv2 N (kernelArg a x)| |2 * (a k - x k)| |2 * (a i - x i)|]
    have hdiag : |if i = k then 2 * invSqrtRemDeriv N (kernelArg a x) else 0| ≤
        12 * ((N : ℝ) + 1) ^ 2 * (8 * r) ^ (N - 1) := by
      split_ifs
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hN1 : (N : ℝ) + 1 ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith
        nlinarith [pow_nonneg (by linarith : 0 ≤ 8 * r) (N - 1)]
      · rw [abs_zero]; positivity
    have htri := abs_sub
      (invSqrtRemDeriv2 N (kernelArg a x) * (2 * (a k - x k)) * (2 * (a i - x i)))
      (if i = k then 2 * invSqrtRemDeriv N (kernelArg a x) else 0)
    have hnn : 0 ≤ ((N : ℝ) + 1) ^ 2 * (8 * r) ^ (N - 1) := by positivity
    linarith

/-! ## Section 6: Self-Contained 3D Banach Contraction Persistence Theorem -/

/-- Strict diagonal dominance implies positive determinant for `3 × 3` matrices `1 - M`
    with `|M i k| ≤ 1 / 6`. -/
lemma det_one_sub_ne_zero_of_entry_le {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : ∀ i k : Fin 3, |M i k| ≤ 1 / 6) :
    Matrix.det (1 - M) ≠ 0 := by
  have hb : ∀ i k : Fin 3, -(1 / 6 : ℝ) ≤ M i k ∧ M i k ≤ 1 / 6 := fun i k => abs_le.mp (hM i k)
  let A : Matrix (Fin 3) (Fin 3) ℝ := 1 - M
  have hd0 : (5 / 6 : ℝ) ≤ A 0 0 ∧ A 0 0 ≤ 7 / 6 := by
    simp only [A, Matrix.sub_apply, Matrix.one_apply_eq]; constructor <;> linarith [hb 0 0]
  have hd1 : (5 / 6 : ℝ) ≤ A 1 1 ∧ A 1 1 ≤ 7 / 6 := by
    simp only [A, Matrix.sub_apply, Matrix.one_apply_eq]; constructor <;> linarith [hb 1 1]
  have hd2 : (5 / 6 : ℝ) ≤ A 2 2 ∧ A 2 2 ≤ 7 / 6 := by
    simp only [A, Matrix.sub_apply, Matrix.one_apply_eq]; constructor <;> linarith [hb 2 2]
  have hoff : ∀ i k : Fin 3, i ≠ k → |A i k| ≤ 1 / 6 := by
    intro i k hik
    simp only [A, Matrix.sub_apply, Matrix.one_apply_ne hik, zero_sub, abs_neg]
    exact hM i k
  have h01 := hoff 0 1 (by decide)
  have h02 := hoff 0 2 (by decide)
  have h10 := hoff 1 0 (by decide)
  have h12 := hoff 1 2 (by decide)
  have h20 := hoff 2 0 (by decide)
  have h21 := hoff 2 1 (by decide)
  have hmain : (125 / 216 : ℝ) ≤ A 0 0 * A 1 1 * A 2 2 := by
    have h01' : (25 / 36 : ℝ) ≤ A 0 0 * A 1 1 := by nlinarith
    nlinarith
  have ht1 : |A 0 1 * A 1 2 * A 2 0| ≤ 1 / 216 := by
    rw [abs_mul, abs_mul]
    have h12' : |A 0 1| * |A 1 2| ≤ 1 / 36 := by nlinarith [abs_nonneg (A 0 1), abs_nonneg (A 1 2)]
    nlinarith [abs_nonneg (A 2 0)]
  have ht2 : |A 0 2 * A 1 0 * A 2 1| ≤ 1 / 216 := by
    rw [abs_mul, abs_mul]
    have h12' : |A 0 2| * |A 1 0| ≤ 1 / 36 := by nlinarith [abs_nonneg (A 0 2), abs_nonneg (A 1 0)]
    nlinarith [abs_nonneg (A 2 1)]
  have ht3 : |A 0 0 * A 1 2 * A 2 1| ≤ 7 / 216 := by
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < A 0 0)]
    have h12' : |A 1 2| * |A 2 1| ≤ 1 / 36 := by nlinarith [abs_nonneg (A 1 2), abs_nonneg (A 2 1)]
    nlinarith [mul_assoc (A 0 0) |A 1 2| |A 2 1|]
  have ht4 : |A 0 1 * A 1 0 * A 2 2| ≤ 7 / 216 := by
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < A 2 2)]
    have h12' : |A 0 1| * |A 1 0| ≤ 1 / 36 := by nlinarith [abs_nonneg (A 0 1), abs_nonneg (A 1 0)]
    nlinarith
  have ht5 : |A 0 2 * A 1 1 * A 2 0| ≤ 7 / 216 := by
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < A 1 1)]
    have h12' : |A 0 2| * |A 2 0| ≤ 1 / 36 := by nlinarith [abs_nonneg (A 0 2), abs_nonneg (A 2 0)]
    nlinarith
  have hdet_pos : 0 < Matrix.det A := by
    rw [Matrix.det_fin_three]
    have e1 := (abs_le.mp ht1).1; have e2 := (abs_le.mp ht2).1
    have e3 := (abs_le.mp ht3).2; have e4 := (abs_le.mp ht4).2; have e5 := (abs_le.mp ht5).2
    linarith
  exact ne_of_gt hdet_pos

/-- Axis-aligned 3-step MVT bound on a cube `closedBall p₀ ρ` in `Fin 3 → ℝ`:
    if every coordinate partial derivative of `f : (Fin 3 → ℝ) → ℝ` is bounded by `c` on
    `closedBall p₀ ρ`, then `|f y - f x| ≤ 3 * c * dist y x` for all `x, y ∈ closedBall p₀ ρ`. -/
lemma abs_sub_le_of_coord_deriv_bound {f : (Fin 3 → ℝ) → ℝ} {df : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {p₀ : Fin 3 → ℝ} {ρ c : ℝ} (hc : 0 ≤ c)
    (hderiv : ∀ z ∈ Metric.closedBall p₀ ρ, ∀ k : Fin 3,
      HasDerivAt (fun s => f (Function.update z k s)) (df z k) (z k))
    (hbound : ∀ z ∈ Metric.closedBall p₀ ρ, ∀ k : Fin 3, |df z k| ≤ c)
    {x y : Fin 3 → ℝ} (hx : x ∈ Metric.closedBall p₀ ρ) (hy : y ∈ Metric.closedBall p₀ ρ) :
    |f y - f x| ≤ 3 * c * dist y x := by
  have hρ0 : 0 ≤ ρ := le_trans dist_nonneg (Metric.mem_closedBall.mp hx)
  have hmem_coord : ∀ z : Fin 3 → ℝ, z ∈ Metric.closedBall p₀ ρ ↔ ∀ i : Fin 3, |z i - p₀ i| ≤ ρ := by
    intro z
    rw [Metric.mem_closedBall, dist_pi_le_iff hρ0]
    simp [Real.dist_eq]
  have hx' := (hmem_coord x).mp hx
  have hy' := (hmem_coord y).mp hy
  have hstep : ∀ (z : Fin 3 → ℝ) (k : Fin 3) (t : ℝ),
      z ∈ Metric.closedBall p₀ ρ → |t - p₀ k| ≤ ρ →
      |f (Function.update z k t) - f z| ≤ c * |t - z k| := by
    intro z k t hz ht
    have hz' := (hmem_coord z).mp hz
    by_cases heq : t = z k
    · subst heq; simp [Function.update_eq_self]
    have hin : ∀ s ∈ Set.uIcc (z k) t, Function.update z k s ∈ Metric.closedBall p₀ ρ := by
      intro s hs
      rw [hmem_coord]
      intro i
      by_cases hik : i = k
      · subst hik; simp only [Function.update_self]
        have hzi := abs_le.mp (hz' i)
        have hti := abs_le.mp ht
        rw [abs_le]
        rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · constructor <;> linarith
        · constructor <;> linarith
      · simp only [Function.update_of_ne hik]; exact hz' i
    have hd_all : ∀ s ∈ Set.uIcc (z k) t,
        HasDerivAt (fun u => f (Function.update z k u)) (df (Function.update z k s) k) s := by
      intro s hs
      have h := hderiv (Function.update z k s) (hin s hs) k
      simp only [Function.update_idem, Function.update_self] at h
      exact h
    rcases lt_or_gt_of_ne heq with hlt | hgt
    · have hcont : ContinuousOn (fun u => f (Function.update z k u)) (Set.Icc t (z k)) := fun s hs =>
        (hd_all s (by rw [Set.uIcc_of_ge (le_of_lt hlt)]; exact hs)).continuousAt.continuousWithinAt
      have hd : ∀ s ∈ Set.Ioo t (z k),
          HasDerivAt (fun u => f (Function.update z k u)) (df (Function.update z k s) k) s := fun s hs =>
        hd_all s (by rw [Set.uIcc_of_ge (le_of_lt hlt)]; exact Set.Ioo_subset_Icc_self hs)
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hlt hcont hd
      have hξ_mem : ξ ∈ Set.uIcc (z k) t := by
        rw [Set.uIcc_of_ge (le_of_lt hlt)]; exact Set.Ioo_subset_Icc_self hξ
      have hdiff : f (Function.update z k t) - f z =
          df (Function.update z k ξ) k * (t - z k) := by
        rw [Function.update_eq_self] at hslope
        have hne : z k - t ≠ 0 := by linarith
        field_simp [hne] at hslope
        linarith
      rw [hdiff, abs_mul]
      exact mul_le_mul_of_nonneg_right (hbound _ (hin ξ hξ_mem) k) (abs_nonneg _)
    · have hcont : ContinuousOn (fun u => f (Function.update z k u)) (Set.Icc (z k) t) := fun s hs =>
        (hd_all s (by rw [Set.uIcc_of_le (le_of_lt hgt)]; exact hs)).continuousAt.continuousWithinAt
      have hd : ∀ s ∈ Set.Ioo (z k) t,
          HasDerivAt (fun u => f (Function.update z k u)) (df (Function.update z k s) k) s := fun s hs =>
        hd_all s (by rw [Set.uIcc_of_le (le_of_lt hgt)]; exact Set.Ioo_subset_Icc_self hs)
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hgt hcont hd
      have hξ_mem : ξ ∈ Set.uIcc (z k) t := by
        rw [Set.uIcc_of_le (le_of_lt hgt)]; exact Set.Ioo_subset_Icc_self hξ
      have hdiff : f (Function.update z k t) - f z =
          df (Function.update z k ξ) k * (t - z k) := by
        rw [Function.update_eq_self] at hslope
        have hne : t - z k ≠ 0 := by linarith
        field_simp [hne] at hslope
        linarith
      rw [hdiff, abs_mul]
      exact mul_le_mul_of_nonneg_right (hbound _ (hin ξ hξ_mem) k) (abs_nonneg _)
  let z1 : Fin 3 → ℝ := Function.update x 0 (y 0)
  let z2 : Fin 3 → ℝ := Function.update z1 1 (y 1)
  have hz1 : z1 ∈ Metric.closedBall p₀ ρ := by
    rw [hmem_coord]; intro i; fin_cases i
    · simpa [z1] using hy' 0
    · simpa [z1] using hx' 1
    · simpa [z1] using hx' 2
  have hz2 : z2 ∈ Metric.closedBall p₀ ρ := by
    rw [hmem_coord]; intro i; fin_cases i
    · simpa [z2, z1] using hy' 0
    · simpa [z2, z1] using hy' 1
    · simpa [z2, z1] using hx' 2
  have hy_eq : Function.update z2 2 (y 2) = y := by
    ext i; fin_cases i <;> simp [z2, z1]
  have hs0 : |f z1 - f x| ≤ c * |y 0 - x 0| := hstep x 0 (y 0) hx (hy' 0)
  have hs1 : |f z2 - f z1| ≤ c * |y 1 - x 1| := by
    have := hstep z1 1 (y 1) hz1 (hy' 1)
    simpa [z2, z1] using this
  have hs2 : |f y - f z2| ≤ c * |y 2 - x 2| := by
    have := hstep z2 2 (y 2) hz2 (hy' 2)
    simpa [hy_eq, z2, z1] using this
  have hd0 : |y 0 - x 0| ≤ dist y x := by
    simpa [Real.dist_eq] using dist_le_pi_dist y x 0
  have hd1 : |y 1 - x 1| ≤ dist y x := by
    simpa [Real.dist_eq] using dist_le_pi_dist y x 1
  have hd2 : |y 2 - x 2| ≤ dist y x := by
    simpa [Real.dist_eq] using dist_le_pi_dist y x 2
  have htri : |f y - f x| ≤ |f y - f z2| + |f z2 - f z1| + |f z1 - f x| := by
    calc |f y - f x| = |(f y - f z2) + ((f z2 - f z1) + (f z1 - f x))| := by ring_nf
      _ ≤ |f y - f z2| + |(f z2 - f z1) + (f z1 - f x)| := abs_add_le _ _
      _ ≤ |f y - f z2| + (|f z2 - f z1| + |f z1 - f x|) := by linarith [abs_add_le (f z2 - f z1) (f z1 - f x)]
      _ = |f y - f z2| + |f z2 - f z1| + |f z1 - f x| := by ring
  nlinarith

/-- **3D Banach Contraction Persistence Theorem**:
    Suppose `G : (Fin 3 → ℝ) → (Fin 3 → ℝ)` has a nondegenerate zero `p₀` (`G p₀ = 0`,
    `det (JG p₀) ≠ 0`), and `E` is a `C¹` perturbation on `closedBall p₀ ρ` (`ρ > 0`) such that,
    writing `B₀ := (JG p₀)⁻¹`:
    1. `∀ z ∈ closedBall p₀ ρ, ∀ i k, |(1 - B₀ * (JG z + JE z)) i k| ≤ 1 / 6`,
    2. `∀ i, |(B₀.mulVec (E p₀)) i| ≤ ρ / 2`.
    Then there exists a point `x* ∈ closedBall p₀ ρ` where `G x* + E x* = 0` AND
    `Matrix.det (JG x* + JE x*) ≠ 0`. -/
theorem banach_persistence_3d
    (G E : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (JG JE : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (p₀ : Fin 3 → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hG0 : G p₀ = 0)
    (hdet : Matrix.det (JG p₀) ≠ 0)
    (hG_deriv : ∀ z ∈ Metric.closedBall p₀ ρ, ∀ i k : Fin 3,
      HasDerivAt (fun s => G (Function.update z k s) i) (JG z i k) (z k))
    (hE_deriv : ∀ z ∈ Metric.closedBall p₀ ρ, ∀ i k : Fin 3,
      HasDerivAt (fun s => E (Function.update z k s) i) (JE z i k) (z k))
    (hJac : ∀ z ∈ Metric.closedBall p₀ ρ, ∀ i k : Fin 3,
      |(1 - (JG p₀)⁻¹ * (JG z + JE z)) i k| ≤ 1 / 6)
    (hRes : ∀ i : Fin 3, |((JG p₀)⁻¹.mulVec (E p₀)) i| ≤ ρ / 2) :
    ∃ x ∈ Metric.closedBall p₀ ρ,
      (∀ i : Fin 3, G x i + E x i = 0) ∧ Matrix.det (JG x + JE x) ≠ 0 := by
  let B₀ : Matrix (Fin 3) (Fin 3) ℝ := (JG p₀)⁻¹
  have hunit : IsUnit (JG p₀).det := isUnit_iff_ne_zero.mpr hdet
  have hmul_B : JG p₀ * B₀ = 1 := Matrix.mul_nonsing_inv (JG p₀) hunit
  let T : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x => x - B₀.mulVec (G x + E x)
  have hT_deriv : ∀ z ∈ Metric.closedBall p₀ ρ, ∀ i k : Fin 3,
      HasDerivAt (fun s => T (Function.update z k s) i)
        ((1 - B₀ * (JG z + JE z)) i k) (z k) := by
    intro z hz i k
    dsimp only [T]
    have hcoord : HasDerivAt (fun s => Function.update z k s i) (if i = k then 1 else 0) (z k) := by
      by_cases hik : i = k
      · subst hik; simp only [Function.update_self, ↓reduceIte]; exact hasDerivAt_id (z i)
      · simp only [Function.update_of_ne hik, hik, ↓reduceIte]; exact hasDerivAt_const (z k) (z i)
    have hsum : HasDerivAt
        (fun s => ∑ j : Fin 3, B₀ i j * (G (Function.update z k s) j + E (Function.update z k s) j))
        (∑ j : Fin 3, B₀ i j * (JG z j k + JE z j k)) (z k) := by
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
          HasDerivAt (fun s => B₀ i j * (G (Function.update z k s) j + E (Function.update z k s) j))
            (B₀ i j * (JG z j k + JE z j k)) (z k) :=
        fun j _ => ((hG_deriv z hz j k).add (hE_deriv z hz j k)).const_mul (B₀ i j)
      convert HasDerivAt.sum hterm using 1
      ext s; simp [Finset.sum_apply]
    have hsub := hcoord.sub hsum
    refine hsub.congr_deriv ?_
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.add_apply]
  have hLip : ∀ x ∈ Metric.closedBall p₀ ρ, ∀ y ∈ Metric.closedBall p₀ ρ,
      dist (T y) (T x) ≤ (1 / 2 : ℝ) * dist y x := by
    intro x hx y hy
    rw [dist_pi_le_iff (by positivity)]
    intro i
    rw [Real.dist_eq]
    have hb := abs_sub_le_of_coord_deriv_bound (f := fun z => T z i)
      (df := fun z k => (1 - B₀ * (JG z + JE z)) i k) (p₀ := p₀) (ρ := ρ) (c := 1 / 6)
      (by norm_num) (fun z hz k => hT_deriv z hz i k) (fun z hz k => hJac z hz i k) hx hy
    linarith
  have hTp0 : dist (T p₀) p₀ ≤ ρ / 2 := by
    rw [dist_pi_le_iff (by linarith)]
    intro i
    rw [Real.dist_eq]
    have hval : T p₀ i - p₀ i = -(B₀.mulVec (E p₀) i) := by
      dsimp only [T]
      simp [hG0]
    rw [hval, abs_neg]
    exact hRes i
  have hmaps : ∀ x ∈ Metric.closedBall p₀ ρ, T x ∈ Metric.closedBall p₀ ρ := by
    intro x hx
    rw [Metric.mem_closedBall] at hx ⊢
    calc dist (T x) p₀ ≤ dist (T x) (T p₀) + dist (T p₀) p₀ := dist_triangle _ _ _
      _ ≤ (1 / 2 : ℝ) * dist x p₀ + ρ / 2 := by
            have := hLip p₀ (Metric.mem_closedBall_self (le_of_lt hρ)) x hx
            linarith
      _ ≤ ρ := by linarith
  let S := Metric.closedBall p₀ ρ
  let fS : S → S := fun x => ⟨T x.1, hmaps x.1 x.2⟩
  let K : NNReal := ⟨1 / 2, by norm_num⟩
  have hKlt : K < 1 := by
    change ((1 / 2 : ℝ) : ℝ) < (1 : ℝ)
    norm_num
  have hcontr : ContractingWith K fS := by
    refine ⟨hKlt, ?_⟩
    intro x y
    rw [edist_dist, edist_dist]
    have hle : dist (fS x) (fS y) ≤ (1 / 2 : ℝ) * dist x y := by
      simpa [fS, Subtype.dist_eq, dist_comm] using hLip y.1 y.2 x.1 x.2
    calc ENNReal.ofReal (dist (fS x) (fS y))
        ≤ ENNReal.ofReal ((1 / 2 : ℝ) * dist x y) := ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (dist x y) :=
            ENNReal.ofReal_mul (by norm_num)
      _ = (K : ENNReal) * ENNReal.ofReal (dist x y) := by
            congr 1
            rw [ENNReal.ofReal_eq_coe_nnreal (by norm_num)]
            rfl
  have : CompleteSpace S := Metric.isClosed_closedBall.completeSpace_coe
  let x0S : S := ⟨p₀, Metric.mem_closedBall_self (le_of_lt hρ)⟩
  have hfin : edist x0S (fS x0S) ≠ ⊤ := edist_ne_top _ _
  obtain ⟨xS, hfix, _, _⟩ := hcontr.exists_fixedPoint x0S hfin
  refine ⟨xS.1, xS.2, ?_, ?_⟩
  · have hTx : T xS.1 = xS.1 := congrArg Subtype.val hfix
    have hBzero : B₀.mulVec (G xS.1 + E xS.1) = 0 := by
      dsimp only [T] at hTx
      ext i
      have hi := congrFun hTx i
      simp only [Pi.sub_apply, Pi.zero_apply] at hi ⊢
      linarith
    have hGE : G xS.1 + E xS.1 = 0 := by
      calc G xS.1 + E xS.1 = (1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec (G xS.1 + E xS.1) := by simp
        _ = (JG p₀ * B₀).mulVec (G xS.1 + E xS.1) := by rw [hmul_B]
        _ = (JG p₀).mulVec (B₀.mulVec (G xS.1 + E xS.1)) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hBzero, Matrix.mulVec_zero]
    intro i
    exact congrFun hGE i
  · have hdet_prod : Matrix.det (B₀ * (JG xS.1 + JE xS.1)) ≠ 0 := by
      have heq : B₀ * (JG xS.1 + JE xS.1) = 1 - (1 - B₀ * (JG xS.1 + JE xS.1)) := by abel
      rw [heq]
      exact det_one_sub_ne_zero_of_entry_le (hJac xS.1 xS.2)
    rw [Matrix.det_mul] at hdet_prod
    exact right_ne_zero_of_mul hdet_prod

/-! ## Section 7: 3D Chain Rule for Rescaling and Smooth Charts -/

/-- Exact rescaling of `grad3D` and `hess3D`: if `F(u) = c * V(R • u)` (`c ≠ 0`, `R ≠ 0`),
    then `grad3D F u = 0 ∧ det (hess3D F u) ≠ 0` implies `grad3D V (R • u) = 0 ∧ det (hess3D V (R • u)) ≠ 0`. -/
theorem nondeg_of_rescaled {V : (Fin 3 → ℝ) → ℝ} {c R : ℝ} (hc : c ≠ 0) (hR : R ≠ 0)
    {u : Fin 3 → ℝ}
    (hV1 : ∀ z ∈ Metric.ball (R • u) (|R|), ∀ i : Fin 3,
      DifferentiableAt ℝ (fun s => V (Function.update z i s)) (z i))
    (hV2 : ∀ i k : Fin 3,
      DifferentiableAt ℝ (fun s => grad3D V (Function.update (R • u) k s) i) ((R • u) k))
    (hgrad : ∀ i : Fin 3, grad3D (fun w => c * V (R • w)) u i = 0)
    (hdet : Matrix.det (hess3D (fun w => c * V (R • w)) u) ≠ 0) :
    (∀ i : Fin 3, grad3D V (R • u) i = 0) ∧ Matrix.det (hess3D V (R • u)) ≠ 0 := by
  have hupd_smul : ∀ (w : Fin 3 → ℝ) (i : Fin 3) (s : ℝ),
      R • Function.update w i s = Function.update (R • w) i (R * s) := by
    intro w i s; ext m
    by_cases hmi : m = i
    · subst hmi; simp
    · simp [Function.update_of_ne hmi]
  have hgrad_rel : ∀ w ∈ Metric.ball u 1, ∀ i : Fin 3,
      grad3D (fun v => c * V (R • v)) w i = c * R * grad3D V (R • w) i := by
    intro w hw i
    have hRw : R • w ∈ Metric.ball (R • u) (|R|) := by
      rw [Metric.mem_ball] at hw ⊢
      have hdist : dist (R • w) (R • u) = |R| * dist w u := by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
      rw [hdist]
      have hRpos : 0 < |R| := abs_pos.mpr hR
      nlinarith
    have hdV : HasDerivAt (fun s => V (Function.update (R • w) i s))
        (grad3D V (R • w) i) ((R • w) i) := (hV1 (R • w) hRw i).hasDerivAt
    have hlin : HasDerivAt (fun s : ℝ => R * s) R (w i) := by
      simpa using (hasDerivAt_id (w i)).const_mul R
    have hcomp : HasDerivAt (fun s => c * V (R • Function.update w i s))
        (c * (grad3D V (R • w) i * R)) (w i) := by
      have h := (HasDerivAt.comp (w i) (by simpa using hdV) hlin).const_mul c
      simpa only [Function.comp_def, hupd_smul] using h
    change deriv (fun s => c * V (R • Function.update w i s)) (w i) = c * R * grad3D V (R • w) i
    rw [hcomp.deriv]; ring
  have hgradV : ∀ i : Fin 3, grad3D V (R • u) i = 0 := by
    intro i
    have h0 := hgrad i
    rw [hgrad_rel u (Metric.mem_ball_self zero_lt_one) i] at h0
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hc hR)
  have hhess_eq : hess3D (fun v => c * V (R • v)) u = (c * R ^ 2) • hess3D V (R • u) := by
    ext i k
    unfold hess3D
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    have hev : (fun s => grad3D (fun v => c * V (R • v)) (Function.update u k s) i) =ᶠ[nhds (u k)]
        (fun s => c * R * grad3D V (Function.update (R • u) k (R * s)) i) := by
      have hcont := continuous_update3 u k
      have hball : ∀ᶠ s in nhds (u k), Function.update u k s ∈ Metric.ball u 1 :=
        hcont.continuousAt.eventually
          (by dsimp only; rw [Function.update_eq_self]; exact Metric.ball_mem_nhds u zero_lt_one)
      filter_upwards [hball] with s hs
      rw [hgrad_rel _ hs i, hupd_smul]
    rw [hev.deriv_eq]
    have hd2 : HasDerivAt (fun s => grad3D V (Function.update (R • u) k s) i)
        (deriv (fun s => grad3D V (Function.update (R • u) k s) i) ((R • u) k)) (R * u k) :=
      (hV2 i k).hasDerivAt
    have hlin : HasDerivAt (fun s : ℝ => R * s) R (u k) := by
      simpa using (hasDerivAt_id (u k)).const_mul R
    have hc2 : HasDerivAt (fun s => c * R * grad3D V (Function.update (R • u) k (R * s)) i)
        (c * R * (deriv (fun s => grad3D V (Function.update (R • u) k s) i) ((R • u) k) * R)) (u k) :=
      (HasDerivAt.comp (u k) hd2 hlin).const_mul (c * R)
    rw [hc2.deriv]; ring
  rw [hhess_eq, Matrix.det_smul, Fintype.card_fin] at hdet
  exact ⟨hgradV, right_ne_zero_of_mul hdet⟩

private lemma hasDerivAt_sqDist3_comp (p : Fin 3 → ℝ) {γ : ℝ → Fin 3 → ℝ} {v : Fin 3 → ℝ} {t : ℝ}
    (hγ : ∀ m : Fin 3, HasDerivAt (fun s => γ s m) (v m) t) :
    HasDerivAt (fun s => sqDist3 (γ s) p) (∑ m : Fin 3, 2 * (γ t m - p m) * v m) t := by
  unfold sqDist3
  have hsq : ∀ m : Fin 3, HasDerivAt (fun s => (γ s m - p m) ^ 2)
      (2 * (γ t m - p m) * v m) t := fun m => by
    have h := ((hγ m).sub_const (p m)).pow 2
    refine h.congr_deriv ?_; ring
  rw [Fin.sum_univ_three]
  exact ((hsq 0).add (hsq 1)).add (hsq 2)

private lemma hasDerivAt_dist3_comp {p : Fin 3 → ℝ} {γ : ℝ → Fin 3 → ℝ} {v : Fin 3 → ℝ} {t : ℝ}
    (hne : γ t ≠ p) (hγ : ∀ m : Fin 3, HasDerivAt (fun s => γ s m) (v m) t) :
    HasDerivAt (fun s => dist3 (γ s) p)
      ((∑ m : Fin 3, (γ t m - p m) * v m) / dist3 (γ t) p) t := by
  have hpos : 0 < sqDist3 (γ t) p := sqDist3_pos_of_ne hne
  have hsq := hasDerivAt_sqDist3_comp p hγ
  have hpow := hsq.rpow_const (p := (1 / 2 : ℝ)) (Or.inl (ne_of_gt hpos))
  have hfun : (fun s => dist3 (γ s) p) = (fun s => (sqDist3 (γ s) p) ^ (1 / 2 : ℝ)) := by
    ext s; unfold dist3; exact Real.sqrt_eq_rpow _
  rw [hfun]
  refine hpow.congr_deriv ?_
  have hs0 : Real.sqrt (sqDist3 (γ t) p) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  unfold dist3
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
    Real.rpow_neg (le_of_lt hpos), ← Real.sqrt_eq_rpow]
  simp only [Fin.sum_univ_three]
  field_simp [hs0]

private lemma hasDerivAt_coulombKernel_comp {p : Fin 3 → ℝ} {γ : ℝ → Fin 3 → ℝ} {v : Fin 3 → ℝ}
    {t : ℝ} (hne : γ t ≠ p) (hγ : ∀ m : Fin 3, HasDerivAt (fun s => γ s m) (v m) t) :
    HasDerivAt (fun s => coulombKernel p (γ s))
      (∑ m : Fin 3, coulombKernelGrad p (γ t) m * v m) t := by
  unfold coulombKernel coulombKernelGrad
  have hd0 : dist3 (γ t) p ≠ 0 := ne_of_gt (dist3_pos_of_ne hne)
  have h := (hasDerivAt_dist3_comp hne hγ).inv hd0
  refine h.congr_deriv ?_
  simp only [Fin.sum_univ_three]
  field_simp [hd0]; ring

private lemma hasDerivAt_coulombPotential_comp {n : ℕ} (a : Fin n → Fin 3 → ℝ) (q : Fin n → ℝ)
    {γ : ℝ → Fin 3 → ℝ} {v : Fin 3 → ℝ} {t : ℝ}
    (hne : ∀ j, γ t ≠ a j) (hγ : ∀ m : Fin 3, HasDerivAt (fun s => γ s m) (v m) t) :
    HasDerivAt (fun s => coulombPotential a q (γ s))
      (∑ m : Fin 3, coulombPotentialGrad a q (γ t) m * v m) t := by
  unfold coulombPotential
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun s => q j * coulombKernel (a j) (γ s))
        (q j * ∑ m : Fin 3, coulombKernelGrad (a j) (γ t) m * v m) t :=
    fun j _ => (hasDerivAt_coulombKernel_comp (hne j) hγ).const_mul (q j)
  have hsum : HasDerivAt (fun s => ∑ j : Fin n, q j * coulombKernel (a j) (γ s))
      (∑ j : Fin n, q j * ∑ m : Fin 3, coulombKernelGrad (a j) (γ t) m * v m) t := by
    convert HasDerivAt.sum hterm using 1
    ext s; simp [Finset.sum_apply]
  refine hsum.congr_deriv ?_
  unfold coulombPotentialGrad
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro m _
  apply Finset.sum_congr rfl; intro j _; ring

private lemma hasDerivAt_coulombKernelGrad_comp {p : Fin 3 → ℝ} {γ : ℝ → Fin 3 → ℝ} {v : Fin 3 → ℝ}
    {t : ℝ} (hne : γ t ≠ p) (hγ : ∀ r : Fin 3, HasDerivAt (fun s => γ s r) (v r) t) (m : Fin 3) :
    HasDerivAt (fun s => coulombKernelGrad p (γ s) m)
      (∑ r : Fin 3, coulombKernelHess p (γ t) m r * v r) t := by
  unfold coulombKernelGrad coulombKernelHess
  have hd0 : dist3 (γ t) p ≠ 0 := ne_of_gt (dist3_pos_of_ne hne)
  have hd2 : (dist3 (γ t) p) ^ 2 = sqDist3 (γ t) p := Real.sq_sqrt (sqDist3_nonneg _ _)
  have hnum : HasDerivAt (fun s => -(γ s m - p m)) (-(v m)) t := ((hγ m).sub_const (p m)).neg
  have hden : HasDerivAt (fun s => (dist3 (γ s) p) ^ 3)
      (3 * (dist3 (γ t) p) ^ 2 * ((∑ r : Fin 3, (γ t r - p r) * v r) / dist3 (γ t) p)) t := by
    have h := (hasDerivAt_dist3_comp hne hγ).pow 3
    refine h.congr_deriv ?_; ring
  have hq := hnum.div hden (pow_ne_zero 3 hd0)
  refine hq.congr_deriv ?_
  have hsum_ite : ∑ r : Fin 3, ((if m = r then sqDist3 (γ t) p else 0) / (dist3 (γ t) p) ^ 5) * v r =
      sqDist3 (γ t) p / (dist3 (γ t) p) ^ 5 * v m := by
    have hrew : ∀ r : Fin 3, ((if m = r then sqDist3 (γ t) p else 0) / (dist3 (γ t) p) ^ 5) * v r =
        if m = r then sqDist3 (γ t) p / (dist3 (γ t) p) ^ 5 * v r else 0 := by
      intro r; split_ifs <;> simp
    simp_rw [hrew]
    simp
  have hrhs : ∑ r : Fin 3,
        (3 * (γ t m - p m) * (γ t r - p r) - if m = r then sqDist3 (γ t) p else 0) /
          (dist3 (γ t) p) ^ 5 * v r =
      (∑ r : Fin 3, 3 * (γ t m - p m) * (γ t r - p r) / (dist3 (γ t) p) ^ 5 * v r) -
      sqDist3 (γ t) p / (dist3 (γ t) p) ^ 5 * v m := by
    rw [← hsum_ite, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro r _; ring
  rw [hrhs]
  have hterm1 : ∑ r : Fin 3, 3 * (γ t m - p m) * (γ t r - p r) / (dist3 (γ t) p) ^ 5 * v r =
      3 * (γ t m - p m) * (∑ r : Fin 3, (γ t r - p r) * v r) / (dist3 (γ t) p) ^ 5 := by
    rw [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro r _; ring
  rw [hterm1]
  field_simp [hd0]; rw [← hd2]; ring

private lemma hasDerivAt_coulombPotentialGrad_comp {n : ℕ} (a : Fin n → Fin 3 → ℝ) (q : Fin n → ℝ)
    {γ : ℝ → Fin 3 → ℝ} {v : Fin 3 → ℝ} {t : ℝ}
    (hne : ∀ j, γ t ≠ a j) (hγ : ∀ r : Fin 3, HasDerivAt (fun s => γ s r) (v r) t) (m : Fin 3) :
    HasDerivAt (fun s => coulombPotentialGrad a q (γ s) m)
      (∑ r : Fin 3, coulombPotentialHess a q (γ t) m r * v r) t := by
  unfold coulombPotentialGrad
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun s => q j * coulombKernelGrad (a j) (γ s) m)
        (q j * ∑ r : Fin 3, coulombKernelHess (a j) (γ t) m r * v r) t :=
    fun j _ => (hasDerivAt_coulombKernelGrad_comp (hne j) hγ m).const_mul (q j)
  have hsum : HasDerivAt (fun s => ∑ j : Fin n, q j * coulombKernelGrad (a j) (γ s) m)
      (∑ j : Fin n, q j * ∑ r : Fin 3, coulombKernelHess (a j) (γ t) m r * v r) t := by
    convert HasDerivAt.sum hterm using 1
    ext s; simp [Finset.sum_apply]
  refine hsum.congr_deriv ?_
  unfold coulombPotentialHess
  simp only [Matrix.of_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r _
  apply Finset.sum_congr rfl; intro j _; ring

/-- Exact 3×3 chain rule for a smooth chart `Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)` at a critical point
    of `coulombPotential a q ∘ Φ`: if `Φ` has nonsingular Jacobian `J` at `u` and
    `∇(V ∘ Φ)(u) = 0`, `det Hess(V ∘ Φ)(u) ≠ 0`, then `IsNondegenerateCoulombEq a q (Φ u)`. -/
theorem nondeg_coulomb_of_chart {n : ℕ} (a : Fin n → Fin 3 → ℝ) (q : Fin n → ℝ)
    (Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (J : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    {u : Fin 3 → ℝ}
    (hne : ∀ j : Fin n, Φ u ≠ a j)
    (hΦ_cont : ContinuousAt Φ u)
    (hΦ_deriv : ∀ᶠ w in nhds u, ∀ m k : Fin 3,
      HasDerivAt (fun s => Φ (Function.update w k s) m) (J w m k) (w k))
    (hJ_diff : ∀ m i k : Fin 3,
      DifferentiableAt ℝ (fun s => J (Function.update u k s) m i) (u k))
    (hdetJ : Matrix.det (J u) ≠ 0)
    (hgrad : ∀ i : Fin 3, grad3D (fun w => coulombPotential a q (Φ w)) u i = 0)
    (hdet : Matrix.det (hess3D (fun w => coulombPotential a q (Φ w)) u) ≠ 0) :
    IsNondegenerateCoulombEq a q (Φ u) := by
  have hΦ_ne_ev : ∀ᶠ w in nhds u, ∀ j : Fin n, Φ w ≠ a j := by
    rw [Filter.eventually_all]
    intro j
    exact hΦ_cont.eventually_ne (hne j)
  have hgrad_comp : ∀ᶠ w in nhds u, ∀ i : Fin 3,
      grad3D (fun v => coulombPotential a q (Φ v)) w i =
        ∑ m : Fin 3, coulombPotentialGrad a q (Φ w) m * J w m i := by
    filter_upwards [hΦ_ne_ev, hΦ_deriv] with w hw_ne hw_d
    intro i
    have hcomp := hasDerivAt_coulombPotential_comp a q
      (γ := fun s => Φ (Function.update w i s)) (v := fun m => J w m i) (t := w i)
      (by simpa [Function.update_eq_self] using hw_ne) (fun m => hw_d m i)
    unfold grad3D
    simpa [Function.update_eq_self] using hcomp.deriv
  have hgrad_u : ∀ i : Fin 3, ∑ m : Fin 3, coulombPotentialGrad a q (Φ u) m * J u m i = 0 := by
    intro i
    have hu := hgrad_comp.self_of_nhds i
    linarith [hgrad i]
  have hJT_mul : (J u).transpose.mulVec (coulombPotentialGrad a q (Φ u)) = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
    simpa [mul_comm] using hgrad_u i
  have hdetJT : Matrix.det (J u).transpose ≠ 0 := by rwa [Matrix.det_transpose]
  have hgradV_zero : coulombPotentialGrad a q (Φ u) = 0 := by
    have hunit : IsUnit (J u).transpose.det := isUnit_iff_ne_zero.mpr hdetJT
    calc coulombPotentialGrad a q (Φ u)
        = (1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec (coulombPotentialGrad a q (Φ u)) := by simp
      _ = ((J u).transpose⁻¹ * (J u).transpose).mulVec (coulombPotentialGrad a q (Φ u)) := by
            rw [Matrix.nonsing_inv_mul _ hunit]
      _ = (J u).transpose⁻¹.mulVec ((J u).transpose.mulVec (coulombPotentialGrad a q (Φ u))) :=
            (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hJT_mul, Matrix.mulVec_zero]
  have hhess_comp : hess3D (fun v => coulombPotential a q (Φ v)) u =
      (J u).transpose * coulombPotentialHess a q (Φ u) * J u := by
    ext i k
    unfold hess3D
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    have hcont_upd := continuous_update3 u k
    have hev : (fun s => grad3D (fun v => coulombPotential a q (Φ v)) (Function.update u k s) i) =ᶠ[nhds (u k)]
        (fun s => ∑ m : Fin 3, coulombPotentialGrad a q (Φ (Function.update u k s)) m *
          J (Function.update u k s) m i) := by
      have hfilt := hcont_upd.continuousAt.eventually
        (by dsimp only; rw [Function.update_eq_self]; exact hgrad_comp)
      filter_upwards [hfilt] with s hs
      exact hs i
    rw [hev.deriv_eq]
    have hterm : ∀ m ∈ (Finset.univ : Finset (Fin 3)),
        HasDerivAt (fun s => coulombPotentialGrad a q (Φ (Function.update u k s)) m *
            J (Function.update u k s) m i)
          ((∑ r : Fin 3, coulombPotentialHess a q (Φ u) m r * J u r k) * J u m i) (u k) := by
      intro m _
      have hg := hasDerivAt_coulombPotentialGrad_comp a q
        (γ := fun s => Φ (Function.update u k s)) (v := fun r => J u r k) (t := u k)
        (by simpa [Function.update_eq_self] using hne)
        (fun r => hΦ_deriv.self_of_nhds r k) m
      have hJ := (hJ_diff m i k).hasDerivAt
      have hm := hg.mul hJ
      refine hm.congr_deriv ?_
      rw [Function.update_eq_self]
      have hgm0 : coulombPotentialGrad a q (Φ u) m = 0 := congrFun hgradV_zero m
      rw [hgm0, zero_mul, add_zero]
    have hsum : HasDerivAt
        (fun s => ∑ m : Fin 3, coulombPotentialGrad a q (Φ (Function.update u k s)) m *
            J (Function.update u k s) m i)
        (∑ m : Fin 3, (∑ r : Fin 3, coulombPotentialHess a q (Φ u) m r * J u r k) * J u m i) (u k) := by
      convert HasDerivAt.sum hterm using 1
      ext s; simp [Finset.sum_apply]
    rw [hsum.deriv]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    apply Finset.sum_congr rfl; intro m _
    ring
  rw [hhess_comp, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
  have hdetH_ne : Matrix.det (coulombPotentialHess a q (Φ u)) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul hdet)
  refine ⟨⟨hne, fun i => ?_⟩, ?_⟩
  · rw [grad3D_coulombPotential a q hne i]
    exact congrFun hgradV_zero i
  · rwa [hess3D_coulombPotential a q hne]

/-! ## Smooth C² Algebra & Local Banach Persistence -/

structure IsSmoothC2 (f : (Fin 3 → ℝ) → ℝ) : Prop where
  cont : Continuous f
  hasDeriv1 : ∀ x i, HasDerivAt (fun t => f (Function.update x i t)) (grad3D f x i) (x i)
  cont1 : ∀ i, Continuous (fun x => grad3D f x i)
  hasDeriv2 : ∀ x i k, HasDerivAt (fun t => grad3D f (Function.update x k t) i) (hess3D f x i k) (x k)
  cont2 : ∀ i k, Continuous (fun x => hess3D f x i k)

lemma isSmoothC2_of_explicit {f : (Fin 3 → ℝ) → ℝ}
    (g : (Fin 3 → ℝ) → Fin 3 → ℝ) (h : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hcf : Continuous f)
    (hd1 : ∀ x i, HasDerivAt (fun t => f (Function.update x i t)) (g x i) (x i))
    (hcg : ∀ i, Continuous (fun x => g x i))
    (hd2 : ∀ x i k, HasDerivAt (fun t => g (Function.update x k t) i) (h x i k) (x k))
    (hch : ∀ i k, Continuous (fun x => h x i k)) : IsSmoothC2 f := by
  have hg_eq : ∀ x i, grad3D f x i = g x i := fun x i => (hd1 x i).deriv
  have hh_eq : ∀ x i k, hess3D f x i k = h x i k := fun x i k => by
    unfold hess3D; simp only [Matrix.of_apply]
    have hfun : (fun t => grad3D f (Function.update x k t) i) = (fun t => g (Function.update x k t) i) :=
      funext fun t => hg_eq _ i
    rw [hfun]
    exact (hd2 x i k).deriv
  refine ⟨hcf, ?_, ?_, ?_, ?_⟩
  · intro x i; rw [hg_eq]; exact hd1 x i
  · intro i; simp_rw [hg_eq]; exact hcg i
  · intro x i k
    have hfun : (fun t => grad3D f (Function.update x k t) i) = (fun t => g (Function.update x k t) i) :=
      funext fun t => hg_eq _ i
    rw [hfun, hh_eq]; exact hd2 x i k
  · intro i k; simp_rw [hh_eq]; exact hch i k

lemma isSmoothC2_const (c : ℝ) : IsSmoothC2 (fun _ : Fin 3 → ℝ => c) :=
  isSmoothC2_of_explicit (fun _ _ => 0) (fun _ _ _ => 0) continuous_const
    (fun x i => hasDerivAt_const (x i) c) (fun _ => continuous_const)
    (fun x _ k => hasDerivAt_const (x k) 0) (fun _ _ => continuous_const)

lemma isSmoothC2_coord (m : Fin 3) : IsSmoothC2 (fun x : Fin 3 → ℝ => x m) :=
  isSmoothC2_of_explicit (fun _ i => if m = i then (1 : ℝ) else 0) (fun _ _ _ => 0) (continuous_apply m)
    (fun x i => by
      by_cases h : m = i
      · subst h; simp only [Function.update_self, ↓reduceIte]; exact hasDerivAt_id (x m)
      · simp only [Function.update_of_ne h, h, ↓reduceIte]; exact hasDerivAt_const (x i) (x m))
    (fun _ => continuous_const)
    (fun x _ k => hasDerivAt_const (x k) _)
    (fun _ _ => continuous_const)

lemma isSmoothC2_add {f g : (Fin 3 → ℝ) → ℝ} (hf : IsSmoothC2 f) (hg : IsSmoothC2 g) :
    IsSmoothC2 (fun x => f x + g x) :=
  isSmoothC2_of_explicit
    (fun x i => grad3D f x i + grad3D g x i)
    (fun x i k => hess3D f x i k + hess3D g x i k)
    (hf.cont.add hg.cont)
    (fun x i => (hf.hasDeriv1 x i).add (hg.hasDeriv1 x i))
    (fun i => (hf.cont1 i).add (hg.cont1 i))
    (fun x i k => (hf.hasDeriv2 x i k).add (hg.hasDeriv2 x i k))
    (fun i k => (hf.cont2 i k).add (hg.cont2 i k))

lemma isSmoothC2_neg {f : (Fin 3 → ℝ) → ℝ} (hf : IsSmoothC2 f) :
    IsSmoothC2 (fun x => -f x) :=
  isSmoothC2_of_explicit
    (fun x i => -grad3D f x i)
    (fun x i k => -hess3D f x i k)
    hf.cont.neg
    (fun x i => (hf.hasDeriv1 x i).neg)
    (fun i => (hf.cont1 i).neg)
    (fun x i k => (hf.hasDeriv2 x i k).neg)
    (fun i k => (hf.cont2 i k).neg)

lemma isSmoothC2_sub {f g : (Fin 3 → ℝ) → ℝ} (hf : IsSmoothC2 f) (hg : IsSmoothC2 g) :
    IsSmoothC2 (fun x => f x - g x) := by
  have h := isSmoothC2_add hf (isSmoothC2_neg hg)
  simpa only [sub_eq_add_neg] using h

lemma isSmoothC2_const_mul (c : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsSmoothC2 f) :
    IsSmoothC2 (fun x => c * f x) :=
  isSmoothC2_of_explicit
    (fun x i => c * grad3D f x i)
    (fun x i k => c * hess3D f x i k)
    (continuous_const.mul hf.cont)
    (fun x i => (hf.hasDeriv1 x i).const_mul c)
    (fun i => continuous_const.mul (hf.cont1 i))
    (fun x i k => (hf.hasDeriv2 x i k).const_mul c)
    (fun i k => continuous_const.mul (hf.cont2 i k))

lemma isSmoothC2_mul {f g : (Fin 3 → ℝ) → ℝ} (hf : IsSmoothC2 f) (hg : IsSmoothC2 g) :
    IsSmoothC2 (fun x => f x * g x) :=
  isSmoothC2_of_explicit
    (fun x i => grad3D f x i * g x + f x * grad3D g x i)
    (fun x i k => (hess3D f x i k * g x + grad3D f x i * grad3D g x k) +
                  (grad3D f x k * grad3D g x i + f x * hess3D g x i k))
    (hf.cont.mul hg.cont)
    (fun x i => by
      convert (hf.hasDeriv1 x i).mul (hg.hasDeriv1 x i) using 1
      simp only [Function.update_eq_self])
    (fun i => ((hf.cont1 i).mul hg.cont).add (hf.cont.mul (hg.cont1 i)))
    (fun x i k => by
      have h1 := (hf.hasDeriv2 x i k).mul (hg.hasDeriv1 x k)
      have h2 := (hf.hasDeriv1 x k).mul (hg.hasDeriv2 x i k)
      convert h1.add h2 using 1
      simp only [Function.update_eq_self])
    (fun i k => (((hf.cont2 i k).mul hg.cont).add ((hf.cont1 i).mul (hg.cont1 k))).add
      (((hf.cont1 k).mul (hg.cont1 i)).add (hf.cont.mul (hg.cont2 i k))))

lemma isSmoothC2_pow {f : (Fin 3 → ℝ) → ℝ} (hf : IsSmoothC2 f) :
    ∀ n : ℕ, IsSmoothC2 (fun x => (f x) ^ n)
  | 0 => by simpa only [pow_zero] using isSmoothC2_const 1
  | n + 1 => by
      simpa only [pow_succ] using isSmoothC2_mul (isSmoothC2_pow hf n) hf

lemma isSmoothC2_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin 3 → ℝ) → ℝ)
    (hf : ∀ a ∈ s, IsSmoothC2 (f a)) :
    IsSmoothC2 (fun x => ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSmoothC2_const 0
  | @insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    have hfun : (fun x => ∑ b ∈ insert a t, f b x) = (fun x => f a x + ∑ b ∈ t, f b x) := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact isSmoothC2_add h1 h2

/-- Any `IsSmoothC2` function admits a uniform `C⁰, C¹, C²` bound on `closedBall 0 B`. -/
theorem isSmoothC2_bound_on_box {f : (Fin 3 → ℝ) → ℝ} (hf : IsSmoothC2 f) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Metric.closedBall (0 : Fin 3 → ℝ) B,
      |f u| ≤ C ∧ (∀ i : Fin 3, |grad3D f u i| ≤ C) ∧ (∀ i k : Fin 3, |hess3D f u i k| ≤ C) := by
  have hcomp : IsCompact (Metric.closedBall (0 : Fin 3 → ℝ) B) := isCompact_closedBall 0 B
  obtain ⟨C0, hC0⟩ := hcomp.exists_bound_of_continuousOn hf.cont.continuousOn
  have h1 : ∀ i : Fin 3, ∃ C : ℝ, ∀ u ∈ Metric.closedBall (0 : Fin 3 → ℝ) B, |grad3D f u i| ≤ C :=
    fun i => by
      obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn (hf.cont1 i).continuousOn
      exact ⟨C, fun u hu => by simpa [Real.norm_eq_abs] using hC u hu⟩
  choose C1 hC1 using h1
  have h2 : ∀ i k : Fin 3, ∃ C : ℝ, ∀ u ∈ Metric.closedBall (0 : Fin 3 → ℝ) B, |hess3D f u i k| ≤ C :=
    fun i k => by
      obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn (hf.cont2 i k).continuousOn
      exact ⟨C, fun u hu => by simpa [Real.norm_eq_abs] using hC u hu⟩
  choose C2 hC2 using h2
  let M : ℝ := max 0 (max C0 (max (max (C1 0) (max (C1 1) (C1 2)))
    (max (max (C2 0 0) (max (C2 0 1) (C2 0 2)))
         (max (max (C2 1 0) (max (C2 1 1) (C2 1 2)))
              (max (C2 2 0) (max (C2 2 1) (C2 2 2)))))))
  refine ⟨M, le_max_left _ _, fun u hu => ⟨?_, ?_, ?_⟩⟩
  · have h0 : |f u| ≤ C0 := by simpa [Real.norm_eq_abs] using hC0 u hu
    exact le_trans h0 (le_trans (le_max_left _ _) (le_max_right _ _))
  · intro i
    have hi := hC1 i u hu
    fin_cases i
    · exact le_trans hi (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))))
    · exact le_trans hi (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
    · exact le_trans hi (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
  · intro i k
    have hik := hC2 i k u hu
    have hM2 : C2 i k ≤ max (max (C2 0 0) (max (C2 0 1) (C2 0 2)))
        (max (max (C2 1 0) (max (C2 1 1) (C2 1 2)))
             (max (C2 2 0) (max (C2 2 1) (C2 2 2)))) := by
      fin_cases i <;> fin_cases k
      · exact le_trans (le_max_left _ _) (le_max_left _ _)
      · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
      · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
      · exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
      · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
      · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    exact le_trans hik (le_trans hM2 (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))



/-- Given a `C¹` map `G : ℝ³ → ℝ³` with continuous Jacobian `JG` near `p₀`, `G p₀ = 0`, and
    `det (JG p₀) ≠ 0`, there exist `ρ₀ > 0` and `δ₀ > 0` (for any chosen `ρ ≤ ρ₀`) such that
    any perturbation `(E, JE)` bounded by `δ` on `closedBall p₀ ρ` yields a root `u ∈ closedBall p₀ ρ`
    of `G + E = 0` with `det (JG u + JE u) ≠ 0`. -/
theorem smooth_banach_persistence_local
    {G : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {JG : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {p₀ : Fin 3 → ℝ} {ρ_max : ℝ} (hρ_max : 0 < ρ_max)
    (hG0 : ∀ i : Fin 3, G p₀ i = 0)
    (hdet : Matrix.det (JG p₀) ≠ 0)
    (hG_deriv : ∀ z ∈ Metric.closedBall p₀ ρ_max, ∀ i k : Fin 3,
      HasDerivAt (fun s => G (Function.update z k s) i) (JG z i k) (z k))
    (hJG_cont : ∀ i k : Fin 3, ContinuousAt (fun z => JG z i k) p₀) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ_max ∧
      ∃ δ : ℝ, 0 < δ ∧
        ∀ (E : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (JE : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
          (∀ z ∈ Metric.closedBall p₀ ρ, ∀ i k : Fin 3,
            HasDerivAt (fun s => E (Function.update z k s) i) (JE z i k) (z k)) →
          (∀ i : Fin 3, |E p₀ i| ≤ δ) →
          (∀ z ∈ Metric.closedBall p₀ ρ, ∀ i k : Fin 3, |JE z i k| ≤ δ) →
          ∃ u ∈ Metric.closedBall p₀ ρ,
            (∀ i : Fin 3, G u i + E u i = 0) ∧ Matrix.det (JG u + JE u) ≠ 0 := by
  let B₀ : Matrix (Fin 3) (Fin 3) ℝ := (JG p₀)⁻¹
  have hunit : IsUnit (JG p₀).det := isUnit_iff_ne_zero.mpr hdet
  have hBmul : B₀ * JG p₀ = 1 := Matrix.nonsing_inv_mul (JG p₀) hunit
  -- Continuity of `z ↦ (1 - B₀ * JG z) i k` at `p₀` (where it vanishes)
  have hcont_dev : ∀ i k : Fin 3, ContinuousAt (fun z => (1 - B₀ * JG z) i k) p₀ := by
    intro i k
    have hsum : ContinuousAt (fun z => ∑ j : Fin 3, B₀ i j * JG z j k) p₀ := by
      simp_rw [Fin.sum_univ_three]
      exact ((continuousAt_const.mul (hJG_cont 0 k)).add (continuousAt_const.mul (hJG_cont 1 k))).add
        (continuousAt_const.mul (hJG_cont 2 k))
    have hfun : (fun z => (1 - B₀ * JG z) i k) =
        (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) i k - ∑ j : Fin 3, B₀ i j * JG z j k) := by
      ext z; simp [Matrix.sub_apply, Matrix.mul_apply]
    rw [hfun]
    exact continuousAt_const.sub hsum
  have hval0 : ∀ i k : Fin 3, (1 - B₀ * JG p₀) i k = 0 := by
    intro i k; simp [hBmul]
  have hev_all : ∀ᶠ z in nhds p₀, ∀ i k : Fin 3, |(1 - B₀ * JG z) i k| < 1 / 12 := by
    rw [Filter.eventually_all]; intro i
    rw [Filter.eventually_all]; intro k
    have h1 := (hcont_dev i k).abs.eventually (Iio_mem_nhds (by rw [hval0 i k, abs_zero]; norm_num : |(1 - B₀ * JG p₀) i k| < 1 / 12))
    exact h1
  rw [Metric.eventually_nhds_iff] at hev_all
  obtain ⟨r1, hr1_pos, hr1⟩ := hev_all
  let ρ : ℝ := min ρ_max (r1 / 2)
  have hρ_pos : 0 < ρ := lt_min hρ_max (half_pos hr1_pos)
  have hρ_le_max : ρ ≤ ρ_max := min_le_left _ _
  have hρ_lt_r1 : ρ < r1 := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr1_pos)
  -- Uniform entry bound `M ≥ 1` on `B₀`
  let M : ℝ := 1 + ∑ i : Fin 3, ∑ j : Fin 3, |B₀ i j|
  have hM_pos : 0 < M := by
    have hnn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, |B₀ i j| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [M]; linarith
  have hB_le : ∀ i j : Fin 3, |B₀ i j| ≤ M := fun i j => by
    have h1 : |B₀ i j| ≤ ∑ k : Fin 3, |B₀ i k| :=
      Finset.single_le_sum (f := fun k => |B₀ i k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 : (∑ k : Fin 3, |B₀ i k|) ≤ ∑ r : Fin 3, ∑ k : Fin 3, |B₀ r k| :=
      Finset.single_le_sum (f := fun r => ∑ k : Fin 3, |B₀ r k|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    dsimp only [M]; linarith
  let δ : ℝ := min (1 / (36 * M)) (ρ / (6 * M))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨ρ, hρ_pos, hρ_le_max, δ, hδ_pos, fun E JE hE_deriv hE0 hJE => ?_⟩
  apply banach_persistence_3d (G := G) (E := E) (JG := JG) (JE := JE) (p₀ := p₀) (ρ := ρ) hρ_pos (funext hG0) hdet
  · intro z hz i k
    exact hG_deriv z (Metric.closedBall_subset_closedBall hρ_le_max hz) i k
  · exact hE_deriv
  · intro z hz i k
    have hdev : |(1 - B₀ * JG z) i k| ≤ 1 / 12 := by
      have hdist : dist z p₀ < r1 := lt_of_le_of_lt (Metric.mem_closedBall.mp hz) hρ_lt_r1
      exact le_of_lt (hr1 hdist i k)
    have hpert : |(B₀ * JE z) i k| ≤ 1 / 12 := by
      rw [Matrix.mul_apply]
      calc |∑ j : Fin 3, B₀ i j * JE z j k|
          ≤ ∑ j : Fin 3, |B₀ i j * JE z j k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin 3, M * δ := Finset.sum_le_sum fun j _ => by
              rw [abs_mul]; exact mul_le_mul (hB_le i j) (hJE z hz j k) (abs_nonneg _) (le_of_lt hM_pos)
        _ = 3 * (M * δ) := by simp
        _ ≤ 3 * (M * (1 / (36 * M))) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (min_le_left _ _) (le_of_lt hM_pos)) (by norm_num)
        _ = 1 / 12 := by field_simp [ne_of_gt hM_pos]; norm_num
    have hsplit : (1 - B₀ * (JG z + JE z)) i k = (1 - B₀ * JG z) i k - (B₀ * JE z) i k := by
      rw [Matrix.mul_add, sub_add_eq_sub_sub]; rfl
    rw [hsplit]
    calc |(1 - B₀ * JG z) i k - (B₀ * JE z) i k|
        ≤ |(1 - B₀ * JG z) i k| + |(B₀ * JE z) i k| := abs_sub _ _
      _ ≤ 1 / 12 + 1 / 12 := add_le_add hdev hpert
      _ = 1 / 6 := by norm_num
  · intro i
    simp only [Matrix.mulVec, dotProduct]
    calc |∑ j : Fin 3, B₀ i j * E p₀ j|
        ≤ ∑ j : Fin 3, |B₀ i j * E p₀ j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin 3, M * δ := Finset.sum_le_sum fun j _ => by
            rw [abs_mul]; exact mul_le_mul (hB_le i j) (hE0 j) (abs_nonneg _) (le_of_lt hM_pos)
      _ = 3 * (M * δ) := by simp
      _ ≤ 3 * (M * (ρ / (6 * M))) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hM_pos)) (by norm_num)
      _ = ρ / 2 := by field_simp [ne_of_gt hM_pos]; ring

/-! ## Section 7: Nondegenerate 3D Coulomb Equilibria Are Literally Isolated -/

private lemma continuous_sqDist3_left_c3d (c : Fin 3 → ℝ) :
    Continuous (fun z : Fin 3 → ℝ => sqDist3 z c) := by
  unfold sqDist3
  exact ((((continuous_apply 0).sub continuous_const).pow 2).add
    (((continuous_apply 1).sub continuous_const).pow 2)).add
    (((continuous_apply 2).sub continuous_const).pow 2)

private lemma continuous_dist3_left_c3d (c : Fin 3 → ℝ) :
    Continuous (fun z : Fin 3 → ℝ => dist3 z c) :=
  Real.continuous_sqrt.comp (continuous_sqDist3_left_c3d c)

private lemma continuousAt_coulombKernelHess_c3d {c x : Fin 3 → ℝ} (hne : x ≠ c) (i l : Fin 3) :
    ContinuousAt (fun z : Fin 3 → ℝ => coulombKernelHess c z i l) x := by
  unfold coulombKernelHess
  have hnum : ContinuousAt
      (fun z : Fin 3 → ℝ => 3 * (z i - c i) * (z l - c l) - (if i = l then sqDist3 z c else 0)) x := by
    have h1 : Continuous (fun z : Fin 3 → ℝ => 3 * (z i - c i) * (z l - c l)) :=
      (continuous_const.mul ((continuous_apply i).sub continuous_const)).mul
        ((continuous_apply l).sub continuous_const)
    have h2 : Continuous (fun z : Fin 3 → ℝ => if i = l then sqDist3 z c else 0) := by
      split_ifs
      · exact continuous_sqDist3_left_c3d c
      · exact continuous_const
    exact (h1.sub h2).continuousAt
  have hden : ContinuousAt (fun z : Fin 3 → ℝ => (dist3 z c) ^ 5) x :=
    ((continuous_dist3_left_c3d c).pow 5).continuousAt
  exact hnum.div hden (pow_ne_zero 5 (ne_of_gt (dist3_pos_of_ne hne)))

private lemma continuousAt_coulombPotentialHess_c3d {n : ℕ} (a : Fin n → Fin 3 → ℝ) (q : Fin n → ℝ)
    {x : Fin 3 → ℝ} (hne : ∀ j, x ≠ a j) (i l : Fin 3) :
    ContinuousAt (fun z : Fin 3 → ℝ => coulombPotentialHess a q z i l) x := by
  unfold coulombPotentialHess
  simp only [Matrix.of_apply]
  have hgen : ∀ S : Finset (Fin n),
      ContinuousAt (fun z : Fin 3 → ℝ => ∑ j ∈ S, q j * coulombKernelHess (a j) z i l) x := fun S => by
    classical
    induction S using Finset.induction_on with
    | empty => simpa using continuousAt_const
    | @insert j s hj ih =>
      have hfn : (fun z : Fin 3 → ℝ => ∑ r ∈ insert j s, q r * coulombKernelHess (a r) z i l) =
          (fun z => q j * coulombKernelHess (a j) z i l + ∑ r ∈ s, q r * coulombKernelHess (a r) z i l) :=
        funext fun z => Finset.sum_insert hj
      rw [hfn]
      exact (continuousAt_const.mul (continuousAt_coulombKernelHess_c3d (hne j) i l)).add ih
  exact hgen Finset.univ

/-- **Non-Degeneracy Implies Strict Isolation for Literal 3D Coulomb Equilibria**:
    Every strictly nondegenerate equilibrium `x` of `coulombPotential a q` (`∇V(x) = 0`,
    `det Hess V(x) ≠ 0`, `∀ j, x ≠ a j`) is literally isolated in `ℝ³`: there exists `r > 0`
    such that no `y ∈ Metric.ball x r` with `y ≠ x` satisfies `∇V(y) = 0`. -/
theorem IsNondegenerateCoulombEq.isIsolated {n : ℕ} {a : Fin n → Fin 3 → ℝ} {q : Fin n → ℝ}
    {x : Fin 3 → ℝ} (h : IsNondegenerateCoulombEq a q x) :
    IsIsolatedCoulombEq a q x := by
  refine ⟨h.1, ?_⟩
  have hne_x : ∀ j : Fin n, x ≠ a j := h.1.1
  have hG0 : ∀ i : Fin 3, coulombPotentialGrad a q x i = 0 := fun i => by
    rw [← grad3D_coulombPotential a q hne_x i]; exact h.1.2 i
  have hdet : Matrix.det (coulombPotentialHess a q x) ≠ 0 := by
    rw [← hess3D_coulombPotential a q hne_x]; exact h.2
  let B₀ : Matrix (Fin 3) (Fin 3) ℝ := (coulombPotentialHess a q x)⁻¹
  have hBmul : B₀ * coulombPotentialHess a q x = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  have hcont_dev : ∀ i k : Fin 3,
      ContinuousAt (fun z => (1 - B₀ * coulombPotentialHess a q z) i k) x := by
    intro i k
    have hsum : ContinuousAt (fun z => ∑ j : Fin 3, B₀ i j * coulombPotentialHess a q z j k) x := by
      simp_rw [Fin.sum_univ_three]
      exact ((continuousAt_const.mul (continuousAt_coulombPotentialHess_c3d a q hne_x 0 k)).add
        (continuousAt_const.mul (continuousAt_coulombPotentialHess_c3d a q hne_x 1 k))).add
        (continuousAt_const.mul (continuousAt_coulombPotentialHess_c3d a q hne_x 2 k))
    have hfun : (fun z => (1 - B₀ * coulombPotentialHess a q z) i k) =
        (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) i k -
          ∑ j : Fin 3, B₀ i j * coulombPotentialHess a q z j k) := by
      ext z; simp [Matrix.sub_apply, Matrix.mul_apply]
    rw [hfun]
    exact continuousAt_const.sub hsum
  have hval0 : ∀ i k : Fin 3, (1 - B₀ * coulombPotentialHess a q x) i k = 0 := fun i k => by
    simp [hBmul]
  have hev_dev : ∀ᶠ z in nhds x, ∀ i k : Fin 3,
      |(1 - B₀ * coulombPotentialHess a q z) i k| < 1 / 6 := by
    rw [Filter.eventually_all]; intro i
    rw [Filter.eventually_all]; intro k
    exact (hcont_dev i k).abs.eventually
      (Iio_mem_nhds (by dsimp only; rw [hval0 i k, abs_zero]; norm_num))
  have hev_ne : ∀ᶠ z in nhds x, ∀ j : Fin n, z ≠ a j := by
    rw [Filter.eventually_all]; intro j
    exact continuousAt_id.eventually_ne (hne_x j)
  have hev : ∀ᶠ z in nhds x,
      (∀ j : Fin n, z ≠ a j) ∧
      (∀ i k : Fin 3, |(1 - B₀ * coulombPotentialHess a q z) i k| < 1 / 6) :=
    hev_ne.and hev_dev
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := hev
  let r : ℝ := r₀ / 2
  have hr_pos : 0 < r := half_pos hr₀_pos
  refine ⟨r, hr_pos, fun y hy hne => ?_⟩
  by_contra hall
  push Not at hall
  have hball_sub : ∀ z ∈ Metric.closedBall x r,
      (∀ j : Fin n, z ≠ a j) ∧
      (∀ i k : Fin 3, |(1 - B₀ * coulombPotentialHess a q z) i k| ≤ 1 / 6) := fun z hz => by
    have hd : dist z x < r₀ := lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (half_lt_self hr₀_pos)
    exact ⟨(hr₀ hd).1, fun i k => le_of_lt ((hr₀ hd).2 i k)⟩
  let F : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun z => z - B₀.mulVec (coulombPotentialGrad a q z)
  have hcoord_lip : ∀ i : Fin 3, |F y i - F x i| ≤ (1 / 2 : ℝ) * dist y x := fun i => by
    have hderiv : ∀ z ∈ Metric.closedBall x r, ∀ k : Fin 3,
        HasDerivAt (fun s => F (Function.update z k s) i)
          ((1 - B₀ * coulombPotentialHess a q z) i k) (z k) := by
      intro z hz k
      have hne_z := (hball_sub z hz).1
      have h1 : HasDerivAt (fun s => Function.update z k s i) (if i = k then 1 else 0) (z k) := by
        by_cases hik : i = k
        · subst hik; simp only [Function.update_self, ↓reduceIte]; exact hasDerivAt_id' (z i)
        · simp only [Function.update_of_ne hik, hik, ↓reduceIte]; exact hasDerivAt_const _ _
      have h2 : HasDerivAt (fun s => B₀.mulVec (coulombPotentialGrad a q (Function.update z k s)) i)
          ((B₀ * coulombPotentialHess a q z) i k) (z k) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
        have hterm : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
            HasDerivAt (fun s => B₀ i j * coulombPotentialGrad a q (Function.update z k s) j)
              (B₀ i j * coulombPotentialHess a q z j k) (z k) :=
          fun j _ => (hasDerivAt_coulombPotentialGrad a q hne_z j k).const_mul (B₀ i j)
        convert HasDerivAt.sum hterm using 1
        ext s; simp [Finset.sum_apply]
      have hsub := h1.sub h2
      refine hsub.congr_deriv ?_
      simp [Matrix.sub_apply, Matrix.one_apply]
    have hbd := abs_sub_le_of_coord_deriv_bound (f := fun z => F z i) (c := (1 / 6 : ℝ)) (by norm_num)
      hderiv (fun z hz k => (hball_sub z hz).2 i k)
      (Metric.mem_closedBall_self (le_of_lt hr_pos)) (Metric.ball_subset_closedBall hy)
    linarith
  have hGy : coulombPotentialGrad a q y = 0 := funext fun i => by
    rw [← grad3D_coulombPotential a q (hball_sub y (Metric.ball_subset_closedBall hy)).1 i]
    exact hall i
  have hGx : coulombPotentialGrad a q x = 0 := funext hG0
  have hFy : F y = y := by simp [F, hGy]
  have hFx : F x = x := by simp [F, hGx]
  have hdist_le : dist y x ≤ (1 / 2 : ℝ) * dist y x := by
    rw [dist_pi_le_iff (by positivity)]
    intro i
    have hci := hcoord_lip i
    rw [hFy, hFx] at hci
    simpa [Real.dist_eq] using hci
  have hdist_pos : 0 < dist y x := dist_pos.mpr hne
  linarith

end MaxwellPositive
