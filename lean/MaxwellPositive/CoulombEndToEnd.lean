import Mathlib
import MaxwellPositive.Coulomb3D
import MaxwellPositive.ComplexHarmonicLattice
import MaxwellPositive.SphericalSubmersion
import MaxwellPositive.AsymptoticBound
import MaxwellPositive.GaussLegendreDesign

/-!
# End-to-End 3D Coulomb Theorem for Strictly Positive Charges on `S²`

Proves directly on the literal 3D Coulomb potential
  `V(x) = ∑_{j=1}^{n(D)} w_j / ‖x - a_j‖`
for EVERY `D ≥ 3`, with `n(D) = (⌊D/2⌋ + 1)(D + 1)` strictly positive charges (`w_j > 0`)
confined strictly to the unit sphere `S²` (`‖a_j‖² = 1`):
1. **Grid-Evaluation Polynomial Uniqueness (`poly3_eq_zero_of_grid`)**:
   Any 3-variable polynomial of coordinate degree `≤ D` vanishing on `{0, 1, ..., D}³`
   vanishes identically on `ℝ³`.
2. **Spherical `D`-Design Submersion & Inverse Function Theorem (`positive_s2_realize_nestedH`)**:
   Using `gauss_legendre_spherical_design`, `spherical_submersion_dual_injective`,
   `harmonic_sum_zero_on_S2`, `planeTerm_in_span_solidZonal`, and Mathlib's
   `HasStrictFDerivAt.toOpenPartialHomeomorph`, we prove there exist `η > 0` and `W_max > 0`
   (depending ONLY on `D`) such that for EVERY `Λ > 1`, there exist `chargeCount D` sites
   `a_j ∈ S²` and strictly positive weights `w_j > 0` (`∑ w_j ≤ W_max`) whose exact
   degree-`1..D` Coulomb Taylor polynomial is `nestedH D (normScaleWeight D η Λ)`.
3. **Uniform `O(Λ⁻²)` `C²` Rescaled Coulomb Approximation & Shell Persistence**:
   Combining `nestedH_rescale`, `invSqrtPoly_eq_solidZonal_add_tail`, `kernelRem3D_c2_bounds`,
   and `smooth_banach_persistence_local` + `nondeg_of_rescaled` across all `d ∈ [3, D]`, we
   establish `coulomb_positive_s2_equilibria` (with pairwise distinct charges `Function.Injective a`)
   and `coulomb_positive_s2_beats_linear` (`D(D - 1)(D - 2) / 3` pairwise distinct strictly
   nondegenerate equilibria inside `B³`).
4. **Single-Charge Monotonicity & Full All-`n` Main Theorem**:
   Adding one sufficiently small positive charge at a fresh site `b ∈ S² \ range(a)` preserves all
   `N` pairwise distinct nondegenerate equilibria (`coulomb_add_one_charge_monotonicity`,
   `coulomb_add_charges_monotonicity`), extending the theorem to EVERY integer `n ≥ 8`
   (`coulomb_positive_s2_equilibria_all_n`, `maxPositiveS2Equilibria_ge`,
   `coulomb_positive_s2_main_theorem`).
-/

namespace MaxwellPositive

open scoped BigOperators
open Polynomial Real Finset

/-! ## Section 1: 3D Grid-Evaluation Polynomial Uniqueness -/

/-- The `(D + 1)³` lattice points in `ℝ³` used to identify degree-`≤ D` polynomials. -/
abbrev GridPt (D : ℕ) := Fin (D + 1) × Fin (D + 1) × Fin (D + 1)

/-- Embed a lattice index `(i, j, l)` into `Fin 3 → ℝ`. -/
def gridPt {D : ℕ} (p : GridPt D) : Fin 3 → ℝ :=
  ![(p.1.val : ℝ), (p.2.1.val : ℝ), (p.2.2.val : ℝ)]

/-- A function `f : (Fin 3 → ℝ) → ℝ` has coordinate degree `≤ D` if each 1D coordinate slice
    is given by a real polynomial of degree `≤ D`. -/
def HasCoordDegLe (D : ℕ) (f : (Fin 3 → ℝ) → ℝ) : Prop :=
  (∀ y z : ℝ, ∃ p : ℝ[X], p.natDegree ≤ D ∧ ∀ t : ℝ, f ![t, y, z] = p.eval t) ∧
  (∀ x z : ℝ, ∃ p : ℝ[X], p.natDegree ≤ D ∧ ∀ t : ℝ, f ![x, t, z] = p.eval t) ∧
  (∀ x y : ℝ, ∃ p : ℝ[X], p.natDegree ≤ D ∧ ∀ t : ℝ, f ![x, y, t] = p.eval t)

lemma hasCoordDegLe_const (D : ℕ) (c : ℝ) : HasCoordDegLe D (fun _ => c) :=
  ⟨fun _ _ => ⟨Polynomial.C c, by simp, fun _ => by simp⟩,
   fun _ _ => ⟨Polynomial.C c, by simp, fun _ => by simp⟩,
   fun _ _ => ⟨Polynomial.C c, by simp, fun _ => by simp⟩⟩

lemma hasCoordDegLe_add {D : ℕ} {f g : (Fin 3 → ℝ) → ℝ}
    (hf : HasCoordDegLe D f) (hg : HasCoordDegLe D g) :
    HasCoordDegLe D (fun x => f x + g x) := by
  refine ⟨fun y z => ?_, fun x z => ?_, fun x y => ?_⟩
  · obtain ⟨pf, hpf, hfe⟩ := hf.1 y z; obtain ⟨pg, hpg, hge⟩ := hg.1 y z
    exact ⟨pf + pg, le_trans (Polynomial.natDegree_add_le _ _) (max_le hpf hpg),
      fun t => by dsimp only; rw [Polynomial.eval_add, hfe t, hge t]⟩
  · obtain ⟨pf, hpf, hfe⟩ := hf.2.1 x z; obtain ⟨pg, hpg, hge⟩ := hg.2.1 x z
    exact ⟨pf + pg, le_trans (Polynomial.natDegree_add_le _ _) (max_le hpf hpg),
      fun t => by dsimp only; rw [Polynomial.eval_add, hfe t, hge t]⟩
  · obtain ⟨pf, hpf, hfe⟩ := hf.2.2 x y; obtain ⟨pg, hpg, hge⟩ := hg.2.2 x y
    exact ⟨pf + pg, le_trans (Polynomial.natDegree_add_le _ _) (max_le hpf hpg),
      fun t => by dsimp only; rw [Polynomial.eval_add, hfe t, hge t]⟩

lemma hasCoordDegLe_sub {D : ℕ} {f g : (Fin 3 → ℝ) → ℝ}
    (hf : HasCoordDegLe D f) (hg : HasCoordDegLe D g) :
    HasCoordDegLe D (fun x => f x - g x) := by
  refine ⟨fun y z => ?_, fun x z => ?_, fun x y => ?_⟩
  · obtain ⟨pf, hpf, hfe⟩ := hf.1 y z; obtain ⟨pg, hpg, hge⟩ := hg.1 y z
    exact ⟨pf - pg, le_trans (Polynomial.natDegree_sub_le _ _) (max_le hpf hpg),
      fun t => by dsimp only; rw [Polynomial.eval_sub, hfe t, hge t]⟩
  · obtain ⟨pf, hpf, hfe⟩ := hf.2.1 x z; obtain ⟨pg, hpg, hge⟩ := hg.2.1 x z
    exact ⟨pf - pg, le_trans (Polynomial.natDegree_sub_le _ _) (max_le hpf hpg),
      fun t => by dsimp only; rw [Polynomial.eval_sub, hfe t, hge t]⟩
  · obtain ⟨pf, hpf, hfe⟩ := hf.2.2 x y; obtain ⟨pg, hpg, hge⟩ := hg.2.2 x y
    exact ⟨pf - pg, le_trans (Polynomial.natDegree_sub_le _ _) (max_le hpf hpg),
      fun t => by dsimp only; rw [Polynomial.eval_sub, hfe t, hge t]⟩

lemma hasCoordDegLe_const_mul {D : ℕ} (c : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : HasCoordDegLe D f) :
    HasCoordDegLe D (fun x => c * f x) := by
  refine ⟨fun y z => ?_, fun x z => ?_, fun x y => ?_⟩
  · obtain ⟨p, hp, he⟩ := hf.1 y z
    exact ⟨Polynomial.C c * p, le_trans (Polynomial.natDegree_C_mul_le _ _) hp,
      fun t => by dsimp only; rw [Polynomial.eval_mul, Polynomial.eval_C, he t]⟩
  · obtain ⟨p, hp, he⟩ := hf.2.1 x z
    exact ⟨Polynomial.C c * p, le_trans (Polynomial.natDegree_C_mul_le _ _) hp,
      fun t => by dsimp only; rw [Polynomial.eval_mul, Polynomial.eval_C, he t]⟩
  · obtain ⟨p, hp, he⟩ := hf.2.2 x y
    exact ⟨Polynomial.C c * p, le_trans (Polynomial.natDegree_C_mul_le _ _) hp,
      fun t => by dsimp only; rw [Polynomial.eval_mul, Polynomial.eval_C, he t]⟩

lemma hasCoordDegLe_mul {D₁ D₂ : ℕ} {f g : (Fin 3 → ℝ) → ℝ}
    (hf : HasCoordDegLe D₁ f) (hg : HasCoordDegLe D₂ g) :
    HasCoordDegLe (D₁ + D₂) (fun x => f x * g x) := by
  refine ⟨fun y z => ?_, fun x z => ?_, fun x y => ?_⟩
  · obtain ⟨pf, hpf, hfe⟩ := hf.1 y z; obtain ⟨pg, hpg, hge⟩ := hg.1 y z
    exact ⟨pf * pg, le_trans Polynomial.natDegree_mul_le (Nat.add_le_add hpf hpg),
      fun t => by dsimp only; rw [Polynomial.eval_mul, hfe t, hge t]⟩
  · obtain ⟨pf, hpf, hfe⟩ := hf.2.1 x z; obtain ⟨pg, hpg, hge⟩ := hg.2.1 x z
    exact ⟨pf * pg, le_trans Polynomial.natDegree_mul_le (Nat.add_le_add hpf hpg),
      fun t => by dsimp only; rw [Polynomial.eval_mul, hfe t, hge t]⟩
  · obtain ⟨pf, hpf, hfe⟩ := hf.2.2 x y; obtain ⟨pg, hpg, hge⟩ := hg.2.2 x y
    exact ⟨pf * pg, le_trans Polynomial.natDegree_mul_le (Nat.add_le_add hpf hpg),
      fun t => by dsimp only; rw [Polynomial.eval_mul, hfe t, hge t]⟩

lemma hasCoordDegLe_mono {D₁ D₂ : ℕ} (h : D₁ ≤ D₂) {f : (Fin 3 → ℝ) → ℝ}
    (hf : HasCoordDegLe D₁ f) : HasCoordDegLe D₂ f :=
  ⟨fun y z => let ⟨p, hp, he⟩ := hf.1 y z; ⟨p, le_trans hp h, he⟩,
   fun x z => let ⟨p, hp, he⟩ := hf.2.1 x z; ⟨p, le_trans hp h, he⟩,
   fun x y => let ⟨p, hp, he⟩ := hf.2.2 x y; ⟨p, le_trans hp h, he⟩⟩

lemma hasCoordDegLe_pow {D : ℕ} {f : (Fin 3 → ℝ) → ℝ} (hf : HasCoordDegLe D f) :
    ∀ n : ℕ, HasCoordDegLe (n * D) (fun x => (f x) ^ n)
  | 0 => by simpa using hasCoordDegLe_const 0 1
  | n + 1 => by
    have h := hasCoordDegLe_mul (hasCoordDegLe_pow hf n) hf
    rw [show n * D + D = (n + 1) * D by ring] at h
    simpa [pow_succ] using h

lemma hasCoordDegLe_sum {ι : Type*} {D : ℕ} (s : Finset ι) (f : ι → (Fin 3 → ℝ) → ℝ)
    (hf : ∀ i ∈ s, HasCoordDegLe D (f i)) :
    HasCoordDegLe D (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasCoordDegLe_const D 0
  | @insert a t ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a t, f i x) = (fun x => f a x + ∑ i ∈ t, f i x) := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact hasCoordDegLe_add (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma hasCoordDegLe_dot3 (a : Fin 3 → ℝ) : HasCoordDegLe 1 (fun x => dot3 a x) := by
  refine ⟨fun y z => ?_, fun x z => ?_, fun x y => ?_⟩
  · refine ⟨Polynomial.C (a 0) * Polynomial.X + Polynomial.C (a 1 * y + a 2 * z), ?_, fun t => ?_⟩
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by rw [Polynomial.natDegree_C]; omega))
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp [Polynomial.natDegree_X])
    · unfold dot3; simp; ring
  · refine ⟨Polynomial.C (a 1) * Polynomial.X + Polynomial.C (a 0 * x + a 2 * z), ?_, fun t => ?_⟩
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by rw [Polynomial.natDegree_C]; omega))
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp [Polynomial.natDegree_X])
    · unfold dot3; simp; ring
  · refine ⟨Polynomial.C (a 2) * Polynomial.X + Polynomial.C (a 0 * x + a 1 * y), ?_, fun t => ?_⟩
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by rw [Polynomial.natDegree_C]; omega))
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp [Polynomial.natDegree_X])
    · unfold dot3; simp; ring

lemma hasCoordDegLe_sqNorm3 : HasCoordDegLe 2 sqNorm3 := by
  refine ⟨fun y z => ?_, fun x z => ?_, fun x y => ?_⟩
  · refine ⟨Polynomial.X ^ 2 + Polynomial.C (y ^ 2 + z ^ 2), ?_, fun t => ?_⟩
    · exact le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by rw [Polynomial.natDegree_C]; omega))
    · unfold sqNorm3; simp; ring
  · refine ⟨Polynomial.X ^ 2 + Polynomial.C (x ^ 2 + z ^ 2), ?_, fun t => ?_⟩
    · exact le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by rw [Polynomial.natDegree_C]; omega))
    · unfold sqNorm3; simp; ring
  · refine ⟨Polynomial.X ^ 2 + Polynomial.C (x ^ 2 + y ^ 2), ?_, fun t => ?_⟩
    · exact le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by rw [Polynomial.natDegree_C]; omega))
    · unfold sqNorm3; simp; ring

lemma hasCoordDegLe_solidZonal (k : ℕ) (a : Fin 3 → ℝ) :
    HasCoordDegLe k (fun x => solidZonal k a x) := by
  unfold solidZonal
  apply hasCoordDegLe_sum; intro j hj
  have hj2 : 2 * j ≤ k := by rw [Finset.mem_range] at hj; omega
  have hfun : (fun x => binomHalf (k - j) * ((Nat.choose (k - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
      ((2 : ℝ) ^ (k - 2 * j)) * (dot3 a x) ^ (k - 2 * j) * (sqNorm3 a) ^ j * (sqNorm3 x) ^ j) =
      (fun x => (binomHalf (k - j) * ((Nat.choose (k - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
        ((2 : ℝ) ^ (k - 2 * j)) * (sqNorm3 a) ^ j) * ((dot3 a x) ^ (k - 2 * j) * (sqNorm3 x) ^ j)) := by
    ext x; ring
  rw [hfun]
  apply hasCoordDegLe_const_mul
  have hm := hasCoordDegLe_mul (hasCoordDegLe_pow (hasCoordDegLe_dot3 a) (k - 2 * j))
    (hasCoordDegLe_pow hasCoordDegLe_sqNorm3 j)
  exact hasCoordDegLe_mono (by omega) hm

/-- **3D Grid Uniqueness**: any function with `HasCoordDegLe D f` that vanishes on `gridPt p`
    for all `p : GridPt D` vanishes identically on `ℝ³`! -/
theorem poly3_eq_zero_of_grid {D : ℕ} {f : (Fin 3 → ℝ) → ℝ} (hf : HasCoordDegLe D f)
    (hgrid : ∀ p : GridPt D, f (gridPt p) = 0) : ∀ x : Fin 3 → ℝ, f x = 0 := by
  have hnat_inj : Function.Injective (fun i : Fin (D + 1) => (i.val : ℝ)) := fun a b h =>
    Fin.ext (Nat.cast_injective h)
  -- Step 1: vanish on `(i, j, z)` for all `z : ℝ`
  have h1 : ∀ (i j : Fin (D + 1)) (z : ℝ), f ![(i.val : ℝ), (j.val : ℝ), z] = 0 := by
    intro i j z
    obtain ⟨p, hp_deg, hp_eval⟩ := hf.2.2 (i.val : ℝ) (j.val : ℝ)
    have hp0 : p = 0 := real_poly_eq_zero_of_roots (fun l : Fin (D + 1) => (l.val : ℝ)) hnat_inj p
      (by omega) (fun l => by rw [← hp_eval]; exact hgrid ⟨i, j, l⟩)
    rw [hp_eval, hp0, Polynomial.eval_zero]
  -- Step 2: vanish on `(i, y, z)` for all `y, z : ℝ`
  have h2 : ∀ (i : Fin (D + 1)) (y z : ℝ), f ![(i.val : ℝ), y, z] = 0 := by
    intro i y z
    obtain ⟨p, hp_deg, hp_eval⟩ := hf.2.1 (i.val : ℝ) z
    have hp0 : p = 0 := real_poly_eq_zero_of_roots (fun j : Fin (D + 1) => (j.val : ℝ)) hnat_inj p
      (by omega) (fun j => by rw [← hp_eval]; exact h1 i j z)
    rw [hp_eval, hp0, Polynomial.eval_zero]
  -- Step 3: vanish on `(x₀, x₁, x₂)` for all `x : Fin 3 → ℝ`
  intro x
  have hx : x = ![x 0, x 1, x 2] := by ext m; fin_cases m <;> rfl
  rw [hx]
  obtain ⟨p, hp_deg, hp_eval⟩ := hf.1 (x 1) (x 2)
  have hp0 : p = 0 := real_poly_eq_zero_of_roots (fun i : Fin (D + 1) => (i.val : ℝ)) hnat_inj p
    (by omega) (fun i => by rw [← hp_eval]; exact h2 i (x 1) (x 2))
  rw [hp_eval, hp0, Polynomial.eval_zero]

/-! ## Section 2: Spherical `D`-Design Submersion & IFT Realization of `nestedH` -/

/-- Scale weights `Λ^{(2D+2)k - k²}` matching `GreatCircleMultipole` and `nestedH_rescale`. -/
noncomputable def scaleWeight (D : ℕ) (Λ : ℝ) (k : ℕ) : ℝ :=
  Λ ^ ((2 * D + 2) * k - k ^ 2)

/-- Fixed-ball normalized scale weights `η * scaleWeight D Λ k / scaleWeight D Λ D ≤ η`
    for all `2 ≤ k ≤ D` and `Λ > 1`! -/
noncomputable def normScaleWeight (D : ℕ) (η Λ : ℝ) (k : ℕ) : ℝ :=
  η * scaleWeight D Λ k / scaleWeight D Λ D

/-- Interior shell radius `r_d = Λ^{2d - 2D - 3} = normScaleWeight(d-1) / normScaleWeight(d) < 1`. -/
noncomputable def interiorRadius (D : ℕ) (Λ : ℝ) (d : ℕ) : ℝ :=
  (Λ ^ (2 * D + 3 - 2 * d))⁻¹

lemma scaleWeight_pos (D : ℕ) {Λ : ℝ} (hΛ : 0 < Λ) (k : ℕ) : 0 < scaleWeight D Λ k := by
  unfold scaleWeight; positivity

lemma normScaleWeight_pos (D : ℕ) {η Λ : ℝ} (hη : 0 < η) (hΛ : 0 < Λ) (k : ℕ) :
    0 < normScaleWeight D η Λ k := by
  unfold normScaleWeight
  exact div_pos (mul_pos hη (scaleWeight_pos D hΛ k)) (scaleWeight_pos D hΛ D)

lemma normScaleWeight_le_eta (D : ℕ) {η Λ : ℝ} (hη : 0 < η) (hΛ : 1 < Λ) {k : ℕ} (hk : k ≤ D) :
    normScaleWeight D η Λ k ≤ η := by
  unfold normScaleWeight scaleWeight
  have hexp : (2 * D + 2) * k - k ^ 2 ≤ (2 * D + 2) * D - D ^ 2 := by
    have h1 : k ^ 2 ≤ (2 * D + 2) * k := by nlinarith
    have h2 : D ^ 2 ≤ (2 * D + 2) * D := by nlinarith
    have h3 : (2 * D + 2) * k + D ^ 2 ≤ (2 * D + 2) * D + k ^ 2 := by nlinarith
    omega
  have hle : Λ ^ ((2 * D + 2) * k - k ^ 2) ≤ Λ ^ ((2 * D + 2) * D - D ^ 2) :=
    pow_le_pow_right₀ (le_of_lt hΛ) hexp
  have hden : 0 < Λ ^ ((2 * D + 2) * D - D ^ 2) := pow_pos (by linarith) _
  rw [div_le_iff₀ hden]
  exact mul_le_mul_of_nonneg_left hle (le_of_lt hη)

lemma interiorRadius_pos (D : ℕ) {Λ : ℝ} (hΛ : 0 < Λ) (d : ℕ) : 0 < interiorRadius D Λ d := by
  unfold interiorRadius; positivity

lemma interiorRadius_eq_ratio (D d : ℕ) (hd3 : 3 ≤ d) (hdD : d ≤ D) {η Λ : ℝ}
    (hη : 0 < η) (hΛ : 0 < Λ) :
    normScaleWeight D η Λ (d - 1) / normScaleWeight D η Λ d = interiorRadius D Λ d := by
  unfold normScaleWeight scaleWeight interiorRadius
  have hswD : Λ ^ ((2 * D + 2) * D - D ^ 2) ≠ 0 := ne_of_gt (pow_pos hΛ _)
  have hη0 : η ≠ 0 := ne_of_gt hη
  have hdiv : η * Λ ^ ((2 * D + 2) * (d - 1) - (d - 1) ^ 2) / Λ ^ ((2 * D + 2) * D - D ^ 2) /
      (η * Λ ^ ((2 * D + 2) * d - d ^ 2) / Λ ^ ((2 * D + 2) * D - D ^ 2)) =
      Λ ^ ((2 * D + 2) * (d - 1) - (d - 1) ^ 2) / Λ ^ ((2 * D + 2) * d - d ^ 2) := by
    field_simp [hswD, hη0]
  rw [hdiv]
  have hexp : ((2 * D + 2) * (d - 1) - (d - 1) ^ 2) + (2 * D + 3 - 2 * d) = (2 * D + 2) * d - d ^ 2 := by
    have hd1 : d - 1 ≤ 2 * D + 2 := by omega
    have h1 : (d - 1) ^ 2 ≤ (2 * D + 2) * (d - 1) := by rw [sq]; exact Nat.mul_le_mul_right _ hd1
    have h2 : d ^ 2 ≤ (2 * D + 2) * d := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    have h3 : 2 * d ≤ 2 * D + 3 := by omega
    zify [h1, h2, h3, show 1 ≤ d by omega]; ring
  have hpow : Λ ^ ((2 * D + 2) * d - d ^ 2) =
      Λ ^ ((2 * D + 2) * (d - 1) - (d - 1) ^ 2) * Λ ^ (2 * D + 3 - 2 * d) := by
    rw [← pow_add, hexp]
  rw [hpow]
  have hne1 : Λ ^ ((2 * D + 2) * (d - 1) - (d - 1) ^ 2) ≠ 0 := ne_of_gt (pow_pos hΛ _)
  have hne2 : Λ ^ (2 * D + 3 - 2 * d) ≠ 0 := ne_of_gt (pow_pos hΛ _)
  field_simp [hne1, hne2]

lemma offscale_ratio_le (D d k : ℕ) (hd3 : 3 ≤ d) (hdD : d ≤ D) (hk2 : 2 ≤ k) (hkD : k ≤ D)
    (hne1 : k ≠ d - 1) (hne2 : k ≠ d) {η Λ : ℝ} (hη : 0 < η) (hΛ : 1 < Λ) :
    let R := interiorRadius D Λ d
    normScaleWeight D η Λ k * R ^ k / (normScaleWeight D η Λ (d - 1) * R ^ (d - 1)) ≤ Λ⁻¹ ^ 2 := by
  intro R
  have hΛ_pos : 0 < Λ := by linarith
  have hR_pos : 0 < R := interiorRadius_pos D hΛ_pos d
  have hswD : scaleWeight D Λ D ≠ 0 := ne_of_gt (scaleWeight_pos D hΛ_pos D)
  have hη0 : η ≠ 0 := ne_of_gt hη
  -- Simplify ratio to `Λ^a / Λ^b`
  have hsimpl : normScaleWeight D η Λ k * R ^ k / (normScaleWeight D η Λ (d - 1) * R ^ (d - 1)) =
      scaleWeight D Λ k * R ^ k / (scaleWeight D Λ (d - 1) * R ^ (d - 1)) := by
    unfold normScaleWeight; field_simp [hswD, hη0]
  rw [hsimpl]
  unfold scaleWeight
  have hR_pow : ∀ m : ℕ, R ^ m = (Λ ^ ((2 * D + 3 - 2 * d) * m))⁻¹ := fun m => by
    dsimp only [R]; unfold interiorRadius; rw [inv_pow, ← pow_mul]
  rw [hR_pow k, hR_pow (d - 1), inv_pow]
  set E_k : ℕ := (2 * D + 2) * k - k ^ 2
  set E_d1 : ℕ := (2 * D + 2) * (d - 1) - (d - 1) ^ 2
  set S : ℕ := 2 * D + 3 - 2 * d
  -- Key exponent inequality: `E_k + S * (d - 1) + 2 ≤ E_d1 + S * k` (exact quadratic `(k - d)(k - d + 1) ≥ 2`!)
  have hexp_gap : E_k + S * (d - 1) + 2 ≤ E_d1 + S * k := by
    have h1 : k ^ 2 ≤ (2 * D + 2) * k := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    have h2 : (d - 1) ^ 2 ≤ (2 * D + 2) * (d - 1) := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    have h3 : 2 * d ≤ 2 * D + 3 := by omega
    have hquad : 2 ≤ ((k : ℤ) - (d : ℤ)) * ((k : ℤ) - (d : ℤ) + 1) := by
      have hlt_or_gt : (k : ℤ) ≤ (d : ℤ) - 2 ∨ (d : ℤ) + 1 ≤ (k : ℤ) := by omega
      rcases hlt_or_gt with hlt | hgt <;> nlinarith
    zify [h1, h2, h3, show 1 ≤ d by omega]
    dsimp only [E_k, E_d1, S]
    zify [h1, h2, h3, show 1 ≤ d by omega]
    nlinarith
  have hpow_le : Λ ^ (E_k + S * (d - 1) + 2) ≤ Λ ^ (E_d1 + S * k) :=
    pow_le_pow_right₀ (le_of_lt hΛ) hexp_gap
  have hpos_a : 0 < Λ ^ (S * k) := pow_pos hΛ_pos _
  have hpos_b : 0 < Λ ^ (S * (d - 1)) := pow_pos hΛ_pos _
  have hpos_c : 0 < Λ ^ E_d1 := pow_pos hΛ_pos _
  have hpos_2 : 0 < Λ ^ 2 := pow_pos hΛ_pos 2
  have hrew : Λ ^ E_k * (Λ ^ (S * k))⁻¹ / (Λ ^ E_d1 * (Λ ^ (S * (d - 1)))⁻¹) =
      Λ ^ (E_k + S * (d - 1)) / Λ ^ (E_d1 + S * k) := by
    rw [pow_add, pow_add]
    field_simp [ne_of_gt hpos_a, ne_of_gt hpos_b, ne_of_gt hpos_c]
  rw [hrew, div_le_iff₀ (pow_pos hΛ_pos _)]
  rw [show (Λ ^ 2)⁻¹ * Λ ^ (E_d1 + S * k) = Λ ^ (E_d1 + S * k) / Λ ^ 2 by ring,
      le_div_iff₀ hpos_2, ← pow_add]
  exact hpow_le

/-- High-degree Coulomb remainder scale suppression:
    `r_d^{D+1} / (normScaleWeight D η Λ (d - 1) * r_d^{d - 1}) ≤ η⁻¹ * Λ⁻³`! -/
lemma tail_scale_suppression (D d : ℕ) (hd3 : 3 ≤ d) (hdD : d ≤ D) {η Λ : ℝ}
    (hη : 0 < η) (hΛ : 1 < Λ) :
    let R := interiorRadius D Λ d
    R ^ (D + 1) / (normScaleWeight D η Λ (d - 1) * R ^ (d - 1)) ≤ η⁻¹ * Λ⁻¹ ^ 3 := by
  intro R
  have hΛ_pos : 0 < Λ := by linarith
  have hswD_pos : 0 < scaleWeight D Λ D := scaleWeight_pos D hΛ_pos D
  have hswd1_pos : 0 < scaleWeight D Λ (d - 1) := scaleWeight_pos D hΛ_pos (d - 1)
  have hR_pow : ∀ m : ℕ, R ^ m = (Λ ^ ((2 * D + 3 - 2 * d) * m))⁻¹ := fun m => by
    dsimp only [R]; unfold interiorRadius; rw [inv_pow, ← pow_mul]
  unfold normScaleWeight scaleWeight
  rw [hR_pow (D + 1), hR_pow (d - 1), inv_pow]
  set E_D : ℕ := (2 * D + 2) * D - D ^ 2
  set E_d1 : ℕ := (2 * D + 2) * (d - 1) - (d - 1) ^ 2
  set S : ℕ := 2 * D + 3 - 2 * d
  -- Exponent gap: `E_D + S * (d - 1) + 3 ≤ E_d1 + S * (D + 1)`!
  -- Check: `(E_d1 + S * (D + 1)) - (E_D + S * (d - 1)) = (D - d + 1)*(D - d + 2) + (2D + 3 - 2d) ≥ 1*2 + 3 = 5 ≥ 3`!
  have hexp_gap : E_D + S * (d - 1) + 3 ≤ E_d1 + S * (D + 1) := by
    have h1 : D ^ 2 ≤ (2 * D + 2) * D := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    have h2 : (d - 1) ^ 2 ≤ (2 * D + 2) * (d - 1) := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    have h3 : 2 * d ≤ 2 * D + 3 := by omega
    zify [h1, h2, h3, show 1 ≤ d by omega]
    dsimp only [E_D, E_d1, S]
    zify [h1, h2, h3, show 1 ≤ d by omega]
    nlinarith
  have hpow_le : Λ ^ (E_D + S * (d - 1) + 3) ≤ Λ ^ (E_d1 + S * (D + 1)) :=
    pow_le_pow_right₀ (le_of_lt hΛ) hexp_gap
  have hrew : (Λ ^ (S * (D + 1)))⁻¹ / (η * Λ ^ E_d1 / Λ ^ E_D * (Λ ^ (S * (d - 1)))⁻¹) =
      η⁻¹ * (Λ ^ (E_D + S * (d - 1)) / Λ ^ (E_d1 + S * (D + 1))) := by
    rw [pow_add, pow_add]
    have hne1 : Λ ^ (S * (D + 1)) ≠ 0 := ne_of_gt (pow_pos hΛ_pos _)
    have hne2 : Λ ^ (S * (d - 1)) ≠ 0 := ne_of_gt (pow_pos hΛ_pos _)
    have hne3 : Λ ^ E_d1 ≠ 0 := ne_of_gt (pow_pos hΛ_pos _)
    have hne4 : Λ ^ E_D ≠ 0 := ne_of_gt (pow_pos hΛ_pos _)
    field_simp [ne_of_gt hη, hne1, hne2, hne3, hne4]
  rw [hrew]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (le_of_lt hη))
  rw [div_le_iff₀ (pow_pos hΛ_pos _),
      show (Λ ^ 3)⁻¹ * Λ ^ (E_d1 + S * (D + 1)) = Λ ^ (E_d1 + S * (D + 1)) / Λ ^ 3 by ring,
      le_div_iff₀ (pow_pos hΛ_pos 3), ← pow_add]
  exact hpow_le

/-- Helper: `HasDerivAt` of `t ↦ (1 - t²)^{|m|/2} * (q m).eval t` on `(-1, 1)`! -/
private lemma hasDerivAt_spherical_mode {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1)
    (m : ℤ) (q : Polynomial ℂ) :
    HasDerivAt
      (fun u : ℝ => (((1 - u ^ 2) ^ ((m.natAbs : ℝ) / 2) : ℝ) : ℂ) * q.eval (u : ℂ))
      ((((1 - t ^ 2) ^ ((m.natAbs : ℝ) / 2) : ℝ) : ℂ) *
        (q.derivative.eval (t : ℂ) -
          ((m.natAbs : ℂ) * (t : ℂ) / ((1 - t ^ 2 : ℝ) : ℂ)) * q.eval (t : ℂ)))
      t := by
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  have h1t_ne : (1 - t ^ 2 : ℝ) ≠ 0 := ne_of_gt h1t
  have hrad_r : HasDerivAt (fun u : ℝ => (1 - u ^ 2) ^ ((m.natAbs : ℝ) / 2))
      (-(((m.natAbs : ℝ) * t / (1 - t ^ 2)) * (1 - t ^ 2) ^ ((m.natAbs : ℝ) / 2))) t := by
    have hbase : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-2 * t) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)
      exact h.congr_deriv (by simp)
    have hr := hbase.rpow_const (p := (m.natAbs : ℝ) / 2) (Or.inl h1t_ne)
    refine hr.congr_deriv ?_
    have hpow : (1 - t ^ 2) ^ ((m.natAbs : ℝ) / 2 - 1) =
        (1 - t ^ 2) ^ ((m.natAbs : ℝ) / 2) / (1 - t ^ 2) := by
      rw [Real.rpow_sub h1t, Real.rpow_one]
    rw [hpow]; field_simp [h1t_ne]
  have hrad_c : HasDerivAt (fun u : ℝ => (((1 - u ^ 2) ^ ((m.natAbs : ℝ) / 2) : ℝ) : ℂ))
      ((-(((m.natAbs : ℝ) * t / (1 - t ^ 2)) * (1 - t ^ 2) ^ ((m.natAbs : ℝ) / 2)) : ℝ) : ℂ) t :=
    hrad_r.ofReal_comp
  have hq_c : HasDerivAt (fun u : ℝ => q.eval (u : ℂ)) (q.derivative.eval (t : ℂ)) t := by
    have h1 := (q.hasDerivAt (t : ℂ)).comp_ofReal
    exact h1
  have hmul := hrad_c.mul hq_c
  refine hmul.congr_deriv ?_
  push_cast; ring

private lemma rpow_half_eq_pow_mul_sqrt {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ((x ^ (n / 2) : ℝ) : ℂ) * (if Even n then 1 else (Real.sqrt x : ℂ)) =
    ((x ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
  have hreal : x ^ (n / 2) * (if Even n then (1 : ℝ) else Real.sqrt x) = x ^ ((n : ℝ) / 2) := by
    by_cases he : Even n
    · simp only [he, ↓reduceIte, mul_one]
      rcases he with ⟨k, rfl⟩
      have h1 : (k + k) / 2 = k := by omega
      have h2 : (((k + k : ℕ) : ℝ) / 2) = (k : ℝ) := by push_cast; ring
      rw [h1, h2, Real.rpow_natCast]
    · simp only [he, ↓reduceIte]
      have ho : Odd n := Nat.not_even_iff_odd.mp he
      rcases ho with ⟨k, rfl⟩
      have h1 : (2 * k + 1) / 2 = k := by omega
      have h2 : (((2 * k + 1 : ℕ) : ℝ) / 2) = (k : ℝ) + (1 / 2 : ℝ) := by push_cast; ring
      rw [h1, h2, Real.rpow_add hx, Real.rpow_natCast, Real.sqrt_eq_rpow]
  rw [← hreal]; split_ifs <;> simp

private lemma differentiableAt_solidZonal_s2pt_phi (k : ℕ) (t φ : ℝ) (x : Fin 3 → ℝ) :
    DifferentiableAt ℝ (fun u => solidZonal k (s2pt t u) x) φ := by
  have h0 : ∀ u, s2pt t u 0 = Real.sqrt (1 - t ^ 2) * Real.cos u := fun _ => rfl
  have h1 : ∀ u, s2pt t u 1 = Real.sqrt (1 - t ^ 2) * Real.sin u := fun _ => rfl
  have h2 : ∀ u, s2pt t u 2 = t := fun _ => rfl
  unfold solidZonal dot3 sqNorm3
  simp_rw [h0, h1, h2]
  fun_prop

private lemma differentiableAt_solidZonal_s2pt_t (k : ℕ) {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1)
    (φ : ℝ) (x : Fin 3 → ℝ) :
    DifferentiableAt ℝ (fun u => solidZonal k (s2pt u φ) x) t := by
  have h1t_ne : 1 - t ^ 2 ≠ 0 := ne_of_gt (by nlinarith)
  have hsq_d : DifferentiableAt ℝ (fun u : ℝ => Real.sqrt (1 - u ^ 2)) t :=
    ((differentiableAt_const (1 : ℝ)).sub (differentiableAt_id.pow 2)).sqrt h1t_ne
  have h0 : ∀ u, s2pt u φ 0 = Real.sqrt (1 - u ^ 2) * Real.cos φ := fun _ => rfl
  have h1 : ∀ u, s2pt u φ 1 = Real.sqrt (1 - u ^ 2) * Real.sin φ := fun _ => rfl
  have h2 : ∀ u, s2pt u φ 2 = u := fun _ => rfl
  unfold solidZonal dot3 sqNorm3
  simp_rw [h0, h1, h2]
  apply DifferentiableAt.fun_sum; intro j _
  have ha0 : DifferentiableAt ℝ (fun u => Real.sqrt (1 - u ^ 2) * Real.cos φ) t :=
    hsq_d.mul (differentiableAt_const _)
  have ha1 : DifferentiableAt ℝ (fun u => Real.sqrt (1 - u ^ 2) * Real.sin φ) t :=
    hsq_d.mul (differentiableAt_const _)
  have ha2 : DifferentiableAt ℝ (fun u : ℝ => u) t := differentiableAt_id
  have hd : DifferentiableAt ℝ (fun u =>
      Real.sqrt (1 - u ^ 2) * Real.cos φ * x 0 +
      Real.sqrt (1 - u ^ 2) * Real.sin φ * x 1 + u * x 2) t :=
    ((ha0.mul (differentiableAt_const _)).add (ha1.mul (differentiableAt_const _))).add
      (ha2.mul (differentiableAt_const _))
  have hs : DifferentiableAt ℝ (fun u =>
      (Real.sqrt (1 - u ^ 2) * Real.cos φ) ^ 2 +
      (Real.sqrt (1 - u ^ 2) * Real.sin φ) ^ 2 + u ^ 2) t :=
    ((ha0.pow 2).add (ha1.pow 2)).add (ha2.pow 2)
  exact (((differentiableAt_const _).mul (hd.pow _)).mul (hs.pow _)).mul (differentiableAt_const _)

set_option maxHeartbeats 800000 in
/-- **Main Submersion + IFT Realization Theorem**:
    For EVERY `D ≥ 3`, there exist `η > 0` and `W_max > 0` (independent of `Λ`) such that
    for EVERY `Λ > 1`, there exist `chargeCount D = (⌊D/2⌋ + 1)(D + 1)` points `a_j ∈ S²`
    and strictly positive weights `w_j > 0` with `∑ w_j ≤ W_max` such that:
    - For `k = 1`: `∑_j w_j * solidZonal 1 (a_j) x = 0` for ALL `x ∈ ℝ³`,
    - For `2 ≤ k ≤ D`: `∑_j w_j * solidZonal k (a_j) x = normScaleWeight D η Λ k * planeTerm k (x 0) (x 1) (x 2)`
      for ALL `x ∈ ℝ³`! -/
theorem positive_s2_realize_nestedH (D : ℕ) (hD : 3 ≤ D) :
    ∃ (η W_max : ℝ), 0 < η ∧ 0 < W_max ∧
      ∀ Λ : ℝ, 1 < Λ →
        ∃ (a : Fin (chargeCount D) → Fin 3 → ℝ) (w : Fin (chargeCount D) → ℝ),
          (∀ j, sqNorm3 (a j) = 1) ∧
          Function.Injective a ∧
          (∀ j, 0 < w j) ∧
          (∑ j : Fin (chargeCount D), w j ≤ W_max) ∧
          (∀ x : Fin 3 → ℝ,
            ∑ k ∈ Finset.Icc 1 D, ∑ j : Fin (chargeCount D), w j * solidZonal k (a j) x =
              nestedH D (normScaleWeight D η Λ) (x 0) (x 1) (x 2)) := by
  let K : ℕ := D / 2 + 1
  let M : ℕ := D + 1
  let Idx := Fin K × Fin M
  -- Ambient finite-dimensional real vector space `FullAmb := Fin D → GridPt D → ℝ`
  let FullAmb := Fin D → GridPt D → ℝ
  let zVec (k : Fin D) (a : Fin 3 → ℝ) : GridPt D → ℝ :=
    fun p => solidZonal (k.val + 1) a (gridPt p)
  let V_k (k : Fin D) : Submodule ℝ (GridPt D → ℝ) :=
    Submodule.span ℝ {v | ∃ a : Fin 3 → ℝ, sqNorm3 a = 1 ∧ v = zVec k a}
  let W : Submodule ℝ FullAmb := Submodule.pi Set.univ (fun k => V_k k)
  let b := Module.finBasis ℝ W
  let N : ℕ := Module.finrank ℝ W
  -- Linear projection `P_proj : FullAmb →ₗ[ℝ] (Fin N → ℝ)` extending `b.equivFun` on `W`!
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl W
  let projW : FullAmb →ₗ[ℝ] W := W.projectionOnto Q hQ
  let P_proj : FullAmb →ₗ[ℝ] (Fin N → ℝ) := (b.equivFun.toLinearMap).comp projW
  have hP_on_W : ∀ v : W, P_proj v.1 = b.equivFun v := fun v => by
    dsimp only [P_proj, projW]
    rw [LinearMap.comp_apply, Submodule.projectionOnto_apply_left hQ v]; rfl
  -- Parameter space `Param := (Idx → ℝ) × (Idx → ℝ) × (Idx → ℝ)` for `(w, t, θ)`
  let Param := (Idx → ℝ) × (Idx → ℝ) × (Idx → ℝ)
  -- Base point `p₀ = (w₀, t₀, θ₀)` from the Gauss–Legendre spherical `D`-design!
  obtain ⟨t_gl, w_gl, ht_mono, ht_Ioo, hw_pos, hdesign⟩ := gauss_legendre_spherical_design D (by omega)
  let w₀ : Idx → ℝ := fun ν => w_gl ν.1 / (M : ℝ)
  let t₀ : Idx → ℝ := fun ν => t_gl ν.1
  let θ₀ : Idx → ℝ := fun ν => azAngle D ν.2
  let p₀ : Param := (w₀, t₀, θ₀)
  have hw₀_pos : ∀ ν : Idx, 0 < w₀ ν := fun ν => div_pos (hw_pos ν.1) (by dsimp only [M]; positivity)
  have ht₀_Ioo : ∀ ν : Idx, t₀ ν ∈ Set.Ioo (-1 : ℝ) 1 := fun ν => ht_Ioo ν.1
  -- Moment map `Φ_raw : Param → FullAmb` and projected `Φ : Param → (Fin N → ℝ)`
  let Φ_raw : Param → FullAmb := fun x k p =>
    ∑ ν : Idx, x.1 ν * solidZonal (k.val + 1) (s2pt (x.2.1 ν) (x.2.2 ν)) (gridPt p)
  let Φ : Param → (Fin N → ℝ) := fun x => P_proj (Φ_raw x)
  have hΦ_p0 : Φ p₀ = 0 := by
    have hraw0 : Φ_raw p₀ = 0 := by
      ext k p; dsimp only [Φ_raw, p₀, w₀, t₀, θ₀, Pi.zero_apply]
      exact hdesign (k.val + 1) (by omega) (by omega) (gridPt p)
    dsimp only [Φ]; rw [hraw0, map_zero]
  -- Step 1: `Φ` is `C¹` at `p₀`, hence has a strict Fréchet derivative `L := fderiv ℝ Φ p₀`!
  have hΦ_raw_smooth : ContDiffAt ℝ 1 Φ_raw p₀ := by
    rw [contDiffAt_pi]; intro k
    rw [contDiffAt_pi]; intro p
    dsimp only [Φ_raw]
    apply ContDiffAt.sum; intro ν _
    have hw_c : ContDiffAt ℝ 1 (fun x : Param => x.1 ν) p₀ :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) ν).comp
        (ContinuousLinearMap.fst ℝ (Idx → ℝ) ((Idx → ℝ) × (Idx → ℝ)))).contDiff.contDiffAt
    have ht_c : ContDiffAt ℝ 1 (fun x : Param => x.2.1 ν) p₀ :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) ν).comp
        ((ContinuousLinearMap.fst ℝ (Idx → ℝ) (Idx → ℝ)).comp
          (ContinuousLinearMap.snd ℝ (Idx → ℝ) ((Idx → ℝ) × (Idx → ℝ))))).contDiff.contDiffAt
    have hθ_c : ContDiffAt ℝ 1 (fun x : Param => x.2.2 ν) p₀ :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) ν).comp
        ((ContinuousLinearMap.snd ℝ (Idx → ℝ) (Idx → ℝ)).comp
          (ContinuousLinearMap.snd ℝ (Idx → ℝ) ((Idx → ℝ) × (Idx → ℝ))))).contDiff.contDiffAt
    have h1t_ne : 1 - (t₀ ν) ^ 2 ≠ 0 := ne_of_gt (by nlinarith [(ht₀_Ioo ν).1, (ht₀_Ioo ν).2])
    have hsqrt_c : ContDiffAt ℝ 1 (fun x : Param => Real.sqrt (1 - (x.2.1 ν) ^ 2)) p₀ :=
      ((contDiffAt_const.sub (ht_c.pow 2)).sqrt h1t_ne)
    have ha0_c : ContDiffAt ℝ 1 (fun x : Param => s2pt (x.2.1 ν) (x.2.2 ν) 0) p₀ := by
      simpa [s2pt] using hsqrt_c.mul (Real.contDiff_cos.contDiffAt.comp p₀ hθ_c)
    have ha1_c : ContDiffAt ℝ 1 (fun x : Param => s2pt (x.2.1 ν) (x.2.2 ν) 1) p₀ := by
      simpa [s2pt] using hsqrt_c.mul (Real.contDiff_sin.contDiffAt.comp p₀ hθ_c)
    have ha2_c : ContDiffAt ℝ 1 (fun x : Param => s2pt (x.2.1 ν) (x.2.2 ν) 2) p₀ := by
      simpa [s2pt] using ht_c
    have hdot_c : ContDiffAt ℝ 1 (fun x : Param => dot3 (s2pt (x.2.1 ν) (x.2.2 ν)) (gridPt p)) p₀ := by
      unfold dot3
      exact ((ha0_c.mul contDiffAt_const).add (ha1_c.mul contDiffAt_const)).add (ha2_c.mul contDiffAt_const)
    have hsq_c : ContDiffAt ℝ 1 (fun x : Param => sqNorm3 (s2pt (x.2.1 ν) (x.2.2 ν))) p₀ := by
      unfold sqNorm3
      exact ((ha0_c.pow 2).add (ha1_c.pow 2)).add (ha2_c.pow 2)
    have hsz_c : ContDiffAt ℝ 1 (fun x : Param => solidZonal (k.val + 1) (s2pt (x.2.1 ν) (x.2.2 ν)) (gridPt p)) p₀ := by
      unfold solidZonal
      apply ContDiffAt.sum; intro j _
      exact (((contDiffAt_const.mul (hdot_c.pow _)).mul (hsq_c.pow _)).mul contDiffAt_const)
    exact hw_c.mul hsz_c
  have hΦ_smooth : ContDiffAt ℝ 1 Φ p₀ :=
    (P_proj.toContinuousLinearMap.contDiff.contDiffAt).comp p₀ hΦ_raw_smooth
  have hΦ_strict : HasStrictFDerivAt Φ (fderiv ℝ Φ p₀) p₀ :=
    hΦ_smooth.hasStrictFDerivAt (hΦ_smooth.differentiableAt (by norm_num)).hasFDerivAt (by norm_num)
  let L : Param →L[ℝ] (Fin N → ℝ) := fderiv ℝ Φ p₀
  -- Step 2: Prove `L` is surjective onto `Fin N → ℝ` via duality + `spherical_submersion_dual_injective` + `harmonic_sum_zero_on_S2`!
  have hL_surj : Function.Surjective L := by
    -- By finite-dimensionality, if `range L ≠ ⊤`, there is a nonzero functional `α : (Fin N → ℝ) →ₗ[ℝ] ℝ` vanishing on `range L`!
    by_contra hnot
    have hne_top : LinearMap.range L.toLinearMap ≠ ⊤ := fun htop =>
      hnot fun y => by
        have hy : y ∈ LinearMap.range L.toLinearMap := by rw [htop]; trivial
        exact hy
    obtain ⟨Q_r, hQ_r⟩ := Submodule.exists_isCompl (LinearMap.range L.toLinearMap)
    have hQ_r_ne : Q_r ≠ ⊥ := by
      intro hbot
      apply hne_top
      have hsup := hQ_r.sup_eq_top
      rw [hbot, sup_bot_eq] at hsup; exact hsup
    obtain ⟨y₀, hy₀_mem, hy₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ_r_ne
    -- Pick a linear functional `α` on `Fin N → ℝ` vanishing on `range L` with `α y₀ ≠ 0`!
    let bQ := Module.finBasis ℝ Q_r
    have hrepr_ne : bQ.equivFun ⟨y₀, hy₀_mem⟩ ≠ 0 := fun h0 => hy₀_ne (by
      have := congrArg (fun v => (bQ.equivFun.symm v).1) h0; simpa using this)
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, bQ.equivFun ⟨y₀, hy₀_mem⟩ i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hrepr_ne (funext hall)
    let projQ : (Fin N → ℝ) →ₗ[ℝ] Q_r := Q_r.projectionOnto (LinearMap.range L.toLinearMap) hQ_r.symm
    let α : (Fin N → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i₀).comp ((bQ.equivFun.toLinearMap).comp projQ)
    have hα_range : ∀ v : Param, α (L v) = 0 := fun v => by
      dsimp only [α, projQ]
      have h0 : Q_r.projectionOnto (LinearMap.range L.toLinearMap) hQ_r.symm (L v) = 0 :=
        Submodule.projectionOnto_apply_right hQ_r.symm ⟨L v, ⟨v, rfl⟩⟩
      simp [h0]
    have hα_ne : α ≠ 0 := fun h0 => hi₀ (by
      have h1 := congrArg (fun f : (Fin N → ℝ) →ₗ[ℝ] ℝ => f y₀) h0
      dsimp only [α, projQ] at h1
      have hpr : Q_r.projectionOnto (LinearMap.range L.toLinearMap) hQ_r.symm y₀ = ⟨y₀, hy₀_mem⟩ :=
        Submodule.projectionOnto_apply_left hQ_r.symm ⟨y₀, hy₀_mem⟩
      simpa [hpr] using h1)
    -- Express `α ∘ P_proj : FullAmb →ₗ[ℝ] ℝ` explicitly via coordinates `β k p`!
    let e_kp (k : Fin D) (p : GridPt D) : FullAmb :=
      fun k' p' => if k' = k ∧ p' = p then 1 else 0
    let β (k : Fin D) (p : GridPt D) : ℝ := α (P_proj (e_kp k p))
    have hαP_eq : ∀ v : FullAmb, α (P_proj v) = ∑ k : Fin D, ∑ p : GridPt D, β k p * v k p := by
      intro v
      have hv_decomp : v = ∑ k : Fin D, ∑ p : GridPt D, v k p • e_kp k p := by
        funext k' p'
        have happly : ((∑ k : Fin D, ∑ p : GridPt D, v k p • e_kp k p) k') p' =
            ∑ k : Fin D, ∑ p : GridPt D, v k p * (if k' = k ∧ p' = p then 1 else 0) := by
          rw [Finset.sum_apply, Finset.sum_apply]
          apply Finset.sum_congr rfl; intro k _
          rw [Finset.sum_apply, Finset.sum_apply]
          apply Finset.sum_congr rfl; intro p _
          rfl
        rw [happly, Finset.sum_eq_single k']
        · rw [Finset.sum_eq_single p']
          · simp
          · intro p _ hp; simp [hp.symm]
          · intro hp; exact absurd (Finset.mem_univ p') hp
        · intro k _ hk
          apply Finset.sum_eq_zero; intro p _; simp [hk.symm]
        · intro hk; exact absurd (Finset.mem_univ k') hk
      conv_lhs => rw [hv_decomp]
      rw [map_sum, map_sum]
      apply Finset.sum_congr rfl; intro k _
      rw [map_sum, map_sum]
      apply Finset.sum_congr rfl; intro p _
      rw [map_smul, map_smul, smul_eq_mul]; dsimp only [β]; ring
    -- Define `Y (d : ℕ) (a : Fin 3 → ℝ) := ∑ p, β ⟨d-1, _⟩ p * solidZonal d a (gridPt p)` and `F a := α (P_proj (fun k => zVec k a))`
    let Y (d : ℕ) (a : Fin 3 → ℝ) : ℝ :=
      if hd : 1 ≤ d ∧ d ≤ D then ∑ p : GridPt D, β ⟨d - 1, by omega⟩ p * solidZonal d a (gridPt p) else 0
    let F (a : Fin 3 → ℝ) : ℝ := α (P_proj (fun k => zVec k a))
    have hF_eq_sum : ∀ a : Fin 3 → ℝ, F a = ∑ d ∈ Finset.Icc 1 D, Y d a := by
      intro a
      dsimp only [F]
      rw [hαP_eq]
      refine Finset.sum_nbij' (fun k : Fin D => k.val + 1)
        (fun d => if h : 1 ≤ d ∧ d ≤ D then ⟨d - 1, by omega⟩ else ⟨0, by omega⟩) ?_ ?_ ?_ ?_ ?_
      · intro k _; rw [Finset.mem_Icc]; omega
      · intro d hd; exact Finset.mem_univ _
      · intro k _
        have hk : 1 ≤ k.val + 1 ∧ k.val + 1 ≤ D := ⟨by omega, by omega⟩
        simp only [hk, ↓reduceDIte]; apply Fin.ext; simp
      · intro d hd
        have hd' : 1 ≤ d ∧ d ≤ D := Finset.mem_Icc.mp hd
        split_ifs
        dsimp only; omega
      · intro k _
        have hcond : 1 ≤ k.val + 1 ∧ k.val + 1 ≤ D := by omega
        dsimp only [Y]; simp only [hcond, ↓reduceDIte, Nat.add_sub_cancel, zVec]
        rfl
    -- Compute directional derivatives of `Φ` along `δ_w ν`, `δ_θ ν`, `δ_t ν`!
    have hdir : ∀ v : Param, HasDerivAt (fun s : ℝ => α (Φ (p₀ + s • v))) 0 0 := fun v => by
      have hline : HasDerivAt (fun s : ℝ => p₀ + s • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p₀
      have hΦ0 : HasFDerivAt Φ (fderiv ℝ Φ p₀) (p₀ + (0 : ℝ) • v) := by
        simpa using hΦ_strict.hasFDerivAt
      have hcomp := hΦ0.comp_hasDerivAt 0 hline
      have hα_comp := α.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hcomp
      change HasDerivAt (fun s : ℝ => α (Φ (p₀ + s • v))) (α (L v)) 0 at hα_comp
      rw [hα_range v] at hα_comp
      exact hα_comp
    have hswap : ∀ (x : (Idx → ℝ) × (Idx → ℝ) × (Idx → ℝ)),
        α (Φ x) = ∑ μ : Idx, x.1 μ * F (s2pt (x.2.1 μ) (x.2.2 μ)) := by
      intro x
      dsimp only [Φ, Φ_raw, F]
      rw [hαP_eq]
      simp_rw [hαP_eq, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro μ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro p _
      dsimp only [zVec]; ring
    have hF_val_zero : ∀ ν : Idx, F (s2pt (t₀ ν) (θ₀ ν)) = 0 := by
      intro ν
      let δw : Param := (Pi.single ν 1, 0, 0)
      have h1 := hdir δw
      have hfun : (fun s : ℝ => α (Φ (p₀ + s • δw))) =
          (fun s : ℝ => α (Φ p₀) + s * F (s2pt (t₀ ν) (θ₀ ν))) := by
        ext s
        rw [hswap (p₀ + s • δw), hswap p₀]
        have hterm : ∀ μ : Idx,
            (p₀ + s • δw).1 μ * F (s2pt ((p₀ + s • δw).2.1 μ) ((p₀ + s • δw).2.2 μ)) =
            w₀ μ * F (s2pt (t₀ μ) (θ₀ μ)) + (if μ = ν then s * F (s2pt (t₀ ν) (θ₀ ν)) else 0) := by
          intro μ
          have h1' : (p₀ + s • δw).1 μ = w₀ μ + s * (Pi.single (M := fun _ : Idx => ℝ) ν (1 : ℝ) μ) := rfl
          have h2' : (p₀ + s • δw).2.1 μ = t₀ μ := by change t₀ μ + s * 0 = t₀ μ; ring
          have h3' : (p₀ + s • δw).2.2 μ = θ₀ μ := by change θ₀ μ + s * 0 = θ₀ μ; ring
          rw [h1', h2', h3']
          by_cases h : μ = ν
          · subst h; rw [Pi.single_eq_same, mul_one, if_pos rfl]; ring
          · rw [Pi.single_eq_of_ne h, mul_zero, add_zero, if_neg h, add_zero]
        simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ ν, Finset.mem_univ, ↓reduceIte]
        rfl
      rw [hfun] at h1
      have h2 : HasDerivAt (fun s : ℝ => α (Φ p₀) + s * F (s2pt (t₀ ν) (θ₀ ν))) (F (s2pt (t₀ ν) (θ₀ ν))) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (F (s2pt (t₀ ν) (θ₀ ν)))).const_add (α (Φ p₀))
      exact h2.unique h1
    have hF_dθ_zero : ∀ ν : Idx, deriv (fun φ => F (s2pt (t₀ ν) φ)) (θ₀ ν) = 0 := by
      intro ν
      let δθ : Param := (0, 0, Pi.single ν 1)
      have h1 := hdir δθ
      have hfun : (fun s : ℝ => α (Φ (p₀ + s • δθ))) =
          (fun s : ℝ => (∑ μ ∈ Finset.univ.erase ν, w₀ μ * F (s2pt (t₀ μ) (θ₀ μ))) +
            w₀ ν * F (s2pt (t₀ ν) (θ₀ ν + s))) := by
        ext s
        rw [hswap (p₀ + s • δθ), ← Finset.add_sum_erase _ _ (Finset.mem_univ ν), add_comm]
        have hc1 : ∀ μ, (p₀ + s • δθ).1 μ = w₀ μ := fun μ => by change w₀ μ + s * 0 = w₀ μ; ring
        have hc2 : ∀ μ, (p₀ + s • δθ).2.1 μ = t₀ μ := fun μ => by change t₀ μ + s * 0 = t₀ μ; ring
        have hc3 : ∀ μ, (p₀ + s • δθ).2.2 μ = θ₀ μ + s * (Pi.single (M := fun _ : Idx => ℝ) ν (1 : ℝ) μ) := fun _ => rfl
        simp_rw [hc1, hc2, hc3]
        apply congrArg₂ (· + ·)
        · apply Finset.sum_congr rfl; intro μ hμ
          have hne : μ ≠ ν := Finset.ne_of_mem_erase hμ
          rw [Pi.single_eq_of_ne hne, mul_zero, add_zero]
        · rw [Pi.single_eq_same, mul_one]
      rw [hfun] at h1
      have hdiff_s : DifferentiableAt ℝ (fun φ => F (s2pt (t₀ ν) φ)) (θ₀ ν) := by
        dsimp only [F]; simp_rw [hαP_eq]
        exact DifferentiableAt.fun_sum fun k _ => DifferentiableAt.fun_sum fun p _ =>
          (differentiableAt_solidZonal_s2pt_phi (k.val + 1) (t₀ ν) (θ₀ ν) (gridPt p)).const_mul (β k p)
      have h2 : HasDerivAt (fun s : ℝ => (∑ μ ∈ Finset.univ.erase ν, w₀ μ * F (s2pt (t₀ μ) (θ₀ μ))) +
            w₀ ν * F (s2pt (t₀ ν) (θ₀ ν + s)))
          (w₀ ν * deriv (fun φ => F (s2pt (t₀ ν) φ)) (θ₀ ν)) 0 := by
        have hshift : HasDerivAt (fun s : ℝ => F (s2pt (t₀ ν) (θ₀ ν + s)))
            (deriv (fun φ => F (s2pt (t₀ ν) φ)) (θ₀ ν)) 0 := by
          have hlin : HasDerivAt (fun s : ℝ => θ₀ ν + s) 1 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).const_add (θ₀ ν)
          have hf0 : HasDerivAt (fun φ => F (s2pt (t₀ ν) φ)) (deriv (fun φ => F (s2pt (t₀ ν) φ)) (θ₀ ν)) (θ₀ ν + 0) := by
            rw [add_zero]; exact hdiff_s.hasDerivAt
          exact (hf0.comp 0 hlin).congr_deriv (mul_one _)
        exact (hshift.const_mul (w₀ ν)).const_add _
      have hprod0 : w₀ ν * deriv (fun φ => F (s2pt (t₀ ν) φ)) (θ₀ ν) = 0 := h2.unique h1
      exact (mul_eq_zero.mp hprod0).resolve_left (ne_of_gt (hw₀_pos ν))
    have hF_dt_zero : ∀ ν : Idx, deriv (fun u => F (s2pt u (θ₀ ν))) (t₀ ν) = 0 := by
      intro ν
      let δt : Param := (0, Pi.single ν 1, 0)
      have h1 := hdir δt
      have hfun : (fun s : ℝ => α (Φ (p₀ + s • δt))) =
          (fun s : ℝ => (∑ μ ∈ Finset.univ.erase ν, w₀ μ * F (s2pt (t₀ μ) (θ₀ μ))) +
            w₀ ν * F (s2pt (t₀ ν + s) (θ₀ ν))) := by
        ext s
        rw [hswap (p₀ + s • δt), ← Finset.add_sum_erase _ _ (Finset.mem_univ ν), add_comm]
        have hc1 : ∀ μ, (p₀ + s • δt).1 μ = w₀ μ := fun μ => by change w₀ μ + s * 0 = w₀ μ; ring
        have hc2 : ∀ μ, (p₀ + s • δt).2.1 μ = t₀ μ + s * (Pi.single (M := fun _ : Idx => ℝ) ν (1 : ℝ) μ) := fun _ => rfl
        have hc3 : ∀ μ, (p₀ + s • δt).2.2 μ = θ₀ μ := fun μ => by change θ₀ μ + s * 0 = θ₀ μ; ring
        simp_rw [hc1, hc2, hc3]
        apply congrArg₂ (· + ·)
        · apply Finset.sum_congr rfl; intro μ hμ
          have hne : μ ≠ ν := Finset.ne_of_mem_erase hμ
          rw [Pi.single_eq_of_ne hne, mul_zero, add_zero]
        · rw [Pi.single_eq_same, mul_one]
      rw [hfun] at h1
      have hdiff_t : DifferentiableAt ℝ (fun u => F (s2pt u (θ₀ ν))) (t₀ ν) := by
        dsimp only [F]; simp_rw [hαP_eq]
        exact DifferentiableAt.fun_sum fun k _ => DifferentiableAt.fun_sum fun p _ =>
          (differentiableAt_solidZonal_s2pt_t (k.val + 1) (ht₀_Ioo ν).1 (ht₀_Ioo ν).2 (θ₀ ν) (gridPt p)).const_mul (β k p)
      have h2 : HasDerivAt (fun s : ℝ => (∑ μ ∈ Finset.univ.erase ν, w₀ μ * F (s2pt (t₀ μ) (θ₀ μ))) +
            w₀ ν * F (s2pt (t₀ ν + s) (θ₀ ν)))
          (w₀ ν * deriv (fun u => F (s2pt u (θ₀ ν))) (t₀ ν)) 0 := by
        have hshift : HasDerivAt (fun s : ℝ => F (s2pt (t₀ ν + s) (θ₀ ν)))
            (deriv (fun u => F (s2pt u (θ₀ ν))) (t₀ ν)) 0 := by
          have hlin : HasDerivAt (fun s : ℝ => t₀ ν + s) 1 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).const_add (t₀ ν)
          have hf0 : HasDerivAt (fun u => F (s2pt u (θ₀ ν))) (deriv (fun u => F (s2pt u (θ₀ ν))) (t₀ ν)) (t₀ ν + 0) := by
            rw [add_zero]; exact hdiff_t.hasDerivAt
          exact (hf0.comp 0 hlin).congr_deriv (mul_one _)
        exact (hshift.const_mul (w₀ ν)).const_add _
      have hprod0 : w₀ ν * deriv (fun u => F (s2pt u (θ₀ ν))) (t₀ ν) = 0 := h2.unique h1
      exact (mul_eq_zero.mp hprod0).resolve_left (ne_of_gt (hw₀_pos ν))
    -- Build spherical Fourier representation of `a ↦ (F a : ℂ)` of degree `≤ D`!
    have hF_rep : HasSphericalFourierRep D (fun a => (F a : ℂ)) := by
      have hsum_fn : (fun a => (F a : ℂ)) =
          (fun a => ∑ k : Fin D, ∑ p : GridPt D, (β k p : ℂ) * (solidZonal (k.val + 1) a (gridPt p) : ℂ)) := by
        ext a; dsimp only [F]; rw [hαP_eq]; push_cast; rfl
      rw [hsum_fn]
      suffices ∀ S : Finset (Fin D),
          HasSphericalFourierRep D (fun a => ∑ k ∈ S, ∑ p : GridPt D, (β k p : ℂ) * (solidZonal (k.val + 1) a (gridPt p) : ℂ)) by
        exact this Finset.univ
      intro S; classical
      induction S using Finset.induction_on with
      | empty => simpa using hasSphericalFourierRep_const D 0
      | @insert k T hkT ih =>
        have h1 : (fun a => ∑ k' ∈ insert k T, ∑ p : GridPt D, (β k' p : ℂ) * (solidZonal (k'.val + 1) a (gridPt p) : ℂ)) =
            (fun a => (∑ p : GridPt D, (β k p : ℂ) * (solidZonal (k.val + 1) a (gridPt p) : ℂ)) +
              ∑ k' ∈ T, ∑ p : GridPt D, (β k' p : ℂ) * (solidZonal (k'.val + 1) a (gridPt p) : ℂ)) := by
          ext a; exact Finset.sum_insert hkT
        rw [h1]
        have hk_rep : HasSphericalFourierRep D (fun a => ∑ p : GridPt D, (β k p : ℂ) * (solidZonal (k.val + 1) a (gridPt p) : ℂ)) := by
          suffices ∀ G : Finset (GridPt D),
              HasSphericalFourierRep D (fun a => ∑ p ∈ G, (β k p : ℂ) * (solidZonal (k.val + 1) a (gridPt p) : ℂ)) from
            this Finset.univ
          intro G
          induction G using Finset.induction_on with
          | empty => simpa using hasSphericalFourierRep_const D 0
          | @insert p H hpH ihG =>
            have hp1 : (fun a => ∑ p' ∈ insert p H, (β k p' : ℂ) * (solidZonal (k.val + 1) a (gridPt p') : ℂ)) =
                (fun a => (β k p : ℂ) * (solidZonal (k.val + 1) a (gridPt p) : ℂ) +
                  ∑ p' ∈ H, (β k p' : ℂ) * (solidZonal (k.val + 1) a (gridPt p') : ℂ)) := by
              ext a; exact Finset.sum_insert hpH
            rw [hp1]
            exact hasSphericalFourierRep_add
              (hasSphericalFourierRep_const_mul _ (hasSphericalFourierRep_mono (by omega) (hasSphericalFourierRep_solidZonal (k.val + 1) (gridPt p))))
              ihG
        exact hasSphericalFourierRep_add hk_rep ih
    obtain ⟨q, hq_deg, hq_eq⟩ := hF_rep
    -- Apply `spherical_submersion_dual_injective`!
    have hq_all_zero : ∀ m ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), q m = 0 := by
      apply spherical_submersion_dual_injective D (by omega) t_gl ht_mono.injective
        (fun a => ⟨(ht_Ioo a).1, (ht_Ioo a).2⟩) q hq_deg
      · intro a s
        have h1t_pos : 0 < 1 - (t_gl a) ^ 2 := by nlinarith [(ht_Ioo a).1, (ht_Ioo a).2]
        have h := hq_eq (t_gl a) (ht_Ioo a).1 (ht_Ioo a).2 (azAngle D s)
        dsimp only at h
        have hv : F (s2pt (t_gl a) (azAngle D s)) = 0 := hF_val_zero (a, s)
        rw [hv, Complex.ofReal_zero] at h
        have hrew : ∀ m ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
            Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) * (s.val : ℂ) / ((D + 1 : ℕ) : ℂ)) =
            Complex.exp (Complex.I * (m : ℂ) * (azAngle D s : ℂ)) := fun m _ => by
          congr 1; unfold azAngle; push_cast; ring
        rw [h]; apply Finset.sum_congr rfl; intro m hm
        rw [rpow_half_eq_pow_mul_sqrt h1t_pos m.natAbs, hrew m hm]
      · intro a s
        have h1t_pos : 0 < 1 - (t_gl a) ^ 2 := by nlinarith [(ht_Ioo a).1, (ht_Ioo a).2]
        have hd_rhs : HasDerivAt (fun φ : ℝ => (F (s2pt (t_gl a) φ) : ℂ))
            (Complex.I * ∑ m ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
              (m : ℂ) * ((((1 - (t_gl a) ^ 2) ^ ((m.natAbs : ℝ) / 2) : ℝ) : ℂ) * (q m).eval (t_gl a : ℂ)) *
                Complex.exp (Complex.I * (m : ℂ) * (azAngle D s : ℂ))) (azAngle D s) := by
          have hfn : (fun φ : ℝ => (F (s2pt (t_gl a) φ) : ℂ)) =
              (fun φ : ℝ => ∑ m ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
                (((1 - (t_gl a) ^ 2) ^ ((m.natAbs : ℝ) / 2) : ℝ) : ℂ) * (q m).eval (t_gl a : ℂ) *
                  Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) :=
            funext fun φ => hq_eq (t_gl a) (ht_Ioo a).1 (ht_Ioo a).2 φ
          rw [hfn]
          have hsum := HasDerivAt.fun_sum fun m (_ : m ∈ Finset.Icc (-(D : ℤ)) (D : ℤ)) => by
            have he : HasDerivAt (fun φ : ℝ => Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)))
                (Complex.exp (Complex.I * (m : ℂ) * (azAngle D s : ℂ)) * (Complex.I * (m : ℂ))) (azAngle D s) := by
              have hlin : HasDerivAt (fun φ : ℝ => Complex.I * (m : ℂ) * (φ : ℂ)) (Complex.I * (m : ℂ)) (azAngle D s) := by
                simpa using (Complex.ofRealCLM.hasDerivAt (x := azAngle D s)).const_mul (Complex.I * (m : ℂ))
              exact hlin.cexp
            exact he.const_mul ((((1 - (t_gl a) ^ 2) ^ ((m.natAbs : ℝ) / 2) : ℝ) : ℂ) * (q m).eval (t_gl a : ℂ))
          refine hsum.congr_deriv ?_
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
        have hd_lhs : HasDerivAt (fun φ : ℝ => (F (s2pt (t_gl a) φ) : ℂ)) 0 (azAngle D s) := by
          have hdiff : DifferentiableAt ℝ (fun φ => F (s2pt (t_gl a) φ)) (azAngle D s) := by
            dsimp only [F]; simp_rw [hαP_eq]
            exact DifferentiableAt.fun_sum fun k _ => DifferentiableAt.fun_sum fun p _ =>
              (differentiableAt_solidZonal_s2pt_phi (k.val + 1) (t_gl a) (azAngle D s) (gridPt p)).const_mul (β k p)
          have h0 : HasDerivAt (fun φ => F (s2pt (t_gl a) φ)) 0 (azAngle D s) := by
            rw [← hF_dθ_zero (a, s)]; exact hdiff.hasDerivAt
          simpa using h0.ofReal_comp
        have heq0 := hd_rhs.unique hd_lhs
        have hsum0 := (mul_eq_zero.mp heq0).resolve_left Complex.I_ne_zero
        have hrew : ∀ m ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
            Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) * (s.val : ℂ) / ((D + 1 : ℕ) : ℂ)) =
            Complex.exp (Complex.I * (m : ℂ) * (azAngle D s : ℂ)) := fun m _ => by
          congr 1; unfold azAngle; push_cast; ring
        rw [← hsum0]; apply Finset.sum_congr rfl; intro m hm
        rw [rpow_half_eq_pow_mul_sqrt h1t_pos m.natAbs, hrew m hm]
      · intro a s
        have h1t_pos : 0 < 1 - (t_gl a) ^ 2 := by nlinarith [(ht_Ioo a).1, (ht_Ioo a).2]
        have hev : (fun u : ℝ => (F (s2pt u (azAngle D s)) : ℂ)) =ᶠ[nhds (t_gl a)]
            (fun u : ℝ => ∑ m ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
              (((1 - u ^ 2) ^ ((m.natAbs : ℝ) / 2) : ℝ) : ℂ) * (q m).eval (u : ℂ) *
                Complex.exp (Complex.I * (m : ℂ) * (azAngle D s : ℂ))) := by
          filter_upwards [Ioo_mem_nhds (ht_Ioo a).1 (ht_Ioo a).2] with u hu
          exact hq_eq u hu.1 hu.2 (azAngle D s)
        have hd_rhs : HasDerivAt (fun u : ℝ => (F (s2pt u (azAngle D s)) : ℂ))
            (∑ m ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
              (((1 - (t_gl a) ^ 2) ^ ((m.natAbs : ℝ) / 2) : ℝ) : ℂ) *
                ((q m).derivative.eval (t_gl a : ℂ) -
                  ((m.natAbs : ℂ) * (t_gl a : ℂ) / ((1 - (t_gl a) ^ 2 : ℝ) : ℂ)) * (q m).eval (t_gl a : ℂ)) *
                Complex.exp (Complex.I * (m : ℂ) * (azAngle D s : ℂ))) (t_gl a) := by
          refine HasDerivAt.congr_of_eventuallyEq ?_ hev
          exact HasDerivAt.fun_sum fun m (_ : m ∈ Finset.Icc (-(D : ℤ)) (D : ℤ)) =>
            (hasDerivAt_spherical_mode (ht_Ioo a).1 (ht_Ioo a).2 m (q m)).mul_const _
        have hd_lhs : HasDerivAt (fun u : ℝ => (F (s2pt u (azAngle D s)) : ℂ)) 0 (t_gl a) := by
          have hdiff : DifferentiableAt ℝ (fun u => F (s2pt u (azAngle D s))) (t_gl a) := by
            dsimp only [F]; simp_rw [hαP_eq]
            exact DifferentiableAt.fun_sum fun k _ => DifferentiableAt.fun_sum fun p _ =>
              (differentiableAt_solidZonal_s2pt_t (k.val + 1) (ht_Ioo a).1 (ht_Ioo a).2 (azAngle D s) (gridPt p)).const_mul (β k p)
          have h0 : HasDerivAt (fun u => F (s2pt u (azAngle D s))) 0 (t_gl a) := by
            rw [← hF_dt_zero (a, s)]; exact hdiff.hasDerivAt
          simpa using h0.ofReal_comp
        have heq0 := hd_rhs.unique hd_lhs
        have hrew : ∀ m ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
            Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) * (s.val : ℂ) / ((D + 1 : ℕ) : ℂ)) =
            Complex.exp (Complex.I * (m : ℂ) * (azAngle D s : ℂ)) := fun m _ => by
          congr 1; unfold azAngle; push_cast; ring
        rw [← heq0]; apply Finset.sum_congr rfl; intro m hm
        rw [rpow_half_eq_pow_mul_sqrt h1t_pos m.natAbs, hrew m hm]
    -- Therefore `F (s2pt t θ) = 0` for all `t ∈ (-1, 1), θ ∈ ℝ`, and by continuity `F a = 0` for ALL `a ∈ S²`!
    have hF_s2pt : ∀ t : ℝ, -1 < t → t < 1 → ∀ θ : ℝ, F (s2pt t θ) = 0 := fun t ht1 ht2 θ => by
      have hc := hq_eq t ht1 ht2 θ
      have h0 : ∑ m ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
          (((1 - t ^ 2) ^ ((m.natAbs : ℝ) / 2) : ℝ) : ℂ) * (q m).eval (t : ℂ) *
            Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) = 0 :=
        Finset.sum_eq_zero fun m hm => by rw [hq_all_zero m hm, Polynomial.eval_zero, mul_zero, zero_mul]
      rw [h0] at hc
      exact Complex.ofReal_eq_zero.mp hc
    have hF_cont : Continuous F := by
      have hsm : IsSmoothC2 F := by
        have hfn : F = fun a => ∑ k : Fin D, ∑ p : GridPt D, β k p * solidZonal (k.val + 1) (gridPt p) a := by
          ext a; dsimp only [F]; rw [hαP_eq]
          apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro p _
          dsimp only [zVec]; rw [solidZonal_symm]
        rw [hfn]
        exact isSmoothC2_sum _ _ fun k _ => isSmoothC2_sum _ _ fun p _ =>
          isSmoothC2_const_mul _ (isSmoothC2_solidZonal _ _)
      exact hsm.cont
    have hF_S2 : ∀ a : Fin 3 → ℝ, sqNorm3 a = 1 → F a = 0 := by
      intro a ha
      by_cases hpole : a 2 = 1 ∨ a 2 = -1
      · -- Pole `(0, 0, ±1)`: take limit `s2pt t 0 → a` as `t → ±1`!
        have ha01 : a 0 = 0 ∧ a 1 = 0 := by
          unfold sqNorm3 at ha
          have ha2sq : a 2 ^ 2 = 1 := by rcases hpole with h | h <;> rw [h] <;> norm_num
          have hsum0 : a 0 ^ 2 + a 1 ^ 2 = 0 := by linarith
          exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]),
                 sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)])⟩
        -- Sequence `t_n = (1 - 1 / (n + 2)) * a 2 ∈ (-1, 1)` converging to `a 2`!
        let tn (n : ℕ) : ℝ := (1 - 1 / ((n : ℝ) + 2)) * a 2
        have htn_Ioo : ∀ n : ℕ, -1 < tn n ∧ tn n < 1 := fun n => by
          have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          have h2 : 1 / ((n : ℝ) + 2) < 1 := by
            rw [div_lt_one (by positivity)]; linarith
          dsimp only [tn]; rcases hpole with h | h <;> rw [h] <;> constructor <;> linarith
        have htn_tend : Filter.Tendsto tn Filter.atTop (nhds (a 2)) := by
          have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have h1 : Filter.Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * a 2) Filter.atTop (nhds ((1 - 0) * a 2)) :=
            (tendsto_const_nhds.sub hinv).mul tendsto_const_nhds
          simpa [tn] using h1
        have hs2_tend : Filter.Tendsto (fun n : ℕ => s2pt (tn n) 0) Filter.atTop (nhds a) := by
          rw [tendsto_pi_nhds]; intro m; fin_cases m
          · have hsq : Filter.Tendsto (fun n : ℕ => Real.sqrt (1 - (tn n) ^ 2)) Filter.atTop
                (nhds (Real.sqrt (1 - (a 2) ^ 2))) :=
              (Real.continuous_sqrt.continuousAt.tendsto).comp (tendsto_const_nhds.sub (htn_tend.pow 2))
            have ha2sq : 1 - (a 2) ^ 2 = 0 := by rcases hpole with h | h <;> rw [h] <;> norm_num
            rw [ha2sq, Real.sqrt_zero] at hsq
            simpa [s2pt, ha01.1] using hsq
          · simp [s2pt, ha01.2]
          · simpa [s2pt] using htn_tend
        have hFtend : Filter.Tendsto (fun n : ℕ => F (s2pt (tn n) 0)) Filter.atTop (nhds (F a)) :=
          (hF_cont.continuousAt.tendsto).comp hs2_tend
        have hzero_seq : (fun n : ℕ => F (s2pt (tn n) 0)) = (fun _ => 0) :=
          funext fun n => hF_s2pt (tn n) (htn_Ioo n).1 (htn_Ioo n).2 0
        rw [hzero_seq] at hFtend
        exact (tendsto_nhds_unique tendsto_const_nhds hFtend).symm
      · push Not at hpole
        have ha2_sq_lt : (a 2) ^ 2 < 1 := by
          have hle : (a 2) ^ 2 ≤ 1 := by unfold sqNorm3 at ha; nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
          have hne : (a 2) ^ 2 ≠ 1 := fun h => by
            rcases sq_eq_one_iff.mp h with h1 | h2
            · exact hpole.1 h1
            · exact hpole.2 h2
          exact lt_of_le_of_ne hle hne
        have ha2_Ioo : -1 < a 2 ∧ a 2 < 1 := ⟨by nlinarith, by nlinarith⟩
        have hr_sq : a 0 ^ 2 + a 1 ^ 2 = 1 - a 2 ^ 2 := by unfold sqNorm3 at ha; linarith
        have hr_pos : 0 < Real.sqrt (1 - a 2 ^ 2) := Real.sqrt_pos.mpr (by linarith)
        -- Express `(a 0, a 1) = √(1 - a 2^2) * (cos θ, sin θ)` using `Complex.arg`!
        let z : ℂ := (a 0 : ℂ) + (a 1 : ℂ) * Complex.I
        let θ : ℝ := Complex.arg z
        have hnorm_z : ‖z‖ = Real.sqrt (1 - a 2 ^ 2) := by
          rw [Complex.norm_def, Complex.normSq_apply]
          simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
            mul_one, zero_add]
          rw [← sq, ← sq, hr_sq]
        have ha_eq : a = s2pt (a 2) θ := by
          have hz_pol := Complex.norm_mul_cos_add_sin_mul_I z
          have hre := congrArg Complex.re hz_pol
          have him := congrArg Complex.im hz_pol
          simp only [z, hnorm_z, Complex.mul_re, Complex.ofReal_re, Complex.add_re, Complex.cos_ofReal_re,
            Complex.mul_im, Complex.sin_ofReal_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
            Complex.add_im, Complex.cos_ofReal_im, Complex.sin_ofReal_im, mul_zero, sub_zero,
            add_zero, mul_one, zero_mul, zero_add] at hre him
          ext m; fin_cases m
          · simpa [s2pt, θ] using hre.symm
          · simpa [s2pt, θ] using him.symm
          · simp [s2pt]
        rw [ha_eq]; exact hF_s2pt (a 2) ha2_Ioo.1 ha2_Ioo.2 θ
    -- Apply `harmonic_sum_zero_on_S2` to separate EVERY degree `d ∈ [1, D]`!
    have hY_all0 : ∀ d ∈ Finset.Icc 1 D, ∀ a : Fin 3 → ℝ, Y d a = 0 := by
      apply harmonic_sum_zero_on_S2 D Y
      · intro d hd
        have hcond : 1 ≤ d ∧ d ≤ D := Finset.mem_Icc.mp hd
        have hYd : Y d = fun a => ∑ p : GridPt D, β ⟨d - 1, by omega⟩ p * solidZonal d a (gridPt p) := by
          ext a; dsimp only [Y]; exact dif_pos hcond
        rw [hYd]
        apply isSmoothC2_sum; intro p _
        apply isSmoothC2_const_mul
        have : (fun a => solidZonal d a (gridPt p)) = (fun a => solidZonal d (gridPt p) a) :=
          funext fun a => solidZonal_symm d a _
        rw [this]; exact isSmoothC2_solidZonal d _
      · intro d hd r a
        have hcond : 1 ≤ d ∧ d ≤ D := Finset.mem_Icc.mp hd
        dsimp only [Y]; rw [dif_pos hcond, dif_pos hcond, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro p _
        rw [solidZonal_homog_a]; ring
      · intro d hd a
        have hcond : 1 ≤ d ∧ d ≤ D := Finset.mem_Icc.mp hd
        have hYd : Y d = fun z => ∑ p : GridPt D, β ⟨d - 1, by omega⟩ p * solidZonal d z (gridPt p) := by
          ext z; dsimp only [Y]; exact dif_pos hcond
        rw [hYd]
        have hsm : ∀ p ∈ (Finset.univ : Finset (GridPt D)),
            IsSmoothC2 (fun z => β ⟨d - 1, by omega⟩ p * solidZonal d z (gridPt p)) := fun p _ => by
          apply isSmoothC2_const_mul
          have : (fun z => solidZonal d z (gridPt p)) = (fun z => solidZonal d (gridPt p) z) :=
            funext fun z => solidZonal_symm d z _
          rw [this]; exact isSmoothC2_solidZonal d _
        rw [laplacian3D_sum _ _ hsm]
        apply Finset.sum_eq_zero; intro p _
        have hsm0 : IsSmoothC2 (fun z => solidZonal d z (gridPt p)) := by
          have : (fun z => solidZonal d z (gridPt p)) = (fun z => solidZonal d (gridPt p) z) :=
            funext fun z => solidZonal_symm d z _
          rw [this]; exact isSmoothC2_solidZonal d _
        rw [laplacian3D_const_mul _ hsm0, solidZonal_harmonic_a, mul_zero]
      · intro a ha; rw [← hF_eq_sum a]; exact hF_S2 a ha
    -- Deduce `α (b.equivFun v) = 0` for EVERY `v : W`, contradicting `α ≠ 0`!
    apply hα_ne
    apply LinearMap.ext; intro z
    let v : W := b.equivFun.symm z
    have hv_eq : z = b.equivFun v := (b.equivFun.apply_symm_apply z).symm
    rw [hv_eq, ← hP_on_W v, hαP_eq]
    -- Each coordinate `v.1 k ∈ V_k k = span {zVec k a | sqNorm3 a = 1}`, and `∑ p, β k p * zVec k a p = Y (k+1) a = 0`!
    apply Finset.sum_eq_zero; intro k _
    let φ_k : (GridPt D → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun u => ∑ p : GridPt D, β k p * u p
        map_add' := fun u₁ u₂ => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c u => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring }
    change φ_k (v.1 k) = 0
    have hmem : v.1 k ∈ V_k k := v.2 k (Set.mem_univ k)
    refine Submodule.span_induction (p := fun u _ => φ_k u = 0) ?_ ?_ ?_ ?_ hmem
    · rintro u ⟨a, _, rfl⟩
      dsimp only [φ_k, LinearMap.coe_mk, AddHom.coe_mk, zVec]
      have h0 := hY_all0 (k.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) a
      have hcond : 1 ≤ k.val + 1 ∧ k.val + 1 ≤ D := ⟨by omega, by omega⟩
      dsimp only [Y] at h0
      simp only [hcond, ↓reduceDIte, Nat.add_sub_cancel] at h0
      exact h0
    · exact map_zero φ_k
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro c x _ hx; rw [map_smul, hx, smul_zero]
  -- Step 3: Build linear right inverse `R : (Fin N → ℝ) →L[ℝ] Param` with `L (R y) = y`!
  choose v_sec hv_sec using fun i : Fin N => hL_surj (Pi.single i 1)
  let R_lin : (Fin N → ℝ) →ₗ[ℝ] Param :=
    { toFun := fun y => ∑ i : Fin N, y i • v_sec i
      map_add' := fun y₁ y₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  let R : (Fin N → ℝ) →L[ℝ] Param := R_lin.toContinuousLinearMap
  have hLR : L.comp R = ContinuousLinearMap.id ℝ (Fin N → ℝ) := by
    ext y j
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    change (L (∑ i : Fin N, y i • v_sec i)) j = y j
    rw [map_sum]
    simp only [map_smul, hv_sec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  -- Step 4: Apply Mathlib IFT (`HasStrictFDerivAt.toOpenPartialHomeomorph`) to `ψ(y) := Φ(p₀ + R y)`!
  let ψ : (Fin N → ℝ) → (Fin N → ℝ) := fun y => Φ (p₀ + R y)
  have hψ0 : ψ 0 = 0 := by dsimp only [ψ]; rw [map_zero, add_zero, hΦ_p0]
  have hψ_strict : HasStrictFDerivAt ψ ((ContinuousLinearEquiv.refl ℝ (Fin N → ℝ)) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) 0 := by
    have haff : HasStrictFDerivAt (fun y : Fin N → ℝ => p₀ + R y) R (0 : Fin N → ℝ) :=
      R.hasStrictFDerivAt.const_add p₀
    have hΦ0 : HasStrictFDerivAt Φ (fderiv ℝ Φ p₀) (p₀ + R 0) := by
      simpa using hΦ_strict
    have hcomp := hΦ0.comp (0 : Fin N → ℝ) haff
    simpa [ψ, L, hLR] using hcomp
  let e := hψ_strict.toOpenPartialHomeomorph ψ
  have he0_src : (0 : Fin N → ℝ) ∈ e.source := hψ_strict.mem_toOpenPartialHomeomorph_source
  have he0_tgt : (0 : Fin N → ℝ) ∈ e.target := by
    rw [← hψ0]; exact hψ_strict.image_mem_toOpenPartialHomeomorph_target
  have he_symm0 : e.symm 0 = 0 := by
    have := e.left_inv he0_src
    rw [HasStrictFDerivAt.toOpenPartialHomeomorph_coe] at this
    rwa [hψ0] at this
  -- Find an open ball `Metric.ball 0 r_open` around `0` where `p₀ + R y` has `w > 0`, `t ∈ (-1, 1)`, `∑ w ≤ W_max`!
  let W_max : ℝ := 1 + ∑ ν : Idx, w₀ ν
  have hW_max_pos : 0 < W_max := by
    have hnn : 0 ≤ ∑ ν : Idx, w₀ ν := Finset.sum_nonneg fun ν _ => le_of_lt (hw₀_pos ν)
    dsimp only [W_max]; linarith
  -- Base-point injectivity: the Gauss–Legendre spherical `D`-design nodes on `S²` are pairwise distinct!
  have hs2_base_inj : ∀ ν₁ ν₂ : Idx, ν₁ ≠ ν₂ → s2pt (t₀ ν₁) (θ₀ ν₁) ≠ s2pt (t₀ ν₂) (θ₀ ν₂) := by
    intro ν₁ ν₂ hne heq
    apply hne
    have h2 : t₀ ν₁ = t₀ ν₂ := by
      have := congr_fun heq 2
      simpa [s2pt] using this
    have hlat : ν₁.1 = ν₂.1 := ht_mono.injective h2
    have h1t : 0 < 1 - (t₀ ν₁) ^ 2 := by
      have hi := ht₀_Ioo ν₁; nlinarith [hi.1, hi.2]
    have hsq_pos : 0 < Real.sqrt (1 - (t₀ ν₁) ^ 2) := Real.sqrt_pos.mpr h1t
    have hsq_ne : Real.sqrt (1 - (t₀ ν₁) ^ 2) ≠ 0 := ne_of_gt hsq_pos
    have hcos : Real.cos (θ₀ ν₁) = Real.cos (θ₀ ν₂) := by
      have h0 := congr_fun heq 0
      simp only [s2pt, Matrix.cons_val_zero] at h0
      rw [h2] at h0
      rw [h2] at hsq_ne
      exact mul_left_cancel₀ hsq_ne h0
    have hsin : Real.sin (θ₀ ν₁) = Real.sin (θ₀ ν₂) := by
      have h1 := congr_fun heq 1
      simp only [s2pt, Matrix.cons_val_one] at h1
      rw [h2] at h1
      rw [h2] at hsq_ne
      exact mul_left_cancel₀ hsq_ne h1
    have hexp_eq : Complex.exp (Complex.I * (θ₀ ν₁ : ℂ)) = Complex.exp (Complex.I * (θ₀ ν₂ : ℂ)) := by
      rw [mul_comm Complex.I, mul_comm Complex.I, Complex.exp_mul_I, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_sin, hcos, hsin]
    have hexp_one : Complex.exp (Complex.I * ((θ₀ ν₁ - θ₀ ν₂ : ℝ) : ℂ)) = 1 := by
      have hdiff : Complex.I * ((θ₀ ν₁ - θ₀ ν₂ : ℝ) : ℂ) =
          Complex.I * (θ₀ ν₁ : ℂ) - Complex.I * (θ₀ ν₂ : ℂ) := by push_cast; ring
      rw [hdiff, Complex.exp_sub, hexp_eq, div_self (Complex.exp_ne_zero _)]
    rw [Complex.exp_eq_one_iff] at hexp_one
    rcases hexp_one with ⟨k, hk⟩
    have hdiff_real : θ₀ ν₁ - θ₀ ν₂ = (k : ℝ) * (2 * Real.pi) := by
      have him := congr_arg Complex.im hk
      simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, add_zero, zero_add, sub_zero,
        Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
      linarith
    have hθ_range : ∀ ν : Idx, 0 ≤ θ₀ ν ∧ θ₀ ν < 2 * Real.pi := fun ν => by
      dsimp only [θ₀, azAngle]
      have hMpos : (0 : ℝ) < ((D + 1 : ℕ) : ℝ) := by positivity
      have hlt_cast : (ν.2.val : ℝ) < ((D + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr ν.2.isLt
      refine ⟨by positivity, ?_⟩
      rw [div_lt_iff₀ hMpos]
      exact mul_lt_mul_of_pos_left hlt_cast (by positivity)
    have h1r := hθ_range ν₁
    have h2r := hθ_range ν₂
    have hk_zero : k = 0 := by
      by_contra hk0
      rcases lt_or_gt_of_ne hk0 with hlt | hgt
      · have hkle : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith [Real.pi_pos]
      · have hkge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
        nlinarith [Real.pi_pos]
    have hθ_eq : θ₀ ν₁ = θ₀ ν₂ := by rw [hk_zero, Int.cast_zero, zero_mul] at hdiff_real; linarith
    have hlon : ν₁.2 = ν₂.2 := by
      dsimp only [θ₀, azAngle] at hθ_eq
      have hMne : ((D + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2pine : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt (by positivity)
      have hval : (ν₁.2.val : ℝ) = (ν₂.2.val : ℝ) := by
        have hmul := (div_left_inj₀ hMne).mp hθ_eq
        exact mul_left_cancel₀ h2pine hmul
      exact Fin.ext (Nat.cast_injective hval)
    exact Prod.ext hlat hlon
  have hopen_cond : ∀ᶠ y in nhds (0 : Fin N → ℝ),
      (∀ ν : Idx, 0 < (p₀ + R y).1 ν ∧ -1 < (p₀ + R y).2.1 ν ∧ (p₀ + R y).2.1 ν < 1) ∧
      (∑ ν : Idx, (p₀ + R y).1 ν ≤ W_max) ∧
      (∀ ν₁ ν₂ : Idx, ν₁ ≠ ν₂ →
        s2pt ((p₀ + R y).2.1 ν₁) ((p₀ + R y).2.2 ν₁) ≠ s2pt ((p₀ + R y).2.1 ν₂) ((p₀ + R y).2.2 ν₂)) := by
    have hcont_aff : Continuous (fun y : Fin N → ℝ => p₀ + R y) := continuous_const.add R.continuous
    have h1 : ∀ ν : Idx, ∀ᶠ y in nhds (0 : Fin N → ℝ),
        0 < (p₀ + R y).1 ν ∧ -1 < (p₀ + R y).2.1 ν ∧ (p₀ + R y).2.1 ν < 1 := fun ν => by
      have hc1 : Continuous (fun y : Fin N → ℝ => (p₀ + R y).1 ν) :=
        (continuous_apply ν).comp (continuous_fst.comp hcont_aff)
      have hc2 : Continuous (fun y : Fin N → ℝ => (p₀ + R y).2.1 ν) :=
        (continuous_apply ν).comp (continuous_fst.comp (continuous_snd.comp hcont_aff))
      have he1 := (hc1.continuousAt (x := (0 : Fin N → ℝ))).eventually (Ioi_mem_nhds (by simpa [p₀] using hw₀_pos ν))
      have he2 := (hc2.continuousAt (x := (0 : Fin N → ℝ))).eventually (Ioi_mem_nhds (by simpa [p₀] using (ht₀_Ioo ν).1))
      have he3 := (hc2.continuousAt (x := (0 : Fin N → ℝ))).eventually (Iio_mem_nhds (by simpa [p₀] using (ht₀_Ioo ν).2))
      exact he1.and (he2.and he3)
    have hall : ∀ᶠ y in nhds (0 : Fin N → ℝ),
        ∀ ν : Idx, 0 < (p₀ + R y).1 ν ∧ -1 < (p₀ + R y).2.1 ν ∧ (p₀ + R y).2.1 ν < 1 :=
      Filter.eventually_all.mpr h1
    have hsum_c : Continuous (fun y : Fin N → ℝ => ∑ ν : Idx, (p₀ + R y).1 ν) := by
      classical
      have hgen : ∀ S : Finset Idx, Continuous (fun y : Fin N → ℝ => ∑ ν ∈ S, (p₀ + R y).1 ν) := fun S =>
        Finset.induction_on S continuous_const fun a s ha ih => by
          have hfn : (fun y : Fin N → ℝ => ∑ ν ∈ insert a s, (p₀ + R y).1 ν) =
              (fun y => (p₀ + R y).1 a + ∑ ν ∈ s, (p₀ + R y).1 ν) := funext fun y => Finset.sum_insert ha
          rw [hfn]; exact ((continuous_apply a).comp (continuous_fst.comp hcont_aff)).add ih
      exact hgen Finset.univ
    have hsum_ev : ∀ᶠ y in nhds (0 : Fin N → ℝ), ∑ ν : Idx, (p₀ + R y).1 ν < W_max :=
      (hsum_c.continuousAt (x := (0 : Fin N → ℝ))).eventually (Iio_mem_nhds (by
        dsimp only
        have : ∑ ν : Idx, (p₀ + R 0).1 ν = ∑ ν : Idx, w₀ ν := by simp [p₀]
        rw [this]; dsimp only [W_max]; linarith))
    have hs2_cont : ∀ ν : Idx, Continuous (fun y : Fin N → ℝ => s2pt ((p₀ + R y).2.1 ν) ((p₀ + R y).2.2 ν)) := fun ν => by
      have hct : Continuous (fun y : Fin N → ℝ => (p₀ + R y).2.1 ν) :=
        (continuous_apply ν).comp (continuous_fst.comp (continuous_snd.comp hcont_aff))
      have hcθ : Continuous (fun y : Fin N → ℝ => (p₀ + R y).2.2 ν) :=
        (continuous_apply ν).comp (continuous_snd.comp (continuous_snd.comp hcont_aff))
      apply continuous_pi; intro i; fin_cases i
      · exact (Real.continuous_sqrt.comp (continuous_const.sub (hct.pow 2))).mul (Real.continuous_cos.comp hcθ)
      · exact (Real.continuous_sqrt.comp (continuous_const.sub (hct.pow 2))).mul (Real.continuous_sin.comp hcθ)
      · exact hct
    have hinj_ev : ∀ᶠ y in nhds (0 : Fin N → ℝ),
        ∀ ν₁ ν₂ : Idx, ν₁ ≠ ν₂ →
          s2pt ((p₀ + R y).2.1 ν₁) ((p₀ + R y).2.2 ν₁) ≠ s2pt ((p₀ + R y).2.1 ν₂) ((p₀ + R y).2.2 ν₂) := by
      rw [Filter.eventually_all]; intro ν₁
      rw [Filter.eventually_all]; intro ν₂
      by_cases hne : ν₁ = ν₂
      · exact Filter.Eventually.of_forall fun _ h => absurd hne h
      · have hev : ∀ᶠ y in nhds (0 : Fin N → ℝ),
            s2pt ((p₀ + R y).2.1 ν₁) ((p₀ + R y).2.2 ν₁) ≠ s2pt ((p₀ + R y).2.1 ν₂) ((p₀ + R y).2.2 ν₂) :=
          (isOpen_ne_fun (hs2_cont ν₁) (hs2_cont ν₂)).mem_nhds (by simpa [p₀] using hs2_base_inj ν₁ ν₂ hne)
        exact hev.mono fun _ hy _ => hy
    exact hall.and ((hsum_ev.mono fun _ hy => le_of_lt hy).and hinj_ev)
  -- Pull back `hopen_cond` through `e.symm` to get a ball `‖z‖ ≤ η₀` inside `e.target`!
  have hsymm_cont : ContinuousAt e.symm 0 := e.continuousOn_symm.continuousAt (e.open_target.mem_nhds he0_tgt)
  have hev_z : ∀ᶠ z in nhds (0 : Fin N → ℝ),
      z ∈ e.target ∧
      ((∀ ν : Idx, 0 < (p₀ + R (e.symm z)).1 ν ∧ -1 < (p₀ + R (e.symm z)).2.1 ν ∧ (p₀ + R (e.symm z)).2.1 ν < 1) ∧
       (∑ ν : Idx, (p₀ + R (e.symm z)).1 ν ≤ W_max) ∧
       (∀ ν₁ ν₂ : Idx, ν₁ ≠ ν₂ →
         s2pt ((p₀ + R (e.symm z)).2.1 ν₁) ((p₀ + R (e.symm z)).2.2 ν₁) ≠
           s2pt ((p₀ + R (e.symm z)).2.1 ν₂) ((p₀ + R (e.symm z)).2.2 ν₂))) := by
    have h1 : ∀ᶠ z in nhds (0 : Fin N → ℝ), z ∈ e.target := e.open_target.mem_nhds he0_tgt
    have h2 := hsymm_cont.tendsto.eventually (by rw [he_symm0]; exact hopen_cond)
    exact h1.and h2
  rw [Metric.eventually_nhds_iff] at hev_z
  obtain ⟨r_z, hr_z_pos, hr_z⟩ := hev_z
  let η₀ : ℝ := r_z / 2
  have hη₀_pos : 0 < η₀ := half_pos hr_z_pos
  -- Step 5: Embed each `planeTerm k` (`2 ≤ k ≤ D`) into `W` via `planeTerm_in_span_solidZonal`!
  have hplane_in_W : ∀ k : Fin D, 2 ≤ k.val + 1 →
      ∃ v : W, ∀ (k' : Fin D) (p : GridPt D),
        v.1 k' p = if k' = k then planeTerm (k.val + 1) (gridPt p 0) (gridPt p 1) (gridPt p 2) else 0 := by
    intro k hk2
    obtain ⟨N_s, a_s, c_s, ha_S2, hspan⟩ := planeTerm_in_span_solidZonal (k.val + 1) (by omega)
    let u : FullAmb := fun k' p =>
      if k' = k then planeTerm (k.val + 1) (gridPt p 0) (gridPt p 1) (gridPt p 2) else 0
    have hu_mem : u ∈ W := by
      intro k' _
      by_cases hkk : k' = k
      · subst hkk
        have hu_eq : u k' = ∑ s : Fin N_s, c_s s • zVec k' (a_s s) := by
          ext p; dsimp only [u, zVec]; simp only [↓reduceIte, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact hspan (gridPt p)
        rw [hu_eq]
        exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨a_s s, ha_S2 s, rfl⟩)
      · have hu0 : u k' = 0 := by ext p; simp [u, hkk]
        rw [hu0]; exact Submodule.zero_mem _
    exact ⟨⟨u, hu_mem⟩, fun k' p => rfl⟩
  have hplane_ex : ∀ k : Fin D, ∃ v : W, 2 ≤ k.val + 1 → ∀ (k' : Fin D) (p : GridPt D),
      v.1 k' p = if k' = k then planeTerm (k.val + 1) (gridPt p 0) (gridPt p 1) (gridPt p 2) else 0 := fun k =>
    if h : 2 ≤ k.val + 1 then
      let ⟨v, hv⟩ := hplane_in_W k h
      ⟨v, fun _ => hv⟩
    else ⟨0, fun hk => absurd hk h⟩
  choose planeW hplaneW using hplane_ex
  -- Choose `η > 0` INDEPENDENT OF `Λ` so `‖b.equivFun (nestedW Λ)‖ ≤ η₀` for ALL `Λ > 1`!
  let M_norm : ℝ := 1 + ∑ k : Fin D, ‖b.equivFun (planeW k)‖
  have hM_norm_pos : 0 < M_norm := by
    have hnn : 0 ≤ ∑ k : Fin D, ‖b.equivFun (planeW k)‖ := Finset.sum_nonneg fun k _ => norm_nonneg _
    dsimp only [M_norm]; linarith
  let η : ℝ := η₀ / M_norm
  have hη_pos : 0 < η := div_pos hη₀_pos hM_norm_pos
  refine ⟨η, W_max, hη_pos, hW_max_pos, fun Λ hΛ => ?_⟩
  -- Target vector in `W`: `targetW := ∑ k : Fin D, if 2 ≤ k.val + 1 then normScaleWeight D η Λ (k.val + 1) • planeW k else 0`
  let targetW : W := ∑ k : Fin D,
    if 2 ≤ k.val + 1 then normScaleWeight D η Λ (k.val + 1) • planeW k else 0
  let z_tgt : Fin N → ℝ := b.equivFun targetW
  have hz_norm : ‖z_tgt‖ ≤ η₀ := by
    dsimp only [z_tgt, targetW]
    rw [map_sum]
    calc ‖∑ k : Fin D, b.equivFun (if 2 ≤ k.val + 1 then normScaleWeight D η Λ (k.val + 1) • planeW k else 0)‖
        ≤ ∑ k : Fin D, ‖b.equivFun (if 2 ≤ k.val + 1 then normScaleWeight D η Λ (k.val + 1) • planeW k else 0)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k : Fin D, η * ‖b.equivFun (planeW k)‖ := Finset.sum_le_sum fun k _ => by
          split_ifs with hk2
          · rw [map_smul, norm_smul, Real.norm_eq_abs,
                abs_of_pos (normScaleWeight_pos D hη_pos (by linarith) (k.val + 1))]
            exact mul_le_mul_of_nonneg_right
              (normScaleWeight_le_eta D hη_pos hΛ (by omega)) (norm_nonneg _)
          · rw [map_zero, norm_zero]; positivity
      _ = η * ∑ k : Fin D, ‖b.equivFun (planeW k)‖ := by rw [← Finset.mul_sum]
      _ ≤ η * M_norm := mul_le_mul_of_nonneg_left (by dsimp only [M_norm]; linarith) (le_of_lt hη_pos)
      _ = η₀ := by dsimp only [η]; field_simp [ne_of_gt hM_norm_pos]
  have hz_dist : dist z_tgt 0 < r_z := by
    rw [dist_zero_right]
    exact lt_of_le_of_lt hz_norm (half_lt_self hr_z_pos)
  obtain ⟨hz_tgt_mem, hopen_y, hsum_w, hinj_y⟩ := hr_z hz_dist
  let y : Fin N → ℝ := e.symm z_tgt
  let x_param : Param := p₀ + R y
  have hΦ_eq_z : Φ x_param = z_tgt := by
    have h := e.right_inv hz_tgt_mem
    simpa [e, HasStrictFDerivAt.toOpenPartialHomeomorph_coe, ψ, y, x_param] using h
  -- Since `x_param` has `t ∈ (-1, 1)`, `Φ_raw x_param ∈ W`, hence `Φ_raw x_param = targetW.1`!
  have hraw_mem : Φ_raw x_param ∈ W := by
    intro k _
    have hfun : Φ_raw x_param k = ∑ ν : Idx, x_param.1 ν • zVec k (s2pt (x_param.2.1 ν) (x_param.2.2 ν)) := by
      ext p; simp [Φ_raw, zVec]
    rw [hfun]
    exact Submodule.sum_mem _ fun ν _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨s2pt (x_param.2.1 ν) (x_param.2.2 ν),
        sqNorm3_s2pt (le_of_lt (hopen_y ν).2.1) (le_of_lt (hopen_y ν).2.2) _, rfl⟩)
  have hraw_eq : Φ_raw x_param = targetW.1 := by
    have hrepr : b.equivFun ⟨Φ_raw x_param, hraw_mem⟩ = b.equivFun targetW := by
      rw [← hP_on_W ⟨Φ_raw x_param, hraw_mem⟩]
      exact hΦ_eq_z
    exact congrArg Subtype.val (b.equivFun.injective hrepr)
  -- Reindex `Idx = Fin K × Fin M` to `Fin (chargeCount D)` via `finProdFinEquiv`!
  have hcard_eq : K * M = chargeCount D := rfl
  let equiv : Fin (chargeCount D) ≃ Idx := finProdFinEquiv.symm
  let a_cfg : Fin (chargeCount D) → Fin 3 → ℝ := fun j =>
    s2pt (x_param.2.1 (equiv j)) (x_param.2.2 (equiv j))
  let w_cfg : Fin (chargeCount D) → ℝ := fun j => x_param.1 (equiv j)
  refine ⟨a_cfg, w_cfg, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact sqNorm3_s2pt (le_of_lt (hopen_y (equiv j)).2.1) (le_of_lt (hopen_y (equiv j)).2.2) _
  · intro j1 j2 heq
    by_contra hne
    exact hinj_y (equiv j1) (equiv j2) (fun h => hne (equiv.injective h)) heq
  · intro j; exact (hopen_y (equiv j)).1
  · calc ∑ j : Fin (chargeCount D), w_cfg j
        = ∑ ν : Idx, x_param.1 ν := Equiv.sum_comp equiv (fun ν => x_param.1 ν)
      _ ≤ W_max := hsum_w
  · -- Finally, by `poly3_eq_zero_of_grid`, the polynomial identity holds for ALL `x ∈ ℝ³`!
    intro x
    let diff (y : Fin 3 → ℝ) : ℝ :=
      (∑ k ∈ Finset.Icc 1 D, ∑ j : Fin (chargeCount D), w_cfg j * solidZonal k (a_cfg j) y) -
      nestedH D (normScaleWeight D η Λ) (y 0) (y 1) (y 2)
    have hdiff_deg : HasCoordDegLe D diff := by
      apply hasCoordDegLe_sub
      · apply hasCoordDegLe_sum; intro k hk
        have hkD : k ≤ D := (Finset.mem_Icc.mp hk).2
        apply hasCoordDegLe_sum; intro j _
        exact hasCoordDegLe_const_mul _ (hasCoordDegLe_mono hkD (hasCoordDegLe_solidZonal k (a_cfg j)))
      · unfold nestedH
        apply hasCoordDegLe_sum; intro k hk
        have hkD : k ≤ D := (Finset.mem_Icc.mp hk).2
        have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
        apply hasCoordDegLe_const_mul
        obtain ⟨N_s, a_s, c_s, _, hspan⟩ := planeTerm_in_span_solidZonal k hk1
        have hfn : (fun y : Fin 3 → ℝ => planeTerm k (y 0) (y 1) (y 2)) =
            (fun y => ∑ s : Fin N_s, c_s s * solidZonal k (a_s s) y) := funext hspan
        rw [hfn]
        apply hasCoordDegLe_sum; intro s _
        exact hasCoordDegLe_const_mul _ (hasCoordDegLe_mono hkD (hasCoordDegLe_solidZonal k (a_s s)))
    have hdiff_grid : ∀ p : GridPt D, diff (gridPt p) = 0 := by
      intro p
      dsimp only [diff]
      rw [sub_eq_zero]
      -- Match each `k ∈ Icc 1 D` using `hraw_eq`!
      have hterm : ∀ k ∈ Finset.Icc 1 D,
          (∑ j : Fin (chargeCount D), w_cfg j * solidZonal k (a_cfg j) (gridPt p)) =
          if 2 ≤ k then normScaleWeight D η Λ k * planeTerm k (gridPt p 0) (gridPt p 1) (gridPt p 2) else 0 := by
        intro k hk
        have hk_range := Finset.mem_Icc.mp hk
        let k' : Fin D := ⟨k - 1, by omega⟩
        have hk'_eq : k'.val + 1 = k := by dsimp only [k']; omega
        have hLHS : (∑ j : Fin (chargeCount D), w_cfg j * solidZonal k (a_cfg j) (gridPt p)) =
            Φ_raw x_param k' p := by
          dsimp only [Φ_raw, w_cfg, a_cfg]
          rw [hk'_eq]
          exact Equiv.sum_comp equiv (fun ν => x_param.1 ν * solidZonal k (s2pt (x_param.2.1 ν) (x_param.2.2 ν)) (gridPt p))
        rw [hLHS, hraw_eq]
        dsimp only [targetW]
        have hsum_app : ((∑ x : Fin D, if 2 ≤ x.val + 1 then normScaleWeight D η Λ (x.val + 1) • planeW x else 0 : W).1 k') p =
            ∑ m : Fin D, ((if 2 ≤ m.val + 1 then normScaleWeight D η Λ (m.val + 1) • planeW m else 0 : W).1 k') p := by
          rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_apply]
        rw [hsum_app, Finset.sum_eq_single k']
        · by_cases hk2 : 2 ≤ k
          · have hk2' : 2 ≤ k'.val + 1 := by omega
            rw [if_pos hk2, if_pos hk2']
            change normScaleWeight D η Λ (k'.val + 1) * (planeW k').1 k' p = _
            rw [hplaneW k' hk2' k' p, if_pos rfl, hk'_eq]
          · have hk2' : ¬ (2 ≤ k'.val + 1) := by omega
            rw [if_neg hk2, if_neg hk2']; rfl
        · intro m _ hmk
          by_cases hm2 : 2 ≤ m.val + 1
          · rw [if_pos hm2]
            change normScaleWeight D η Λ (m.val + 1) * (planeW m).1 k' p = 0
            rw [hplaneW m hm2 k' p, if_neg hmk.symm, mul_zero]
          · rw [if_neg hm2]; rfl
        · intro hk'_not; exact absurd (Finset.mem_univ k') hk'_not
      rw [Finset.sum_congr rfl hterm]
      unfold nestedH
      have hsplit : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp only [show ¬ (2 ≤ (1 : ℕ)) by omega, ↓reduceIte, zero_add]
      apply Finset.sum_congr rfl; intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      simp [hk2]
    exact sub_eq_zero.mp (poly3_eq_zero_of_grid hdiff_deg hdiff_grid x)

/-! ## Section 3: Leading Shell Harmonics & Uniform `O(Λ⁻²)` `C²` Coulomb Approximation -/

/-- The leading rescaled harmonic polynomial on interior shell `d`:
    `HdEven d` for even `d`, `Hd d` for odd `d`. -/
noncomputable def leadShellH (d : ℕ) (u : Fin 3 → ℝ) : ℝ :=
  if Even d then HdEven d (u 0) (u 1) (u 2) else Hd d (u 0) (u 1) (u 2)

private lemma isSmoothC2_complex_pow {reF imF : (Fin 3 → ℝ) → ℝ}
    (hre : IsSmoothC2 reF) (him : IsSmoothC2 imF) :
    ∀ n : ℕ, IsSmoothC2 (fun x => (((reF x : ℂ) + (imF x : ℂ) * Complex.I) ^ n).re) ∧
             IsSmoothC2 (fun x => (((reF x : ℂ) + (imF x : ℂ) * Complex.I) ^ n).im)
  | 0 => by simp only [pow_zero, Complex.one_re, Complex.one_im]; exact ⟨isSmoothC2_const 1, isSmoothC2_const 0⟩
  | n + 1 => by
    obtain ⟨ihr, ihi⟩ := isSmoothC2_complex_pow hre him n
    have hre_eq : (fun x => (((reF x : ℂ) + (imF x : ℂ) * Complex.I) ^ (n + 1)).re) =
        (fun x => (((reF x : ℂ) + (imF x : ℂ) * Complex.I) ^ n).re * reF x -
                  (((reF x : ℂ) + (imF x : ℂ) * Complex.I) ^ n).im * imF x) := by
      ext x; rw [pow_succ]; simp [Complex.mul_re, Complex.add_re, Complex.add_im]
    have him_eq : (fun x => (((reF x : ℂ) + (imF x : ℂ) * Complex.I) ^ (n + 1)).im) =
        (fun x => (((reF x : ℂ) + (imF x : ℂ) * Complex.I) ^ n).re * imF x +
                  (((reF x : ℂ) + (imF x : ℂ) * Complex.I) ^ n).im * reF x) := by
      ext x; rw [pow_succ]; simp [Complex.mul_im, Complex.add_re, Complex.add_im]
    rw [hre_eq, him_eq]
    exact ⟨isSmoothC2_sub (isSmoothC2_mul ihr hre) (isSmoothC2_mul ihi him),
           isSmoothC2_add (isSmoothC2_mul ihr him) (isSmoothC2_mul ihi hre)⟩

private lemma isSmoothC2_planeTerm (k : ℕ) : IsSmoothC2 (fun u : Fin 3 → ℝ => planeTerm k (u 0) (u 1) (u 2)) := by
  unfold planeTerm
  split_ifs
  · obtain ⟨hr, hi⟩ := isSmoothC2_complex_pow (isSmoothC2_coord 0) (isSmoothC2_coord 1) k
    have hfun : (fun u : Fin 3 → ℝ => (phase * ((u 0 : ℂ) + (u 1 : ℂ) * Complex.I) ^ k).re) =
        (fun u => phase.re * (((u 0 : ℂ) + (u 1 : ℂ) * Complex.I) ^ k).re -
                  phase.im * (((u 0 : ℂ) + (u 1 : ℂ) * Complex.I) ^ k).im) := by
      ext u; simp [Complex.mul_re]
    rw [hfun]; exact isSmoothC2_sub (isSmoothC2_const_mul _ hr) (isSmoothC2_const_mul _ hi)
  · obtain ⟨hr, hi⟩ := isSmoothC2_complex_pow (isSmoothC2_coord 1) (isSmoothC2_coord 2) k
    have hfun : (fun u : Fin 3 → ℝ => (phase * ((u 1 : ℂ) + (u 2 : ℂ) * Complex.I) ^ k).re) =
        (fun u => phase.re * (((u 1 : ℂ) + (u 2 : ℂ) * Complex.I) ^ k).re -
                  phase.im * (((u 1 : ℂ) + (u 2 : ℂ) * Complex.I) ^ k).im) := by
      ext u; simp [Complex.mul_re]
    rw [hfun]; exact isSmoothC2_sub (isSmoothC2_const_mul _ hr) (isSmoothC2_const_mul _ hi)

private lemma isSmoothC2_leadShellH (d : ℕ) (hd : 3 ≤ d) : IsSmoothC2 (leadShellH d) := by
  have hfun : leadShellH d = fun u => planeTerm (d - 1) (u 0) (u 1) (u 2) + planeTerm d (u 0) (u 1) (u 2) := by
    ext u; unfold leadShellH; exact (planeTerm_pair_eq d hd (u 0) (u 1) (u 2)).symm
  rw [hfun]; exact isSmoothC2_add (isSmoothC2_planeTerm (d - 1)) (isSmoothC2_planeTerm d)

/-- Uniform `C⁰, C¹, C²` bound on `highDegTerm D m a u` valid for ALL `sqNorm3 a = 1` and `u ∈ closedBall 0 B`! -/
private lemma highDegTerm_uniform_c2_bound (D m : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin 3 → ℝ), sqNorm3 a = 1 → ∀ u ∈ Metric.closedBall (0 : Fin 3 → ℝ) B,
      |highDegTerm D m a u| ≤ C ∧
      (∀ i : Fin 3, |grad3D (fun w => highDegTerm D m a w) u i| ≤ C) ∧
      (∀ i k : Fin 3, |hess3D (fun w => highDegTerm D m a w) u i k| ≤ C) := by
  -- Use compactness of `(a, u) ∈ closedBall 0 1 × closedBall 0 B` (since `sqNorm3 a = 1 → ‖a‖ ≤ 1`)!
  let Kset : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) := Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 B
  have hK_comp : IsCompact Kset := (isCompact_closedBall 0 1).prod (isCompact_closedBall 0 B)
  -- Explicit continuous formulas for `grad3D` and `hess3D` of `highDegTerm D m a u` in `(a, u)`!
  -- Actually, even simpler: bound each `(dot3 a u)^p * (sqNorm3 u)^j` explicitly using `|a i| ≤ 1`, `|u i| ≤ B`!
  have ha_le : ∀ (a : Fin 3 → ℝ), sqNorm3 a = 1 → ∀ i : Fin 3, |a i| ≤ 1 := fun a ha i => by
    have hsq : a i ^ 2 ≤ 1 := by
      unfold sqNorm3 at ha; fin_cases i
      · change a 0 ^ 2 ≤ 1; nlinarith [sq_nonneg (a 1), sq_nonneg (a 2)]
      · change a 1 ^ 2 ≤ 1; nlinarith [sq_nonneg (a 0), sq_nonneg (a 2)]
      · change a 2 ^ 2 ≤ 1; nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
    nlinarith [abs_nonneg (a i), sq_abs (a i)]
  have hu_le : ∀ u ∈ Metric.closedBall (0 : Fin 3 → ℝ) B, ∀ i : Fin 3, |u i| ≤ B := fun u hu i => by
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    exact le_trans (norm_le_pi_norm u i) hu
  have hdot_le : ∀ (a u : Fin 3 → ℝ), sqNorm3 a = 1 → u ∈ Metric.closedBall (0 : Fin 3 → ℝ) B →
      |dot3 a u| ≤ 3 * B := fun a u ha hu => by
    unfold dot3
    have h0 : |a 0 * u 0| ≤ B := by rw [abs_mul]; nlinarith [ha_le a ha 0, hu_le u hu 0, abs_nonneg (u 0)]
    have h1 : |a 1 * u 1| ≤ B := by rw [abs_mul]; nlinarith [ha_le a ha 1, hu_le u hu 1, abs_nonneg (u 1)]
    have h2 : |a 2 * u 2| ≤ B := by rw [abs_mul]; nlinarith [ha_le a ha 2, hu_le u hu 2, abs_nonneg (u 2)]
    linarith [abs_add_le (a 0 * u 0 + a 1 * u 1) (a 2 * u 2), abs_add_le (a 0 * u 0) (a 1 * u 1)]
  have hsq_le : ∀ u ∈ Metric.closedBall (0 : Fin 3 → ℝ) B, |sqNorm3 u| ≤ 3 * B ^ 2 := fun u hu => by
    rw [abs_of_nonneg (sqNorm3_nonneg u)]; unfold sqNorm3
    have h0 : u 0 ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (u 0)]) (hu_le u hu 0)
    have h1 : u 1 ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (u 1)]) (hu_le u hu 1)
    have h2 : u 2 ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (u 2)]) (hu_le u hu 2)
    linarith
  -- Bound a single monomial `g(u) = (dot3 a u)^p * (sqNorm3 u)^j`!
  have hmono : ∀ p j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin 3 → ℝ), sqNorm3 a = 1 →
      ∀ u ∈ Metric.closedBall (0 : Fin 3 → ℝ) B,
        |(dot3 a u) ^ p * (sqNorm3 u) ^ j| ≤ C ∧
        (∀ i : Fin 3, |grad3D (fun w => (dot3 a w) ^ p * (sqNorm3 w) ^ j) u i| ≤ C) ∧
        (∀ i k : Fin 3, |hess3D (fun w => (dot3 a w) ^ p * (sqNorm3 w) ^ j) u i k| ≤ C) := by
    intro p j
    let D0 : ℝ := (3 * B + 1) ^ p * (3 * B ^ 2 + 1) ^ j
    let C : ℝ := (1 + (p : ℝ) + (p : ℝ) * (p : ℝ)) * (1 + 2 * (j : ℝ) + 4 * (j : ℝ) * (j : ℝ)) *
      (1 + B) ^ 2 * D0
    have hD0_pos : 0 < D0 := by dsimp only [D0]; positivity
    have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
    refine ⟨C, hC_nn, fun a ha u hu => ?_⟩
    have hdu : ∀ (w : Fin 3 → ℝ) (i : Fin 3), HasDerivAt (fun s => dot3 a (Function.update w i s)) (a i) (w i) := by
      intro w i; unfold dot3; fin_cases i
      · change HasDerivAt (fun s => a 0 * Function.update w 0 s 0 + a 1 * Function.update w 0 s 1 + a 2 * Function.update w 0 s 2) (a 0) (w 0)
        have hfn : (fun s => a 0 * Function.update w 0 s 0 + a 1 * Function.update w 0 s 1 + a 2 * Function.update w 0 s 2) =
            (fun s => a 0 * s + a 1 * w 1 + a 2 * w 2) := by ext s; simp [Function.update]
        rw [hfn]
        exact ((((hasDerivAt_id (w 0)).const_mul (a 0)).add (hasDerivAt_const (w 0) (a 1 * w 1))).add
          (hasDerivAt_const (w 0) (a 2 * w 2))).congr_deriv (by ring)
      · change HasDerivAt (fun s => a 0 * Function.update w 1 s 0 + a 1 * Function.update w 1 s 1 + a 2 * Function.update w 1 s 2) (a 1) (w 1)
        have hfn : (fun s => a 0 * Function.update w 1 s 0 + a 1 * Function.update w 1 s 1 + a 2 * Function.update w 1 s 2) =
            (fun s => a 0 * w 0 + a 1 * s + a 2 * w 2) := by ext s; simp [Function.update]
        rw [hfn]
        exact (((hasDerivAt_const (w 1) (a 0 * w 0)).add ((hasDerivAt_id (w 1)).const_mul (a 1))).add
          (hasDerivAt_const (w 1) (a 2 * w 2))).congr_deriv (by ring)
      · change HasDerivAt (fun s => a 0 * Function.update w 2 s 0 + a 1 * Function.update w 2 s 1 + a 2 * Function.update w 2 s 2) (a 2) (w 2)
        have hfn : (fun s => a 0 * Function.update w 2 s 0 + a 1 * Function.update w 2 s 1 + a 2 * Function.update w 2 s 2) =
            (fun s => a 0 * w 0 + a 1 * w 1 + a 2 * s) := by ext s; simp [Function.update]
        rw [hfn]
        exact (((hasDerivAt_const (w 2) (a 0 * w 0)).add (hasDerivAt_const (w 2) (a 1 * w 1))).add
          ((hasDerivAt_id (w 2)).const_mul (a 2))).congr_deriv (by ring)
    have hdv : ∀ (w : Fin 3 → ℝ) (i : Fin 3), HasDerivAt (fun s => sqNorm3 (Function.update w i s)) (2 * w i) (w i) := by
      intro w i; unfold sqNorm3; fin_cases i
      · change HasDerivAt (fun s => Function.update w 0 s 0 ^ 2 + Function.update w 0 s 1 ^ 2 + Function.update w 0 s 2 ^ 2) (2 * w 0) (w 0)
        have hfn : (fun s => Function.update w 0 s 0 ^ 2 + Function.update w 0 s 1 ^ 2 + Function.update w 0 s 2 ^ 2) =
            (fun s => s ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by ext s; simp [Function.update]
        rw [hfn]
        exact (((hasDerivAt_pow 2 (w 0)).add (hasDerivAt_const (w 0) (w 1 ^ 2))).add
          (hasDerivAt_const (w 0) (w 2 ^ 2))).congr_deriv (by simp)
      · change HasDerivAt (fun s => Function.update w 1 s 0 ^ 2 + Function.update w 1 s 1 ^ 2 + Function.update w 1 s 2 ^ 2) (2 * w 1) (w 1)
        have hfn : (fun s => Function.update w 1 s 0 ^ 2 + Function.update w 1 s 1 ^ 2 + Function.update w 1 s 2 ^ 2) =
            (fun s => w 0 ^ 2 + s ^ 2 + w 2 ^ 2) := by ext s; simp [Function.update]
        rw [hfn]
        exact (((hasDerivAt_const (w 1) (w 0 ^ 2)).add (hasDerivAt_pow 2 (w 1))).add
          (hasDerivAt_const (w 1) (w 2 ^ 2))).congr_deriv (by simp)
      · change HasDerivAt (fun s => Function.update w 2 s 0 ^ 2 + Function.update w 2 s 1 ^ 2 + Function.update w 2 s 2 ^ 2) (2 * w 2) (w 2)
        have hfn : (fun s => Function.update w 2 s 0 ^ 2 + Function.update w 2 s 1 ^ 2 + Function.update w 2 s 2 ^ 2) =
            (fun s => w 0 ^ 2 + w 1 ^ 2 + s ^ 2) := by ext s; simp [Function.update]
        rw [hfn]
        exact (((hasDerivAt_const (w 2) (w 0 ^ 2)).add (hasDerivAt_const (w 2) (w 1 ^ 2))).add
          (hasDerivAt_pow 2 (w 2))).congr_deriv (by simp)
    have hgrad_eq : ∀ (w : Fin 3 → ℝ) (i : Fin 3),
        grad3D (fun z => (dot3 a z) ^ p * (sqNorm3 z) ^ j) w i =
          (p : ℝ) * a i * (dot3 a w) ^ (p - 1) * (sqNorm3 w) ^ j +
          2 * (j : ℝ) * w i * (dot3 a w) ^ p * (sqNorm3 w) ^ (j - 1) := fun w i => by
      have h1 := (hdu w i).pow p
      have h2 := (hdv w i).pow j
      have hm := h1.mul h2
      simp only [Pi.pow_apply, Function.update_eq_self] at hm
      have hmd : deriv (fun s => (dot3 a (Function.update w i s)) ^ p * (sqNorm3 (Function.update w i s)) ^ j) (w i) = _ :=
        hm.deriv
      change deriv (fun s => (dot3 a (Function.update w i s)) ^ p * (sqNorm3 (Function.update w i s)) ^ j) (w i) = _
      rw [hmd]; ring
    have hpow_dot : ∀ q ≤ p, |(dot3 a u) ^ q| ≤ (3 * B + 1) ^ p := fun q hq => by
      rw [abs_pow]
      calc |dot3 a u| ^ q ≤ (3 * B + 1) ^ q := pow_le_pow_left₀ (abs_nonneg _) (by linarith [hdot_le a u ha hu]) q
        _ ≤ (3 * B + 1) ^ p := pow_le_pow_right₀ (by linarith) hq
    have hpow_sq : ∀ q ≤ j, |(sqNorm3 u) ^ q| ≤ (3 * B ^ 2 + 1) ^ j := fun q hq => by
      rw [abs_pow]
      calc |sqNorm3 u| ^ q ≤ (3 * B ^ 2 + 1) ^ q := pow_le_pow_left₀ (abs_nonneg _) (by linarith [hsq_le u hu]) q
        _ ≤ (3 * B ^ 2 + 1) ^ j := pow_le_pow_right₀ (by nlinarith) hq
    have hprod_le : ∀ q₁ ≤ p, ∀ q₂ ≤ j, |(dot3 a u) ^ q₁ * (sqNorm3 u) ^ q₂| ≤ D0 := fun q₁ hq1 q₂ hq2 => by
      rw [abs_mul]; exact mul_le_mul (hpow_dot q₁ hq1) (hpow_sq q₂ hq2) (abs_nonneg _) (by positivity)
    refine ⟨?_, ?_, ?_⟩
    · have h1 := hprod_le p le_rfl j le_rfl
      have hge1 : 1 ≤ (1 + (p : ℝ) + (p : ℝ) * (p : ℝ)) * (1 + 2 * (j : ℝ) + 4 * (j : ℝ) * (j : ℝ)) * (1 + B) ^ 2 := by
        have hA : 1 ≤ 1 + (p : ℝ) + (p : ℝ) * (p : ℝ) := by
          have : 0 ≤ (p : ℝ) + (p : ℝ) * (p : ℝ) := by positivity
          linarith
        have hB' : 1 ≤ 1 + 2 * (j : ℝ) + 4 * (j : ℝ) * (j : ℝ) := by
          have : 0 ≤ 2 * (j : ℝ) + 4 * (j : ℝ) * (j : ℝ) := by positivity
          linarith
        have hC' : 1 ≤ (1 + B) ^ 2 := one_le_pow₀ (by linarith)
        have hAB : 1 ≤ (1 + (p : ℝ) + (p : ℝ) * (p : ℝ)) * (1 + 2 * (j : ℝ) + 4 * (j : ℝ) * (j : ℝ)) :=
          one_le_mul_of_one_le_of_one_le hA hB'
        exact one_le_mul_of_one_le_of_one_le hAB hC'
      dsimp only [C]; exact le_trans h1 (le_mul_of_one_le_left (le_of_lt hD0_pos) hge1)
    · intro i; rw [hgrad_eq u i]
      have h1 : |(p : ℝ) * a i * (dot3 a u) ^ (p - 1) * (sqNorm3 u) ^ j| ≤ (p : ℝ) * D0 := by
        rw [show (p : ℝ) * a i * (dot3 a u) ^ (p - 1) * (sqNorm3 u) ^ j =
            ((p : ℝ) * a i) * ((dot3 a u) ^ (p - 1) * (sqNorm3 u) ^ j) by ring, abs_mul, abs_mul,
            abs_of_nonneg (Nat.cast_nonneg p)]
        have ha1 : (p : ℝ) * |a i| ≤ (p : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg p) (ha_le a ha i)
        exact mul_le_mul ha1 (hprod_le (p - 1) (Nat.sub_le p 1) j le_rfl) (abs_nonneg _) (Nat.cast_nonneg p)
      have h2 : |2 * (j : ℝ) * u i * (dot3 a u) ^ p * (sqNorm3 u) ^ (j - 1)| ≤ 2 * (j : ℝ) * B * D0 := by
        rw [show 2 * (j : ℝ) * u i * (dot3 a u) ^ p * (sqNorm3 u) ^ (j - 1) =
            (2 * (j : ℝ) * u i) * ((dot3 a u) ^ p * (sqNorm3 u) ^ (j - 1)) by ring, abs_mul, abs_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (j : ℝ))]
        have hu1 : 2 * (j : ℝ) * |u i| ≤ 2 * (j : ℝ) * B :=
          mul_le_mul_of_nonneg_left (hu_le u hu i) (by positivity)
        exact mul_le_mul hu1 (hprod_le p le_rfl (j - 1) (Nat.sub_le j 1)) (abs_nonneg _) (by positivity)
      have hsum := le_trans (abs_add_le _ _) (add_le_add h1 h2)
      have hcoeff : (p : ℝ) + 2 * (j : ℝ) * B ≤
          (1 + (p : ℝ) + (p : ℝ) * (p : ℝ)) * (1 + 2 * (j : ℝ) + 4 * (j : ℝ) * (j : ℝ)) * (1 + B) ^ 2 := by
        have hdiff : (1 + (p : ℝ) + (p : ℝ) * (p : ℝ)) * (1 + 2 * (j : ℝ) + 4 * (j : ℝ) * (j : ℝ)) * (1 + B) ^ 2 -
            ((p : ℝ) + 2 * (j : ℝ) * B) =
            (1 + (p : ℝ) * (p : ℝ) + 2 * (j : ℝ) + 4 * (j : ℝ) * (j : ℝ) +
              (p : ℝ) * (2 * (j : ℝ) + 4 * (j : ℝ) * (j : ℝ)) +
              (p : ℝ) * (p : ℝ) * (2 * (j : ℝ) + 4 * (j : ℝ) * (j : ℝ))) +
            2 * B * (1 + (p : ℝ) + (p : ℝ) * (p : ℝ) + (j : ℝ) + 4 * (j : ℝ) * (j : ℝ) +
              ((p : ℝ) + (p : ℝ) * (p : ℝ)) * (2 * (j : ℝ) + 4 * (j : ℝ) * (j : ℝ))) +
            B ^ 2 * ((1 + (p : ℝ) + (p : ℝ) * (p : ℝ)) * (1 + 2 * (j : ℝ) + 4 * (j : ℝ) * (j : ℝ))) := by ring
        have hnn : 0 ≤ (1 + (p : ℝ) + (p : ℝ) * (p : ℝ)) * (1 + 2 * (j : ℝ) + 4 * (j : ℝ) * (j : ℝ)) * (1 + B) ^ 2 -
            ((p : ℝ) + 2 * (j : ℝ) * B) := by rw [hdiff]; positivity
        linarith
      dsimp only [C]
      calc _ ≤ ((p : ℝ) + 2 * (j : ℝ) * B) * D0 := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (le_of_lt hD0_pos)
    · intro i k
      have hhess_eq : hess3D (fun z => (dot3 a z) ^ p * (sqNorm3 z) ^ j) u i k =
          (p : ℝ) * ((p - 1 : ℕ) : ℝ) * a i * a k * (dot3 a u) ^ (p - 2) * (sqNorm3 u) ^ j +
          2 * (p : ℝ) * (j : ℝ) * a i * u k * (dot3 a u) ^ (p - 1) * (sqNorm3 u) ^ (j - 1) +
          (if i = k then 2 * (j : ℝ) else 0) * (dot3 a u) ^ p * (sqNorm3 u) ^ (j - 1) +
          2 * (j : ℝ) * (p : ℝ) * u i * a k * (dot3 a u) ^ (p - 1) * (sqNorm3 u) ^ (j - 1) +
          4 * (j : ℝ) * ((j - 1 : ℕ) : ℝ) * u i * u k * (dot3 a u) ^ p * (sqNorm3 u) ^ (j - 2) := by
        change deriv (fun s => grad3D (fun z => (dot3 a z) ^ p * (sqNorm3 z) ^ j) (Function.update u k s) i) (u k) = _
        simp_rw [hgrad_eq]
        have h1a := ((hdu u k).pow (p - 1)).const_mul ((p : ℝ) * a i)
        have h1b := (hdv u k).pow j
        have ht1 := h1a.mul h1b
        have h2a : HasDerivAt (fun s => 2 * (j : ℝ) * Function.update u k s i)
            (if i = k then 2 * (j : ℝ) else 0) (u k) := by
          by_cases hik : i = k
          · subst hik; simp only [Function.update_self, ↓reduceIte]
            simpa using (hasDerivAt_id (u i)).const_mul (2 * (j : ℝ))
          · simp only [Function.update_of_ne hik, hik, ↓reduceIte]; exact hasDerivAt_const _ _
        have h2b := (hdu u k).pow p
        have h2c := (hdv u k).pow (j - 1)
        have ht2 := (h2a.mul h2b).mul h2c
        have htot := ht1.add ht2
        simp only [Function.update_eq_self] at htot
        have htot_d : deriv (fun s => (p : ℝ) * a i * dot3 a (Function.update u k s) ^ (p - 1) * sqNorm3 (Function.update u k s) ^ j +
            2 * (j : ℝ) * Function.update u k s i * dot3 a (Function.update u k s) ^ p * sqNorm3 (Function.update u k s) ^ (j - 1)) (u k) = _ :=
          htot.deriv
        rw [htot_d]
        simp only [Pi.pow_apply, Pi.mul_apply, Function.update_eq_self, show p - 1 - 1 = p - 2 by omega,
          show j - 1 - 1 = j - 2 by omega]
        ring
      rw [hhess_eq]
      have hp1_le : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr (Nat.sub_le p 1)
      have hj1_le : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (Nat.sub_le j 1)
      have hb1 : |(p : ℝ) * ((p - 1 : ℕ) : ℝ) * a i * a k * (dot3 a u) ^ (p - 2) * (sqNorm3 u) ^ j| ≤ (p : ℝ) * (p : ℝ) * D0 := by
        rw [show (p : ℝ) * ((p - 1 : ℕ) : ℝ) * a i * a k * (dot3 a u) ^ (p - 2) * (sqNorm3 u) ^ j =
            ((p : ℝ) * ((p - 1 : ℕ) : ℝ) * a i * a k) * ((dot3 a u) ^ (p - 2) * (sqNorm3 u) ^ j) by ring, abs_mul]
        have hc : |(p : ℝ) * ((p - 1 : ℕ) : ℝ) * a i * a k| ≤ (p : ℝ) * (p : ℝ) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg p), abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
          have h1 : |a i| * |a k| ≤ 1 := mul_le_one₀ (ha_le a ha i) (abs_nonneg _) (ha_le a ha k)
          have h2 : (p : ℝ) * ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) * (p : ℝ) :=
            mul_le_mul_of_nonneg_left hp1_le (Nat.cast_nonneg p)
          calc (p : ℝ) * ((p - 1 : ℕ) : ℝ) * (|a i| * |a k|)
              ≤ (p : ℝ) * (p : ℝ) * 1 := mul_le_mul h2 h1 (by positivity) (by positivity)
            _ = (p : ℝ) * (p : ℝ) := mul_one _
        exact mul_le_mul hc (hprod_le (p - 2) (Nat.sub_le p 2) j le_rfl) (abs_nonneg _) (by positivity)
      have hb2 : |2 * (p : ℝ) * (j : ℝ) * a i * u k * (dot3 a u) ^ (p - 1) * (sqNorm3 u) ^ (j - 1)| ≤ 2 * (p : ℝ) * (j : ℝ) * B * D0 := by
        rw [show 2 * (p : ℝ) * (j : ℝ) * a i * u k * (dot3 a u) ^ (p - 1) * (sqNorm3 u) ^ (j - 1) =
            (2 * (p : ℝ) * (j : ℝ) * a i * u k) * ((dot3 a u) ^ (p - 1) * (sqNorm3 u) ^ (j - 1)) by ring, abs_mul]
        have hc : |2 * (p : ℝ) * (j : ℝ) * a i * u k| ≤ 2 * (p : ℝ) * (j : ℝ) * B := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (p : ℝ) * (j : ℝ)), mul_assoc]
          have h1 : |a i| * |u k| ≤ B := by
            calc |a i| * |u k| ≤ 1 * B := mul_le_mul (ha_le a ha i) (hu_le u hu k) (abs_nonneg _) zero_le_one
              _ = B := one_mul B
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
        exact mul_le_mul hc (hprod_le (p - 1) (Nat.sub_le p 1) (j - 1) (Nat.sub_le j 1)) (abs_nonneg _) (by positivity)
      have hb3 : |(if i = k then 2 * (j : ℝ) else 0) * (dot3 a u) ^ p * (sqNorm3 u) ^ (j - 1)| ≤ 2 * (j : ℝ) * D0 := by
        rw [mul_assoc, abs_mul]
        have hc : |if i = k then 2 * (j : ℝ) else 0| ≤ 2 * (j : ℝ) := by
          split_ifs <;> [rw [abs_of_nonneg (by positivity)]; (rw [abs_zero]; positivity)]
        exact mul_le_mul hc (hprod_le p le_rfl (j - 1) (Nat.sub_le j 1)) (abs_nonneg _) (by positivity)
      have hb4 : |2 * (j : ℝ) * (p : ℝ) * u i * a k * (dot3 a u) ^ (p - 1) * (sqNorm3 u) ^ (j - 1)| ≤ 2 * (p : ℝ) * (j : ℝ) * B * D0 := by
        rw [show 2 * (j : ℝ) * (p : ℝ) * u i * a k * (dot3 a u) ^ (p - 1) * (sqNorm3 u) ^ (j - 1) =
            (2 * (p : ℝ) * (j : ℝ) * a k * u i) * ((dot3 a u) ^ (p - 1) * (sqNorm3 u) ^ (j - 1)) by ring, abs_mul]
        have hc : |2 * (p : ℝ) * (j : ℝ) * a k * u i| ≤ 2 * (p : ℝ) * (j : ℝ) * B := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (p : ℝ) * (j : ℝ)), mul_assoc]
          have h1 : |a k| * |u i| ≤ B := by
            calc |a k| * |u i| ≤ 1 * B := mul_le_mul (ha_le a ha k) (hu_le u hu i) (abs_nonneg _) zero_le_one
              _ = B := one_mul B
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
        exact mul_le_mul hc (hprod_le (p - 1) (Nat.sub_le p 1) (j - 1) (Nat.sub_le j 1)) (abs_nonneg _) (by positivity)
      have hb5 : |4 * (j : ℝ) * ((j - 1 : ℕ) : ℝ) * u i * u k * (dot3 a u) ^ p * (sqNorm3 u) ^ (j - 2)| ≤ 4 * (j : ℝ) * (j : ℝ) * B ^ 2 * D0 := by
        rw [show 4 * (j : ℝ) * ((j - 1 : ℕ) : ℝ) * u i * u k * (dot3 a u) ^ p * (sqNorm3 u) ^ (j - 2) =
            (4 * (j : ℝ) * ((j - 1 : ℕ) : ℝ) * u i * u k) * ((dot3 a u) ^ p * (sqNorm3 u) ^ (j - 2)) by ring, abs_mul]
        have hc : |4 * (j : ℝ) * ((j - 1 : ℕ) : ℝ) * u i * u k| ≤ 4 * (j : ℝ) * (j : ℝ) * B ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * (j : ℝ) * ((j - 1 : ℕ) : ℝ)), mul_assoc]
          have h1 : |u i| * |u k| ≤ B ^ 2 := by
            rw [sq]; exact mul_le_mul (hu_le u hu i) (hu_le u hu k) (abs_nonneg _) hB
          have h2 : 4 * (j : ℝ) * ((j - 1 : ℕ) : ℝ) ≤ 4 * (j : ℝ) * (j : ℝ) :=
            mul_le_mul_of_nonneg_left hj1_le (by positivity)
          exact mul_le_mul h2 h1 (by positivity) (by positivity)
        exact mul_le_mul hc (hprod_le p le_rfl (j - 2) (Nat.sub_le j 2)) (abs_nonneg _) (by positivity)
      have htri : ∀ x1 x2 x3 x4 x5 : ℝ, |x1 + x2 + x3 + x4 + x5| ≤ |x1| + |x2| + |x3| + |x4| + |x5| := fun x1 x2 x3 x4 x5 => by
        linarith [abs_add_le (x1 + x2 + x3 + x4) x5, abs_add_le (x1 + x2 + x3) x4,
          abs_add_le (x1 + x2) x3, abs_add_le x1 x2]
      have hsum := le_trans (htri _ _ _ _ _) (add_le_add (add_le_add (add_le_add (add_le_add hb1 hb2) hb3) hb4) hb5)
      have hcoeff : (p : ℝ) * (p : ℝ) + 2 * (p : ℝ) * (j : ℝ) * B + 2 * (j : ℝ) +
          2 * (p : ℝ) * (j : ℝ) * B + 4 * (j : ℝ) * (j : ℝ) * B ^ 2 ≤
          (1 + (p : ℝ) + (p : ℝ) * (p : ℝ)) * (1 + 2 * (j : ℝ) + 4 * (j : ℝ) * (j : ℝ)) * (1 + B) ^ 2 := by
        have hdiff : (1 + (p : ℝ) + (p : ℝ) * (p : ℝ)) * (1 + 2 * (j : ℝ) + 4 * (j : ℝ) * (j : ℝ)) * (1 + B) ^ 2 -
            ((p : ℝ) * (p : ℝ) + 2 * (p : ℝ) * (j : ℝ) * B + 2 * (j : ℝ) +
              2 * (p : ℝ) * (j : ℝ) * B + 4 * (j : ℝ) * (j : ℝ) * B ^ 2) =
            (1 + (p : ℝ) + 4 * (j : ℝ) * (j : ℝ) +
              (p : ℝ) * (2 * (j : ℝ) + 4 * (j : ℝ) * (j : ℝ)) +
              (p : ℝ) * (p : ℝ) * (2 * (j : ℝ) + 4 * (j : ℝ) * (j : ℝ))) +
            2 * B * (1 + (p : ℝ) + (p : ℝ) * (p : ℝ) + 2 * (j : ℝ) + 4 * (j : ℝ) * (j : ℝ) +
              (p : ℝ) * 4 * (j : ℝ) * (j : ℝ) +
              (p : ℝ) * (p : ℝ) * (2 * (j : ℝ) + 4 * (j : ℝ) * (j : ℝ))) +
            B ^ 2 * (1 + (p : ℝ) + (p : ℝ) * (p : ℝ) + 2 * (j : ℝ) +
              ((p : ℝ) + (p : ℝ) * (p : ℝ)) * (2 * (j : ℝ) + 4 * (j : ℝ) * (j : ℝ))) := by ring
        have hnn : 0 ≤ (1 + (p : ℝ) + (p : ℝ) * (p : ℝ)) * (1 + 2 * (j : ℝ) + 4 * (j : ℝ) * (j : ℝ)) * (1 + B) ^ 2 -
            ((p : ℝ) * (p : ℝ) + 2 * (p : ℝ) * (j : ℝ) * B + 2 * (j : ℝ) +
              2 * (p : ℝ) * (j : ℝ) * B + 4 * (j : ℝ) * (j : ℝ) * B ^ 2) := by rw [hdiff]; positivity
        linarith
      dsimp only [C]
      calc _ ≤ ((p : ℝ) * (p : ℝ) + 2 * (p : ℝ) * (j : ℝ) * B + 2 * (j : ℝ) +
            2 * (p : ℝ) * (j : ℝ) * B + 4 * (j : ℝ) * (j : ℝ) * B ^ 2) * D0 := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (le_of_lt hD0_pos)
  -- Sum over `j ∈ Finset.range (m / 2 + 1)`!
  choose Cj hCj_nn hCj_bdd using fun j : Fin (m / 2 + 1) => hmono (m - 2 * j.val) j.val
  let coef (j : ℕ) : ℝ :=
    if m - j ≤ D then
      |binomHalf (m - j) * ((Nat.choose (m - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) * ((2 : ℝ) ^ (m - 2 * j))|
    else 0
  let Ctot : ℝ := ∑ j : Fin (m / 2 + 1), coef j.val * Cj j
  refine ⟨Ctot, Finset.sum_nonneg fun j _ => mul_nonneg (by dsimp only [coef]; split_ifs <;> positivity) (hCj_nn j),
    fun a ha u hu => ?_⟩
  have hterm_eq : (fun w => highDegTerm D m a w) =
      fun w => ∑ j : Fin (m / 2 + 1),
        (if m - j.val ≤ D then binomHalf (m - j.val) * ((Nat.choose (m - j.val) j.val : ℕ) : ℝ) *
          ((-1 : ℝ) ^ j.val) * ((2 : ℝ) ^ (m - 2 * j.val)) else 0) *
        ((dot3 a w) ^ (m - 2 * j.val) * (sqNorm3 w) ^ j.val) := by
    ext w; unfold highDegTerm; rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
  have hsm_j : ∀ j : Fin (m / 2 + 1), IsSmoothC2 (fun w => (dot3 a w) ^ (m - 2 * j.val) * (sqNorm3 w) ^ j.val) :=
    fun j => isSmoothC2_mul (isSmoothC2_pow (isSmoothC2_dot3 a) _) (isSmoothC2_pow isSmoothC2_sqNorm3 _)
  have hgrad_sum : ∀ (w : Fin 3 → ℝ) (i : Fin 3),
      grad3D (fun z => highDegTerm D m a z) w i =
      ∑ j : Fin (m / 2 + 1),
        (if m - j.val ≤ D then binomHalf (m - j.val) * ((Nat.choose (m - j.val) j.val : ℕ) : ℝ) *
          ((-1 : ℝ) ^ j.val) * ((2 : ℝ) ^ (m - 2 * j.val)) else 0) *
        grad3D (fun z => (dot3 a z) ^ (m - 2 * j.val) * (sqNorm3 z) ^ j.val) w i := fun w i => by
    rw [hterm_eq]
    have hd := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
      ((hsm_j j).hasDeriv1 w i).const_mul (if m - j.val ≤ D then binomHalf (m - j.val) *
        ((Nat.choose (m - j.val) j.val : ℕ) : ℝ) * ((-1 : ℝ) ^ j.val) * ((2 : ℝ) ^ (m - 2 * j.val)) else 0)
    change deriv (fun s => ∑ j : Fin (m / 2 + 1), _) (w i) = _
    exact hd.deriv
  have hhess_sum : ∀ (i k : Fin 3),
      hess3D (fun z => highDegTerm D m a z) u i k =
      ∑ j : Fin (m / 2 + 1),
        (if m - j.val ≤ D then binomHalf (m - j.val) * ((Nat.choose (m - j.val) j.val : ℕ) : ℝ) *
          ((-1 : ℝ) ^ j.val) * ((2 : ℝ) ^ (m - 2 * j.val)) else 0) *
        hess3D (fun z => (dot3 a z) ^ (m - 2 * j.val) * (sqNorm3 z) ^ j.val) u i k := fun i k => by
    change deriv (fun s => grad3D (fun z => highDegTerm D m a z) (Function.update u k s) i) (u k) = _
    simp_rw [hgrad_sum]
    have hd := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
      ((hsm_j j).hasDeriv2 u i k).const_mul (if m - j.val ≤ D then binomHalf (m - j.val) *
        ((Nat.choose (m - j.val) j.val : ℕ) : ℝ) * ((-1 : ℝ) ^ j.val) * ((2 : ℝ) ^ (m - 2 * j.val)) else 0)
    exact hd.deriv
  have hcoef_abs : ∀ j : Fin (m / 2 + 1),
      |if m - j.val ≤ D then binomHalf (m - j.val) * ((Nat.choose (m - j.val) j.val : ℕ) : ℝ) *
        ((-1 : ℝ) ^ j.val) * ((2 : ℝ) ^ (m - 2 * j.val)) else 0| = coef j.val := fun j => by
    dsimp only [coef]; split_ifs <;> simp
  refine ⟨?_, ?_, ?_⟩
  · rw [congrFun hterm_eq u]
    calc |∑ j : Fin (m / 2 + 1), _|
        ≤ ∑ j : Fin (m / 2 + 1), |_ * _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (m / 2 + 1), coef j.val * Cj j := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, hcoef_abs j]
          exact mul_le_mul_of_nonneg_left (hCj_bdd j a ha u hu).1 (by dsimp only [coef]; split_ifs <;> positivity)
  · intro i; rw [hgrad_sum u i]
    calc |∑ j : Fin (m / 2 + 1), _|
        ≤ ∑ j : Fin (m / 2 + 1), |_ * _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (m / 2 + 1), coef j.val * Cj j := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, hcoef_abs j]
          exact mul_le_mul_of_nonneg_left ((hCj_bdd j a ha u hu).2.1 i) (by dsimp only [coef]; split_ifs <;> positivity)
  · intro i k; rw [hhess_sum i k]
    calc |∑ j : Fin (m / 2 + 1), _|
        ≤ ∑ j : Fin (m / 2 + 1), |_ * _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (m / 2 + 1), coef j.val * Cj j := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, hcoef_abs j]
          exact mul_le_mul_of_nonneg_left ((hCj_bdd j a ha u hu).2.2 i k) (by dsimp only [coef]; split_ifs <;> positivity)

/-! ## Section 4: Critical Points of `leadShellH`, Shell Persistence & Main Theorems -/

private def prod3ToFin3 (v : ℝ × ℝ × ℝ) : Fin 3 → ℝ := ![v.1, v.2.1, v.2.2]

private lemma prod3ToFin3_injective : Function.Injective prod3ToFin3 := by
  intro a b h
  exact Prod.ext (by simpa [prod3ToFin3] using congrFun h 0)
    (Prod.ext (by simpa [prod3ToFin3] using congrFun h 1)
              (by simpa [prod3ToFin3] using congrFun h 2))

private lemma eventually_update_mem_ball {B : ℝ} {u : Fin 3 → ℝ}
    (hu : u ∈ Metric.ball (0 : Fin 3 → ℝ) B) (l : Fin 3) :
    ∀ᶠ s in nhds (u l), Function.update u l s ∈ Metric.ball (0 : Fin 3 → ℝ) B := by
  have hcont : Continuous (fun s : ℝ => Function.update u l s) :=
    continuous_pi fun m => by
      by_cases hml : m = l
      · subst hml; simpa [Function.update] using continuous_id'
      · simpa [Function.update, hml] using continuous_const
  exact hcont.continuousAt.tendsto.eventually (by
    rw [Function.update_eq_self]; exact Metric.isOpen_ball.mem_nhds hu)

/-- Unified indexing of the `(d - 2) * (d - 1)` explicit interior critical points of `leadShellH d`. -/
private noncomputable def intCritPt (d : ℕ) (idx : Fin (d - 2) × Fin (d - 1)) : Fin 3 → ℝ :=
  if Even d then prod3ToFin3 (critPtEven d idx.2 idx.1) else prod3ToFin3 (critPt d idx.1 idx.2)

private lemma intCritPt_injective (d : ℕ) (hd : 3 ≤ d) : Function.Injective (intCritPt d) := by
  intro p q hpq; unfold intCritPt at hpq; split_ifs at hpq
  · have h1 := prod3ToFin3_injective hpq
    have h2 : (p.2, p.1) = (q.2, q.1) := critPtEven_injective d hd h1
    exact Prod.ext (congrArg Prod.snd h2) (congrArg Prod.fst h2)
  · have h1 := prod3ToFin3_injective hpq
    exact critPt_injective d hd h1

private lemma intCritPt_grad_zero (d : ℕ) (hd : 3 ≤ d) (idx : Fin (d - 2) × Fin (d - 1)) (i : Fin 3) :
    grad3D (leadShellH d) (intCritPt d idx) i = 0 := by
  have hg : ∀ p q : ℕ, ∀ u : Fin 3 → ℝ,
      grad3D (fun w => Hpq p q (w 0) (w 1) (w 2)) u =
        ![(gradHpq p q (u 0) (u 1) (u 2)).1, (gradHpq p q (u 0) (u 1) (u 2)).2.1, (gradHpq p q (u 0) (u 1) (u 2)).2.2] := by
    intro p q u; ext m; unfold grad3D; fin_cases m
    · simpa [Function.update] using (hasDerivAt_Hpq_x p q (u 0) (u 1) (u 2)).deriv
    · simpa [Function.update] using (hasDerivAt_Hpq_y p q (u 0) (u 1) (u 2)).deriv
    · simpa [Function.update] using (hasDerivAt_Hpq_z p q (u 0) (u 1) (u 2)).deriv
  unfold leadShellH intCritPt; split_ifs
  · have h := critPtEven_grad_zero d hd idx.2 idx.1
    have hfun : (fun w : Fin 3 → ℝ => HdEven d (w 0) (w 1) (w 2)) = (fun w => Hpq d (d - 1) (w 0) (w 1) (w 2)) := rfl
    rw [hfun, hg d (d - 1)]
    have h0 : prod3ToFin3 (critPtEven d idx.2 idx.1) 0 = (critPtEven d idx.2 idx.1).1 := rfl
    have h1 : prod3ToFin3 (critPtEven d idx.2 idx.1) 1 = (critPtEven d idx.2 idx.1).2.1 := rfl
    have h2 : prod3ToFin3 (critPtEven d idx.2 idx.1) 2 = (critPtEven d idx.2 idx.1).2.2 := rfl
    rw [h0, h1, h2]
    unfold gradHdEven at h
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg (fun v => v.2.1) h
    · exact congrArg (fun v => v.2.2) h
  · have h := critPt_grad_zero d hd idx.1 idx.2
    have hfun : (fun w : Fin 3 → ℝ => Hd d (w 0) (w 1) (w 2)) = (fun w => Hpq (d - 1) d (w 0) (w 1) (w 2)) := rfl
    rw [hfun, hg (d - 1) d]
    have h0 : prod3ToFin3 (critPt d idx.1 idx.2) 0 = (critPt d idx.1 idx.2).1 := rfl
    have h1 : prod3ToFin3 (critPt d idx.1 idx.2) 1 = (critPt d idx.1 idx.2).2.1 := rfl
    have h2 : prod3ToFin3 (critPt d idx.1 idx.2) 2 = (critPt d idx.1 idx.2).2.2 := rfl
    rw [h0, h1, h2]
    unfold gradHd at h
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg (fun v => v.2.1) h
    · exact congrArg (fun v => v.2.2) h

private lemma intCritPt_hess_det_ne_zero (d : ℕ) (hd : 3 ≤ d) (idx : Fin (d - 2) × Fin (d - 1)) :
    Matrix.det (hess3D (leadShellH d) (intCritPt d idx)) ≠ 0 := by
  have hh : ∀ p q : ℕ, 2 ≤ p → 2 ≤ q → ∀ u : Fin 3 → ℝ,
      hess3D (fun w => Hpq p q (w 0) (w 1) (w 2)) u = hessHpq p q (u 0) (u 1) (u 2) := by
    intro p q hp hq u
    have hg : ∀ w : Fin 3 → ℝ,
        grad3D (fun z => Hpq p q (z 0) (z 1) (z 2)) w =
          ![(gradHpq p q (w 0) (w 1) (w 2)).1, (gradHpq p q (w 0) (w 1) (w 2)).2.1, (gradHpq p q (w 0) (w 1) (w 2)).2.2] := by
      intro w; ext m; unfold grad3D; fin_cases m
      · simpa [Function.update] using (hasDerivAt_Hpq_x p q (w 0) (w 1) (w 2)).deriv
      · simpa [Function.update] using (hasDerivAt_Hpq_y p q (w 0) (w 1) (w 2)).deriv
      · simpa [Function.update] using (hasDerivAt_Hpq_z p q (w 0) (w 1) (w 2)).deriv
    ext i k; unfold hess3D; simp only [Matrix.of_apply]; simp_rw [hg]
    fin_cases i <;> fin_cases k
    · simpa [Function.update] using (hasDerivAt_gradHpq_x_x p q hp (u 0) (u 1) (u 2)).deriv
    · simpa [Function.update] using (hasDerivAt_gradHpq_x_y p q hp (u 0) (u 1) (u 2)).deriv
    · simpa [Function.update] using (hasDerivAt_gradHpq_x_z p q (u 0) (u 1) (u 2)).deriv
    · simpa [Function.update] using (hasDerivAt_gradHpq_y_x p q hp (u 0) (u 1) (u 2)).deriv
    · simpa [Function.update] using (hasDerivAt_gradHpq_y_y p q hp hq (u 0) (u 1) (u 2)).deriv
    · simpa [Function.update] using (hasDerivAt_gradHpq_y_z p q hq (u 0) (u 1) (u 2)).deriv
    · simpa [Function.update] using (hasDerivAt_gradHpq_z_x p q (u 0) (u 1) (u 2)).deriv
    · simpa [Function.update] using (hasDerivAt_gradHpq_z_y p q hq (u 0) (u 1) (u 2)).deriv
    · simpa [Function.update] using (hasDerivAt_gradHpq_z_z p q hq (u 0) (u 1) (u 2)).deriv
  unfold leadShellH intCritPt; split_ifs
  · have hfun : (fun w : Fin 3 → ℝ => HdEven d (w 0) (w 1) (w 2)) = (fun w => Hpq d (d - 1) (w 0) (w 1) (w 2)) := rfl
    rw [hfun, hh d (d - 1) (by omega) (by omega)]
    exact critPtEven_hess_det_ne_zero d hd idx.2 idx.1
  · have hfun : (fun w : Fin 3 → ℝ => Hd d (w 0) (w 1) (w 2)) = (fun w => Hpq (d - 1) d (w 0) (w 1) (w 2)) := rfl
    rw [hfun, hh (d - 1) d (by omega) (by omega)]
    exact critPt_hess_det_ne_zero d hd idx.1 idx.2

private lemma intCritPt_ne_zero (d : ℕ) (hd : 3 ≤ d) (idx : Fin (d - 2) × Fin (d - 1)) :
    intCritPt d idx ≠ 0 := by
  intro h0
  have h1 := congrFun h0 1
  unfold intCritPt prod3ToFin3 at h1
  split_ifs at h1
  · exact critYEven_ne_zero d hd idx.2 idx.1 (by simpa [critPtEven] using h1)
  · exact critY_ne_zero d hd idx.1 idx.2 (by simpa [critPt] using h1)

set_option maxHeartbeats 400000 in
/-- **Main End-to-End 3D Coulomb Theorem (Positive Charges on `S²`)**:
    For EVERY `D ≥ 3`, there exist `n(D) = chargeCount D = (⌊D/2⌋ + 1)(D + 1)` points `a_j ∈ S²`
    (`sqNorm3 (a j) = 1`) and **strictly positive** charges `w_j > 0` such that the literal 3D
    Coulomb potential `coulombPotential a w x = ∑_j w_j / ‖x - a_j‖` admits
    `N(D) = critCount D = D(D - 1)(D - 2) / 3` pairwise distinct strictly nondegenerate
    equilibria inside the open unit ball `B³` (`sqNorm3 (pts k) < 1`)! -/
theorem coulomb_positive_s2_equilibria (D : ℕ) (hD : 3 ≤ D) :
    ∃ (a : Fin (chargeCount D) → Fin 3 → ℝ) (w : Fin (chargeCount D) → ℝ)
      (pts : Fin (critCount D) → Fin 3 → ℝ),
      (∀ j, sqNorm3 (a j) = 1) ∧
      Function.Injective a ∧
      (∀ j, 0 < w j) ∧
      Function.Injective pts ∧
      (∀ k, sqNorm3 (pts k) < 1) ∧
      (∀ k, IsNondegenerateCoulombEq a w (pts k)) ∧
      (∀ k, IsIsolatedCoulombEq a w (pts k)) := by
  obtain ⟨η, W_max, hη_pos, hW_max_pos, hrealize⟩ := positive_s2_realize_nestedH D hD
  -- Step 1: For each shell `d ∈ Icc 3 D`, construct local persistence parameters `(B_d, c_lo d, c_hi d, Λ_d)`!
  have hshell : ∀ d ∈ Finset.Icc 3 D,
      ∃ (c_lo c_hi Λ_d : ℝ), 0 < c_lo ∧ c_lo ≤ c_hi ∧ 1 < Λ_d ∧
        ∀ (Λ : ℝ), Λ_d ≤ Λ →
          ∀ (a : Fin (chargeCount D) → Fin 3 → ℝ) (w : Fin (chargeCount D) → ℝ),
            (∀ j, sqNorm3 (a j) = 1) → (∀ j, 0 < w j) → (∑ j, w j ≤ W_max) →
            (∀ x : Fin 3 → ℝ,
              ∑ k ∈ Finset.Icc 1 D, ∑ j : Fin (chargeCount D), w j * solidZonal k (a j) x =
                nestedH D (normScaleWeight D η Λ) (x 0) (x 1) (x 2)) →
            ∃ x : Fin (d - 2) × Fin (d - 1) → Fin 3 → ℝ,
              Function.Injective x ∧
              (∀ idx, sqNorm3 (x idx) < 1) ∧
              (∀ idx, c_lo * (interiorRadius D Λ d) ^ 2 ≤ sqNorm3 (x idx) ∧
                      sqNorm3 (x idx) ≤ c_hi * (interiorRadius D Λ d) ^ 2) ∧
              (∀ idx, IsNondegenerateCoulombEq a w (x idx)) := by
    intro d hd_mem
    have hd3 : 3 ≤ d := (Finset.mem_Icc.mp hd_mem).1
    have hdD : d ≤ D := (Finset.mem_Icc.mp hd_mem).2
    let p : Fin (d - 2) × Fin (d - 1) → Fin 3 → ℝ := intCritPt d
    have hp_inj : Function.Injective p := intCritPt_injective d hd3
    have hsmH : IsSmoothC2 (leadShellH d) := isSmoothC2_leadShellH d hd3
    -- Choose pairwise-disjoint closed balls `closedBall (p idx) (ρ idx)` avoiding `0` with local persistence!
    have hloc : ∀ idx : Fin (d - 2) × Fin (d - 1),
        ∃ (ρ δ : ℝ), 0 < ρ ∧ 0 < δ ∧
          (∀ idx' : Fin (d - 2) × Fin (d - 1), idx' ≠ idx → 3 * ρ ≤ dist (p idx) (p idx')) ∧
          (∀ u ∈ Metric.closedBall (p idx) ρ, sqNorm3 (p idx) / 4 ≤ sqNorm3 u ∧ sqNorm3 u ≤ 4 * sqNorm3 (p idx)) ∧
          (∀ (E : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (JE : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
            (∀ z ∈ Metric.closedBall (p idx) ρ, ∀ i k : Fin 3,
              HasDerivAt (fun s => E (Function.update z k s) i) (JE z i k) (z k)) →
            (∀ i : Fin 3, |E (p idx) i| ≤ δ) →
            (∀ z ∈ Metric.closedBall (p idx) ρ, ∀ i k : Fin 3, |JE z i k| ≤ δ) →
            ∃ u ∈ Metric.closedBall (p idx) ρ,
              (∀ i : Fin 3, grad3D (leadShellH d) u i + E u i = 0) ∧
              Matrix.det (hess3D (leadShellH d) u + JE u) ≠ 0) := by
      intro idx
      have hsq_pos : 0 < sqNorm3 (p idx) := sqNorm3_pos_of_ne_zero (intCritPt_ne_zero d hd3 idx)
      -- Separation radius from other critical points
      have hsep : ∃ r_sep : ℝ, 0 < r_sep ∧ ∀ idx' : Fin (d - 2) × Fin (d - 1), idx' ≠ idx → 3 * r_sep ≤ dist (p idx) (p idx') := by
        let S := Finset.univ.erase idx
        by_cases hS : S.Nonempty
        · let m := S.inf' hS (fun idx' => dist (p idx) (p idx'))
          have hm_pos : 0 < m := by
            rw [Finset.lt_inf'_iff]
            intro idx' hidx'
            exact dist_pos.mpr fun h => (Finset.ne_of_mem_erase hidx') (hp_inj h).symm
          refine ⟨m / 3, by positivity, fun idx' hne => ?_⟩
          have hle : m ≤ dist (p idx) (p idx') := Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
          linarith
        · refine ⟨1, zero_lt_one, fun idx' hne => absurd ⟨idx', Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩⟩ hS⟩
      obtain ⟨r_sep, hr_sep_pos, hr_sep⟩ := hsep
      -- Norm-preservation radius around `p idx`
      have hcont_sq : Continuous sqNorm3 := isSmoothC2_sqNorm3.cont
      have hev_sq : ∀ᶠ u in nhds (p idx), sqNorm3 (p idx) / 4 < sqNorm3 u ∧ sqNorm3 u < 4 * sqNorm3 (p idx) :=
        (hcont_sq.continuousAt.eventually (Ioi_mem_nhds (by linarith))).and
          (hcont_sq.continuousAt.eventually (Iio_mem_nhds (by linarith)))
      rw [Metric.eventually_nhds_iff] at hev_sq
      obtain ⟨r_sq, hr_sq_pos, hr_sq⟩ := hev_sq
      let ρ_max : ℝ := min r_sep (r_sq / 2)
      have hρ_max : 0 < ρ_max := lt_min hr_sep_pos (half_pos hr_sq_pos)
      obtain ⟨ρ, hρ_pos, hρ_le, δ, hδ_pos, hban⟩ := smooth_banach_persistence_local
        (G := grad3D (leadShellH d)) (JG := hess3D (leadShellH d)) (p₀ := p idx) hρ_max
        (intCritPt_grad_zero d hd3 idx) (intCritPt_hess_det_ne_zero d hd3 idx)
        (fun z _ i k => hsmH.hasDeriv2 z i k) (fun i k => (hsmH.cont2 i k).continuousAt)
      refine ⟨ρ, δ, hρ_pos, hδ_pos, ?_, ?_, hban⟩
      · intro idx' hne
        have h1 : ρ ≤ r_sep := le_trans hρ_le (min_le_left _ _)
        linarith [hr_sep idx' hne]
      · intro u hu
        have hdist : dist u (p idx) < r_sq :=
          lt_of_le_of_lt (Metric.mem_closedBall.mp hu)
            (lt_of_le_of_lt (le_trans hρ_le (min_le_right _ _)) (half_lt_self hr_sq_pos))
        exact ⟨le_of_lt (hr_sq hdist).1, le_of_lt (hr_sq hdist).2⟩
    choose ρ δ hρ_pos hδ_pos hρ_sep hρ_norm hpers using hloc
    have hnonemp : (Finset.univ : Finset (Fin (d - 2) × Fin (d - 1))).Nonempty :=
      ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
    let B : ℝ := 1 + Finset.univ.sup' hnonemp (fun idx => ‖p idx‖ + ρ idx)
    have hB_pos : 0 < B := by
      have h0 := hnonemp.choose_spec
      have hle : 0 ≤ ‖p hnonemp.choose‖ + ρ hnonemp.choose := add_nonneg (norm_nonneg _) (le_of_lt (hρ_pos _))
      have hsup := Finset.le_sup' (f := fun idx => ‖p idx‖ + ρ idx) h0
      dsimp only [B]; linarith
    have hball_open : ∀ idx, Metric.closedBall (p idx) (ρ idx) ⊆ Metric.ball (0 : Fin 3 → ℝ) B := by
      intro idx u hu
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : ‖u - p idx‖ ≤ ρ idx := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hu
      have h2 : ‖u‖ ≤ ‖p idx‖ + ρ idx := by
        have := norm_add_le (u - p idx) (p idx); rw [sub_add_cancel] at this; linarith
      have hsup : ‖p idx‖ + ρ idx ≤ Finset.univ.sup' hnonemp (fun j => ‖p j‖ + ρ j) :=
        Finset.le_sup' (f := fun j => ‖p j‖ + ρ j) (Finset.mem_univ idx)
      dsimp only [B]; linarith
    have hball_sub : ∀ idx, Metric.closedBall (p idx) (ρ idx) ⊆ Metric.closedBall (0 : Fin 3 → ℝ) B :=
      fun idx _ hu => Metric.ball_subset_closedBall (hball_open idx hu)
    let c_lo : ℝ := Finset.univ.inf' hnonemp (fun idx => sqNorm3 (p idx) / 4)
    let c_hi : ℝ := Finset.univ.sup' hnonemp (fun idx => 4 * sqNorm3 (p idx))
    have hc_lo_pos : 0 < c_lo := by
      rw [Finset.lt_inf'_iff]; intro idx _
      have := sqNorm3_pos_of_ne_zero (intCritPt_ne_zero d hd3 idx); linarith
    have hc_lo_le_hi : c_lo ≤ c_hi := by
      have idx0 := hnonemp.choose
      have h1 : c_lo ≤ sqNorm3 (p idx0) / 4 := Finset.inf'_le _ (Finset.mem_univ idx0)
      have h2 : 4 * sqNorm3 (p idx0) ≤ c_hi := Finset.le_sup' (f := fun idx => 4 * sqNorm3 (p idx)) (Finset.mem_univ idx0)
      have h3 : 0 ≤ sqNorm3 (p idx0) := sqNorm3_nonneg _
      linarith
    let δ_min : ℝ := Finset.univ.inf' hnonemp δ
    have hδ_min_pos : 0 < δ_min := by rw [Finset.lt_inf'_iff]; intro idx _; exact hδ_pos idx
    -- Uniform `C²` bounds on off-scale `planeTerm k` (`2 ≤ k ≤ D`), `highDegTerm D m` (`D+1 ≤ m ≤ 2D`), and `kernelRem3D D`!
    choose C_pl hC_pl_nn hC_pl_bdd using fun k : Fin (D + 1) =>
      isSmoothC2_bound_on_box (isSmoothC2_planeTerm k.val) B
    let M_pl : ℝ := ∑ k : Fin (D + 1), C_pl k
    have hM_pl_nn : 0 ≤ M_pl := Finset.sum_nonneg fun k _ => hC_pl_nn k
    choose C_hd hC_hd_nn hC_hd_bdd using fun m : Fin (2 * D + 1) =>
      highDegTerm_uniform_c2_bound D m.val B (le_of_lt hB_pos)
    let M_hd : ℝ := ∑ m : Fin (2 * D + 1), C_hd m
    have hM_hd_nn : 0 ≤ M_hd := Finset.sum_nonneg fun m _ => hC_hd_nn m
    let C_rem : ℝ := 200 * ((D : ℝ) + 1) ^ 2 * (8 * B + 1) ^ D
    have hC_rem_pos : 0 < C_rem := by dsimp only [C_rem]; positivity
    let C_tot : ℝ := M_pl + W_max * η⁻¹ * (M_hd + C_rem)
    have hC_tot_pos : 0 < C_tot := by
      have : 0 < W_max * η⁻¹ * C_rem := by positivity
      dsimp only [C_tot]; nlinarith [hM_pl_nn, hM_hd_nn, mul_nonneg (le_of_lt hW_max_pos) (inv_nonneg.mpr (le_of_lt hη_pos))]
    -- Choose `Λ_d > 1` so:
    -- 1. `r_d * (3 * B + 1) ≤ 1 / 6` (ensures `|kernelArg (a j) (r_d • u)| ≤ 1 / 2` and `sqNorm3 (r_d • u) < 1`),
    -- 2. `C_tot / Λ ^ 2 ≤ δ_min`!
    let Λ_d : ℝ := max (max 2 (6 * (3 * B + 1))) (Real.sqrt (C_tot / δ_min) + 1)
    have hΛ_d_gt1 : 1 < Λ_d := by
      have : (2 : ℝ) ≤ Λ_d := le_trans (le_max_left _ _) (le_max_left _ _)
      linarith
    refine ⟨c_lo, c_hi, Λ_d, hc_lo_pos, hc_lo_le_hi, hΛ_d_gt1, fun Λ hΛ a w ha_S2 hw_pos hw_sum hmatch => ?_⟩
    have hΛ_gt1 : 1 < Λ := lt_of_lt_of_le hΛ_d_gt1 hΛ
    have hΛ_pos : 0 < Λ := by linarith
    have hΛ_ge_6 : 6 * (3 * B + 1) ≤ Λ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hΛ
    have hC_div_le : C_tot / Λ ^ 2 ≤ δ_min := by
      have hsq : Real.sqrt (C_tot / δ_min) < Λ := by
        have := le_trans (le_max_right _ _) hΛ; linarith
      have hlt : C_tot / δ_min < Λ ^ 2 := by
        rw [← Real.sq_sqrt (div_nonneg (le_of_lt hC_tot_pos) (le_of_lt hδ_min_pos))]
        exact sq_lt_sq' (by linarith [Real.sqrt_nonneg (C_tot / δ_min)]) hsq
      rw [div_le_iff₀ (sq_pos_of_pos hΛ_pos)]
      have hmul := (div_lt_iff₀ hδ_min_pos).mp hlt
      linarith
    let R : ℝ := interiorRadius D Λ d
    have hR_pos : 0 < R := interiorRadius_pos D hΛ_pos d
    have hR_le_invΛ : R ≤ Λ⁻¹ := by
      dsimp only [R]; unfold interiorRadius
      apply inv_anti₀ hΛ_pos
      calc Λ = Λ ^ 1 := (pow_one Λ).symm
        _ ≤ Λ ^ (2 * D + 3 - 2 * d) := pow_le_pow_right₀ (le_of_lt hΛ_gt1) (by omega)
    have hR_le_1 : R ≤ 1 := le_trans hR_le_invΛ (inv_le_one_of_one_le₀ (le_of_lt hΛ_gt1))
    have hRB_small : R * (3 * B + 1) ≤ 1 / 6 := by
      calc R * (3 * B + 1) ≤ Λ⁻¹ * (3 * B + 1) := mul_le_mul_of_nonneg_right hR_le_invΛ (by positivity)
        _ = (3 * B + 1) / Λ := by rw [div_eq_inv_mul]
        _ ≤ (3 * B + 1) / (6 * (3 * B + 1)) := div_le_div_of_nonneg_left (by positivity) (by positivity) hΛ_ge_6
        _ = 1 / 6 := by
            have hne : 3 * B + 1 ≠ 0 := by positivity
            field_simp [hne]
    have hRB : R * B ≤ 1 / 18 := by linarith
    have hdom : ∀ u ∈ Metric.closedBall (0 : Fin 3 → ℝ) B,
        sqNorm3 (R • u) < 1 ∧ (∀ j, R • u ≠ a j) ∧ ∀ j, |kernelArg (a j) (R • u)| ≤ 1 / 2 := by
      intro u hu
      have hu_norm : ‖u‖ ≤ B := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
      have hsq_u : sqNorm3 u ≤ 3 * B ^ 2 := by
        unfold sqNorm3
        have hm : ∀ m : Fin 3, u m ^ 2 ≤ B ^ 2 := fun m => by
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (u m)]) (le_trans (norm_le_pi_norm u m) hu_norm)
        linarith [hm 0, hm 1, hm 2]
      have hsq_Ru' : sqNorm3 (R • u) ≤ 3 * (R * B) ^ 2 := by
        have h1 : sqNorm3 (R • u) = R ^ 2 * sqNorm3 u := by
          unfold sqNorm3; simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [h1, mul_pow, show 3 * (R ^ 2 * B ^ 2) = R ^ 2 * (3 * B ^ 2) by ring]
        exact mul_le_mul_of_nonneg_left hsq_u (sq_nonneg R)
      have hRB_sq : (R * B) ^ 2 ≤ (1 / 18 : ℝ) ^ 2 :=
        sq_le_sq' (by linarith [mul_nonneg (le_of_lt hR_pos) (le_of_lt hB_pos)]) hRB
      have hsq_Ru : sqNorm3 (R • u) < 1 := by linarith
      refine ⟨hsq_Ru, fun j heq => by have := ha_S2 j; rw [← heq] at this; linarith, fun j => ?_⟩
      unfold kernelArg
      have hdot : |dot3 (R • u) (a j)| ≤ 3 * (R * B) := by
        unfold dot3; simp only [Pi.smul_apply, smul_eq_mul]
        have hterm : ∀ m : Fin 3, |R * u m * a j m| ≤ R * B := fun m => by
          rw [abs_mul, abs_mul, abs_of_pos hR_pos, mul_assoc]
          have hm1 : |u m| ≤ B := le_trans (norm_le_pi_norm u m) hu_norm
          have hm2 : |a j m| ≤ 1 := abs_coord_le_one_of_sqNorm3_eq_one (ha_S2 j) m
          have hprod : |u m| * |a j m| ≤ B := by
            calc |u m| * |a j m| ≤ B * 1 := mul_le_mul hm1 hm2 (abs_nonneg _) (le_of_lt hB_pos)
              _ = B := mul_one B
          exact mul_le_mul_of_nonneg_left hprod (le_of_lt hR_pos)
        linarith [abs_add_le (R * u 0 * a j 0 + R * u 1 * a j 1) (R * u 2 * a j 2),
          abs_add_le (R * u 0 * a j 0) (R * u 1 * a j 1), hterm 0, hterm 1, hterm 2]
      calc |2 * dot3 (R • u) (a j) - sqNorm3 (R • u)|
          ≤ |2 * dot3 (R • u) (a j)| + |sqNorm3 (R • u)| := abs_sub _ _
        _ = 2 * |dot3 (R • u) (a j)| + sqNorm3 (R • u) := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sqNorm3_nonneg _)]
        _ ≤ 6 * (R * B) + 3 * (R * B) ^ 2 := by linarith
        _ ≤ 1 / 2 := by linarith
    -- Define rescaled Coulomb potential `V_resc u := (coulombPotential a w (R • u) - ∑ w j) / amp`!
    let amp : ℝ := normScaleWeight D η Λ (d - 1) * R ^ (d - 1)
    have hamp_pos : 0 < amp := mul_pos (normScaleWeight_pos D hη_pos hΛ_pos (d - 1)) (pow_pos hR_pos _)
    let V_resc (u : Fin 3 → ℝ) : ℝ := (coulombPotential a w (R • u) - ∑ j : Fin (chargeCount D), w j) / amp
    let E_pot (u : Fin 3 → ℝ) : ℝ := V_resc u - leadShellH d u
    -- Exact decomposition of `E_pot u = E_off u + E_hd u + E_rem u`!
    let E_off (u : Fin 3 → ℝ) : ℝ :=
      (∑ k ∈ Finset.Icc 2 (d - 2), (normScaleWeight D η Λ k * R ^ k / amp) * planeTerm k (u 0) (u 1) (u 2)) +
      (∑ k ∈ Finset.Icc (d + 1) D, (normScaleWeight D η Λ k * R ^ k / amp) * planeTerm k (u 0) (u 1) (u 2))
    let E_hd (u : Fin 3 → ℝ) : ℝ :=
      amp⁻¹ * ∑ j : Fin (chargeCount D), w j * ∑ m ∈ Finset.Icc (D + 1) (2 * D), R ^ m * highDegTerm D m (a j) u
    let E_rem (u : Fin 3 → ℝ) : ℝ :=
      amp⁻¹ * ∑ j : Fin (chargeCount D), w j * kernelRem3D D (a j) (R • u)
    have hE_decomp : ∀ u ∈ Metric.closedBall (0 : Fin 3 → ℝ) B,
        E_pot u = E_off u + E_hd u + E_rem u := by
      intro u hu
      have hdom_u := hdom u hu
      -- For each `j`, `coulombKernel (a j) (R • u) = 1 + ∑_{k=1}^D solidZonal k (a j) (R • u) + highDegTail + kernelRem3D`!
      have hkern : ∀ j : Fin (chargeCount D),
          coulombKernel (a j) (R • u) - 1 =
            (∑ k ∈ Finset.Icc 1 D, solidZonal k (a j) (R • u)) +
            (∑ m ∈ Finset.Icc (D + 1) (2 * D), R ^ m * highDegTerm D m (a j) u) +
            kernelRem3D D (a j) (R • u) := fun j => by
        have hka_lt1 : 2 * dot3 (R • u) (a j) - sqNorm3 (R • u) < 1 := by
          have := (abs_le.mp (hdom_u.2.2 j)).2
          unfold kernelArg at this; linarith
        have hk1 : coulombKernel (a j) (R • u) = invSqrtPoly D (kernelArg (a j) (R • u)) + kernelRem3D D (a j) (R • u) := by
          unfold kernelRem3D invSqrtRem
          rw [coulombKernel_eq_rpow (ha_S2 j) hka_lt1]
          unfold kernelArg; ring
        rw [invSqrtPoly_eq_solidZonal_add_tail D (ha_S2 j) (R • u)] at hk1
        have hsplit0 : ∑ k ∈ Finset.range (D + 1), solidZonal k (a j) (R • u) =
            1 + ∑ k ∈ Finset.Icc 1 D, solidZonal k (a j) (R • u) := by
          have h0 : Finset.range (D + 1) = insert 0 (Finset.Icc 1 D) := by
            ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [h0, Finset.sum_insert (by simp), solidZonal_zero]
        have hhd : highDegTail D (a j) (R • u) =
            ∑ m ∈ Finset.Icc (D + 1) (2 * D), R ^ m * highDegTerm D m (a j) u := by
          unfold highDegTail; apply Finset.sum_congr rfl; intro m _; exact highDegTerm_homog_x D m (a j) u R
        rw [hsplit0, hhd] at hk1; linarith
      have hV_sub : coulombPotential a w (R • u) - ∑ j, w j =
          nestedH D (normScaleWeight D η Λ) (R * u 0) (R * u 1) (R * u 2) +
          (∑ j, w j * ∑ m ∈ Finset.Icc (D + 1) (2 * D), R ^ m * highDegTerm D m (a j) u) +
          (∑ j, w j * kernelRem3D D (a j) (R • u)) := by
        unfold coulombPotential
        rw [← Finset.sum_sub_distrib]
        have hterm : ∀ j : Fin (chargeCount D), w j * coulombKernel (a j) (R • u) - w j =
            w j * (∑ k ∈ Finset.Icc 1 D, solidZonal k (a j) (R • u)) +
            w j * (∑ m ∈ Finset.Icc (D + 1) (2 * D), R ^ m * highDegTerm D m (a j) u) +
            w j * kernelRem3D D (a j) (R • u) := fun j => by
          have := hkern j; linear_combination w j * this
        simp_rw [hterm, Finset.sum_add_distrib]
        congr 2
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        simpa [Pi.smul_apply, smul_eq_mul] using hmatch (R • u)
      have hresc := nestedH_rescale D d hd3 hdD (normScaleWeight D η Λ)
        (ne_of_gt (normScaleWeight_pos D hη_pos hΛ_pos (d - 1)))
        (ne_of_gt (normScaleWeight_pos D hη_pos hΛ_pos d)) (u 0) (u 1) (u 2)
      dsimp only at hresc
      rw [interiorRadius_eq_ratio D d hd3 hdD hη_pos hΛ_pos] at hresc
      dsimp only [E_pot, V_resc, E_off, E_hd, E_rem]
      rw [hV_sub, add_div, add_div]
      change nestedH D (normScaleWeight D η Λ) (R * u 0) (R * u 1) (R * u 2) / amp + _ + _ - leadShellH d u = _
      have hlead_eq : nestedH D (normScaleWeight D η Λ) (R * u 0) (R * u 1) (R * u 2) / amp =
          leadShellH d u + E_off u := by
        unfold leadShellH; dsimp only [amp, E_off, R]; rw [hresc]; ring
      rw [hlead_eq, div_eq_inv_mul, div_eq_inv_mul]; ring
    -- Uniform `C¹`/`C²` bounds on `E_off`, `E_hd`, `E_rem` on `closedBall 0 B`!
    have hE_off_sm : IsSmoothC2 E_off := by
      apply isSmoothC2_add <;> (apply isSmoothC2_sum; intro k _; exact isSmoothC2_const_mul _ (isSmoothC2_planeTerm k))
    have hE_hd_sm : IsSmoothC2 E_hd := by
      apply isSmoothC2_const_mul; apply isSmoothC2_sum; intro j _
      apply isSmoothC2_const_mul; apply isSmoothC2_sum; intro m _
      exact isSmoothC2_const_mul _ (isSmoothC2_highDegTerm D m (a j))
    have hE_off_bdd : ∀ u ∈ Metric.closedBall (0 : Fin 3 → ℝ) B,
        (∀ i : Fin 3, |grad3D E_off u i| ≤ M_pl / Λ ^ 2) ∧
        (∀ i k : Fin 3, |hess3D E_off u i k| ≤ M_pl / Λ ^ 2) := by
      intro u hu
      -- Bound gradient and Hessian term-by-term using `offscale_ratio_le` and `hC_pl_bdd`!
      have hsum_part : ∀ (S : Finset ℕ), (∀ k ∈ S, 2 ≤ k ∧ k ≤ D ∧ k ≠ d - 1 ∧ k ≠ d) →
          (∀ i : Fin 3, |grad3D (fun w => ∑ k ∈ S, (normScaleWeight D η Λ k * R ^ k / amp) * planeTerm k (w 0) (w 1) (w 2)) u i| ≤
            (∑ k ∈ S, if h : k ≤ D then C_pl ⟨k, by omega⟩ else 0) / Λ ^ 2) ∧
          (∀ i l : Fin 3, |hess3D (fun w => ∑ k ∈ S, (normScaleWeight D η Λ k * R ^ k / amp) * planeTerm k (w 0) (w 1) (w 2)) u i l| ≤
            (∑ k ∈ S, if h : k ≤ D then C_pl ⟨k, by omega⟩ else 0) / Λ ^ 2) := by
        intro S hS
        have hgrad_S : ∀ (z0 : Fin 3 → ℝ) (i : Fin 3),
            grad3D (fun z => ∑ k ∈ S, (normScaleWeight D η Λ k * R ^ k / amp) * planeTerm k (z 0) (z 1) (z 2)) z0 i =
            ∑ k ∈ S, (normScaleWeight D η Λ k * R ^ k / amp) *
              grad3D (fun z => planeTerm k (z 0) (z 1) (z 2)) z0 i := fun z0 i => by
          have hd := HasDerivAt.fun_sum fun k (_ : k ∈ S) =>
            ((isSmoothC2_planeTerm k).hasDeriv1 z0 i).const_mul (normScaleWeight D η Λ k * R ^ k / amp)
          change deriv (fun s => ∑ k ∈ S, _) (z0 i) = _
          exact hd.deriv
        have hhess_S : ∀ i l : Fin 3,
            hess3D (fun z => ∑ k ∈ S, (normScaleWeight D η Λ k * R ^ k / amp) * planeTerm k (z 0) (z 1) (z 2)) u i l =
            ∑ k ∈ S, (normScaleWeight D η Λ k * R ^ k / amp) *
              hess3D (fun z => planeTerm k (z 0) (z 1) (z 2)) u i l := fun i l => by
          change deriv (fun s => grad3D _ (Function.update u l s) i) (u l) = _
          simp_rw [hgrad_S]
          have hd := HasDerivAt.fun_sum fun k (_ : k ∈ S) =>
            ((isSmoothC2_planeTerm k).hasDeriv2 u i l).const_mul (normScaleWeight D η Λ k * R ^ k / amp)
          exact hd.deriv
        refine ⟨fun i => ?_, fun i l => ?_⟩
        · rw [hgrad_S u i, Finset.sum_div]
          calc |∑ k ∈ S, _| ≤ ∑ k ∈ S, |_ * _| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k ∈ S, (if h : k ≤ D then C_pl ⟨k, by omega⟩ else 0) / Λ ^ 2 := Finset.sum_le_sum fun k hk => by
                obtain ⟨hk2, hkD, hne1, hne2⟩ := hS k hk
                simp only [hkD, ↓reduceDIte]
                have hrat_pos : 0 ≤ normScaleWeight D η Λ k * R ^ k / amp := by
                  dsimp only [amp]; exact div_nonneg (mul_nonneg (le_of_lt (normScaleWeight_pos D hη_pos hΛ_pos k)) (pow_nonneg (le_of_lt hR_pos) k)) (le_of_lt hamp_pos)
                have hrat_le : normScaleWeight D η Λ k * R ^ k / amp ≤ Λ⁻¹ ^ 2 :=
                  offscale_ratio_le D d k hd3 hdD hk2 hkD hne1 hne2 hη_pos hΛ_gt1
                rw [abs_mul, abs_of_nonneg hrat_pos, show C_pl ⟨k, by omega⟩ / Λ ^ 2 = Λ⁻¹ ^ 2 * C_pl ⟨k, by omega⟩ by rw [inv_pow]; ring]
                exact mul_le_mul hrat_le ((hC_pl_bdd ⟨k, by omega⟩ u hu).2.1 i) (abs_nonneg _) (by positivity)
        · rw [hhess_S i l, Finset.sum_div]
          calc |∑ k ∈ S, _| ≤ ∑ k ∈ S, |_ * _| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k ∈ S, (if h : k ≤ D then C_pl ⟨k, by omega⟩ else 0) / Λ ^ 2 := Finset.sum_le_sum fun k hk => by
                obtain ⟨hk2, hkD, hne1, hne2⟩ := hS k hk
                simp only [hkD, ↓reduceDIte]
                have hrat_pos : 0 ≤ normScaleWeight D η Λ k * R ^ k / amp := by
                  dsimp only [amp]; exact div_nonneg (mul_nonneg (le_of_lt (normScaleWeight_pos D hη_pos hΛ_pos k)) (pow_nonneg (le_of_lt hR_pos) k)) (le_of_lt hamp_pos)
                have hrat_le : normScaleWeight D η Λ k * R ^ k / amp ≤ Λ⁻¹ ^ 2 :=
                  offscale_ratio_le D d k hd3 hdD hk2 hkD hne1 hne2 hη_pos hΛ_gt1
                rw [abs_mul, abs_of_nonneg hrat_pos, show C_pl ⟨k, by omega⟩ / Λ ^ 2 = Λ⁻¹ ^ 2 * C_pl ⟨k, by omega⟩ by rw [inv_pow]; ring]
                exact mul_le_mul hrat_le ((hC_pl_bdd ⟨k, by omega⟩ u hu).2.2 i l) (abs_nonneg _) (by positivity)
      have hS1 := hsum_part (Finset.Icc 2 (d - 2)) (fun k hk => by rw [Finset.mem_Icc] at hk; omega)
      have hS2 := hsum_part (Finset.Icc (d + 1) D) (fun k hk => by rw [Finset.mem_Icc] at hk; omega)
      have hsum_le_M : (∑ k ∈ Finset.Icc 2 (d - 2), if h : k ≤ D then C_pl ⟨k, by omega⟩ else 0) +
          (∑ k ∈ Finset.Icc (d + 1) D, if h : k ≤ D then C_pl ⟨k, by omega⟩ else 0) ≤ M_pl := by
        have hdisj : Disjoint (Finset.Icc 2 (d - 2)) (Finset.Icc (d + 1) D) := by
          rw [Finset.disjoint_left]; intro k h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
        rw [← Finset.sum_union hdisj]
        have hsub : Finset.Icc 2 (d - 2) ∪ Finset.Icc (d + 1) D ⊆ Finset.range (D + 1) := by
          intro k hk; rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
        calc ∑ k ∈ Finset.Icc 2 (d - 2) ∪ Finset.Icc (d + 1) D, (if h : k ≤ D then C_pl ⟨k, by omega⟩ else 0)
            ≤ ∑ k ∈ Finset.range (D + 1), (if h : k ≤ D then C_pl ⟨k, by omega⟩ else 0) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by split_ifs <;> [exact hC_pl_nn _; exact le_rfl]
          _ = M_pl := by
              dsimp only [M_pl]; rw [← Fin.sum_univ_eq_sum_range]
              apply Finset.sum_congr rfl; intro k _; simp [Nat.le_of_lt_succ k.isLt]
      have hE1_sm : IsSmoothC2 (fun w => ∑ k ∈ Finset.Icc 2 (d - 2), (normScaleWeight D η Λ k * R ^ k / amp) * planeTerm k (w 0) (w 1) (w 2)) :=
        isSmoothC2_sum _ _ fun k _ => isSmoothC2_const_mul _ (isSmoothC2_planeTerm k)
      have hE2_sm : IsSmoothC2 (fun w => ∑ k ∈ Finset.Icc (d + 1) D, (normScaleWeight D η Λ k * R ^ k / amp) * planeTerm k (w 0) (w 1) (w 2)) :=
        isSmoothC2_sum _ _ fun k _ => isSmoothC2_const_mul _ (isSmoothC2_planeTerm k)
      refine ⟨fun i => ?_, fun i l => ?_⟩
      · have hg_add : grad3D E_off u i =
            grad3D (fun w => ∑ k ∈ Finset.Icc 2 (d - 2), (normScaleWeight D η Λ k * R ^ k / amp) * planeTerm k (w 0) (w 1) (w 2)) u i +
            grad3D (fun w => ∑ k ∈ Finset.Icc (d + 1) D, (normScaleWeight D η Λ k * R ^ k / amp) * planeTerm k (w 0) (w 1) (w 2)) u i :=
          ((hE1_sm.hasDeriv1 u i).add (hE2_sm.hasDeriv1 u i)).deriv
        rw [hg_add]
        calc |_+_| ≤ |_| + |_| := abs_add_le _ _
          _ ≤ _ / Λ ^ 2 + _ / Λ ^ 2 := add_le_add (hS1.1 i) (hS2.1 i)
          _ = (_ + _) / Λ ^ 2 := (add_div _ _ _).symm
          _ ≤ M_pl / Λ ^ 2 := div_le_div_of_nonneg_right hsum_le_M (sq_nonneg Λ)
      · have hh_add : hess3D E_off u i l =
            hess3D (fun w => ∑ k ∈ Finset.Icc 2 (d - 2), (normScaleWeight D η Λ k * R ^ k / amp) * planeTerm k (w 0) (w 1) (w 2)) u i l +
            hess3D (fun w => ∑ k ∈ Finset.Icc (d + 1) D, (normScaleWeight D η Λ k * R ^ k / amp) * planeTerm k (w 0) (w 1) (w 2)) u i l := by
          have hg_all : ∀ w, grad3D E_off w i =
              grad3D (fun z => ∑ k ∈ Finset.Icc 2 (d - 2), (normScaleWeight D η Λ k * R ^ k / amp) * planeTerm k (z 0) (z 1) (z 2)) w i +
              grad3D (fun z => ∑ k ∈ Finset.Icc (d + 1) D, (normScaleWeight D η Λ k * R ^ k / amp) * planeTerm k (z 0) (z 1) (z 2)) w i :=
            fun w => ((hE1_sm.hasDeriv1 w i).add (hE2_sm.hasDeriv1 w i)).deriv
          change deriv (fun s => grad3D E_off (Function.update u l s) i) (u l) = _
          simp_rw [hg_all]
          exact ((hE1_sm.hasDeriv2 u i l).add (hE2_sm.hasDeriv2 u i l)).deriv
        rw [hh_add]
        calc |_+_| ≤ |_| + |_| := abs_add_le _ _
          _ ≤ _ / Λ ^ 2 + _ / Λ ^ 2 := add_le_add (hS1.2 i l) (hS2.2 i l)
          _ = (_ + _) / Λ ^ 2 := (add_div _ _ _).symm
          _ ≤ M_pl / Λ ^ 2 := div_le_div_of_nonneg_right hsum_le_M (sq_nonneg Λ)
    -- Uniform `C¹`/`C²` bounds on `E_hd` (`≤ W_max * η⁻¹ * M_hd / Λ ^ 2`)!
    have htail_le : R ^ (D + 1) / amp ≤ η⁻¹ / Λ ^ 2 := by
      have h1 := tail_scale_suppression D d hd3 hdD hη_pos hΛ_gt1
      have h2 : Λ⁻¹ ^ 3 ≤ Λ⁻¹ ^ 2 := by
        rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) (inv_le_one_of_one_le₀ (le_of_lt hΛ_gt1))
      calc R ^ (D + 1) / amp ≤ η⁻¹ * Λ⁻¹ ^ 3 := h1
        _ ≤ η⁻¹ * Λ⁻¹ ^ 2 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (le_of_lt hη_pos))
        _ = η⁻¹ / Λ ^ 2 := by rw [inv_pow, div_eq_mul_inv]
    have hE_hd_bdd : ∀ u ∈ Metric.closedBall (0 : Fin 3 → ℝ) B,
        (∀ i : Fin 3, |grad3D E_hd u i| ≤ W_max * η⁻¹ * M_hd / Λ ^ 2) ∧
        (∀ i l : Fin 3, |hess3D E_hd u i l| ≤ W_max * η⁻¹ * M_hd / Λ ^ 2) := by
      intro u hu
      have hgrad_hd : ∀ (w_pt : Fin 3 → ℝ) (i : Fin 3),
          grad3D E_hd w_pt i = amp⁻¹ * ∑ j : Fin (chargeCount D), w j *
            ∑ m ∈ Finset.Icc (D + 1) (2 * D), R ^ m * grad3D (fun z => highDegTerm D m (a j) z) w_pt i := by
        intro w_pt i
        have h1 : ∀ j : Fin (chargeCount D),
            HasDerivAt (fun s => w j * ∑ m ∈ Finset.Icc (D + 1) (2 * D), R ^ m * highDegTerm D m (a j) (Function.update w_pt i s))
              (w j * ∑ m ∈ Finset.Icc (D + 1) (2 * D), R ^ m * grad3D (fun z => highDegTerm D m (a j) z) w_pt i) (w_pt i) := fun j => by
          have hs := HasDerivAt.fun_sum fun m (_ : m ∈ Finset.Icc (D + 1) (2 * D)) =>
            ((isSmoothC2_highDegTerm D m (a j)).hasDeriv1 w_pt i).const_mul (R ^ m)
          exact hs.const_mul (w j)
        have htot := (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => h1 j).const_mul amp⁻¹
        change deriv (fun s => amp⁻¹ * ∑ j : Fin (chargeCount D), _) (w_pt i) = _
        exact htot.deriv
      have hhess_hd : ∀ i l : Fin 3,
          hess3D E_hd u i l = amp⁻¹ * ∑ j : Fin (chargeCount D), w j *
            ∑ m ∈ Finset.Icc (D + 1) (2 * D), R ^ m * hess3D (fun z => highDegTerm D m (a j) z) u i l := by
        intro i l
        change deriv (fun s => grad3D E_hd (Function.update u l s) i) (u l) = _
        simp_rw [hgrad_hd]
        have h1 : ∀ j : Fin (chargeCount D),
            HasDerivAt (fun s => w j * ∑ m ∈ Finset.Icc (D + 1) (2 * D), R ^ m * grad3D (fun z => highDegTerm D m (a j) z) (Function.update u l s) i)
              (w j * ∑ m ∈ Finset.Icc (D + 1) (2 * D), R ^ m * hess3D (fun z => highDegTerm D m (a j) z) u i l) (u l) := fun j => by
          have hs := HasDerivAt.fun_sum fun m (_ : m ∈ Finset.Icc (D + 1) (2 * D)) =>
            ((isSmoothC2_highDegTerm D m (a j)).hasDeriv2 u i l).const_mul (R ^ m)
          exact hs.const_mul (w j)
        have htot := (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => h1 j).const_mul amp⁻¹
        exact htot.deriv
      have hinner_le : ∀ (f : Fin (chargeCount D) → ℕ → ℝ),
          (∀ j, ∀ m ∈ Finset.Icc (D + 1) (2 * D), |f j m| ≤ if h : m < 2 * D + 1 then C_hd ⟨m, h⟩ else 0) →
          |amp⁻¹ * ∑ j : Fin (chargeCount D), w j * ∑ m ∈ Finset.Icc (D + 1) (2 * D), R ^ m * f j m| ≤
            W_max * η⁻¹ * M_hd / Λ ^ 2 := by
        intro f hf
        have hm_sum : ∀ j : Fin (chargeCount D),
            |∑ m ∈ Finset.Icc (D + 1) (2 * D), R ^ m * f j m| ≤ R ^ (D + 1) * M_hd := fun j => by
          calc |∑ m ∈ Finset.Icc (D + 1) (2 * D), R ^ m * f j m|
              ≤ ∑ m ∈ Finset.Icc (D + 1) (2 * D), |R ^ m * f j m| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ m ∈ Finset.Icc (D + 1) (2 * D), R ^ (D + 1) * (if h : m < 2 * D + 1 then C_hd ⟨m, h⟩ else 0) :=
                Finset.sum_le_sum fun m hm => by
                  have hm_r := Finset.mem_Icc.mp hm
                  rw [abs_mul, abs_of_pos (pow_pos hR_pos m)]
                  have hR_le : R ^ m ≤ R ^ (D + 1) := pow_le_pow_of_le_one (le_of_lt hR_pos) hR_le_1 hm_r.1
                  exact mul_le_mul hR_le (hf j m hm) (abs_nonneg _) (pow_nonneg (le_of_lt hR_pos) _)
            _ = R ^ (D + 1) * ∑ m ∈ Finset.Icc (D + 1) (2 * D), (if h : m < 2 * D + 1 then C_hd ⟨m, h⟩ else 0) := by
                rw [← Finset.mul_sum]
            _ ≤ R ^ (D + 1) * M_hd := mul_le_mul_of_nonneg_left (by
                have hsub : Finset.Icc (D + 1) (2 * D) ⊆ Finset.range (2 * D + 1) := fun m hm => by
                  rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
                calc ∑ m ∈ Finset.Icc (D + 1) (2 * D), (if h : m < 2 * D + 1 then C_hd ⟨m, h⟩ else 0)
                    ≤ ∑ m ∈ Finset.range (2 * D + 1), (if h : m < 2 * D + 1 then C_hd ⟨m, h⟩ else 0) :=
                      Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => by split_ifs <;> [exact hC_hd_nn _; exact le_rfl]
                  _ = M_hd := by
                      dsimp only [M_hd]; rw [← Fin.sum_univ_eq_sum_range]
                      apply Finset.sum_congr rfl; intro m _; simp [m.isLt]) (pow_nonneg (le_of_lt hR_pos) _)
        rw [abs_mul, abs_of_pos (inv_pos.mpr hamp_pos)]
        calc amp⁻¹ * |∑ j : Fin (chargeCount D), w j * ∑ m ∈ Finset.Icc (D + 1) (2 * D), R ^ m * f j m|
            ≤ amp⁻¹ * ∑ j : Fin (chargeCount D), |w j * ∑ m ∈ Finset.Icc (D + 1) (2 * D), R ^ m * f j m| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (le_of_lt hamp_pos))
          _ ≤ amp⁻¹ * ∑ j : Fin (chargeCount D), w j * (R ^ (D + 1) * M_hd) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => by
                rw [abs_mul, abs_of_pos (hw_pos j)]
                exact mul_le_mul_of_nonneg_left (hm_sum j) (le_of_lt (hw_pos j))) (inv_nonneg.mpr (le_of_lt hamp_pos))
          _ = (∑ j : Fin (chargeCount D), w j) * (R ^ (D + 1) / amp) * M_hd := by
              rw [← Finset.sum_mul, div_eq_mul_inv]; ring
          _ ≤ W_max * (η⁻¹ / Λ ^ 2) * M_hd := by
              have h1 := mul_le_mul hw_sum htail_le (div_nonneg (pow_nonneg (le_of_lt hR_pos) _) (le_of_lt hamp_pos)) (le_of_lt hW_max_pos)
              exact mul_le_mul_of_nonneg_right h1 hM_hd_nn
          _ = W_max * η⁻¹ * M_hd / Λ ^ 2 := by ring
      refine ⟨fun i => ?_, fun i l => ?_⟩
      · rw [hgrad_hd u i]
        exact hinner_le (fun j m => grad3D (fun z => highDegTerm D m (a j) z) u i)
          (fun j m hm => by
            have hlt : m < 2 * D + 1 := by rw [Finset.mem_Icc] at hm; omega
            simp only [hlt, ↓reduceDIte]
            exact (hC_hd_bdd ⟨m, hlt⟩ (a j) (ha_S2 j) u hu).2.1 i)
      · rw [hhess_hd i l]
        exact hinner_le (fun j m => hess3D (fun z => highDegTerm D m (a j) z) u i l)
          (fun j m hm => by
            have hlt : m < 2 * D + 1 := by rw [Finset.mem_Icc] at hm; omega
            simp only [hlt, ↓reduceDIte]
            exact (hC_hd_bdd ⟨m, hlt⟩ (a j) (ha_S2 j) u hu).2.2 i l)
    -- Uniform `C¹`/`C²` bounds on `E_rem` on open `Metric.ball 0 B` using `kernelRem3D_c2_bounds`!
    have hE_rem_bdd : ∀ u ∈ Metric.ball (0 : Fin 3 → ℝ) B,
        (∀ i : Fin 3, HasDerivAt (fun s => E_rem (Function.update u i s)) (grad3D E_rem u i) (u i) ∧
          |grad3D E_rem u i| ≤ W_max * η⁻¹ * C_rem / Λ ^ 2) ∧
        (∀ i l : Fin 3, HasDerivAt (fun s => grad3D E_rem (Function.update u l s) i) (hess3D E_rem u i l) (u l) ∧
          |hess3D E_rem u i l| ≤ W_max * η⁻¹ * C_rem / Λ ^ 2) := by
      have hkr_rescaled : ∀ u ∈ Metric.closedBall (0 : Fin 3 → ℝ) B, ∀ j : Fin (chargeCount D),
          (∀ i : Fin 3, HasDerivAt (fun s => kernelRem3D D (a j) (R • Function.update u i s))
              (R * kernelRem3DGrad D (a j) (R • u) i) (u i) ∧
            |R * kernelRem3DGrad D (a j) (R • u) i| ≤ C_rem * R ^ (D + 1)) ∧
          (∀ i l : Fin 3, HasDerivAt (fun s => R * kernelRem3DGrad D (a j) (R • Function.update u l s) i)
              (R ^ 2 * kernelRem3DHess D (a j) (R • u) i l) (u l) ∧
            |R ^ 2 * kernelRem3DHess D (a j) (R • u) i l| ≤ C_rem * R ^ (D + 1)) := by
        intro u hu j
        have hu_norm : ‖u‖ ≤ B := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
        have hRu_norm : ∀ m : Fin 3, |(R • u) m| ≤ R * B := fun m => by
          simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hR_pos]
          exact mul_le_mul_of_nonneg_left (le_trans (norm_le_pi_norm u m) hu_norm) (le_of_lt hR_pos)
        have hkr := kernelRem3D_c2_bounds D (by omega) (ha_S2 j)
          (mul_nonneg (le_of_lt hR_pos) (le_of_lt hB_pos)) (by linarith) hRu_norm
        have hka_lt1 : kernelArg (a j) (R • u) < 1 := by linarith [(abs_le.mp hkr.1).2]
        have hupd : ∀ (i : Fin 3) (s : ℝ), R • Function.update u i s = Function.update (R • u) i (R * s) := fun i s => by
          ext m; by_cases hmi : m = i
          · subst hmi; simp [Function.update]
          · simp [Function.update, hmi]
        have h8B_ge1 : (1 : ℝ) ≤ 8 * B + 1 := by linarith
        have hD1_ge1 : (1 : ℝ) ≤ (D : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) D]
        refine ⟨fun i => ?_, fun i l => ?_⟩
        · have hd1 := hasDerivAt_kernelRem3D D hka_lt1 i
          have hcomp : HasDerivAt (fun s => kernelRem3D D (a j) (R • Function.update u i s))
              (kernelRem3DGrad D (a j) (R • u) i * R) (u i) := by
            simp_rw [hupd]
            have hlin : HasDerivAt (fun s : ℝ => R * s) R (u i) :=
              ((hasDerivAt_id (u i)).const_mul R).congr_deriv (by ring)
            exact HasDerivAt.comp (u i)
              (h₂ := fun t => kernelRem3D D (a j) (Function.update (R • u) i t))
              (by simpa [Pi.smul_apply, smul_eq_mul] using hd1) hlin
          refine ⟨hcomp.congr_deriv (by ring), ?_⟩
          rw [abs_mul, abs_of_pos hR_pos]
          have h8pow : (8 * (R * B)) ^ D ≤ (8 * B + 1) ^ D * R ^ D := by
            rw [show 8 * (R * B) = (8 * B) * R by ring, mul_pow]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) D) (by positivity)
          have hcoeff : 18 * ((D : ℝ) + 1) ≤ 200 * ((D : ℝ) + 1) ^ 2 := by
            have hsq : (D : ℝ) + 1 ≤ ((D : ℝ) + 1) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by positivity) hD1_ge1
            linarith
          calc R * |kernelRem3DGrad D (a j) (R • u) i|
              ≤ R * (18 * ((D : ℝ) + 1) * (8 * (R * B)) ^ D) := mul_le_mul_of_nonneg_left (hkr.2.1 i) (le_of_lt hR_pos)
            _ ≤ R * (200 * ((D : ℝ) + 1) ^ 2 * ((8 * B + 1) ^ D * R ^ D)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hcoeff h8pow (by positivity) (by positivity)) (le_of_lt hR_pos)
            _ = C_rem * R ^ (D + 1) := by dsimp only [C_rem]; rw [pow_succ]; ring
        · have hd2 := hasDerivAt_kernelRem3DGrad D hka_lt1 i l
          have hcomp : HasDerivAt (fun s => R * kernelRem3DGrad D (a j) (R • Function.update u l s) i)
              (R * (kernelRem3DHess D (a j) (R • u) i l * R)) (u l) := by
            simp_rw [hupd]
            have hlin : HasDerivAt (fun s : ℝ => R * s) R (u l) :=
              ((hasDerivAt_id (u l)).const_mul R).congr_deriv (by ring)
            exact (HasDerivAt.comp (u l)
              (h₂ := fun t => kernelRem3DGrad D (a j) (Function.update (R • u) l t) i)
              (by simpa [Pi.smul_apply, smul_eq_mul] using hd2) hlin).const_mul R
          refine ⟨hcomp.congr_deriv (by ring), ?_⟩
          rw [abs_mul, abs_of_pos (sq_pos_of_pos hR_pos)]
          have h8pow : (8 * (R * B)) ^ (D - 1) ≤ (8 * B + 1) ^ D * R ^ (D - 1) := by
            rw [show 8 * (R * B) = (8 * B) * R by ring, mul_pow]
            have h1 : (8 * B) ^ (D - 1) ≤ (8 * B + 1) ^ (D - 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
            have h2 : (8 * B + 1) ^ (D - 1) ≤ (8 * B + 1) ^ D := pow_le_pow_right₀ h8B_ge1 (Nat.sub_le D 1)
            exact mul_le_mul_of_nonneg_right (le_trans h1 h2) (by positivity)
          have hRpow : R ^ 2 * R ^ (D - 1) = R ^ (D + 1) := by rw [← pow_add]; congr 1; omega
          calc R ^ 2 * |kernelRem3DHess D (a j) (R • u) i l|
              ≤ R ^ 2 * (200 * ((D : ℝ) + 1) ^ 2 * (8 * (R * B)) ^ (D - 1)) :=
                mul_le_mul_of_nonneg_left (hkr.2.2 i l) (sq_nonneg R)
            _ ≤ R ^ 2 * (200 * ((D : ℝ) + 1) ^ 2 * ((8 * B + 1) ^ D * R ^ (D - 1))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h8pow (by positivity)) (sq_nonneg R)
            _ = C_rem * (R ^ 2 * R ^ (D - 1)) := by dsimp only [C_rem]; ring
            _ = C_rem * R ^ (D + 1) := by rw [hRpow]
      intro u hu
      have hu_cb : u ∈ Metric.closedBall (0 : Fin 3 → ℝ) B := Metric.ball_subset_closedBall hu
      have hg_all : ∀ z ∈ Metric.closedBall (0 : Fin 3 → ℝ) B, ∀ i : Fin 3,
          HasDerivAt (fun s => E_rem (Function.update z i s))
            (amp⁻¹ * ∑ j : Fin (chargeCount D), w j * (R * kernelRem3DGrad D (a j) (R • z) i)) (z i) := fun z hz i => by
        have hs := (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
          ((hkr_rescaled z hz j).1 i).1.const_mul (w j)).const_mul amp⁻¹
        exact hs
      refine ⟨fun i => ?_, fun i l => ?_⟩
      · have hd1 := hg_all u hu_cb i
        have hgeq : grad3D E_rem u i = amp⁻¹ * ∑ j : Fin (chargeCount D), w j * (R * kernelRem3DGrad D (a j) (R • u) i) :=
          hd1.deriv
        refine ⟨hd1.congr_deriv hgeq.symm, ?_⟩
        rw [hgeq, abs_mul, abs_of_pos (inv_pos.mpr hamp_pos)]
        calc amp⁻¹ * |∑ j, w j * (R * kernelRem3DGrad D (a j) (R • u) i)|
            ≤ amp⁻¹ * ∑ j, |w j * (R * kernelRem3DGrad D (a j) (R • u) i)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (le_of_lt hamp_pos))
          _ ≤ amp⁻¹ * ∑ j, w j * (C_rem * R ^ (D + 1)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => by
                rw [abs_mul, abs_of_pos (hw_pos j)]
                exact mul_le_mul_of_nonneg_left ((hkr_rescaled u hu_cb j).1 i).2 (le_of_lt (hw_pos j))) (inv_nonneg.mpr (le_of_lt hamp_pos))
          _ = (∑ j, w j) * (R ^ (D + 1) / amp) * C_rem := by rw [← Finset.sum_mul, div_eq_mul_inv]; ring
          _ ≤ W_max * (η⁻¹ / Λ ^ 2) * C_rem :=
              mul_le_mul_of_nonneg_right (mul_le_mul hw_sum htail_le (by positivity) (le_of_lt hW_max_pos)) (le_of_lt hC_rem_pos)
          _ = W_max * η⁻¹ * C_rem / Λ ^ 2 := by ring
      · have hev_mem : ∀ᶠ s in nhds (u l), Function.update u l s ∈ Metric.ball (0 : Fin 3 → ℝ) B :=
          eventually_update_mem_ball hu l
        have hev_eq : (fun s => grad3D E_rem (Function.update u l s) i) =ᶠ[nhds (u l)]
            (fun s => amp⁻¹ * ∑ j : Fin (chargeCount D), w j * (R * kernelRem3DGrad D (a j) (R • Function.update u l s) i)) :=
          hev_mem.mono fun s hs => (hg_all _ (Metric.ball_subset_closedBall hs) i).deriv
        have hd2_rhs : HasDerivAt
            (fun s => amp⁻¹ * ∑ j : Fin (chargeCount D), w j * (R * kernelRem3DGrad D (a j) (R • Function.update u l s) i))
            (amp⁻¹ * ∑ j : Fin (chargeCount D), w j * (R ^ 2 * kernelRem3DHess D (a j) (R • u) i l)) (u l) := by
          have hs := (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
            ((hkr_rescaled u hu_cb j).2 i l).1.const_mul (w j)).const_mul amp⁻¹
          exact hs
        have hd2 : HasDerivAt (fun s => grad3D E_rem (Function.update u l s) i)
            (amp⁻¹ * ∑ j : Fin (chargeCount D), w j * (R ^ 2 * kernelRem3DHess D (a j) (R • u) i l)) (u l) :=
          hd2_rhs.congr_of_eventuallyEq hev_eq
        have hheq : hess3D E_rem u i l = amp⁻¹ * ∑ j : Fin (chargeCount D), w j * (R ^ 2 * kernelRem3DHess D (a j) (R • u) i l) :=
          hd2.deriv
        refine ⟨hd2.congr_deriv hheq.symm, ?_⟩
        rw [hheq, abs_mul, abs_of_pos (inv_pos.mpr hamp_pos)]
        calc amp⁻¹ * |∑ j, w j * (R ^ 2 * kernelRem3DHess D (a j) (R • u) i l)|
            ≤ amp⁻¹ * ∑ j, |w j * (R ^ 2 * kernelRem3DHess D (a j) (R • u) i l)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (le_of_lt hamp_pos))
          _ ≤ amp⁻¹ * ∑ j, w j * (C_rem * R ^ (D + 1)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => by
                rw [abs_mul, abs_of_pos (hw_pos j)]
                exact mul_le_mul_of_nonneg_left ((hkr_rescaled u hu_cb j).2 i l).2 (le_of_lt (hw_pos j))) (inv_nonneg.mpr (le_of_lt hamp_pos))
          _ = (∑ j, w j) * (R ^ (D + 1) / amp) * C_rem := by rw [← Finset.sum_mul, div_eq_mul_inv]; ring
          _ ≤ W_max * (η⁻¹ / Λ ^ 2) * C_rem :=
              mul_le_mul_of_nonneg_right (mul_le_mul hw_sum htail_le (by positivity) (le_of_lt hW_max_pos)) (le_of_lt hC_rem_pos)
          _ = W_max * η⁻¹ * C_rem / Λ ^ 2 := by ring
    -- Combine `E_off + E_hd + E_rem = E_pot` on `Metric.ball 0 B` with total `C¹`/`C²` bound `≤ C_tot / Λ^2 ≤ δ_min`!
    have hE_pot_bdd : ∀ u ∈ Metric.ball (0 : Fin 3 → ℝ) B,
        (∀ i : Fin 3, HasDerivAt (fun s => E_pot (Function.update u i s)) (grad3D E_pot u i) (u i) ∧
          |grad3D E_pot u i| ≤ δ_min) ∧
        (∀ i l : Fin 3, HasDerivAt (fun s => grad3D E_pot (Function.update u l s) i) (hess3D E_pot u i l) (u l) ∧
          |hess3D E_pot u i l| ≤ δ_min) := by
      have hgrad_sum : ∀ z ∈ Metric.ball (0 : Fin 3 → ℝ) B, ∀ i : Fin 3,
          HasDerivAt (fun s => E_pot (Function.update z i s))
            (grad3D E_off z i + grad3D E_hd z i + grad3D E_rem z i) (z i) := fun z hz i => by
        have hev_eq : (fun s => E_pot (Function.update z i s)) =ᶠ[nhds (z i)]
            (fun s => E_off (Function.update z i s) + E_hd (Function.update z i s) + E_rem (Function.update z i s)) :=
          (eventually_update_mem_ball hz i).mono fun s hs => hE_decomp _ (Metric.ball_subset_closedBall hs)
        exact (((hE_off_sm.hasDeriv1 z i).add (hE_hd_sm.hasDeriv1 z i)).add ((hE_rem_bdd z hz).1 i).1).congr_of_eventuallyEq hev_eq
      intro u hu
      have hu_cb : u ∈ Metric.closedBall (0 : Fin 3 → ℝ) B := Metric.ball_subset_closedBall hu
      refine ⟨fun i => ?_, fun i l => ?_⟩
      · have hd1 := hgrad_sum u hu i
        have hgeq : grad3D E_pot u i = grad3D E_off u i + grad3D E_hd u i + grad3D E_rem u i := hd1.deriv
        refine ⟨hd1.congr_deriv hgeq.symm, ?_⟩
        rw [hgeq]
        have b1 := (hE_off_bdd u hu_cb).1 i
        have b2 := (hE_hd_bdd u hu_cb).1 i
        have b3 := ((hE_rem_bdd u hu).1 i).2
        have hsum_abs : |grad3D E_off u i + grad3D E_hd u i + grad3D E_rem u i| ≤ C_tot / Λ ^ 2 := by
          have h1 := abs_add_le (grad3D E_off u i + grad3D E_hd u i) (grad3D E_rem u i)
          have h2 := abs_add_le (grad3D E_off u i) (grad3D E_hd u i)
          have hCeq : M_pl / Λ ^ 2 + W_max * η⁻¹ * M_hd / Λ ^ 2 + W_max * η⁻¹ * C_rem / Λ ^ 2 = C_tot / Λ ^ 2 := by
            dsimp only [C_tot]; ring
          linarith
        exact le_trans hsum_abs hC_div_le
      · have hev_eq : (fun s => grad3D E_pot (Function.update u l s) i) =ᶠ[nhds (u l)]
            (fun s => grad3D E_off (Function.update u l s) i + grad3D E_hd (Function.update u l s) i + grad3D E_rem (Function.update u l s) i) :=
          (eventually_update_mem_ball hu l).mono fun s hs => (hgrad_sum _ hs i).deriv
        have hd2 := (((hE_off_sm.hasDeriv2 u i l).add (hE_hd_sm.hasDeriv2 u i l)).add ((hE_rem_bdd u hu).2 i l).1).congr_of_eventuallyEq hev_eq
        have hheq : hess3D E_pot u i l = hess3D E_off u i l + hess3D E_hd u i l + hess3D E_rem u i l := hd2.deriv
        refine ⟨hd2.congr_deriv hheq.symm, ?_⟩
        rw [hheq]
        have b1 := (hE_off_bdd u hu_cb).2 i l
        have b2 := (hE_hd_bdd u hu_cb).2 i l
        have b3 := ((hE_rem_bdd u hu).2 i l).2
        have hsum_abs : |hess3D E_off u i l + hess3D E_hd u i l + hess3D E_rem u i l| ≤ C_tot / Λ ^ 2 := by
          have h1 := abs_add_le (hess3D E_off u i l + hess3D E_hd u i l) (hess3D E_rem u i l)
          have h2 := abs_add_le (hess3D E_off u i l) (hess3D E_hd u i l)
          have hCeq : M_pl / Λ ^ 2 + W_max * η⁻¹ * M_hd / Λ ^ 2 + W_max * η⁻¹ * C_rem / Λ ^ 2 = C_tot / Λ ^ 2 := by
            dsimp only [C_tot]; ring
          linarith
        exact le_trans hsum_abs hC_div_le
    -- Apply `hpers idx` to every `idx : Fin (d - 2) × Fin (d - 1)` to obtain persisted equilibria `u_sol idx`!
    have hex_u : ∀ idx : Fin (d - 2) × Fin (d - 1),
        ∃ u ∈ Metric.closedBall (p idx) (ρ idx),
          (∀ i : Fin 3, grad3D (leadShellH d) u i + grad3D E_pot u i = 0) ∧
          Matrix.det (hess3D (leadShellH d) u + hess3D E_pot u) ≠ 0 := by
      intro idx
      have hδ_le : δ_min ≤ δ idx := Finset.inf'_le _ (Finset.mem_univ idx)
      exact hpers idx (grad3D E_pot) (hess3D E_pot)
        (fun z hz i l => ((hE_pot_bdd z (hball_open idx hz)).2 i l).1)
        (fun i => le_trans ((hE_pot_bdd (p idx) (hball_open idx (Metric.mem_closedBall_self (le_of_lt (hρ_pos idx))))).1 i).2 hδ_le)
        (fun z hz i l => le_trans ((hE_pot_bdd z (hball_open idx hz)).2 i l).2 hδ_le)
    choose u_sol hu_mem hu_grad hu_det using hex_u
    refine ⟨fun idx => R • u_sol idx, ?_, ?_, ?_, ?_⟩
    · -- Injectivity of `idx ↦ R • u_sol idx` via `hρ_sep`!
      intro idx1 idx2 heq
      by_contra hne
      have hu_eq : u_sol idx1 = u_sol idx2 := smul_right_injective (Fin 3 → ℝ) (ne_of_gt hR_pos) heq
      have hd1 : dist (u_sol idx1) (p idx1) ≤ ρ idx1 := Metric.mem_closedBall.mp (hu_mem idx1)
      have hd2 : dist (u_sol idx1) (p idx2) ≤ ρ idx2 := by rw [hu_eq]; exact Metric.mem_closedBall.mp (hu_mem idx2)
      have htri : dist (p idx1) (p idx2) ≤ ρ idx1 + ρ idx2 := by
        calc dist (p idx1) (p idx2) ≤ dist (p idx1) (u_sol idx1) + dist (u_sol idx1) (p idx2) := dist_triangle _ _ _
          _ = dist (u_sol idx1) (p idx1) + dist (u_sol idx1) (p idx2) := by rw [dist_comm]
          _ ≤ ρ idx1 + ρ idx2 := add_le_add hd1 hd2
      have hs1 := hρ_sep idx1 idx2 (Ne.symm hne)
      have hs2 := hρ_sep idx2 idx1 hne
      rw [dist_comm] at hs2
      linarith [hρ_pos idx1, hρ_pos idx2]
    · -- Strictly inside `B³`: `sqNorm3 (R • u_sol idx) < 1`!
      intro idx; exact (hdom (u_sol idx) (hball_sub idx (hu_mem idx))).1
    · -- Shell radial band: `c_lo * R^2 ≤ sqNorm3 (R • u_sol idx) ≤ c_hi * R^2`!
      intro idx
      have hsq : sqNorm3 (R • u_sol idx) = R ^ 2 * sqNorm3 (u_sol idx) := by
        unfold sqNorm3; simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [hsq]
      have hnb := hρ_norm idx (u_sol idx) (hu_mem idx)
      have hlo : c_lo ≤ sqNorm3 (p idx) / 4 := Finset.inf'_le _ (Finset.mem_univ idx)
      have hhi : 4 * sqNorm3 (p idx) ≤ c_hi := Finset.le_sup' (f := fun j => 4 * sqNorm3 (p j)) (Finset.mem_univ idx)
      constructor <;> nlinarith [sq_nonneg R]
    · -- Strictly nondegenerate equilibrium of literal 3D Coulomb potential `coulombPotential a w`!
      intro idx
      let u := u_sol idx
      have hu_open : u ∈ Metric.ball (0 : Fin 3 → ℝ) B := hball_open idx (hu_mem idx)
      have hu_cb : u ∈ Metric.closedBall (0 : Fin 3 → ℝ) B := Metric.ball_subset_closedBall hu_open
      -- Note `V_resc z = leadShellH d z + E_pot z = amp⁻¹ * coulombPotential a w (R • z) - amp⁻¹ * ∑ w j`!
      let F (z : Fin 3 → ℝ) : ℝ := amp⁻¹ * coulombPotential a w (R • z)
      have hV_eq_F : ∀ z, F z = leadShellH d z + E_pot z + (∑ j, w j) / amp := fun z => by
        dsimp only [F, E_pot, V_resc]; ring
      have hgrad_F : ∀ z ∈ Metric.ball (0 : Fin 3 → ℝ) B, ∀ i : Fin 3,
          grad3D F z i = grad3D (leadShellH d) z i + grad3D E_pot z i := fun z hz i => by
        have hd := ((hsmH.hasDeriv1 z i).add ((hE_pot_bdd z hz).1 i).1).add (hasDerivAt_const (z i) ((∑ j, w j) / amp))
        have hd' : HasDerivAt (fun s => F (Function.update z i s)) (grad3D (leadShellH d) z i + grad3D E_pot z i) (z i) := by
          have hfn : (fun s => F (Function.update z i s)) =
              (((fun t => leadShellH d (Function.update z i t)) + (fun s => E_pot (Function.update z i s))) +
                fun _ => (∑ j, w j) / amp) :=
            funext fun s => hV_eq_F _
          rw [hfn]; exact hd.congr_deriv (by ring)
        exact hd'.deriv
      have hhess_F : hess3D F u = hess3D (leadShellH d) u + hess3D E_pot u := by
        ext i l
        have hev_eq : (fun s => grad3D F (Function.update u l s) i) =ᶠ[nhds (u l)]
            (fun s => grad3D (leadShellH d) (Function.update u l s) i + grad3D E_pot (Function.update u l s) i) :=
          (eventually_update_mem_ball hu_open l).mono fun s hs => hgrad_F _ hs i
        have hd := ((hsmH.hasDeriv2 u i l).add ((hE_pot_bdd u hu_open).2 i l).1).congr_of_eventuallyEq hev_eq
        change deriv (fun s => grad3D F (Function.update u l s) i) (u l) = _
        exact hd.deriv
      have hne_ball : ∀ z ∈ Metric.ball (R • u) (|R|), ∀ j : Fin (chargeCount D), z ≠ a j := by
        intro z hz j heq
        have hz_dist : ‖z - R • u‖ < R := by
          rw [Metric.mem_ball, dist_eq_norm, abs_of_pos hR_pos] at hz; exact hz
        have hu_norm : ‖u‖ ≤ B := by simpa [Metric.mem_closedBall, dist_zero_right] using hu_cb
        have hz_norm : ‖z‖ ≤ R * (B + 1) := by
          have h1 := norm_add_le (z - R • u) (R • u); rw [sub_add_cancel] at h1
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos] at h1
          have hRu : R * ‖u‖ ≤ R * B := mul_le_mul_of_nonneg_left hu_norm (le_of_lt hR_pos)
          linarith
        have hsq_z : sqNorm3 z ≤ 3 * (R * (B + 1)) ^ 2 := by
          unfold sqNorm3
          have hm : ∀ m : Fin 3, z m ^ 2 ≤ (R * (B + 1)) ^ 2 := fun m => by
            rw [← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (z m), mul_nonneg (le_of_lt hR_pos) (by linarith : (0 : ℝ) ≤ B + 1)])
              (le_trans (norm_le_pi_norm z m) hz_norm)
          linarith [hm 0, hm 1, hm 2]
        have hRB1 : R * (B + 1) ≤ 1 / 6 := by
          have hB1 : 1 ≤ B := by
            have h0 := hnonemp.choose_spec
            have hnn : 0 ≤ ‖p hnonemp.choose‖ + ρ hnonemp.choose := add_nonneg (norm_nonneg _) (le_of_lt (hρ_pos _))
            have hsup := Finset.le_sup' (f := fun j => ‖p j‖ + ρ j) h0
            dsimp only [B]; linarith
          have hle : R * (B + 1) ≤ R * (3 * B + 1) := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hR_pos)
          exact le_trans hle hRB_small
        have hRB1_sq : (R * (B + 1)) ^ 2 ≤ (1 / 6 : ℝ) ^ 2 :=
          sq_le_sq' (by linarith [mul_nonneg (le_of_lt hR_pos) (by linarith : (0 : ℝ) ≤ B + 1)]) hRB1
        have hsq_lt1 : sqNorm3 z < 1 := by linarith
        rw [heq, ha_S2 j] at hsq_lt1; linarith
      have hV2_diff : ∀ i l : Fin 3,
          DifferentiableAt ℝ (fun s => grad3D (coulombPotential a w) (Function.update (R • u) l s) i) ((R • u) l) := by
        intro i l
        have hcont_l : Continuous (fun s : ℝ => Function.update (R • u) l s) :=
          continuous_pi fun m => by
            by_cases hml : m = l
            · subst hml; simpa [Function.update] using continuous_id'
            · simpa [Function.update, hml] using continuous_const
        have hev_mem : ∀ᶠ s in nhds ((R • u) l), Function.update (R • u) l s ∈ Metric.ball (R • u) (|R|) :=
          hcont_l.continuousAt.tendsto.eventually (by
            rw [Function.update_eq_self]
            exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (abs_pos.mpr (ne_of_gt hR_pos))))
        have hev_eq : (fun s => grad3D (coulombPotential a w) (Function.update (R • u) l s) i) =ᶠ[nhds ((R • u) l)]
            (fun s => coulombPotentialGrad a w (Function.update (R • u) l s) i) :=
          hev_mem.mono fun s hs => (hasDerivAt_coulombPotential a w (hne_ball _ hs) i).deriv
        exact ((hasDerivAt_coulombPotentialGrad a w (hdom u hu_cb).2.1 i l).congr_of_eventuallyEq hev_eq).differentiableAt
      have hnd := nondeg_of_rescaled (V := coulombPotential a w) (c := amp⁻¹) (R := R)
        (inv_ne_zero (ne_of_gt hamp_pos)) (ne_of_gt hR_pos)
        (fun z hz i => (hasDerivAt_coulombPotential a w (hne_ball z hz) i).differentiableAt)
        hV2_diff
        (fun i => by rw [hgrad_F u hu_open i]; exact hu_grad idx i)
        (by rw [hhess_F]; exact hu_det idx)
      exact ⟨⟨(hdom u hu_cb).2.1, hnd.1⟩, hnd.2⟩
  -- Step 2: Choose ONE global `Λ` satisfying every shell's `Λ_d` AND strictly separating all radial bands!
  haveI : Nonempty { d // d ∈ Finset.Icc 3 D } := ⟨⟨3, Finset.mem_Icc.mpr ⟨le_rfl, hD⟩⟩⟩
  choose c_lo c_hi Λ_d hc_lo_pos hc_lo_le_hi hΛ_d_gt1 hshell_run using fun d : { d // d ∈ Finset.Icc 3 D } => hshell d.1 d.2
  let C_lo_min : ℝ := Finset.univ.inf' Finset.univ_nonempty c_lo
  have hClo_pos : 0 < C_lo_min := by rw [Finset.lt_inf'_iff]; intro d _; exact hc_lo_pos d
  let C_hi_max : ℝ := Finset.univ.sup' Finset.univ_nonempty c_hi
  have hChi_pos : 0 < C_hi_max := by
    have d0 : { d // d ∈ Finset.Icc 3 D } := ⟨3, Finset.mem_Icc.mpr ⟨le_rfl, hD⟩⟩
    exact lt_of_lt_of_le (lt_of_lt_of_le (hc_lo_pos d0) (hc_lo_le_hi d0))
      (Finset.le_sup' (f := c_hi) (Finset.mem_univ d0))
  let Λ_max : ℝ := Finset.univ.sup' Finset.univ_nonempty Λ_d
  let Λ : ℝ := max Λ_max (Real.sqrt (C_hi_max / C_lo_min) + 1)
  have hΛ_ge_d : ∀ d : { d // d ∈ Finset.Icc 3 D }, Λ_d d ≤ Λ := fun d =>
    le_trans (Finset.le_sup' (f := Λ_d) (Finset.mem_univ d)) (le_max_left _ _)
  have hΛ_gt1 : 1 < Λ := by
    have d0 : { d // d ∈ Finset.Icc 3 D } := ⟨3, Finset.mem_Icc.mpr ⟨le_rfl, hD⟩⟩
    exact lt_of_lt_of_le (hΛ_d_gt1 d0) (hΛ_ge_d d0)
  have hΛ_pos : 0 < Λ := by linarith
  have hsep_sq : C_hi_max < C_lo_min * Λ ^ 2 := by
    have hsq : Real.sqrt (C_hi_max / C_lo_min) < Λ := by
      have := le_max_right Λ_max (Real.sqrt (C_hi_max / C_lo_min) + 1); linarith
    have hlt : C_hi_max / C_lo_min < Λ ^ 2 := by
      rw [← Real.sq_sqrt (div_nonneg (le_of_lt hChi_pos) (le_of_lt hClo_pos))]
      exact sq_lt_sq' (by linarith [Real.sqrt_nonneg (C_hi_max / C_lo_min)]) hsq
    linarith [(div_lt_iff₀ hClo_pos).mp hlt]
  -- Realize ONE positive charge configuration on `S²` at this global `Λ`!
  obtain ⟨a, w, ha_S2, ha_inj, hw_pos, hw_sum, hmatch⟩ := hrealize Λ hΛ_gt1
  choose x_sh hx_inj hx_lt1 hx_band hx_nd using fun d : { d // d ∈ Finset.Icc 3 D } =>
    hshell_run d Λ (hΛ_ge_d d) a w ha_S2 hw_pos hw_sum hmatch
  -- Reindex the disjoint union `Σ d : {d // d ∈ Icc 3 D}, Fin (d.1 - 2) × Fin (d.1 - 1)` to `Fin (critCount D)`!
  let TotIdx := Σ d : { d // d ∈ Finset.Icc 3 D }, Fin (d.1 - 2) × Fin (d.1 - 1)
  have hcard : Fintype.card TotIdx = critCount D := by
    rw [critCount_eq_sum]
    dsimp only [TotIdx]
    rw [Fintype.card_sigma]
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact Finset.sum_attach (Finset.Icc 3 D) (fun d => (d - 2) * (d - 1))
  let equivTot : Fin (critCount D) ≃ TotIdx := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a, w, fun k => x_sh (equivTot k).1 (equivTot k).2, ha_S2, ha_inj, hw_pos, ?_, ?_, ?_, ?_⟩
  · intro k1 k2 heq
    apply equivTot.injective
    let s1 := equivTot k1
    let s2 := equivTot k2
    have hpt : x_sh s1.1 s1.2 = x_sh s2.1 s2.2 := heq
    -- First show `s1.1 = s2.1` by strict shell radial band separation!
    have hd_eq : s1.1 = s2.1 := by
      by_contra hne
      have hne_val : s1.1.1 ≠ s2.1.1 := fun h => hne (Subtype.ext h)
      have hlt_imp : ∀ d1 d2 : { d // d ∈ Finset.Icc 3 D }, d1.1 < d2.1 →
          ∀ (i1 : Fin (d1.1 - 2) × Fin (d1.1 - 1)) (i2 : Fin (d2.1 - 2) × Fin (d2.1 - 1)),
            sqNorm3 (x_sh d1 i1) < sqNorm3 (x_sh d2 i2) := by
        intro d1 d2 hlt i1 i2
        have h1 := (hx_band d1 i1).2
        have h2 := (hx_band d2 i2).1
        have hc1 : c_hi d1 ≤ C_hi_max := Finset.le_sup' (f := c_hi) (Finset.mem_univ d1)
        have hc2 : C_lo_min ≤ c_lo d2 := Finset.inf'_le _ (Finset.mem_univ d2)
        have hr1_pos : 0 < interiorRadius D Λ d1.1 := interiorRadius_pos D hΛ_pos d1.1
        have hr_ratio : Λ ^ 2 * interiorRadius D Λ d1.1 ≤ interiorRadius D Λ d2.1 := by
          unfold interiorRadius
          have hd1D : d1.1 ≤ D := (Finset.mem_Icc.mp d1.2).2
          have hd2D : d2.1 ≤ D := (Finset.mem_Icc.mp d2.2).2
          have hexp : 2 * D + 3 - 2 * d2.1 + 2 ≤ 2 * D + 3 - 2 * d1.1 := by omega
          have hpow : Λ ^ (2 * D + 3 - 2 * d2.1) * Λ ^ 2 ≤ Λ ^ (2 * D + 3 - 2 * d1.1) := by
            rw [← pow_add]; exact pow_le_pow_right₀ (le_of_lt hΛ_gt1) hexp
          have hinv : (Λ ^ (2 * D + 3 - 2 * d1.1))⁻¹ ≤ (Λ ^ (2 * D + 3 - 2 * d2.1) * Λ ^ 2)⁻¹ :=
            inv_anti₀ (by positivity) hpow
          rw [mul_inv] at hinv
          have hmul := mul_le_mul_of_nonneg_left hinv (sq_nonneg Λ)
          have hneΛ : Λ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hΛ_pos)
          have hlhs : Λ ^ 2 * ((Λ ^ (2 * D + 3 - 2 * d2.1))⁻¹ * (Λ ^ 2)⁻¹) = (Λ ^ (2 * D + 3 - 2 * d2.1))⁻¹ := by
            field_simp [hneΛ]
          linarith
        have hsq_ratio : Λ ^ 2 * (interiorRadius D Λ d1.1) ^ 2 ≤ (interiorRadius D Λ d2.1) ^ 2 := by
          have h1' : (Λ ^ 2 * interiorRadius D Λ d1.1) ^ 2 ≤ (interiorRadius D Λ d2.1) ^ 2 :=
            sq_le_sq' (by nlinarith [sq_nonneg Λ]) hr_ratio
          have hΛ4 : Λ ^ 2 ≤ Λ ^ 4 := by
            have : (1 : ℝ) ≤ Λ ^ 2 := by nlinarith
            nlinarith [sq_nonneg Λ]
          nlinarith [sq_nonneg (interiorRadius D Λ d1.1)]
        calc sqNorm3 (x_sh d1 i1) ≤ c_hi d1 * (interiorRadius D Λ d1.1) ^ 2 := h1
          _ ≤ C_hi_max * (interiorRadius D Λ d1.1) ^ 2 :=
              mul_le_mul_of_nonneg_right hc1 (sq_nonneg _)
          _ < (C_lo_min * Λ ^ 2) * (interiorRadius D Λ d1.1) ^ 2 :=
              mul_lt_mul_of_pos_right hsep_sq (sq_pos_of_pos hr1_pos)
          _ = C_lo_min * (Λ ^ 2 * (interiorRadius D Λ d1.1) ^ 2) := by ring
          _ ≤ C_lo_min * (interiorRadius D Λ d2.1) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq_ratio (le_of_lt hClo_pos)
          _ ≤ c_lo d2 * (interiorRadius D Λ d2.1) ^ 2 :=
              mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)
          _ ≤ sqNorm3 (x_sh d2 i2) := h2
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · have := hlt_imp s1.1 s2.1 hlt s1.2 s2.2; rw [hpt] at this; exact lt_irrefl _ this
      · have := hlt_imp s2.1 s1.1 hgt s2.2 s1.2; rw [hpt] at this; exact lt_irrefl _ this
    have hs_eq : s1 = s2 := by
      rcases s1 with ⟨d1, i1⟩
      rcases s2 with ⟨d2, i2⟩
      dsimp only at hd_eq hpt
      subst hd_eq
      rw [hx_inj d1 hpt]
    exact hs_eq
  · intro k; exact hx_lt1 (equivTot k).1 (equivTot k).2
  · intro k; exact hx_nd (equivTot k).1 (equivTot k).2
  · intro k; exact (hx_nd (equivTot k).1 (equivTot k).2).isIsolated

/-- **End-to-End 3D Coulomb Superlinear Beats-10n Corollary**:
    For every `D ≥ 21`, there exist `n = chargeCount D` pairwise distinct strictly positive point
    charges on `S²` whose literal 3D Coulomb potential has `critCount D > 10 * chargeCount D`
    pairwise distinct isolated, strictly nondegenerate equilibria inside the open unit ball `B³`! -/
theorem coulomb_positive_s2_beats_linear (D : ℕ) (hD : 21 ≤ D) :
    ∃ (a : Fin (chargeCount D) → Fin 3 → ℝ) (w : Fin (chargeCount D) → ℝ)
      (pts : Fin (critCount D) → Fin 3 → ℝ),
      critCount D > 10 * chargeCount D ∧
      (∀ j, sqNorm3 (a j) = 1) ∧
      Function.Injective a ∧
      (∀ j, 0 < w j) ∧
      Function.Injective pts ∧
      (∀ k, sqNorm3 (pts k) < 1) ∧
      (∀ k, IsNondegenerateCoulombEq a w (pts k)) ∧
      (∀ k, IsIsolatedCoulombEq a w (pts k)) := by
  obtain ⟨a, w, pts, ha, ha_inj, hw, hinj, hlt1, hnd, hiso⟩ := coulomb_positive_s2_equilibria D (by omega)
  exact ⟨a, w, pts, beats_linear_10n_all_ge_21 D hD, ha, ha_inj, hw, hinj, hlt1, hnd, hiso⟩

/-! ## Section 5: Monotonicity by Adding a Small Positive Charge on `S²` & Full All-`n` Main Theorem -/

/-- `HasPositiveS2Equilibria n N` asserts the existence of `n` pairwise distinct strictly
    positive point charges on the unit sphere `S²` (`sqNorm3 (a j) = 1`, `Function.Injective a`,
    `0 < w j`) whose literal 3D Coulomb potential admits `N` pairwise distinct isolated, strictly
    nondegenerate equilibria inside the open unit ball `B³` (`sqNorm3 (pts k) < 1`). -/
def HasPositiveS2Equilibria (n N : ℕ) : Prop :=
  ∃ (a : Fin n → Fin 3 → ℝ) (w : Fin n → ℝ) (pts : Fin N → Fin 3 → ℝ),
    (∀ j, sqNorm3 (a j) = 1) ∧
    Function.Injective a ∧
    (∀ j, 0 < w j) ∧
    Function.Injective pts ∧
    (∀ k, sqNorm3 (pts k) < 1) ∧
    (∀ k, IsNondegenerateCoulombEq a w (pts k)) ∧
    (∀ k, IsIsolatedCoulombEq a w (pts k))

/-- `maxPositiveS2Equilibria n : ENat` is the exact supremum `M^+_{S²}(n)` in `ℕ∞` (avoiding any
    unproved finiteness assumption) of the number of pairwise distinct strictly nondegenerate
    equilibria inside `B³` realized by `n` pairwise distinct strictly positive charges on `S²`. -/
noncomputable def maxPositiveS2Equilibria (n : ℕ) : ENat :=
  ⨆ (N : ℕ) (_ : HasPositiveS2Equilibria n N), (N : ENat)

private lemma continuous_sqDist3_left (c : Fin 3 → ℝ) :
    Continuous (fun z : Fin 3 → ℝ => sqDist3 z c) := by
  unfold sqDist3
  exact ((((continuous_apply 0).sub continuous_const).pow 2).add
    (((continuous_apply 1).sub continuous_const).pow 2)).add
    (((continuous_apply 2).sub continuous_const).pow 2)

private lemma continuous_dist3_left (c : Fin 3 → ℝ) :
    Continuous (fun z : Fin 3 → ℝ => dist3 z c) :=
  Real.continuous_sqrt.comp (continuous_sqDist3_left c)

private lemma continuousAt_coulombKernelGrad {c x : Fin 3 → ℝ} (hne : x ≠ c) (i : Fin 3) :
    ContinuousAt (fun z : Fin 3 → ℝ => coulombKernelGrad c z i) x := by
  unfold coulombKernelGrad
  have hnum : ContinuousAt (fun z : Fin 3 → ℝ => -(z i - c i)) x :=
    (((continuous_apply i).sub continuous_const).neg).continuousAt
  have hden : ContinuousAt (fun z : Fin 3 → ℝ => (dist3 z c) ^ 3) x :=
    ((continuous_dist3_left c).pow 3).continuousAt
  exact hnum.div hden (pow_ne_zero 3 (ne_of_gt (dist3_pos_of_ne hne)))

private lemma continuousAt_coulombKernelHess {c x : Fin 3 → ℝ} (hne : x ≠ c) (i l : Fin 3) :
    ContinuousAt (fun z : Fin 3 → ℝ => coulombKernelHess c z i l) x := by
  unfold coulombKernelHess
  have hnum : ContinuousAt
      (fun z : Fin 3 → ℝ => 3 * (z i - c i) * (z l - c l) - (if i = l then sqDist3 z c else 0)) x := by
    have h1 : Continuous (fun z : Fin 3 → ℝ => 3 * (z i - c i) * (z l - c l)) :=
      (continuous_const.mul ((continuous_apply i).sub continuous_const)).mul
        ((continuous_apply l).sub continuous_const)
    have h2 : Continuous (fun z : Fin 3 → ℝ => if i = l then sqDist3 z c else 0) := by
      split_ifs
      · exact continuous_sqDist3_left c
      · exact continuous_const
    exact (h1.sub h2).continuousAt
  have hden : ContinuousAt (fun z : Fin 3 → ℝ => (dist3 z c) ^ 5) x :=
    ((continuous_dist3_left c).pow 5).continuousAt
  exact hnum.div hden (pow_ne_zero 5 (ne_of_gt (dist3_pos_of_ne hne)))

private lemma continuousAt_coulombPotentialHess {n : ℕ} (a : Fin n → Fin 3 → ℝ) (w : Fin n → ℝ)
    {x : Fin 3 → ℝ} (hne : ∀ j, x ≠ a j) (i l : Fin 3) :
    ContinuousAt (fun z : Fin 3 → ℝ => coulombPotentialHess a w z i l) x := by
  unfold coulombPotentialHess
  simp only [Matrix.of_apply]
  have hgen : ∀ S : Finset (Fin n),
      ContinuousAt (fun z : Fin 3 → ℝ => ∑ j ∈ S, w j * coulombKernelHess (a j) z i l) x := fun S => by
    classical
    induction S using Finset.induction_on with
    | empty => simpa using continuousAt_const
    | @insert j s hj ih =>
      have hfn : (fun z : Fin 3 → ℝ => ∑ r ∈ insert j s, w r * coulombKernelHess (a r) z i l) =
          (fun z => w j * coulombKernelHess (a j) z i l + ∑ r ∈ s, w r * coulombKernelHess (a r) z i l) :=
        funext fun z => Finset.sum_insert hj
      rw [hfn]
      exact (continuousAt_const.mul (continuousAt_coulombKernelHess (hne j) i l)).add ih
  exact hgen Finset.univ

private lemma exists_fresh_s2_point {n : ℕ} (a : Fin n → Fin 3 → ℝ) :
    ∃ b : Fin 3 → ℝ, sqNorm3 b = 1 ∧ ∀ j : Fin n, b ≠ a j := by
  let s2Seq : ℕ → Fin 3 → ℝ := fun m =>
    ![(1 - (m : ℝ) ^ 2) / (1 + (m : ℝ) ^ 2), (2 * (m : ℝ)) / (1 + (m : ℝ) ^ 2), 0]
  have hs2_unit : ∀ m : ℕ, sqNorm3 (s2Seq m) = 1 := fun m => by
    unfold sqNorm3 s2Seq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have hden : (1 + (m : ℝ) ^ 2) ≠ 0 := by positivity
    field_simp [hden]
    ring
  have hs2_inj : Function.Injective s2Seq := by
    intro m₁ m₂ heq
    have h0 := congr_fun heq 0
    simp only [s2Seq, Matrix.cons_val_zero] at h0
    have h1 : (0 : ℝ) < 1 + (m₁ : ℝ) ^ 2 := by positivity
    have h2 : (0 : ℝ) < 1 + (m₂ : ℝ) ^ 2 := by positivity
    have hcross : (1 - (m₁ : ℝ) ^ 2) * (1 + (m₂ : ℝ) ^ 2) = (1 - (m₂ : ℝ) ^ 2) * (1 + (m₁ : ℝ) ^ 2) := by
      have hne1 : (1 + (m₁ : ℝ) ^ 2) ≠ 0 := ne_of_gt h1
      have hne2 : (1 + (m₂ : ℝ) ^ 2) ≠ 0 := ne_of_gt h2
      field_simp [hne1, hne2] at h0
      linarith
    have hsq : (m₁ : ℝ) ^ 2 = (m₂ : ℝ) ^ 2 := by linarith
    have hm_eq : (m₁ : ℝ) = (m₂ : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) m₁, Nat.cast_nonneg (α := ℝ) m₂]
    exact Nat.cast_injective hm_eq
  have hinf : (Set.range s2Seq).Infinite := Set.infinite_range_of_injective hs2_inj
  obtain ⟨b, ⟨m, rfl⟩, hb_not⟩ := hinf.exists_notMem_finset (Finset.univ.image a)
  refine ⟨s2Seq m, hs2_unit m, fun j heq => hb_not ?_⟩
  rw [heq]
  exact Finset.mem_image_of_mem a (Finset.mem_univ j)

/-- **Single-Charge Positive-`S²` Monotonicity Theorem**:
    Adding one sufficiently small strictly positive charge `ε > 0` at a fresh site
    `b ∈ S² \ range(a)` preserves all `N` pairwise distinct strictly nondegenerate
    3D Coulomb equilibria inside the open unit ball `B³`. -/
theorem coulomb_add_one_charge_monotonicity {n N : ℕ}
    (h : HasPositiveS2Equilibria n N) : HasPositiveS2Equilibria (n + 1) N := by
  obtain ⟨a, w, pts, ha_S2, ha_inj, hw_pos, hpts_inj, hpts_lt1, hpts_nd, _⟩ := h
  obtain ⟨b, hb_S2, hb_ne⟩ := exists_fresh_s2_point a
  let a' : Fin (n + 1) → Fin 3 → ℝ := Fin.snoc a b
  have ha'_S2 : ∀ j : Fin (n + 1), sqNorm3 (a' j) = 1 := fun j =>
    Fin.lastCases (by simpa [a'] using hb_S2) (fun i => by simpa [a'] using ha_S2 i) j
  have ha'_inj : Function.Injective a' := by
    intro j1 j2
    refine Fin.lastCases ?_ (fun i1 => ?_) j1
    · refine Fin.lastCases (fun _ => rfl) (fun i2 heq => ?_) j2
      simp only [a', Fin.snoc_last, Fin.snoc_castSucc] at heq
      exact absurd heq (hb_ne i2)
    · refine Fin.lastCases (fun heq => ?_) (fun i2 heq => ?_) j2
      · simp only [a', Fin.snoc_castSucc, Fin.snoc_last] at heq
        exact absurd heq.symm (hb_ne i1)
      · simp only [a', Fin.snoc_castSucc] at heq
        exact congrArg Fin.castSucc (ha_inj heq)
  by_cases hN0 : N = 0
  · subst hN0
    refine ⟨a', Fin.snoc w 1, Fin.elim0, ha'_S2, ha'_inj, ?_, fun k => k.elim0, fun k => k.elim0,
      fun k => k.elim0, fun k => k.elim0⟩
    intro j
    exact Fin.lastCases (by simp) (fun i => by simpa using hw_pos i) j
  have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN0⟩⟩
  -- For each equilibrium `pts k`, build a disjoint closed ball strictly inside `B³` with local persistence!
  have hloc : ∀ k : Fin N,
      ∃ (ρ δ M : ℝ), 0 < ρ ∧ 0 < δ ∧ 0 ≤ M ∧
        (∀ z ∈ Metric.closedBall (pts k) ρ, sqNorm3 z < 1) ∧
        (∀ k' : Fin N, k' ≠ k → 3 * ρ ≤ dist (pts k) (pts k')) ∧
        (∀ i : Fin 3, |coulombKernelGrad b (pts k) i| ≤ M) ∧
        (∀ z ∈ Metric.closedBall (pts k) ρ, ∀ i l : Fin 3, |coulombKernelHess b z i l| ≤ M) ∧
        (∀ (E : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (JE : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
          (∀ z ∈ Metric.closedBall (pts k) ρ, ∀ i l : Fin 3,
            HasDerivAt (fun s => E (Function.update z l s) i) (JE z i l) (z l)) →
          (∀ i : Fin 3, |E (pts k) i| ≤ δ) →
          (∀ z ∈ Metric.closedBall (pts k) ρ, ∀ i l : Fin 3, |JE z i l| ≤ δ) →
          ∃ u ∈ Metric.closedBall (pts k) ρ,
            (∀ i : Fin 3, coulombPotentialGrad a w u i + E u i = 0) ∧
            Matrix.det (coulombPotentialHess a w u + JE u) ≠ 0) := by
    intro k
    -- Ball strictly inside `B³`
    have hcont_sq : Continuous sqNorm3 := isSmoothC2_sqNorm3.cont
    have hev_lt1 : ∀ᶠ z in nhds (pts k), sqNorm3 z < 1 :=
      hcont_sq.continuousAt.eventually (Iio_mem_nhds (hpts_lt1 k))
    rw [Metric.eventually_nhds_iff] at hev_lt1
    obtain ⟨r_b0, hr_b0_pos, hr_b0⟩ := hev_lt1
    let r_b : ℝ := r_b0 / 2
    have hr_b_pos : 0 < r_b := half_pos hr_b0_pos
    have hball_lt1 : ∀ z ∈ Metric.closedBall (pts k) r_b, sqNorm3 z < 1 := fun z hz =>
      hr_b0 (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (half_lt_self hr_b0_pos))
    -- Separation radius from other equilibria
    have hsep : ∃ r_sep : ℝ, 0 < r_sep ∧ ∀ k' : Fin N, k' ≠ k → 3 * r_sep ≤ dist (pts k) (pts k') := by
      let S := Finset.univ.erase k
      by_cases hS : S.Nonempty
      · let m := S.inf' hS (fun k' => dist (pts k) (pts k'))
        have hm_pos : 0 < m := by
          rw [Finset.lt_inf'_iff]
          intro k' hk'
          exact dist_pos.mpr fun h => (Finset.ne_of_mem_erase hk') (hpts_inj h).symm
        refine ⟨m / 3, by positivity, fun k' hne => ?_⟩
        have hle : m ≤ dist (pts k) (pts k') := Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
        linarith
      · refine ⟨1, zero_lt_one, fun k' hne => absurd ⟨k', Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩⟩ hS⟩
    obtain ⟨r_sep, hr_sep_pos, hr_sep⟩ := hsep
    let ρ_max : ℝ := min r_b r_sep
    have hρ_max_pos : 0 < ρ_max := lt_min hr_b_pos hr_sep_pos
    have hG0 : ∀ i : Fin 3, coulombPotentialGrad a w (pts k) i = 0 := fun i => by
      rw [← grad3D_coulombPotential a w (hpts_nd k).1.1 i]
      exact (hpts_nd k).1.2 i
    have hdet : Matrix.det (coulombPotentialHess a w (pts k)) ≠ 0 := by
      rw [← hess3D_coulombPotential a w (hpts_nd k).1.1]
      exact (hpts_nd k).2
    have hG_deriv : ∀ z ∈ Metric.closedBall (pts k) ρ_max, ∀ i l : Fin 3,
        HasDerivAt (fun s => coulombPotentialGrad a w (Function.update z l s) i)
          (coulombPotentialHess a w z i l) (z l) := by
      intro z hz i l
      have hz_lt1 : sqNorm3 z < 1 := hball_lt1 z (Metric.closedBall_subset_closedBall (min_le_left _ _) hz)
      have hne_z : ∀ j : Fin n, z ≠ a j := fun j heq => by rw [heq, ha_S2 j] at hz_lt1; linarith
      exact hasDerivAt_coulombPotentialGrad a w hne_z i l
    have hJG_cont : ∀ i l : Fin 3, ContinuousAt (fun z => coulombPotentialHess a w z i l) (pts k) :=
      fun i l => continuousAt_coulombPotentialHess a w (hpts_nd k).1.1 i l
    obtain ⟨ρ, hρ_pos, hρ_le_max, δ, hδ_pos, hpers⟩ :=
      smooth_banach_persistence_local hρ_max_pos hG0 hdet hG_deriv hJG_cont
    have hρ_lt1 : ∀ z ∈ Metric.closedBall (pts k) ρ, sqNorm3 z < 1 := fun z hz =>
      hball_lt1 z (Metric.closedBall_subset_closedBall (le_trans hρ_le_max (min_le_left _ _)) hz)
    have hρ_sep : ∀ k' : Fin N, k' ≠ k → 3 * ρ ≤ dist (pts k) (pts k') := fun k' hne =>
      le_trans (by linarith [le_trans hρ_le_max (min_le_right r_b r_sep)]) (hr_sep k' hne)
    -- Compactness bound `M ≥ 0` on `|coulombKernelGrad b (pts k) i|` and `|coulombKernelHess b z i l|`
    have hcomp : IsCompact (Metric.closedBall (pts k) ρ) := isCompact_closedBall (pts k) ρ
    have hC2_ex : ∀ i l : Fin 3, ∃ C : ℝ, ∀ z ∈ Metric.closedBall (pts k) ρ,
        |coulombKernelHess b z i l| ≤ C := fun i l => by
      have hcont_on : ContinuousOn (fun z => coulombKernelHess b z i l) (Metric.closedBall (pts k) ρ) := by
        intro z hz
        have hlt1 := hρ_lt1 z hz
        have hne_b : z ≠ b := fun heq => by rw [heq, hb_S2] at hlt1; linarith
        exact (continuousAt_coulombKernelHess hne_b i l).continuousWithinAt
      obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont_on
      exact ⟨C, fun z hz => by simpa [Real.norm_eq_abs] using hC z hz⟩
    choose C2 hC2 using hC2_ex
    let M : ℝ := max 0 (max (max |coulombKernelGrad b (pts k) 0|
        (max |coulombKernelGrad b (pts k) 1| |coulombKernelGrad b (pts k) 2|))
      (max (max (C2 0 0) (max (C2 0 1) (C2 0 2)))
           (max (max (C2 1 0) (max (C2 1 1) (C2 1 2)))
                (max (C2 2 0) (max (C2 2 1) (C2 2 2))))))
    refine ⟨ρ, δ, M, hρ_pos, hδ_pos, le_max_left _ _, hρ_lt1, hρ_sep, ?_, ?_, hpers⟩
    · intro i
      have h1 : |coulombKernelGrad b (pts k) i| ≤ max |coulombKernelGrad b (pts k) 0|
          (max |coulombKernelGrad b (pts k) 1| |coulombKernelGrad b (pts k) 2|) := by
        fin_cases i
        · exact le_max_left _ _
        · exact le_trans (le_max_left _ _) (le_max_right _ _)
        · exact le_trans (le_max_right _ _) (le_max_right _ _)
      exact le_trans h1 (le_trans (le_max_left _ _) (le_max_right _ _))
    · intro z hz i l
      have h2 := hC2 i l z hz
      have hM2 : C2 i l ≤ max (max (C2 0 0) (max (C2 0 1) (C2 0 2)))
          (max (max (C2 1 0) (max (C2 1 1) (C2 1 2)))
               (max (C2 2 0) (max (C2 2 1) (C2 2 2)))) := by
        fin_cases i <;> fin_cases l
        · exact le_trans (le_max_left _ _) (le_max_left _ _)
        · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
        · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
        · exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
        · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
        · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
        · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
        · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      exact le_trans h2 (le_trans hM2 (le_trans (le_max_right _ _) (le_max_right _ _)))
  choose ρ δ M hρ_pos hδ_pos hM_nn hρ_lt1 hρ_sep hM_grad hM_hess hpers using hloc
  -- Pick ONE global `ε > 0` small enough for all `N` equilibria simultaneously!
  let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun k : Fin N => δ k / (M k + 1))
  have hε_pos : 0 < ε := by
    rw [Finset.lt_inf'_iff]
    intro k _
    exact div_pos (hδ_pos k) (by linarith [hM_nn k])
  have hε_le : ∀ k : Fin N, ε * M k ≤ δ k := fun k => by
    have hle : ε ≤ δ k / (M k + 1) := Finset.inf'_le _ (Finset.mem_univ k)
    have hM1_pos : 0 < M k + 1 := by linarith [hM_nn k]
    have hmul : ε * (M k + 1) ≤ δ k := (le_div_iff₀ hM1_pos).mp hle
    linarith [hε_pos]
  let w' : Fin (n + 1) → ℝ := Fin.snoc w ε
  have hw'_pos : ∀ j : Fin (n + 1), 0 < w' j := fun j =>
    Fin.lastCases (by simpa [w'] using hε_pos) (fun i => by simpa [w'] using hw_pos i) j
  let E : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun z i => ε * coulombKernelGrad b z i
  let JE : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun z =>
    Matrix.of fun i l => ε * coulombKernelHess b z i l
  have hgrad_snoc : ∀ z i, coulombPotentialGrad a' w' z i = coulombPotentialGrad a w z i + E z i := fun z i => by
    unfold coulombPotentialGrad
    rw [Fin.sum_univ_castSucc]
    simp [a', w', E]
  have hhess_snoc : ∀ z, coulombPotentialHess a' w' z = coulombPotentialHess a w z + JE z := fun z => by
    ext i l
    unfold coulombPotentialHess
    simp only [Matrix.add_apply, Matrix.of_apply, JE]
    rw [Fin.sum_univ_castSucc]
    simp [a', w']
  have hsol : ∀ k : Fin N,
      ∃ u ∈ Metric.closedBall (pts k) (ρ k),
        (∀ i : Fin 3, coulombPotentialGrad a w u i + E u i = 0) ∧
        Matrix.det (coulombPotentialHess a w u + JE u) ≠ 0 := fun k => by
    apply hpers k E JE
    · intro z hz i l
      have hlt1 := hρ_lt1 k z hz
      have hne_b : z ≠ b := fun heq => by rw [heq, hb_S2] at hlt1; linarith
      exact (hasDerivAt_coulombKernelGrad hne_b i l).const_mul ε
    · intro i
      dsimp only [E]
      rw [abs_mul, abs_of_pos hε_pos]
      exact le_trans (mul_le_mul_of_nonneg_left (hM_grad k i) (le_of_lt hε_pos)) (hε_le k)
    · intro z hz i l
      dsimp only [JE]; simp only [Matrix.of_apply]
      rw [abs_mul, abs_of_pos hε_pos]
      exact le_trans (mul_le_mul_of_nonneg_left (hM_hess k z hz i l) (le_of_lt hε_pos)) (hε_le k)
  choose pts' hpts'_mem hpts'_grad hpts'_det using hsol
  have hpts'_nd' : ∀ k, IsNondegenerateCoulombEq a' w' (pts' k) := by
    intro k
    have hlt1 : sqNorm3 (pts' k) < 1 := hρ_lt1 k (pts' k) (hpts'_mem k)
    have hne' : ∀ j : Fin (n + 1), pts' k ≠ a' j := fun j heq => by
      rw [heq, ha'_S2 j] at hlt1; linarith
    refine ⟨⟨hne', fun i => ?_⟩, ?_⟩
    · rw [grad3D_coulombPotential a' w' hne' i, hgrad_snoc]
      exact hpts'_grad k i
    · rw [hess3D_coulombPotential a' w' hne', hhess_snoc]
      exact hpts'_det k
  refine ⟨a', w', pts', ha'_S2, ha'_inj, hw'_pos, ?_, ?_, hpts'_nd', fun k => (hpts'_nd' k).isIsolated⟩
  · intro k1 k2 heq
    by_contra hne
    have hd1 : dist (pts' k1) (pts k1) ≤ ρ k1 := Metric.mem_closedBall.mp (hpts'_mem k1)
    have hd2 : dist (pts' k2) (pts k2) ≤ ρ k2 := Metric.mem_closedBall.mp (hpts'_mem k2)
    have htri : dist (pts k1) (pts k2) ≤ ρ k1 + ρ k2 := by
      calc dist (pts k1) (pts k2)
          ≤ dist (pts k1) (pts' k1) + dist (pts' k1) (pts k2) := dist_triangle _ _ _
        _ = dist (pts' k1) (pts k1) + dist (pts' k2) (pts k2) := by rw [dist_comm (pts k1), heq]
        _ ≤ ρ k1 + ρ k2 := add_le_add hd1 hd2
    have hsep1 : 3 * ρ k1 ≤ dist (pts k1) (pts k2) := hρ_sep k1 k2 (Ne.symm hne)
    have hsep2 : 3 * ρ k2 ≤ dist (pts k1) (pts k2) := by
      rw [dist_comm]; exact hρ_sep k2 k1 hne
    linarith [hρ_pos k1, hρ_pos k2]
  · intro k; exact hρ_lt1 k (pts' k) (hpts'_mem k)

/-- **Iterated Positive-`S²` Monotonicity Theorem**:
    For every `m ≤ n`, `HasPositiveS2Equilibria m N → HasPositiveS2Equilibria n N`. -/
theorem coulomb_add_charges_monotonicity {m n N : ℕ} (hmn : m ≤ n)
    (h : HasPositiveS2Equilibria m N) : HasPositiveS2Equilibria n N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => simpa using h
  | succ k ih => exact coulomb_add_one_charge_monotonicity ih

/-- **All-`n` Positive-`S²` 3D Coulomb Existence Theorem**:
    For EVERY integer `n ≥ 8`, there exist `n` pairwise distinct strictly positive point charges
    on `S²` whose literal 3D Coulomb potential admits `critCount (maxDegree n)` pairwise distinct
    strictly nondegenerate equilibria inside the open unit ball `B³`. -/
theorem coulomb_positive_s2_equilibria_all_n (n : ℕ) (hn : 8 ≤ n) :
    HasPositiveS2Equilibria n (critCount (maxDegree n)) := by
  obtain ⟨hD3, hle, _⟩ := maxDegree_spec n hn
  exact coulomb_add_charges_monotonicity hle (coulomb_positive_s2_equilibria (maxDegree n) hD3)

/-- Lower bound on `M^+_{S²}(n) = maxPositiveS2Equilibria n` in `ℕ∞` for every `n ≥ 8`. -/
theorem maxPositiveS2Equilibria_ge (n : ℕ) (hn : 8 ≤ n) :
    (critCount (maxDegree n) : ENat) ≤ maxPositiveS2Equilibria n :=
  le_iSup₂_of_le (critCount (maxDegree n)) (coulomb_positive_s2_equilibria_all_n n hn) le_rfl

/-- **Headline All-`n` Asymptotic Theorem (Positive Charges on `S²`)**:
    Combines exact realization for every `D ≥ 3`, monotonicity to every integer `n ≥ 8`,
    the lower bound on `M^+_{S²}(n)` in `ℕ∞`, the exact all-`n` `n^{3/2}` asymptotic constant
    `2√2 / 3`, and the quantitative comparisons against `10n` (`D ≥ 21`) and Kintali's constant
    (`> 2621×`). -/
theorem coulomb_positive_s2_main_theorem :
    (∀ D : ℕ, 3 ≤ D → HasPositiveS2Equilibria (chargeCount D) (critCount D)) ∧
    (∀ n : ℕ, 8 ≤ n → HasPositiveS2Equilibria n (critCount (maxDegree n))) ∧
    (∀ n : ℕ, 8 ≤ n → (critCount (maxDegree n) : ENat) ≤ maxPositiveS2Equilibria n) ∧
    Filter.Tendsto (fun n : ℕ => (critCount (maxDegree n) : ℝ) / ((n : ℝ) ^ ((3 : ℝ) / 2)))
      Filter.atTop (nhds (2 * Real.sqrt 2 / 3)) ∧
    (∀ D : ℕ, 21 ≤ D → critCount D > 10 * chargeCount D) ∧
    2 * Real.sqrt 2 / 3 > 2621 * (3596 / 10000000 : ℝ) :=
  ⟨coulomb_positive_s2_equilibria,
   coulomb_positive_s2_equilibria_all_n,
   maxPositiveS2Equilibria_ge,
   asymptotic_constant_all_n_tendsto,
   beats_linear_10n_all_ge_21,
   beats_kintali_by_2621x⟩

end MaxwellPositive
