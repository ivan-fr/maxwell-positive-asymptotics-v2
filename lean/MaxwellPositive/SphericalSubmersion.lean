import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Explicit Spherical D-Design Submersion Theorem (Dual Injectivity, All D ≥ 1)

We formalize the 12-line Hermite–Fourier root-counting proof establishing that
at the explicit positive Gauss–Legendre spherical `D`-design on `S²` with
  `K = D / 2 + 1` latitudes `t₁, ..., t_K ∈ (-1, 1)` and `M = D + 1` longitudes
  `θ_s = 2 π s / (D + 1)` (total `n(D) = (⌊D/2⌋ + 1)(D + 1) = (1/2) D² + O(D)` points),
the dual evaluation map of the degree-`D` spherical harmonic moment map with respect
to `(δw, δt, δθ)` on `S²` is **injective** on the full `(D + 1)² - 1`-dimensional
space of spherical harmonics of degrees `1, ..., D`.
-/

namespace MaxwellPositive

open Complex Polynomial Finset

/-- Discrete Fourier decoupling on `M = D + 1` equally spaced angles:
    if `∑_{m ∈ [-D, D]} c(m) exp(2π i m s / (D + 1)) = 0` for all `s : Fin (D + 1)`,
    then `c(0) = 0` and `c(k) + c(k - (D + 1)) = 0` for all `1 ≤ k ≤ D`. -/
theorem dft_decouple (D : ℕ) (c : ℤ → ℂ)
    (hsum : ∀ s : Fin (D + 1),
      ∑ m ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
        c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((s : ℕ) : ℂ) / ((D + 1 : ℕ) : ℂ)) = 0) :
    c 0 = 0 ∧ ∀ k : ℕ, 1 ≤ k → k ≤ D → c (k : ℤ) + c ((k : ℤ) - ((D + 1 : ℕ) : ℤ)) = 0 := by
  set M : ℕ := D + 1
  have hM_pos : 0 < M := Nat.succ_pos D
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM_pos)
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))
  have hω_pow : ∀ (a : ℤ) (s : ℕ),
      Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (s : ℂ) / (M : ℂ)) = (ω ^ a) ^ s := by
    intro a s
    rw [← zpow_natCast (ω ^ a) s, ← zpow_mul]
    unfold ω
    rw [← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  -- Key orthogonality identity: `∑_{s=0}^{M-1} ω^{(m - r) s} = M` if `M ∣ (m - r)`, else `0`
  have horth : ∀ (r : ℤ),
      ∑ m ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
        c m * (∑ s : Fin M, (ω ^ (m - r)) ^ (s : ℕ)) = 0 := by
    intro r
    calc ∑ m ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), c m * (∑ s : Fin M, (ω ^ (m - r)) ^ (s : ℕ))
        = ∑ m ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), ∑ s : Fin M, c m * (ω ^ (m - r)) ^ (s : ℕ) := by
          refine Finset.sum_congr rfl fun m _ => Finset.mul_sum _ _ _
      _ = ∑ s : Fin M, ∑ m ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), c m * (ω ^ (m - r)) ^ (s : ℕ) :=
          Finset.sum_comm
      _ = ∑ s : Fin M, (ω ^ (-r)) ^ (s : ℕ) *
            (∑ m ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), c m * (ω ^ m) ^ (s : ℕ)) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          have hmul : (ω ^ (-r)) ^ (s : ℕ) * (ω ^ m) ^ (s : ℕ) = (ω ^ (m - r)) ^ (s : ℕ) := by
            rw [← mul_pow, ← zpow_add₀ (Complex.exp_ne_zero _), show -r + m = m - r by ring]
          calc c m * (ω ^ (m - r)) ^ (s : ℕ)
              = c m * ((ω ^ (-r)) ^ (s : ℕ) * (ω ^ m) ^ (s : ℕ)) := by rw [hmul]
            _ = (ω ^ (-r)) ^ (s : ℕ) * (c m * (ω ^ m) ^ (s : ℕ)) := by ring
      _ = ∑ s : Fin M, (ω ^ (-r)) ^ (s : ℕ) * 0 := by
          refine Finset.sum_congr rfl fun s _ => ?_
          congr 1
          convert hsum s using 1
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [hω_pow m s]
      _ = 0 := by simp
  have hgeom : ∀ (d : ℤ),
      ∑ s : Fin M, (ω ^ d) ^ (s : ℕ) = if (M : ℤ) ∣ d then (M : ℂ) else 0 := by
    intro d
    split_ifs with hd
    · rcases hd with ⟨q, hq⟩
      have h1 : ω ^ d = 1 := by
        rw [hq]
        unfold ω
        rw [← Complex.exp_int_mul]
        have : (((M : ℤ) * q : ℤ) : ℂ) * (2 * Real.pi * Complex.I / (M : ℂ)) =
            (q : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast
          field_simp [hM_ne]
        rw [this, Complex.exp_int_mul_two_pi_mul_I]
      simp [h1]
    · have hne1 : ω ^ d ≠ 1 := by
        intro h1
        unfold ω at h1
        rw [← Complex.exp_int_mul, Complex.exp_eq_one_iff] at h1
        rcases h1 with ⟨q, hq⟩
        have hpiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
        have hq' : ((d : ℂ) / (M : ℂ)) * (2 * Real.pi * Complex.I) =
            (q : ℂ) * (2 * Real.pi * Complex.I) := by
          calc ((d : ℂ) / (M : ℂ)) * (2 * Real.pi * Complex.I)
              = (d : ℂ) * (2 * Real.pi * Complex.I / (M : ℂ)) := by ring
            _ = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
        have hdiv : (d : ℂ) / (M : ℂ) = (q : ℂ) := mul_right_cancel₀ hpiI hq'
        have hmul : (d : ℂ) = (M : ℂ) * (q : ℂ) := by
          rw [div_eq_iff hM_ne] at hdiv
          exact hdiv.trans (mul_comm _ _)
        have hint : d = (M : ℤ) * q := by exact_mod_cast hmul
        exact hd ⟨q, hint⟩
      rw [Fin.sum_univ_eq_sum_range (fun s => (ω ^ d) ^ s)]
      rw [geom_sum_eq hne1]
      have hpowM : (ω ^ d) ^ M = 1 := by
        rw [← zpow_natCast (ω ^ d) M, ← zpow_mul]
        unfold ω
        rw [← Complex.exp_int_mul]
        have : ((d * (M : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I / (M : ℂ)) =
            (d : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast
          field_simp [hM_ne]
        rw [this, Complex.exp_int_mul_two_pi_mul_I]
      rw [hpowM, sub_self, zero_div]
  constructor
  · -- r = 0: only m = 0 in [-D, D] is divisible by M = D + 1
    have h0 := horth 0
    simp only [sub_zero, hgeom] at h0
    have hsingle : ∑ m ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
        c m * (if (M : ℤ) ∣ m then (M : ℂ) else 0) = c 0 * (M : ℂ) := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro m hm hm0
        rw [Finset.mem_Icc] at hm
        have hndiv : ¬ ((M : ℤ) ∣ m) := by
          rintro ⟨q, hq⟩
          have hMeq : (M : ℤ) = (D : ℤ) + 1 := by omega
          have : q = 0 := by nlinarith
          exact hm0 (by rw [hq, this, mul_zero])
        simp [hndiv]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [hsingle] at h0
    exact (mul_eq_zero.mp h0).resolve_right hM_ne
  · -- r = k (1 ≤ k ≤ D): only m = k and m = k - M in [-D, D] satisfy M ∣ (m - k)
    intro k hk1 hkD
    have hk := horth (k : ℤ)
    simp only [hgeom] at hk
    set k' : ℤ := (k : ℤ) - (M : ℤ)
    have hpair : ∑ m ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
        c m * (if (M : ℤ) ∣ (m - (k : ℤ)) then (M : ℂ) else 0) =
        (c (k : ℤ) + c k') * (M : ℂ) := by
      have hsub : ({(k : ℤ), k'} : Finset ℤ) ⊆ Finset.Icc (-(D : ℤ)) (D : ℤ) := by
        intro m hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rw [Finset.mem_Icc]
        rcases hm with rfl | rfl <;> omega
      rw [← Finset.sum_subset hsub]
      · have hne : (k : ℤ) ≠ k' := by omega
        rw [Finset.sum_pair hne]
        have hd2 : (M : ℤ) ∣ (k' - (k : ℤ)) := ⟨-1, by omega⟩
        simp [hd2]
        ring
      · intro m hm hnot
        rw [Finset.mem_Icc] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hndiv : ¬ ((M : ℤ) ∣ (m - (k : ℤ))) := by
          rintro ⟨q, hq⟩
          have hMeq : (M : ℤ) = (D : ℤ) + 1 := by omega
          have hq_lo : -2 < q := by nlinarith
          have hq_hi : q < 1 := by nlinarith
          have hq_cases : q = 0 ∨ q = -1 := by omega
          rcases hq_cases with rfl | rfl
          · exact hnot.1 (by omega)
          · exact hnot.2 (by omega)
        simp [hndiv]
    rw [hpair] at hk
    exact (mul_eq_zero.mp hk).resolve_right hM_ne

/-- Simple root-counting: a polynomial of degree `< K` vanishing at `K` distinct points is `0`. -/
lemma poly_eq_zero_of_roots (K : ℕ) (t : Fin K → ℝ) (ht : Function.Injective t)
    (p : Polynomial ℂ) (hdeg : p.natDegree < K)
    (hval : ∀ a : Fin K, p.eval (t a : ℂ) = 0) : p = 0 := by
  by_contra hp
  let S : Finset ℂ := Finset.univ.image (fun a : Fin K => (t a : ℂ))
  have hcard : S.card = K := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact ht (Complex.ofReal_injective hab)
  have hsub : S.val ⊆ p.roots := by
    intro z hz
    rw [Finset.mem_val, Finset.mem_image] at hz
    rcases hz with ⟨a, _, rfl⟩
    rw [Polynomial.mem_roots hp]
    exact hval a
  have hle : K ≤ p.roots.card := by
    rw [← hcard]
    exact Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub)
  have hroots := Polynomial.card_roots' p
  omega

/-- Hermite root-counting: a polynomial of degree `< 2K` vanishing together with its
    derivative at `K` distinct points is `0`. -/
lemma poly_eq_zero_of_double_roots (K : ℕ) (t : Fin K → ℝ) (ht : Function.Injective t)
    (p : Polynomial ℂ) (hdeg : p.natDegree < 2 * K)
    (hval : ∀ a : Fin K, p.eval (t a : ℂ) = 0)
    (hder : ∀ a : Fin K, p.derivative.eval (t a : ℂ) = 0) : p = 0 := by
  by_contra hp
  let S : Finset ℂ := Finset.univ.image (fun a : Fin K => (t a : ℂ))
  have hcard : S.card = K := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact ht (Complex.ofReal_injective hab)
  -- Each `z ∈ S` has multiplicity ≥ 2 in `p.roots`
  have hmult : ∀ z ∈ S, 2 ≤ p.roots.count z := by
    intro z hz
    rw [Finset.mem_image] at hz
    rcases hz with ⟨a, _, rfl⟩
    rw [Polynomial.count_roots]
    have h1 : (X - C (t a : ℂ)) ∣ p := Polynomial.dvd_iff_isRoot.mpr (hval a)
    rcases h1 with ⟨q, hq⟩
    have hq_val : q.eval (t a : ℂ) = 0 := by
      have hdp := congrArg (fun r => r.derivative.eval (t a : ℂ)) hq
      simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at hdp
      rw [hder a] at hdp
      exact hdp.symm
    have h2 : (X - C (t a : ℂ)) ∣ q := Polynomial.dvd_iff_isRoot.mpr hq_val
    rcases h2 with ⟨r, hr⟩
    have hpr : p = (X - C (t a : ℂ)) * ((X - C (t a : ℂ)) * r) := by rw [hq, hr]
    have hmul_ne1 : (X - C (t a : ℂ)) * ((X - C (t a : ℂ)) * r) ≠ 0 := by rw [← hpr]; exact hp
    have hmul_ne2 : (X - C (t a : ℂ)) * r ≠ 0 := right_ne_zero_of_mul hmul_ne1
    rw [hpr, Polynomial.rootMultiplicity_mul hmul_ne1, Polynomial.rootMultiplicity_mul hmul_ne2,
      Polynomial.rootMultiplicity_X_sub_C]
    simp only [↓reduceIte]
    omega
  have hsum_le : ∑ z ∈ S, 2 ≤ ∑ z ∈ S, p.roots.count z := Finset.sum_le_sum hmult
  have hcount_le : ∑ z ∈ S, p.roots.count z ≤ p.roots.card := by
    calc ∑ z ∈ S, p.roots.count z
        ≤ ∑ z ∈ S ∪ p.roots.toFinset, p.roots.count z :=
          Finset.sum_le_sum_of_subset (Finset.subset_union_left)
      _ = ∑ z ∈ p.roots.toFinset, p.roots.count z := by
          symm
          apply Finset.sum_subset Finset.subset_union_right
          intro z _ hz
          rw [Multiset.mem_toFinset] at hz
          exact Multiset.count_eq_zero.mpr hz
      _ = p.roots.card := by rw [← Multiset.toFinset_sum_count_eq]
  have h2K : ∑ _z ∈ S, 2 = 2 * K := by simp [hcard]; ring
  have hroots := Polynomial.card_roots' p
  omega

/--
**Main Submersion Theorem (Dual Injectivity, All `D ≥ 1`)**:
Let `K = D / 2 + 1` and `M = D + 1`, with any `K` distinct latitudes `t_a ∈ (-1, 1)`.
Consider any spherical harmonic combination of degrees `≤ D`,
  `F(t, θ) = ∑_{m=-D}^{D} (1 - t²)^{|m|/2} q_m(t) e^{i m θ}`
with `deg(q_m) ≤ D - |m|`. If `F`, `∂_t F`, and `∂_θ F` vanish at every grid point
`(t_a, 2π s / (D + 1))`, then `q_m = 0` for EVERY `m ∈ [-D, D]`.

Consequently, by finite-dimensional linear duality, the differential of the degree-`D`
spherical moment map with respect to `(δw, δt, δθ)` on `S²` at the `(⌊D/2⌋ + 1)(D + 1)`-point
Gauss–Legendre spherical `D`-design has full rank `(D + 1)² - 1` for every `D ≥ 1`.
-/
theorem spherical_submersion_dual_injective (D : ℕ) (hD : 1 ≤ D)
    (t : Fin (D / 2 + 1) → ℝ) (ht_inj : Function.Injective t)
    (ht_open : ∀ a, -1 < t a ∧ t a < 1)
    (q : ℤ → Polynomial ℂ)
    (hdeg : ∀ m ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), (q m).natDegree ≤ D - m.natAbs)
    -- Mode values `f_m(t_a) = (1 - t_a²)^{|m|/2} q_m(t_a)` and their t-derivatives:
    (hF : ∀ (a : Fin (D / 2 + 1)) (s : Fin (D + 1)),
      ∑ m ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
        (((1 - (t a) ^ 2) ^ (m.natAbs / 2 : ℕ) : ℝ) : ℂ) *
          (if Even m.natAbs then 1 else ((Real.sqrt (1 - (t a) ^ 2) : ℝ) : ℂ)) *
          (q m).eval (t a : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((s : ℕ) : ℂ) / ((D + 1 : ℕ) : ℂ)) = 0)
    (hFth : ∀ (a : Fin (D / 2 + 1)) (s : Fin (D + 1)),
      ∑ m ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
        (m : ℂ) *
          ((((1 - (t a) ^ 2) ^ (m.natAbs / 2 : ℕ) : ℝ) : ℂ) *
            (if Even m.natAbs then 1 else ((Real.sqrt (1 - (t a) ^ 2) : ℝ) : ℂ)) *
            (q m).eval (t a : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((s : ℕ) : ℂ) / ((D + 1 : ℕ) : ℂ)) = 0)
    (hFt : ∀ (a : Fin (D / 2 + 1)) (s : Fin (D + 1)),
      ∑ m ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
        ((((1 - (t a) ^ 2) ^ (m.natAbs / 2 : ℕ) : ℝ) : ℂ) *
          (if Even m.natAbs then 1 else ((Real.sqrt (1 - (t a) ^ 2) : ℝ) : ℂ)) *
          ((q m).derivative.eval (t a : ℂ) -
            ((m.natAbs : ℂ) * (t a : ℂ) / ((1 - (t a) ^ 2 : ℝ) : ℂ)) * (q m).eval (t a : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((s : ℕ) : ℂ) / ((D + 1 : ℕ) : ℂ)) = 0) :
    ∀ m ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), q m = 0 := by
  -- Non-vanishing of the latitude factor `W(m, a) = (1 - t_a²)^{|m|/2}`
  let W : ℤ → Fin (D / 2 + 1) → ℂ := fun m a =>
    (((1 - (t a) ^ 2) ^ (m.natAbs / 2 : ℕ) : ℝ) : ℂ) *
      (if Even m.natAbs then 1 else ((Real.sqrt (1 - (t a) ^ 2) : ℝ) : ℂ))
  have hW_ne : ∀ m a, W m a ≠ 0 := by
    intro m a
    have hpos : 0 < 1 - (t a) ^ 2 := by
      have ⟨h1, h2⟩ := ht_open a
      nlinarith
    have h1 : (((1 - (t a) ^ 2) ^ (m.natAbs / 2 : ℕ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (ne_of_gt hpos))
    have h2 : (if Even m.natAbs then (1 : ℂ) else ((Real.sqrt (1 - (t a) ^ 2) : ℝ) : ℂ)) ≠ 0 := by
      split_ifs
      · exact one_ne_zero
      · exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hpos))
    exact mul_ne_zero h1 h2
  -- Extract decoupled identities at each latitude `a : Fin (D / 2 + 1)`
  have hF_dec := fun a => dft_decouple D (fun m => W m a * (q m).eval (t a : ℂ)) (hF a)
  have hFth_dec := fun a => dft_decouple D (fun m => (m : ℂ) * (W m a * (q m).eval (t a : ℂ))) (hFth a)
  have hFt_dec := fun a => dft_decouple D
    (fun m => W m a * ((q m).derivative.eval (t a : ℂ) -
      ((m.natAbs : ℂ) * (t a : ℂ) / ((1 - (t a) ^ 2 : ℝ) : ℂ)) * (q m).eval (t a : ℂ))) (hFt a)
  -- Case 1: `m = 0` (`q 0` has K double roots, degree ≤ D < 2K)
  have hq0 : q 0 = 0 := by
    have hval0 : ∀ a : Fin (D / 2 + 1), (q 0).eval (t a : ℂ) = 0 := fun a =>
      (mul_eq_zero.mp (hF_dec a).1).resolve_left (hW_ne 0 a)
    have hder0 : ∀ a : Fin (D / 2 + 1), (q 0).derivative.eval (t a : ℂ) = 0 := by
      intro a
      have h := (mul_eq_zero.mp (hFt_dec a).1).resolve_left (hW_ne 0 a)
      simpa [hval0 a] using h
    have hdeg0 : (q 0).natDegree < 2 * (D / 2 + 1) := by
      have := hdeg 0 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      simp only [Int.natAbs_zero, Nat.sub_zero] at this
      omega
    exact poly_eq_zero_of_double_roots (D / 2 + 1) t ht_inj (q 0) hdeg0 hval0 hder0
  -- Case 2: paired frequencies `k ∈ {1, ..., D}` and `k' = k - (D + 1)`
  have hpair_zero : ∀ k : ℕ, 1 ≤ k → k ≤ D → q (k : ℤ) = 0 ∧ q ((k : ℤ) - ((D + 1 : ℕ) : ℤ)) = 0 := by
    intro k hk1 hkD
    set k' : ℤ := (k : ℤ) - ((D + 1 : ℕ) : ℤ)
    -- Step 2a: `(hF_dec, hFth_dec)` decouple `q k` and `q k'` at every latitude `a`!
    have hvals : ∀ a : Fin (D / 2 + 1), (q (k : ℤ)).eval (t a : ℂ) = 0 ∧ (q k').eval (t a : ℂ) = 0 := by
      intro a
      have e1 := (hF_dec a).2 k hk1 hkD
      have e2 := (hFth_dec a).2 k hk1 hkD
      have hdiff_ne : ((k : ℤ) : ℂ) - (k' : ℂ) ≠ 0 := by
        have : ((k : ℤ) : ℂ) - (k' : ℂ) = ((D + 1 : ℕ) : ℂ) := by
          simp only [k']; push_cast; ring
        rw [this]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero D)
      have hfk : W (k : ℤ) a * (q (k : ℤ)).eval (t a : ℂ) = 0 := by
        have hlin : (((k : ℤ) : ℂ) - (k' : ℂ)) * (W (k : ℤ) a * (q (k : ℤ)).eval (t a : ℂ)) = 0 := by
          linear_combination e2 - (k' : ℂ) * e1
        exact (mul_eq_zero.mp hlin).resolve_left hdiff_ne
      have hfk' : W k' a * (q k').eval (t a : ℂ) = 0 := by
        linear_combination e1 - hfk
      exact ⟨(mul_eq_zero.mp hfk).resolve_left (hW_ne _ a),
             (mul_eq_zero.mp hfk').resolve_left (hW_ne _ a)⟩
    have hval_k : ∀ a : Fin (D / 2 + 1), (q (k : ℤ)).eval (t a : ℂ) = 0 := fun a => (hvals a).1
    have hval_k' : ∀ a : Fin (D / 2 + 1), (q k').eval (t a : ℂ) = 0 := fun a => (hvals a).2
    have hmem_k : (k : ℤ) ∈ Finset.Icc (-(D : ℤ)) (D : ℤ) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hmem_k' : k' ∈ Finset.Icc (-(D : ℤ)) (D : ℤ) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hnat_k' : k'.natAbs = D + 1 - k := by omega
    by_cases hkK : k ≤ D / 2 + 1
    · have hdeg_k' : (q k').natDegree < D / 2 + 1 := by
        have := hdeg k' hmem_k'
        rw [hnat_k'] at this
        omega
      have hqk' : q k' = 0 := poly_eq_zero_of_roots (D / 2 + 1) t ht_inj (q k') hdeg_k' hval_k'
      have hder_k : ∀ a : Fin (D / 2 + 1), (q (k : ℤ)).derivative.eval (t a : ℂ) = 0 := by
        intro a
        have h := (hFt_dec a).2 k hk1 hkD
        rw [show (k : ℤ) - ((D + 1 : ℕ) : ℤ) = k' from rfl] at h
        simp only [hqk', Polynomial.derivative_zero, Polynomial.eval_zero, mul_zero, sub_zero,
          add_zero, hval_k a] at h
        exact (mul_eq_zero.mp h).resolve_left (hW_ne _ a)
      have hdeg_k : (q (k : ℤ)).natDegree < 2 * (D / 2 + 1) := by
        have := hdeg (k : ℤ) hmem_k
        simp only [Int.natAbs_natCast] at this
        omega
      exact ⟨poly_eq_zero_of_double_roots (D / 2 + 1) t ht_inj (q (k : ℤ)) hdeg_k hval_k hder_k, hqk'⟩
    · have hdeg_k : (q (k : ℤ)).natDegree < D / 2 + 1 := by
        have := hdeg (k : ℤ) hmem_k
        simp only [Int.natAbs_natCast] at this
        omega
      have hqk : q (k : ℤ) = 0 := poly_eq_zero_of_roots (D / 2 + 1) t ht_inj (q (k : ℤ)) hdeg_k hval_k
      have hder_k' : ∀ a : Fin (D / 2 + 1), (q k').derivative.eval (t a : ℂ) = 0 := by
        intro a
        have h := (hFt_dec a).2 k hk1 hkD
        rw [show (k : ℤ) - ((D + 1 : ℕ) : ℤ) = k' from rfl] at h
        simp only [hqk, Polynomial.derivative_zero, Polynomial.eval_zero, mul_zero, sub_zero,
          zero_add, hval_k' a] at h
        exact (mul_eq_zero.mp h).resolve_left (hW_ne _ a)
      have hdeg_k' : (q k').natDegree < 2 * (D / 2 + 1) := by
        have := hdeg k' hmem_k'
        rw [hnat_k'] at this
        omega
      exact ⟨hqk, poly_eq_zero_of_double_roots (D / 2 + 1) t ht_inj (q k') hdeg_k' hval_k' hder_k'⟩
  -- Combine all `m ∈ [-D, D]`
  intro m hm
  rw [Finset.mem_Icc] at hm
  by_cases hm0 : m = 0
  · rw [hm0]; exact hq0
  · by_cases hmpos : 0 < m
    · set k : ℕ := m.toNat
      have hk_eq : (k : ℤ) = m := Int.toNat_of_nonneg (by omega)
      rw [← hk_eq]
      exact (hpair_zero k (by omega) (by omega)).1
    · set k : ℕ := (m + ((D + 1 : ℕ) : ℤ)).toNat
      have hk_eq : (k : ℤ) - ((D + 1 : ℕ) : ℤ) = m := by
        have hnn : 0 ≤ m + ((D + 1 : ℕ) : ℤ) := by omega
        have := Int.toNat_of_nonneg hnn
        omega
      rw [← hk_eq]
      exact (hpair_zero k (by omega) (by omega)).2

end MaxwellPositive
