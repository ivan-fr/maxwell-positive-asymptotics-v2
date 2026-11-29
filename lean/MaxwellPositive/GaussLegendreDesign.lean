import Mathlib
import MaxwellPositive.Coulomb3D
import MaxwellPositive.ComplexHarmonicLattice
import MaxwellPositive.SphericalSubmersion

/-!
# Gauss–Legendre Spherical `D`-Design, Solid Zonal Harmonics & Algebraic Submersion Tools

This module provides the exact algebraic bridge between the literal 3D Coulomb potential on `S²`
and the spherical submersion dual-injectivity theorem (`spherical_submersion_dual_injective`):
1. **Legendre polynomials & exact polynomial Gauss–Legendre quadrature** (`gaussLegendre_quadrature`):
   Using Rodrigues' formula `P_K(X) = (1 / (2^K K!)) (d/dX)^K ((X^2 - 1)^K)`, we prove `P_K` has
   `K` strictly increasing simple roots `t_a ∈ (-1, 1)` and strictly positive Christoffel weights
   `w_a = polyInt (L_a^2) > 0` integrating every polynomial of degree `< 2K` identically.
2. **Symmetric solid zonal harmonics** (`solidZonal k a x`) and exact `invSqrtPoly` split:
   - `invSqrtPoly_eq_solidZonal_add_tail`: for `‖a‖² = 1`, `invSqrtPoly D (kernelArg a x)` equals
     `∑_{k=0}^D solidZonal k a x` plus a degree-`(D+1..2D)` polynomial tail `highDegTail D a x`.
   - `solidZonal_harmonic_a`: `Δ_a (solidZonal k a x) = 0` for all `k, a, x`.
   - `gauss_legendre_spherical_design`: the `(⌊D/2⌋ + 1)(D + 1)`-point Gauss–Legendre grid on `S²`
     with strictly positive weights `w_a / (D + 1) > 0` annihilates `solidZonal k · x` for all
     `1 ≤ k ≤ D` and all `x ∈ ℝ³` (proved via azimuthal DFT + Legendre ODE + FTC on `polyInt`).
3. **Algebraic tools for the submersion & nested harmonic realization**:
   - `harmonic_sum_zero_on_S2`: if `∑_{k=1}^D Y_k(a) = 0` on `S²` where each `Y_k` is homogeneous
     of degree `k` and 3D harmonic, then `Y_k ≡ 0` for every `k` (via iterated Laplacian of
     `‖a‖^{2r} Y_d`).
   - `poly3_s2pt_fourier_rep`: every polynomial of total degree `≤ D` in `(a₀, a₁, a₂)` evaluated
     at `s2pt t θ = (√(1 - t²) cos θ, √(1 - t²) sin θ, t)` has the exact representation
     `∑_{m=-D}^D (1 - t²)^{|m|/2} q_m(t) e^{imθ}` with `deg(q_m) ≤ D - |m|`.
   - `planeTerm_in_span_solidZonal`: every alternating-plane harmonic `planeTerm k` (`k ≥ 1`)
     lies in the `ℝ`-linear span of `{x ↦ solidZonal k a x | ‖a‖² = 1}`.
-/

namespace MaxwellPositive

open scoped BigOperators
open Polynomial Real Finset

/-! ## Section 1: Legendre Polynomials & Exact Polynomial Gauss–Legendre Quadrature -/

/-- Rodrigues' base polynomial `(X^2 - 1)^n`. -/
noncomputable def rodriguesBase (n : ℕ) : ℝ[X] := (X ^ 2 - 1) ^ n

/-- The `n`-th Legendre polynomial `P_n ∈ ℝ[X]` via Rodrigues' formula. -/
noncomputable def legendrePoly (n : ℕ) : ℝ[X] :=
  Polynomial.C ((1 : ℝ) / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ))) *
    (Polynomial.derivative^[n] (rodriguesBase n))

private lemma two_pow_mul_fact_pos (n : ℕ) : (0 : ℝ) < (2 : ℝ) ^ n * (Nat.factorial n : ℝ) :=
  mul_pos (pow_pos (by norm_num) n) (Nat.cast_pos.mpr (Nat.factorial_pos n))

private lemma natDegree_rodriguesBase (n : ℕ) : (rodriguesBase n).natDegree = 2 * n := by
  unfold rodriguesBase
  have h1 : (X ^ 2 - 1 : ℝ[X]).natDegree = 2 := by compute_degree!
  rw [Polynomial.natDegree_pow, h1]; ring

private lemma leadingCoeff_rodriguesBase (n : ℕ) : (rodriguesBase n).leadingCoeff = 1 := by
  unfold rodriguesBase
  have h1 : (X ^ 2 - 1 : ℝ[X]).leadingCoeff = 1 := by
    have hm : (X ^ 2 - 1 : ℝ[X]).Monic := by
      rw [show (X ^ 2 - 1 : ℝ[X]) = X ^ 2 + (-1) by ring]
      exact Polynomial.monic_X_pow_add (by compute_degree!)
    exact hm
  rw [Polynomial.leadingCoeff_pow, h1, one_pow]

private lemma natDegree_derivative_real {q : ℝ[X]} (hq : 0 < q.natDegree) :
    (Polynomial.derivative q).natDegree = q.natDegree - 1 ∧
    (Polynomial.derivative q).leadingCoeff ≠ 0 := by
  have hne : q ≠ 0 := by intro h; subst h; simp at hq
  have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  have hcoeff : (Polynomial.derivative q).coeff (q.natDegree - 1) ≠ 0 := by
    rw [Polynomial.coeff_derivative, show q.natDegree - 1 + 1 = q.natDegree by omega]
    exact mul_ne_zero hlc (by positivity)
  have hdeg : (Polynomial.derivative q).natDegree = q.natDegree - 1 :=
    le_antisymm (Polynomial.natDegree_derivative_le q) (Polynomial.le_natDegree_of_ne_zero hcoeff)
  exact ⟨hdeg, by rw [Polynomial.leadingCoeff, hdeg]; exact hcoeff⟩

private lemma natDegree_iterate_derivative (p : ℝ[X]) (hp : p ≠ 0) (k : ℕ) (hk : k ≤ p.natDegree) :
    (Polynomial.derivative^[k] p).natDegree = p.natDegree - k ∧
    (Polynomial.derivative^[k] p).leadingCoeff ≠ 0 := by
  induction k with
  | zero =>
    rw [Function.iterate_zero, id_eq]
    exact ⟨(Nat.sub_zero _).symm, Polynomial.leadingCoeff_ne_zero.mpr hp⟩
  | succ k ih =>
    obtain ⟨hdeg, _⟩ := ih (Nat.le_of_succ_le hk)
    have hpos : 0 < (Polynomial.derivative^[k] p).natDegree := by omega
    rw [Function.iterate_succ_apply']
    obtain ⟨hd, hlc⟩ := natDegree_derivative_real hpos
    exact ⟨by omega, hlc⟩

private lemma rodriguesBase_ne_zero (n : ℕ) : rodriguesBase n ≠ 0 := by
  rw [← Polynomial.leadingCoeff_ne_zero, leadingCoeff_rodriguesBase]; norm_num

lemma natDegree_legendrePoly (n : ℕ) : (legendrePoly n).natDegree = n := by
  unfold legendrePoly
  have hc : (1 : ℝ) / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ)) ≠ 0 :=
    one_div_ne_zero (ne_of_gt (two_pow_mul_fact_pos n))
  rw [Polynomial.natDegree_C_mul hc]
  have h := (natDegree_iterate_derivative (rodriguesBase n) (rodriguesBase_ne_zero n) n
    (by rw [natDegree_rodriguesBase]; omega)).1
  rw [natDegree_rodriguesBase] at h; omega

lemma legendrePoly_ne_zero (n : ℕ) : legendrePoly n ≠ 0 := by
  unfold legendrePoly
  have hc : (1 : ℝ) / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ)) ≠ 0 :=
    one_div_ne_zero (ne_of_gt (two_pow_mul_fact_pos n))
  apply mul_ne_zero (Polynomial.C_ne_zero.mpr hc)
  exact Polynomial.leadingCoeff_ne_zero.mp
    (natDegree_iterate_derivative (rodriguesBase n) (rodriguesBase_ne_zero n) n
      (by rw [natDegree_rodriguesBase]; omega)).2

private lemma dvd_pow_iterate_derivative {p : ℝ[X]} {a : ℝ} :
    ∀ (k m : ℕ), (X - C a) ^ m ∣ p → (X - C a) ^ (m - k) ∣ (Polynomial.derivative^[k] p)
  | 0, m, h => by simpa using h
  | k + 1, m, h => by
    rw [Function.iterate_succ_apply']
    rcases dvd_pow_iterate_derivative k m h with ⟨q, hq⟩
    by_cases hmk : m - k = 0
    · rw [show m - (k + 1) = 0 by omega]; simp
    · have hsub : m - (k + 1) = (m - k) - 1 := by omega
      rw [hsub, hq, Polynomial.derivative_mul, Polynomial.derivative_pow,
          Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
          mul_one]
      have hsplit : (X - C a) ^ (m - k) = (X - C a) ^ ((m - k) - 1) * (X - C a) := by
        rw [← pow_succ]; congr 1; omega
      rw [hsplit]
      exact ⟨C ((m - k : ℕ) : ℝ) * q + (X - C a) * Polynomial.derivative q, by ring⟩

private lemma eval_iterate_derivative_rodrigues_one (n k : ℕ) (hk : k < n) :
    (Polynomial.derivative^[k] (rodriguesBase n)).eval 1 = 0 := by
  have hdvd : (X - C (1 : ℝ)) ^ n ∣ rodriguesBase n :=
    ⟨(X + 1) ^ n, by unfold rodriguesBase; rw [← mul_pow]; congr 1; simp; ring⟩
  rcases dvd_pow_iterate_derivative k n hdvd with ⟨q, hq⟩
  rw [hq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_pow (by omega), zero_mul]

private lemma eval_iterate_derivative_rodrigues_neg_one (n k : ℕ) (hk : k < n) :
    (Polynomial.derivative^[k] (rodriguesBase n)).eval (-1) = 0 := by
  have hdvd : (X - C (-1 : ℝ)) ^ n ∣ rodriguesBase n :=
    ⟨(X - 1) ^ n, by unfold rodriguesBase; rw [← mul_pow]; congr 1; simp; ring⟩
  rcases dvd_pow_iterate_derivative k n hdvd with ⟨q, hq⟩
  rw [hq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_pow (by omega), zero_mul]

private lemma poly_rolle (p : ℝ[X]) {a b : ℝ} (hab : a < b)
    (ha : p.eval a = 0) (hb : p.eval b = 0) :
    ∃ c ∈ Set.Ioo a b, (Polynomial.derivative p).eval c = 0 := by
  obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_zero hab p.continuous.continuousOn (by rw [ha, hb])
  exact ⟨c, hc, by rwa [Polynomial.deriv] at hderiv⟩

private lemma rodrigues_iter_roots (n : ℕ) :
    ∀ k ≤ n, ∃ r : Fin k → ℝ,
      StrictMono r ∧
      (∀ i, r i ∈ Set.Ioo (-1 : ℝ) 1) ∧
      (∀ i, (Polynomial.derivative^[k] (rodriguesBase n)).eval (r i) = 0) := by
  intro k hk
  induction k with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    have hk_lt : k < n := by omega
    obtain ⟨r, hr_mono, hr_Ioo, hr_zero⟩ := ih (Nat.le_of_succ_le hk)
    let p := Polynomial.derivative^[k] (rodriguesBase n)
    let e : Fin (k + 2) → ℝ := fun j =>
      if h0 : j.val = 0 then -1
      else if hlast : j.val = k + 1 then 1
      else r ⟨j.val - 1, by omega⟩
    have he_strict : ∀ i : Fin (k + 1), e ⟨i.val, by omega⟩ < e ⟨i.val + 1, by omega⟩ := by
      intro i; dsimp only [e]
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        by_cases hk0 : k = 0
        · simp [hk0]
        · have hne : (1 : ℕ) ≠ k + 1 := by omega
          simp only [hne, ↓reduceDIte]; exact (hr_Ioo ⟨0, by omega⟩).1
      · have hne_last : i.val ≠ k + 1 := by omega
        have hne0' : i.val + 1 ≠ 0 := by omega
        simp only [hi0, hne_last, hne0', ↓reduceDIte]
        by_cases hilast : i.val + 1 = k + 1
        · simp only [hilast, ↓reduceDIte]; exact (hr_Ioo ⟨i.val - 1, by omega⟩).2
        · simp only [hilast, ↓reduceDIte]
          exact hr_mono (Fin.mk_lt_mk.mpr (by omega))
    have he_zero : ∀ j : Fin (k + 2), p.eval (e j) = 0 := by
      intro j; dsimp only [e]; split_ifs
      · exact eval_iterate_derivative_rodrigues_neg_one n k hk_lt
      · exact eval_iterate_derivative_rodrigues_one n k hk_lt
      · exact hr_zero _
    have hex : ∀ i : Fin (k + 1),
        ∃ c ∈ Set.Ioo (e ⟨i.val, by omega⟩) (e ⟨i.val + 1, by omega⟩),
          (Polynomial.derivative p).eval c = 0 := fun i =>
      poly_rolle p (he_strict i) (he_zero ⟨i.val, by omega⟩) (he_zero ⟨i.val + 1, by omega⟩)
    choose c hc_Ioo hc_zero using hex
    have he_mono : StrictMono e := by
      intro a b hab
      have hstep : ∀ d : ℕ, ∀ (x : ℕ) (hx : x + d < k + 2), d > 0 →
          e ⟨x, by omega⟩ < e ⟨x + d, hx⟩ := by
        intro d; induction d with
        | zero => intro _ _ hd; omega
        | succ d ihd =>
          intro x hx _
          by_cases hd0 : d = 0
          · subst hd0; exact he_strict ⟨x, by omega⟩
          · exact lt_trans (ihd x (by omega) (by omega))
              (by simpa [Nat.add_assoc] using he_strict ⟨x + d, by omega⟩)
      have h := hstep (b.val - a.val) a.val (by omega) (by omega)
      convert h using 2; apply Fin.ext; dsimp only; omega
    refine ⟨c, ?_, ?_, ?_⟩
    · intro i j hij
      have h1 : c i < e ⟨i.val + 1, by omega⟩ := (hc_Ioo i).2
      have h2 : e ⟨i.val + 1, by omega⟩ ≤ e ⟨j.val, by omega⟩ :=
        he_mono.monotone (Fin.mk_le_mk.mpr (by omega))
      have h3 : e ⟨j.val, by omega⟩ < c j := (hc_Ioo j).1
      linarith
    · intro i
      have hge : (-1 : ℝ) ≤ e ⟨i.val, by omega⟩ := by
        have h0 : e ⟨0, by omega⟩ = -1 := by simp [e]
        rw [← h0]; exact he_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le i.val))
      have hle : e ⟨i.val + 1, by omega⟩ ≤ 1 := by
        have h1 : e ⟨k + 1, by omega⟩ = 1 := by simp [e]
        rw [← h1]; exact he_mono.monotone (Fin.mk_le_mk.mpr (by omega))
      exact ⟨lt_of_le_of_lt hge (hc_Ioo i).1, lt_of_lt_of_le (hc_Ioo i).2 hle⟩
    · intro i; rw [Function.iterate_succ_apply']; exact hc_zero i

/-- For every `n`, `legendrePoly n` has `n` strictly increasing roots in `(-1, 1)`. -/
theorem legendrePoly_roots (n : ℕ) :
    ∃ r : Fin n → ℝ, StrictMono r ∧ (∀ i, r i ∈ Set.Ioo (-1 : ℝ) 1) ∧
      (∀ i, (legendrePoly n).eval (r i) = 0) := by
  obtain ⟨r, hmono, hIoo, hzero⟩ := rodrigues_iter_roots n n (le_refl n)
  exact ⟨r, hmono, hIoo, fun i => by unfold legendrePoly; rw [Polynomial.eval_mul, hzero i, mul_zero]⟩

/-- Polynomial antiderivative `∫₀^X p(t) dt`. -/
noncomputable def polyAntideriv (p : ℝ[X]) : ℝ[X] :=
  ∑ i ∈ Finset.range (p.natDegree + 1),
    Polynomial.C (p.coeff i / ((i : ℝ) + 1)) * X ^ (i + 1)

lemma derivative_polyAntideriv (p : ℝ[X]) :
    Polynomial.derivative (polyAntideriv p) = p := by
  ext n
  unfold polyAntideriv
  rw [Polynomial.derivative_sum]; change (Polynomial.lcoeff ℝ n) (∑ i ∈ Finset.range (p.natDegree + 1), _) = _; rw [map_sum]; simp only [Polynomial.lcoeff_apply]
  have hterm : ∀ i : ℕ,
      (Polynomial.derivative (Polynomial.C (p.coeff i / ((i : ℝ) + 1)) * X ^ (i + 1))).coeff n =
      if i = n then p.coeff n else 0 := by
    intro i
    rw [Polynomial.derivative_C_mul_X_pow]
    simp only [Nat.add_sub_cancel, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases h : i = n
    · subst h; simp only [↓reduceIte]; push_cast
      have hne : (i : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]
    · simp [h, Ne.symm h]
  simp_rw [hterm]
  by_cases hn : n < p.natDegree + 1
  · rw [Finset.sum_ite_eq' (Finset.range (p.natDegree + 1)) n]
    simp [Finset.mem_range.mpr hn]
  · rw [Finset.sum_eq_zero]
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    · intro i hi; rw [Finset.mem_range] at hi; simp [show i ≠ n by omega]

/-- Exact definite integral `∫_{-1}^1 p(t) dt` defined algebraically on `ℝ[X]`. -/
noncomputable def polyInt (p : ℝ[X]) : ℝ :=
  (polyAntideriv p).eval 1 - (polyAntideriv p).eval (-1)

lemma polyInt_eq_of_derivative {F p : ℝ[X]} (hF : Polynomial.derivative F = p) :
    polyInt p = F.eval 1 - F.eval (-1) := by
  have hdiff : Polynomial.derivative (polyAntideriv p - F) = 0 := by
    rw [Polynomial.derivative_sub, derivative_polyAntideriv, hF, sub_self]
  have hconst : ∃ c : ℝ, polyAntideriv p - F = Polynomial.C c := by
    have hdeg : (polyAntideriv p - F).natDegree = 0 := by
      by_contra hne
      have hpos : 0 < (polyAntideriv p - F).natDegree := Nat.pos_of_ne_zero hne
      have hlc := (natDegree_derivative_real hpos).2
      rw [hdiff] at hlc
      exact hlc rfl
    exact ⟨(polyAntideriv p - F).coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hdeg⟩
  rcases hconst with ⟨c, hc⟩
  have h1 := congrArg (fun q : ℝ[X] => q.eval 1) hc
  have h2 := congrArg (fun q : ℝ[X] => q.eval (-1)) hc
  simp only [Polynomial.eval_sub, Polynomial.eval_C] at h1 h2
  unfold polyInt; linarith

lemma polyInt_add (p q : ℝ[X]) : polyInt (p + q) = polyInt p + polyInt q := by
  rw [polyInt_eq_of_derivative (F := polyAntideriv p + polyAntideriv q)
    (by rw [Polynomial.derivative_add, derivative_polyAntideriv, derivative_polyAntideriv])]
  simp only [Polynomial.eval_add]; unfold polyInt; ring

lemma polyInt_sub (p q : ℝ[X]) : polyInt (p - q) = polyInt p - polyInt q := by
  rw [polyInt_eq_of_derivative (F := polyAntideriv p - polyAntideriv q)
    (by rw [Polynomial.derivative_sub, derivative_polyAntideriv, derivative_polyAntideriv])]
  simp only [Polynomial.eval_sub]; unfold polyInt; ring

lemma polyInt_C_mul (c : ℝ) (p : ℝ[X]) : polyInt (Polynomial.C c * p) = c * polyInt p := by
  rw [polyInt_eq_of_derivative (F := Polynomial.C c * polyAntideriv p)
    (by rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
            derivative_polyAntideriv])]
  simp only [Polynomial.eval_mul, Polynomial.eval_C]; unfold polyInt; ring

lemma polyInt_zero : polyInt 0 = 0 := by
  rw [polyInt_eq_of_derivative (F := 0) (by simp)]; simp

lemma polyInt_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) :
    polyInt (∑ i ∈ s, f i) = ∑ i ∈ s, polyInt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyInt_zero]
  | @insert a t ha ih => rw [Finset.sum_insert ha, polyInt_add, ih, Finset.sum_insert ha]

lemma polyInt_derivative (p : ℝ[X]) : polyInt (Polynomial.derivative p) = p.eval 1 - p.eval (-1) :=
  polyInt_eq_of_derivative rfl

lemma polyInt_ibp (p q : ℝ[X]) :
    polyInt (p * Polynomial.derivative q) =
      (p * q).eval 1 - (p * q).eval (-1) - polyInt (Polynomial.derivative p * q) := by
  have h := polyInt_derivative (p * q)
  rw [Polynomial.derivative_mul, polyInt_add] at h
  linarith

/-- Iterated integration by parts: `polyInt (q * derivative^[k] (rodriguesBase n)) = 0`
    whenever `k ≤ n` and `q.natDegree < k` (or more generally `derivative^[k] q = 0`). -/
lemma polyInt_mul_iterate_rodrigues (n : ℕ) :
    ∀ k ≤ n, ∀ q : ℝ[X],
      polyInt (q * Polynomial.derivative^[k] (rodriguesBase n)) =
        (-1 : ℝ) ^ k * polyInt (Polynomial.derivative^[k] q * rodriguesBase n) := by
  intro k hk
  induction k with
  | zero => intro q; simp
  | succ k ih =>
    intro q
    rw [Function.iterate_succ_apply' (f := Polynomial.derivative) k (rodriguesBase n)]
    rw [polyInt_ibp]
    have h1 : (q * Polynomial.derivative^[k] (rodriguesBase n)).eval 1 = 0 := by
      rw [Polynomial.eval_mul, eval_iterate_derivative_rodrigues_one n k (by omega), mul_zero]
    have h2 : (q * Polynomial.derivative^[k] (rodriguesBase n)).eval (-1) = 0 := by
      rw [Polynomial.eval_mul, eval_iterate_derivative_rodrigues_neg_one n k (by omega), mul_zero]
    rw [h1, h2, sub_self, zero_sub, ih (Nat.le_of_succ_le hk) (Polynomial.derivative q)]
    rw [Function.iterate_succ_apply]
    ring

lemma iterate_derivative_eq_zero_of_natDegree_lt :
    ∀ (k : ℕ) (q : ℝ[X]), q.natDegree < k → Polynomial.derivative^[k] q = 0
  | 0, _, h => by omega
  | k + 1, q, h => by
    rw [Function.iterate_succ_apply]
    by_cases hq0 : q.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hq0, Polynomial.derivative_C]
      clear h hq0
      induction k with
      | zero => simp
      | succ m ihm => rw [Function.iterate_succ_apply', ihm, Polynomial.derivative_zero]
    · have hpos : 0 < q.natDegree := Nat.pos_of_ne_zero hq0
      have hd := (natDegree_derivative_real hpos).1
      exact iterate_derivative_eq_zero_of_natDegree_lt k (Polynomial.derivative q) (by omega)

/-- Orthogonality of `legendrePoly n`: `polyInt (q * legendrePoly n) = 0` for every `deg(q) < n`. -/
lemma polyInt_mul_legendrePoly_eq_zero (n : ℕ) (q : ℝ[X]) (hq : q.natDegree < n) :
    polyInt (q * legendrePoly n) = 0 := by
  unfold legendrePoly
  have hmul : q * (Polynomial.C ((1 : ℝ) / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ))) *
      Polynomial.derivative^[n] (rodriguesBase n)) =
      Polynomial.C ((1 : ℝ) / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ))) *
      (q * Polynomial.derivative^[n] (rodriguesBase n)) := by ring
  rw [hmul, polyInt_C_mul, polyInt_mul_iterate_rodrigues n n (le_refl n) q,
      iterate_derivative_eq_zero_of_natDegree_lt n q hq, zero_mul, polyInt_zero]
  ring

/-- Strict positivity: `polyInt (p ^ 2) > 0` for every nonzero polynomial `p : ℝ[X]`. -/
lemma polyInt_sq_pos {p : ℝ[X]} (hp : p ≠ 0) : 0 < polyInt (p ^ 2) := by
  let F : ℝ → ℝ := fun t => (polyAntideriv (p ^ 2)).eval t
  have hF_deriv : ∀ t : ℝ, HasDerivAt F ((p.eval t) ^ 2) t := fun t => by
    have h := (polyAntideriv (p ^ 2)).hasDerivAt t
    rw [derivative_polyAntideriv, Polynomial.eval_pow] at h
    exact h
  have hF_mono : Monotone F := monotone_of_deriv_nonneg
    (fun t => (hF_deriv t).differentiableAt)
    (fun t => by rw [(hF_deriv t).deriv]; exact sq_nonneg _)
  -- Pick `c ∈ (-1, 1)` where `p.eval c ≠ 0` (since `p` has finitely many roots!)
  have hex_c : ∃ c ∈ Set.Ioo (-1 : ℝ) 1, p.eval c ≠ 0 := by
    by_contra hall
    push Not at hall
    -- `p` vanishes on the infinite set `Ioo (-1) 1`, contradicting `p ≠ 0`
    have hfin : (p.roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
    have hinf : (Set.Ioo (-1 : ℝ) 1).Infinite := Set.Ioo_infinite (by norm_num)
    have hsub : Set.Ioo (-1 : ℝ) 1 ⊆ (p.roots.toFinset : Set ℝ) := fun x hx => by
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot.def]
      exact hall x hx
    exact hinf (hfin.subset hsub)
  obtain ⟨c, hc, hpc_ne⟩ := hex_c
  have hpos : 0 < (p.eval c) ^ 2 := sq_pos_of_ne_zero hpc_ne
  -- Since `F'(c) > 0`, there exists `t₁ ∈ (c, 1)` with `F c < F t₁`
  have htend := (hF_deriv c).tendsto_slope_zero_right
  have hev : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < h⁻¹ * (F (c + h) - F c) :=
    htend.eventually (Ioi_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε_pos, hε⟩ := hev
  let δ : ℝ := min (ε / 2) ((1 - c) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (half_pos (by linarith [hc.2]))
  have hδ_dist : dist δ 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
  have hslope_pos : 0 < δ⁻¹ * (F (c + δ) - F c) := hε hδ_dist hδ_pos
  have hF_lt : F c < F (c + δ) := by
    have hmul := mul_pos hδ_pos hslope_pos
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hδ_pos), one_mul] at hmul
    linarith
  have hle1 : F (-1) ≤ F c := hF_mono (le_of_lt hc.1)
  have hle2 : F (c + δ) ≤ F 1 := hF_mono (by linarith [min_le_right (ε / 2) ((1 - c) / 2), hc.2])
  change 0 < F 1 - F (-1)
  linarith

/-- **Legendre ODE Integral Vanishing**: if `q : ℝ[X]` satisfies
    `((1 - X^2) * q')' + k(k + 1) q = 0` with `k ≥ 1`, then `polyInt q = 0`! -/
lemma polyInt_eq_zero_of_legendre_ode (k : ℕ) (hk : 1 ≤ k) (q : ℝ[X])
    (hode : Polynomial.derivative ((1 - X ^ 2) * Polynomial.derivative q) +
      Polynomial.C ((k : ℝ) * ((k : ℝ) + 1)) * q = 0) :
    polyInt q = 0 := by
  have h0 := congrArg polyInt hode
  rw [polyInt_add, polyInt_C_mul, polyInt_zero, polyInt_derivative] at h0
  have he1 : ((1 - X ^ 2) * Polynomial.derivative q).eval 1 = 0 := by simp
  have he2 : ((1 - X ^ 2) * Polynomial.derivative q).eval (-1) = 0 := by simp
  rw [he1, he2, sub_self, zero_add] at h0
  have hk_ne : (k : ℝ) * ((k : ℝ) + 1) ≠ 0 := by positivity
  exact (mul_eq_zero.mp h0).resolve_left hk_ne

/-- Lagrange basis polynomial `L_a(X) = ∏_{b ≠ a} (X - t_b) / (t_a - t_b)`. -/
noncomputable def lagrangeBasis {K : ℕ} (t : Fin K → ℝ) (a : Fin K) : ℝ[X] :=
  ∏ b ∈ Finset.univ.erase a, Polynomial.C ((t a - t b)⁻¹) * (X - Polynomial.C (t b))

lemma lagrangeBasis_eval_self {K : ℕ} {t : Fin K → ℝ} (ht : Function.Injective t) (a : Fin K) :
    (lagrangeBasis t a).eval (t a) = 1 := by
  unfold lagrangeBasis
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_one
  intro b hb
  have hne : t a - t b ≠ 0 := sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hb) (ht h).symm
  simp [inv_mul_cancel₀ hne]

lemma lagrangeBasis_eval_ne {K : ℕ} {t : Fin K → ℝ} {a b : Fin K} (hab : b ≠ a) :
    (lagrangeBasis t a).eval (t b) = 0 := by
  unfold lagrangeBasis
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ b⟩) (by simp)

lemma lagrangeBasis_natDegree_le {K : ℕ} (t : Fin K → ℝ) (a : Fin K) :
    (lagrangeBasis t a).natDegree ≤ K - 1 := by
  unfold lagrangeBasis
  calc (∏ b ∈ Finset.univ.erase a, (Polynomial.C ((t a - t b)⁻¹) * ((X : ℝ[X]) - Polynomial.C (t b)))).natDegree
      ≤ ∑ b ∈ Finset.univ.erase a, (Polynomial.C ((t a - t b)⁻¹) * ((X : ℝ[X]) - Polynomial.C (t b))).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _b ∈ Finset.univ.erase a, 1 := Finset.sum_le_sum fun b _ =>
        le_trans (Polynomial.natDegree_C_mul_le _ _) (Polynomial.natDegree_X_sub_C_le (t b))
    _ = (Finset.univ.erase a).card := by simp
    _ = K - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]

lemma real_poly_eq_zero_of_roots {K : ℕ} (t : Fin K → ℝ) (ht : Function.Injective t)
    (p : ℝ[X]) (hdeg : p.natDegree < K) (hval : ∀ a : Fin K, p.eval (t a) = 0) :
    p = 0 := by
  by_contra hp
  have hsub : Finset.univ.image t ⊆ p.roots.toFinset := fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    simp [Polynomial.mem_roots hp, Polynomial.IsRoot.def, hval a]
  have hcard : K ≤ p.roots.card := calc
    K = (Finset.univ.image t).card := by rw [Finset.card_image_of_injective _ ht, Finset.card_fin]
    _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
  have := Polynomial.card_roots' p
  omega

lemma lagrange_interpolation {K : ℕ} (hK : 1 ≤ K) (t : Fin K → ℝ) (ht : Function.Injective t)
    (R : ℝ[X]) (hR : R.natDegree < K) :
    R = ∑ a : Fin K, Polynomial.C (R.eval (t a)) * lagrangeBasis t a := by
  let S : ℝ[X] := ∑ a : Fin K, Polynomial.C (R.eval (t a)) * lagrangeBasis t a
  have hS_deg : S.natDegree < K := by
    have hle : S.natDegree ≤ K - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ =>
        le_trans (Polynomial.natDegree_C_mul_le _ _) (lagrangeBasis_natDegree_le t a)
    omega
  have hdiff_deg : (R - S).natDegree < K := lt_of_le_of_lt (Polynomial.natDegree_sub_le R S) (max_lt hR hS_deg)
  have hdiff_zero : ∀ b : Fin K, (R - S).eval (t b) = 0 := fun b => by
    rw [Polynomial.eval_sub, sub_eq_zero]
    dsimp only [S]
    rw [← Polynomial.coe_evalRingHom, map_sum]; simp only [Polynomial.coe_evalRingHom]
    rw [Finset.sum_eq_single b]
    · simp [lagrangeBasis_eval_self ht b]
    · intro a _ hab; simp [lagrangeBasis_eval_ne hab.symm]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  exact sub_eq_zero.mp (real_poly_eq_zero_of_roots t ht (R - S) hdiff_deg hdiff_zero)

/-- **Gauss–Legendre Quadrature Theorem**:
    For every `K ≥ 1`, there exist `K` strictly increasing nodes `t_a ∈ (-1, 1)` and strictly
    positive weights `w_a > 0` such that `polyInt f = ∑_a w_a * f.eval (t_a)` for EVERY
    polynomial `f : ℝ[X]` of degree `< 2 * K`! -/
theorem gaussLegendre_quadrature (K : ℕ) (hK : 1 ≤ K) :
    ∃ (t w : Fin K → ℝ),
      StrictMono t ∧
      (∀ a, t a ∈ Set.Ioo (-1 : ℝ) 1) ∧
      (∀ a, 0 < w a) ∧
      (∀ f : ℝ[X], f.natDegree < 2 * K → polyInt f = ∑ a : Fin K, w a * f.eval (t a)) := by
  obtain ⟨t, ht_mono, ht_Ioo, ht_root⟩ := legendrePoly_roots K
  let P : ℝ[X] := legendrePoly K
  have hP_ne : P ≠ 0 := legendrePoly_ne_zero K
  have hP_deg : P.natDegree = K := natDegree_legendrePoly K
  let w : Fin K → ℝ := fun a => polyInt ((lagrangeBasis t a) ^ 2)
  have hw_pos : ∀ a : Fin K, 0 < w a := fun a => by
    apply polyInt_sq_pos
    intro h0
    have h1 := lagrangeBasis_eval_self ht_mono.injective a
    rw [h0, Polynomial.eval_zero] at h1
    norm_num at h1
  -- Monic scaling of `P` for Euclidean division
  have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  let Pm : ℝ[X] := Polynomial.C P.leadingCoeff⁻¹ * P
  have hPm_monic : Pm.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hlc_ne]
  have hPm_deg : Pm.natDegree = K := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hlc_ne), hP_deg]
  have hPm_root : ∀ a : Fin K, Pm.eval (t a) = 0 := fun a => by
    dsimp only [Pm, P]; rw [Polynomial.eval_mul, ht_root a, mul_zero]
  have hpolyInt_mul_Pm : ∀ Q : ℝ[X], Q.natDegree < K → polyInt (Q * Pm) = 0 := fun Q hQ => by
    have heq : Q * Pm = Polynomial.C P.leadingCoeff⁻¹ * (Q * P) := by dsimp only [Pm]; ring
    rw [heq, polyInt_C_mul, polyInt_mul_legendrePoly_eq_zero K Q hQ, mul_zero]
  -- Core step: `polyInt f = ∑ a, polyInt (L_a) * f.eval (t a)` for `deg(f) < 2K`
  have hquad_raw : ∀ f : ℝ[X], f.natDegree < 2 * K →
      polyInt f = ∑ a : Fin K, polyInt (lagrangeBasis t a) * f.eval (t a) := by
    intro f hf
    let Q := f /ₘ Pm
    let R := f %ₘ Pm
    have hdiv : R + Pm * Q = f := Polynomial.modByMonic_add_div f Pm
    have hR_deg : R.natDegree < K := by
      have hlt := Polynomial.degree_modByMonic_lt f hPm_monic
      by_cases hR0 : R = 0
      · rw [hR0, Polynomial.natDegree_zero]; omega
      · rw [Polynomial.degree_eq_natDegree hR0, Polynomial.degree_eq_natDegree hPm_monic.ne_zero,
            hPm_deg] at hlt
        exact WithBot.coe_lt_coe.mp hlt
    have hQ_deg : Q.natDegree < K := by
      by_cases hQ0 : Q = 0
      · rw [hQ0, Polynomial.natDegree_zero]; omega
      · have hmul_deg : (Pm * Q).natDegree = K + Q.natDegree := by
          rw [Polynomial.natDegree_mul hPm_monic.ne_zero hQ0, hPm_deg]
        have hPmQ_eq : Pm * Q = f - R := by linear_combination hdiv
        have hle : (Pm * Q).natDegree ≤ max f.natDegree R.natDegree := by
          rw [hPmQ_eq]; exact Polynomial.natDegree_sub_le f R
        omega
    have hR_eq : R = ∑ a : Fin K, Polynomial.C (f.eval (t a)) * lagrangeBasis t a := by
      have hRf : ∀ a, R.eval (t a) = f.eval (t a) := fun a => by
        have := congrArg (fun g : ℝ[X] => g.eval (t a)) hdiv
        simp only [Polynomial.eval_add, Polynomial.eval_mul, hPm_root a, zero_mul, add_zero] at this
        exact this
      rw [lagrange_interpolation hK t ht_mono.injective R hR_deg]
      apply Finset.sum_congr rfl; intro a _; rw [hRf a]
    calc polyInt f = polyInt (R + Q * Pm) := by rw [← hdiv, mul_comm Q Pm]
      _ = polyInt R + polyInt (Q * Pm) := polyInt_add R (Q * Pm)
      _ = polyInt R := by rw [hpolyInt_mul_Pm Q hQ_deg, add_zero]
      _ = ∑ a : Fin K, f.eval (t a) * polyInt (lagrangeBasis t a) := by
            rw [hR_eq, polyInt_sum]
            apply Finset.sum_congr rfl; intro a _; exact polyInt_C_mul _ _
      _ = ∑ a : Fin K, polyInt (lagrangeBasis t a) * f.eval (t a) := by
            apply Finset.sum_congr rfl; intro a _; ring
  -- Deduce `w a = polyInt (L_a^2) = polyInt (L_a)` by applying `hquad_raw` to `L_a^2`!
  have hw_eq : ∀ a : Fin K, w a = polyInt (lagrangeBasis t a) := fun a => by
    have hdeg2 : ((lagrangeBasis t a) ^ 2).natDegree < 2 * K := by
      have h1 := lagrangeBasis_natDegree_le t a
      calc ((lagrangeBasis t a) ^ 2).natDegree ≤ 2 * (lagrangeBasis t a).natDegree :=
            Polynomial.natDegree_pow_le
        _ ≤ 2 * (K - 1) := Nat.mul_le_mul_left 2 h1
        _ < 2 * K := by omega
    dsimp only [w]
    rw [hquad_raw ((lagrangeBasis t a) ^ 2) hdeg2]
    rw [Finset.sum_eq_single a]
    · simp [lagrangeBasis_eval_self ht_mono.injective a]
    · intro b _ hba; simp [lagrangeBasis_eval_ne hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  exact ⟨t, w, ht_mono, ht_Ioo, hw_pos, fun f hf => by
    rw [hquad_raw f hf]; apply Finset.sum_congr rfl; intro a _; rw [hw_eq a]⟩

/-! ## Section 2: Symmetric Solid Zonal Harmonics & Exact `invSqrtPoly` Split -/

/-- Exact symmetric degree-`k` solid zonal harmonic in `(a, x) ∈ ℝ³ × ℝ³`:
    on `‖a‖² = 1`, `solidZonal k a x` is the homogeneous degree-`k` part in `x` of `1 / ‖x - a‖`. -/
noncomputable def solidZonal (k : ℕ) (a x : Fin 3 → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k / 2 + 1),
    binomHalf (k - j) * ((Nat.choose (k - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
      ((2 : ℝ) ^ (k - 2 * j)) * (dot3 a x) ^ (k - 2 * j) * (sqNorm3 a) ^ j * (sqNorm3 x) ^ j

lemma solidZonal_zero (a x : Fin 3 → ℝ) : solidZonal 0 a x = 1 := by
  unfold solidZonal; simp [binomHalf_zero]

lemma solidZonal_homog_x (k : ℕ) (a x : Fin 3 → ℝ) (r : ℝ) :
    solidZonal k a (r • x) = r ^ k * solidZonal k a x := by
  unfold solidZonal
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj2 : 2 * j ≤ k := by rw [Finset.mem_range] at hj; omega
  have hdot : dot3 a (r • x) = r * dot3 a x := by
    unfold dot3; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hsq : sqNorm3 (r • x) = r ^ 2 * sqNorm3 x := by
    unfold sqNorm3; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hdot, hsq, mul_pow, mul_pow, ← pow_mul]
  have hexp : r ^ (k - 2 * j) * r ^ (2 * j) = r ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hj2]
  linear_combination
    (binomHalf (k - j) * ((Nat.choose (k - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
      ((2 : ℝ) ^ (k - 2 * j)) * (dot3 a x) ^ (k - 2 * j) * (sqNorm3 a) ^ j * (sqNorm3 x) ^ j) * hexp

lemma solidZonal_homog_a (k : ℕ) (a x : Fin 3 → ℝ) (r : ℝ) :
    solidZonal k (r • a) x = r ^ k * solidZonal k a x := by
  unfold solidZonal
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj2 : 2 * j ≤ k := by rw [Finset.mem_range] at hj; omega
  have hdot : dot3 (r • a) x = r * dot3 a x := by
    unfold dot3; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hsq : sqNorm3 (r • a) = r ^ 2 * sqNorm3 a := by
    unfold sqNorm3; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hdot, hsq, mul_pow, mul_pow, ← pow_mul]
  have hexp : r ^ (k - 2 * j) * r ^ (2 * j) = r ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hj2]
  linear_combination
    (binomHalf (k - j) * ((Nat.choose (k - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
      ((2 : ℝ) ^ (k - 2 * j)) * (dot3 a x) ^ (k - 2 * j) * (sqNorm3 a) ^ j * (sqNorm3 x) ^ j) * hexp

lemma solidZonal_symm (k : ℕ) (a x : Fin 3 → ℝ) : solidZonal k a x = solidZonal k x a := by
  unfold solidZonal
  apply Finset.sum_congr rfl; intro j _
  have hdot : dot3 a x = dot3 x a := by unfold dot3; ring
  rw [hdot]; ring

lemma isSmoothC2_dot3 (a : Fin 3 → ℝ) : IsSmoothC2 (fun x => dot3 a x) := by
  have h : (fun x => dot3 a x) = (fun x => a 0 * x 0 + (a 1 * x 1 + a 2 * x 2)) := by
    ext x; unfold dot3; ring
  rw [h]
  exact isSmoothC2_add (isSmoothC2_const_mul _ (isSmoothC2_coord 0))
    (isSmoothC2_add (isSmoothC2_const_mul _ (isSmoothC2_coord 1))
      (isSmoothC2_const_mul _ (isSmoothC2_coord 2)))

lemma isSmoothC2_sqNorm3 : IsSmoothC2 sqNorm3 := by
  have h : sqNorm3 = (fun x => x 0 ^ 2 + (x 1 ^ 2 + x 2 ^ 2)) := by
    ext x; unfold sqNorm3; ring
  rw [h]
  exact isSmoothC2_add (isSmoothC2_pow (isSmoothC2_coord 0) 2)
    (isSmoothC2_add (isSmoothC2_pow (isSmoothC2_coord 1) 2)
      (isSmoothC2_pow (isSmoothC2_coord 2) 2))

lemma isSmoothC2_solidZonal (k : ℕ) (a : Fin 3 → ℝ) : IsSmoothC2 (fun x => solidZonal k a x) := by
  unfold solidZonal
  apply isSmoothC2_sum; intro j _
  exact isSmoothC2_mul
    (isSmoothC2_mul (isSmoothC2_const_mul _ (isSmoothC2_pow (isSmoothC2_dot3 a) _))
      (isSmoothC2_const _))
    (isSmoothC2_pow isSmoothC2_sqNorm3 j)

/-- Homogeneous degree-`m` (`D + 1 ≤ m ≤ 2D`) part of `invSqrtPoly D (kernelArg a x)`. -/
noncomputable def highDegTerm (D m : ℕ) (a x : Fin 3 → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m / 2 + 1),
    if m - j ≤ D then
      binomHalf (m - j) * ((Nat.choose (m - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
        ((2 : ℝ) ^ (m - 2 * j)) * (dot3 a x) ^ (m - 2 * j) * (sqNorm3 x) ^ j
    else 0

/-- Total higher-degree (`D + 1 .. 2D`) polynomial tail of `invSqrtPoly D (kernelArg a x)`. -/
noncomputable def highDegTail (D : ℕ) (a x : Fin 3 → ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc (D + 1) (2 * D), highDegTerm D m a x

lemma highDegTerm_homog_x (D m : ℕ) (a x : Fin 3 → ℝ) (r : ℝ) :
    highDegTerm D m a (r • x) = r ^ m * highDegTerm D m a x := by
  unfold highDegTerm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j hj
  have hj2 : 2 * j ≤ m := by rw [Finset.mem_range] at hj; omega
  split_ifs
  · have hdot : dot3 a (r • x) = r * dot3 a x := by
      unfold dot3; simp only [Pi.smul_apply, smul_eq_mul]; ring
    have hsq : sqNorm3 (r • x) = r ^ 2 * sqNorm3 x := by
      unfold sqNorm3; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hdot, hsq, mul_pow, mul_pow, ← pow_mul]
    have hexp : r ^ (m - 2 * j) * r ^ (2 * j) = r ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hj2]
    linear_combination
      (binomHalf (m - j) * ((Nat.choose (m - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
        ((2 : ℝ) ^ (m - 2 * j)) * (dot3 a x) ^ (m - 2 * j) * (sqNorm3 x) ^ j) * hexp
  · ring

lemma isSmoothC2_highDegTerm (D m : ℕ) (a : Fin 3 → ℝ) : IsSmoothC2 (fun x => highDegTerm D m a x) := by
  unfold highDegTerm
  apply isSmoothC2_sum; intro j _
  split_ifs
  · exact isSmoothC2_mul (isSmoothC2_const_mul _ (isSmoothC2_pow (isSmoothC2_dot3 a) _))
      (isSmoothC2_pow isSmoothC2_sqNorm3 j)
  · exact isSmoothC2_const 0

/-- **Exact `invSqrtPoly` Split on `S²`**:
    for `sqNorm3 a = 1`, `invSqrtPoly D (kernelArg a x) = (∑_{k=0}^D solidZonal k a x) + highDegTail D a x`. -/
theorem invSqrtPoly_eq_solidZonal_add_tail (D : ℕ) {a : Fin 3 → ℝ} (ha : sqNorm3 a = 1)
    (x : Fin 3 → ℝ) :
    invSqrtPoly D (kernelArg a x) =
      (∑ k ∈ Finset.range (D + 1), solidZonal k a x) + highDegTail D a x := by
  -- Expand `(2⟨a, x⟩ - ‖x‖²)^p` via binomial theorem and reindex by total degree `m = p + j`.
  let term (p j : ℕ) : ℝ :=
    binomHalf p * ((Nat.choose p j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
      ((2 : ℝ) ^ (p - j)) * (dot3 a x) ^ (p - j) * (sqNorm3 x) ^ j
  have hLHS : invSqrtPoly D (kernelArg a x) =
      ∑ p ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (p + 1), term p j := by
    unfold invSqrtPoly kernelArg
    apply Finset.sum_congr rfl; intro p _
    rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
    rw [← Finset.sum_flip]
    apply Finset.sum_congr rfl; intro j hj
    have hjp : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hdot : dot3 x a = dot3 a x := by unfold dot3; ring
    rw [Nat.choose_symm hjp, Nat.sub_sub_self hjp, hdot, neg_eq_neg_one_mul, mul_pow, mul_pow]
    dsimp only [term]; ring
  have hRHS : (∑ k ∈ Finset.range (D + 1), solidZonal k a x) + highDegTail D a x =
      ∑ m ∈ Finset.range (2 * D + 1), ∑ j ∈ Finset.range (m / 2 + 1),
        if m - j ≤ D then term (m - j) j else 0 := by
    have hsplit : Finset.range (2 * D + 1) = Finset.range (D + 1) ∪ Finset.Icc (D + 1) (2 * D) := by
      ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range (D + 1)) (Finset.Icc (D + 1) (2 * D)) := by
      rw [Finset.disjoint_left]; intro m h1 h2
      rw [Finset.mem_range] at h1; rw [Finset.mem_Icc] at h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    congr 1
    · apply Finset.sum_congr rfl; intro k hk
      have hkD : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      unfold solidZonal
      apply Finset.sum_congr rfl; intro j hj
      have hkj : k - j ≤ D := by omega
      have hsub : k - j - j = k - 2 * j := by omega
      simp only [hkj, ↓reduceIte, term, hsub, ha, one_pow, mul_one]
    · unfold highDegTail highDegTerm
      apply Finset.sum_congr rfl; intro m _
      apply Finset.sum_congr rfl; intro j _
      have hsub : m - j - j = m - 2 * j := by omega
      simp only [term, hsub]
  rw [hLHS, hRHS]
  -- Bijection `(p, j) ↔ (p + j, j)` between `{(p, j) | p ≤ D, j ≤ p}` and `{(m, j) | m ≤ 2D, j ≤ m/2, m - j ≤ D}`
  have hS1 : (∑ p ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (p + 1), term p j) =
      ∑ q ∈ (Finset.range (D + 1)).sigma (fun p => Finset.range (p + 1)), term q.1 q.2 :=
    Finset.sum_sigma' _ _ _
  have hS2 : (∑ m ∈ Finset.range (2 * D + 1), ∑ j ∈ Finset.range (m / 2 + 1),
      if m - j ≤ D then term (m - j) j else 0) =
      ∑ q ∈ ((Finset.range (2 * D + 1)).sigma (fun m => Finset.range (m / 2 + 1))).filter (fun q => q.1 - q.2 ≤ D),
        term (q.1 - q.2) q.2 := by
    rw [Finset.sum_filter]
    exact Finset.sum_sigma' (Finset.range (2 * D + 1)) (fun m => Finset.range (m / 2 + 1))
      (fun m j => if m - j ≤ D then term (m - j) j else 0)
  rw [hS1, hS2]
  refine Finset.sum_nbij'
    (fun ⟨p, j⟩ => (⟨p + j, j⟩ : Σ m : ℕ, ℕ))
    (fun ⟨m, j⟩ => (⟨m - j, j⟩ : Σ p : ℕ, ℕ))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨p, j⟩ h
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at h ⊢
    omega
  · rintro ⟨m, j⟩ h
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at h ⊢
    omega
  · rintro ⟨p, j⟩ _
    simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]; omega
  · rintro ⟨m, j⟩ h
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at h
    simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]; omega
  · rintro ⟨p, j⟩ _
    dsimp only
    congr 1; omega

/-! ## Section 3: 3D Laplacian & Harmonicity of `solidZonal` -/

/-- The 3D Laplacian `Δ f(a) = ∑_{i=0}^2 ∂_i² f(a)` defined via `hess3D`. -/
noncomputable def laplacian3D (f : (Fin 3 → ℝ) → ℝ) (a : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, hess3D f a i i

lemma laplacian3D_add {f g : (Fin 3 → ℝ) → ℝ} (hf : IsSmoothC2 f) (hg : IsSmoothC2 g) (a : Fin 3 → ℝ) :
    laplacian3D (fun z => f z + g z) a = laplacian3D f a + laplacian3D g a := by
  unfold laplacian3D
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  have hgrad : ∀ w, grad3D (fun z => f z + g z) w i = grad3D f w i + grad3D g w i := fun w =>
    ((hf.hasDeriv1 w i).add (hg.hasDeriv1 w i)).deriv
  have h2 : HasDerivAt (fun s => grad3D (fun z => f z + g z) (Function.update a i s) i)
      (hess3D f a i i + hess3D g a i i) (a i) := by
    simp_rw [hgrad]
    exact (hf.hasDeriv2 a i i).add (hg.hasDeriv2 a i i)
  unfold hess3D; simp only [Matrix.of_apply]; exact h2.deriv

lemma laplacian3D_const_mul (c : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsSmoothC2 f) (a : Fin 3 → ℝ) :
    laplacian3D (fun z => c * f z) a = c * laplacian3D f a := by
  unfold laplacian3D
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  have hgrad : ∀ w, grad3D (fun z => c * f z) w i = c * grad3D f w i := fun w =>
    ((hf.hasDeriv1 w i).const_mul c).deriv
  have h2 : HasDerivAt (fun s => grad3D (fun z => c * f z) (Function.update a i s) i)
      (c * hess3D f a i i) (a i) := by
    simp_rw [hgrad]
    exact (hf.hasDeriv2 a i i).const_mul c
  unfold hess3D; simp only [Matrix.of_apply]; exact h2.deriv

lemma laplacian3D_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin 3 → ℝ) → ℝ)
    (hf : ∀ b ∈ s, IsSmoothC2 (f b)) (a : Fin 3 → ℝ) :
    laplacian3D (fun z => ∑ b ∈ s, f b z) a = ∑ b ∈ s, laplacian3D (f b) a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold laplacian3D hess3D grad3D
    simp [deriv_const]
  | @insert b t hb ih =>
    have hfun : (fun z => ∑ c ∈ insert b t, f c z) = (fun z => f b z + ∑ c ∈ t, f c z) := by
      ext z; exact Finset.sum_insert hb
    rw [hfun, laplacian3D_add (hf b (Finset.mem_insert_self b t))
      (isSmoothC2_sum t f (fun c hc => hf c (Finset.mem_insert_of_mem hc))),
      ih (fun c hc => hf c (Finset.mem_insert_of_mem hc)), Finset.sum_insert hb]

/-- Product-rule Laplacian of `(dot3 a x)^p * (sqNorm3 a)^j` in `a`. -/
lemma laplacian3D_dot_pow_sqNorm_pow (x : Fin 3 → ℝ) (p j : ℕ) (a : Fin 3 → ℝ) :
    laplacian3D (fun z => (dot3 z x) ^ p * (sqNorm3 z) ^ j) a =
      (p : ℝ) * ((p : ℝ) - 1) * sqNorm3 x * (dot3 a x) ^ (p - 2) * (sqNorm3 a) ^ j +
      (2 * (j : ℝ)) * (2 * (p : ℝ) + 2 * (j : ℝ) + 1) * (dot3 a x) ^ p * (sqNorm3 a) ^ (j - 1) := by
  have hdu : ∀ (w : Fin 3 → ℝ) (i : Fin 3),
      HasDerivAt (fun s => dot3 (Function.update w i s) x) (x i) (w i) := by
    intro w i; unfold dot3
    fin_cases i
    · change HasDerivAt (fun s => Function.update w 0 s 0 * x 0 + Function.update w 0 s 1 * x 1 + Function.update w 0 s 2 * x 2) (x 0) (w 0)
      have hfn : (fun s => Function.update w 0 s 0 * x 0 + Function.update w 0 s 1 * x 1 + Function.update w 0 s 2 * x 2) =
          (fun s => s * x 0 + w 1 * x 1 + w 2 * x 2) := by ext s; simp [Function.update]
      rw [hfn]
      exact ((((hasDerivAt_id (w 0)).mul_const (x 0)).add (hasDerivAt_const (w 0) (w 1 * x 1))).add
        (hasDerivAt_const (w 0) (w 2 * x 2))).congr_deriv (by ring)
    · change HasDerivAt (fun s => Function.update w 1 s 0 * x 0 + Function.update w 1 s 1 * x 1 + Function.update w 1 s 2 * x 2) (x 1) (w 1)
      have hfn : (fun s => Function.update w 1 s 0 * x 0 + Function.update w 1 s 1 * x 1 + Function.update w 1 s 2 * x 2) =
          (fun s => w 0 * x 0 + s * x 1 + w 2 * x 2) := by ext s; simp [Function.update]
      rw [hfn]
      exact (((hasDerivAt_const (w 1) (w 0 * x 0)).add ((hasDerivAt_id (w 1)).mul_const (x 1))).add
        (hasDerivAt_const (w 1) (w 2 * x 2))).congr_deriv (by ring)
    · change HasDerivAt (fun s => Function.update w 2 s 0 * x 0 + Function.update w 2 s 1 * x 1 + Function.update w 2 s 2 * x 2) (x 2) (w 2)
      have hfn : (fun s => Function.update w 2 s 0 * x 0 + Function.update w 2 s 1 * x 1 + Function.update w 2 s 2 * x 2) =
          (fun s => w 0 * x 0 + w 1 * x 1 + s * x 2) := by ext s; simp [Function.update]
      rw [hfn]
      exact (((hasDerivAt_const (w 2) (w 0 * x 0)).add (hasDerivAt_const (w 2) (w 1 * x 1))).add
        ((hasDerivAt_id (w 2)).mul_const (x 2))).congr_deriv (by ring)
  have hdv : ∀ (w : Fin 3 → ℝ) (i : Fin 3),
      HasDerivAt (fun s => sqNorm3 (Function.update w i s)) (2 * w i) (w i) := by
    intro w i; unfold sqNorm3
    fin_cases i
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
  have hd_pow : ∀ (f : ℝ → ℝ) (f' t : ℝ) (n : ℕ), HasDerivAt f f' t →
      HasDerivAt (fun s => (f s) ^ n) ((n : ℝ) * (f t) ^ (n - 1) * f') t := fun f f' t n hf =>
    (hf.pow n).congr_deriv (by ring)
  have hgrad : ∀ (w : Fin 3 → ℝ) (i : Fin 3),
      grad3D (fun z => (dot3 z x) ^ p * (sqNorm3 z) ^ j) w i =
        (p : ℝ) * (dot3 w x) ^ (p - 1) * x i * (sqNorm3 w) ^ j +
        (dot3 w x) ^ p * ((j : ℝ) * (sqNorm3 w) ^ (j - 1) * (2 * w i)) := by
    intro w i
    have h1 := hd_pow (fun s => dot3 (Function.update w i s) x) (x i) (w i) p (hdu w i)
    have h2 := hd_pow (fun s => sqNorm3 (Function.update w i s)) (2 * w i) (w i) j (hdv w i)
    have hmul := h1.mul h2
    simp only [Function.update_eq_self] at hmul
    unfold grad3D; exact hmul.deriv
  have hhess : ∀ i : Fin 3,
      hess3D (fun z => (dot3 z x) ^ p * (sqNorm3 z) ^ j) a i i =
        (p : ℝ) * ((p - 1 : ℕ) : ℝ) * (dot3 a x) ^ (p - 2) * (x i) ^ 2 * (sqNorm3 a) ^ j +
        4 * (p : ℝ) * (j : ℝ) * (dot3 a x) ^ (p - 1) * (x i * a i) * (sqNorm3 a) ^ (j - 1) +
        2 * (j : ℝ) * (dot3 a x) ^ p * (sqNorm3 a) ^ (j - 1) +
        4 * (j : ℝ) * ((j - 1 : ℕ) : ℝ) * (dot3 a x) ^ p * (sqNorm3 a) ^ (j - 2) * (a i) ^ 2 := by
    intro i
    unfold hess3D; simp only [Matrix.of_apply]
    simp_rw [hgrad]
    have hdu_a := hdu a i
    have hdv_a := hdv a i
    have h1a := ((hd_pow _ (x i) (a i) (p - 1) hdu_a).const_mul (p : ℝ)).mul_const (x i)
    have h1b := hd_pow _ (2 * a i) (a i) j hdv_a
    have ht1 := h1a.mul h1b
    have h2a := hd_pow _ (x i) (a i) p hdu_a
    have h2b1 := (hd_pow _ (2 * a i) (a i) (j - 1) hdv_a).const_mul (j : ℝ)
    have h2b2 : HasDerivAt (fun s => 2 * Function.update a i s i) 2 (a i) := by
      simpa [Function.update] using (hasDerivAt_id (a i)).const_mul 2
    have h2b := h2b1.mul h2b2
    have ht2 := h2a.mul h2b
    have htot := ht1.add ht2
    simp only [Function.update_eq_self] at htot
    have htot_d : deriv (fun s => (p : ℝ) * dot3 (Function.update a i s) x ^ (p - 1) * x i *
        sqNorm3 (Function.update a i s) ^ j +
        dot3 (Function.update a i s) x ^ p *
          ((j : ℝ) * sqNorm3 (Function.update a i s) ^ (j - 1) * (2 * Function.update a i s i))) (a i) = _ :=
      htot.deriv
    rw [htot_d]
    simp only [Pi.mul_apply, Function.update_eq_self]
    have hsubp : p - 1 - 1 = p - 2 := by omega
    have hsubj : j - 1 - 1 = j - 2 := by omega
    rw [hsubp, hsubj]; ring
  unfold laplacian3D
  simp_rw [hhess, Fin.sum_univ_three]
  have h1 : (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 = sqNorm3 x := rfl
  have h2 : x 0 * a 0 + x 1 * a 1 + x 2 * a 2 = dot3 a x := by unfold dot3; ring
  have h3 : (a 0) ^ 2 + (a 1) ^ 2 + (a 2) ^ 2 = sqNorm3 a := rfl
  have hp_cast : (p : ℝ) * ((p - 1 : ℕ) : ℝ) = (p : ℝ) * ((p : ℝ) - 1) := by
    cases p with
    | zero => simp
    | succ n => push_cast; ring
  have hpu : (p : ℝ) * (dot3 a x) ^ (p - 1) * dot3 a x = (p : ℝ) * (dot3 a x) ^ p := by
    cases p with
    | zero => simp
    | succ n => simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring
  have hjv : (j : ℝ) * ((j - 1 : ℕ) : ℝ) * (sqNorm3 a) ^ (j - 2) * sqNorm3 a =
      (j : ℝ) * ((j : ℝ) - 1) * (sqNorm3 a) ^ (j - 1) := by
    cases j with
    | zero => simp
    | succ m =>
      cases m with
      | zero => simp
      | succ r =>
        simp only [Nat.add_sub_cancel, show r + 1 + 1 - 2 = r by omega]
        push_cast; rw [pow_succ]; ring
  calc
      ((p : ℝ) * ((p - 1 : ℕ) : ℝ) * dot3 a x ^ (p - 2) * x 0 ^ 2 * sqNorm3 a ^ j +
        4 * (p : ℝ) * (j : ℝ) * dot3 a x ^ (p - 1) * (x 0 * a 0) * sqNorm3 a ^ (j - 1) +
        2 * (j : ℝ) * dot3 a x ^ p * sqNorm3 a ^ (j - 1) +
        4 * (j : ℝ) * ((j - 1 : ℕ) : ℝ) * dot3 a x ^ p * sqNorm3 a ^ (j - 2) * a 0 ^ 2) +
      ((p : ℝ) * ((p - 1 : ℕ) : ℝ) * dot3 a x ^ (p - 2) * x 1 ^ 2 * sqNorm3 a ^ j +
        4 * (p : ℝ) * (j : ℝ) * dot3 a x ^ (p - 1) * (x 1 * a 1) * sqNorm3 a ^ (j - 1) +
        2 * (j : ℝ) * dot3 a x ^ p * sqNorm3 a ^ (j - 1) +
        4 * (j : ℝ) * ((j - 1 : ℕ) : ℝ) * dot3 a x ^ p * sqNorm3 a ^ (j - 2) * a 1 ^ 2) +
      ((p : ℝ) * ((p - 1 : ℕ) : ℝ) * dot3 a x ^ (p - 2) * x 2 ^ 2 * sqNorm3 a ^ j +
        4 * (p : ℝ) * (j : ℝ) * dot3 a x ^ (p - 1) * (x 2 * a 2) * sqNorm3 a ^ (j - 1) +
        2 * (j : ℝ) * dot3 a x ^ p * sqNorm3 a ^ (j - 1) +
        4 * (j : ℝ) * ((j - 1 : ℕ) : ℝ) * dot3 a x ^ p * sqNorm3 a ^ (j - 2) * a 2 ^ 2)
      = (p : ℝ) * ((p - 1 : ℕ) : ℝ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * dot3 a x ^ (p - 2) * sqNorm3 a ^ j +
        4 * (j : ℝ) * ((p : ℝ) * dot3 a x ^ (p - 1) * (x 0 * a 0 + x 1 * a 1 + x 2 * a 2)) * sqNorm3 a ^ (j - 1) +
        6 * (j : ℝ) * dot3 a x ^ p * sqNorm3 a ^ (j - 1) +
        4 * dot3 a x ^ p * ((j : ℝ) * ((j - 1 : ℕ) : ℝ) * sqNorm3 a ^ (j - 2) * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2)) := by
          ring
    _ = (p : ℝ) * ((p : ℝ) - 1) * sqNorm3 x * dot3 a x ^ (p - 2) * sqNorm3 a ^ j +
        4 * (j : ℝ) * ((p : ℝ) * dot3 a x ^ p) * sqNorm3 a ^ (j - 1) +
        6 * (j : ℝ) * dot3 a x ^ p * sqNorm3 a ^ (j - 1) +
        4 * dot3 a x ^ p * ((j : ℝ) * ((j : ℝ) - 1) * sqNorm3 a ^ (j - 1)) := by
          rw [h1, h2, h3, hp_cast, hpu, hjv]
    _ = (p : ℝ) * ((p : ℝ) - 1) * sqNorm3 x * dot3 a x ^ (p - 2) * sqNorm3 a ^ j +
        2 * (j : ℝ) * (2 * (p : ℝ) + 2 * (j : ℝ) + 1) * dot3 a x ^ p * sqNorm3 a ^ (j - 1) := by
          ring

/-- Exact recurrence ratio `binomHalf (m + 1) = ((2m + 1) / (2m + 2)) * binomHalf m`. -/
private lemma binomHalf_succ_ratio (m : ℕ) :
    binomHalf (m + 1) = ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) * binomHalf m := by
  have h := binomHalf_succ m
  have h2m2 : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
  field_simp [h2m2]
  push_cast at h
  linarith

/-- **3D Harmonicity of `solidZonal k · x`**: `Δ_a (solidZonal k a x) = 0` for ALL `k, a, x`! -/
theorem solidZonal_harmonic_a (k : ℕ) (a x : Fin 3 → ℝ) :
    laplacian3D (fun z => solidZonal k z x) a = 0 := by
  unfold solidZonal
  have hsmooth : ∀ j ∈ Finset.range (k / 2 + 1), IsSmoothC2 (fun z =>
      binomHalf (k - j) * ((Nat.choose (k - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
        ((2 : ℝ) ^ (k - 2 * j)) * (dot3 z x) ^ (k - 2 * j) * (sqNorm3 z) ^ j * (sqNorm3 x) ^ j) := by
    intro j _
    have hfun : (fun z => binomHalf (k - j) * ((Nat.choose (k - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
        ((2 : ℝ) ^ (k - 2 * j)) * (dot3 z x) ^ (k - 2 * j) * (sqNorm3 z) ^ j * (sqNorm3 x) ^ j) =
        (fun z => (binomHalf (k - j) * ((Nat.choose (k - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
          ((2 : ℝ) ^ (k - 2 * j)) * (sqNorm3 x) ^ j) * ((dot3 z x) ^ (k - 2 * j) * (sqNorm3 z) ^ j)) := by
      ext z; ring
    rw [hfun]
    have hdot_z : IsSmoothC2 (fun z => dot3 z x) := by
      have : (fun z => dot3 z x) = (fun z => dot3 x z) := by ext z; unfold dot3; ring
      rw [this]; exact isSmoothC2_dot3 x
    exact isSmoothC2_const_mul _ (isSmoothC2_mul (isSmoothC2_pow hdot_z _) (isSmoothC2_pow isSmoothC2_sqNorm3 j))
  rw [laplacian3D_sum _ _ hsmooth]
  -- Define the telescoping sequence `A j` so term `j` equals `A j - A (j - 1)`!
  let A (j : ℕ) : ℝ :=
    if 2 * (j + 1) ≤ k then
      binomHalf (k - j) * ((Nat.choose (k - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
        ((2 : ℝ) ^ (k - 2 * j)) * ((k - 2 * j : ℕ) : ℝ) * (((k - 2 * j : ℕ) : ℝ) - 1) *
        (dot3 a x) ^ (k - 2 * j - 2) * (sqNorm3 a) ^ j * (sqNorm3 x) ^ (j + 1)
    else 0
  have hterm : ∀ j ∈ Finset.range (k / 2 + 1),
      laplacian3D (fun z => binomHalf (k - j) * ((Nat.choose (k - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
        ((2 : ℝ) ^ (k - 2 * j)) * (dot3 z x) ^ (k - 2 * j) * (sqNorm3 z) ^ j * (sqNorm3 x) ^ j) a =
      A j - (if j = 0 then 0 else A (j - 1)) := by
    intro j hj
    have hj2 : 2 * j ≤ k := by rw [Finset.mem_range] at hj; omega
    have hfun : (fun z => binomHalf (k - j) * ((Nat.choose (k - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
        ((2 : ℝ) ^ (k - 2 * j)) * (dot3 z x) ^ (k - 2 * j) * (sqNorm3 z) ^ j * (sqNorm3 x) ^ j) =
        (fun z => (binomHalf (k - j) * ((Nat.choose (k - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
          ((2 : ℝ) ^ (k - 2 * j)) * (sqNorm3 x) ^ j) * ((dot3 z x) ^ (k - 2 * j) * (sqNorm3 z) ^ j)) := by
      ext z; ring
    have hdot_z : IsSmoothC2 (fun z => dot3 z x) := by
      have : (fun z => dot3 z x) = (fun z => dot3 x z) := by ext z; unfold dot3; ring
      rw [this]; exact isSmoothC2_dot3 x
    rw [hfun, laplacian3D_const_mul _ (isSmoothC2_mul (isSmoothC2_pow hdot_z _) (isSmoothC2_pow isSmoothC2_sqNorm3 j)),
        laplacian3D_dot_pow_sqNorm_pow]
    have hpart1 : (binomHalf (k - j) * ((Nat.choose (k - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
          ((2 : ℝ) ^ (k - 2 * j)) * (sqNorm3 x) ^ j) *
        (((k - 2 * j : ℕ) : ℝ) * (((k - 2 * j : ℕ) : ℝ) - 1) * sqNorm3 x *
          (dot3 a x) ^ (k - 2 * j - 2) * (sqNorm3 a) ^ j) = A j := by
      dsimp only [A]
      split_ifs with hle
      · rw [pow_succ]; ring
      · have hlt : k - 2 * j = 0 ∨ k - 2 * j = 1 := by omega
        rcases hlt with hlt | hlt <;> simp [hlt]
    have hpart2 : (binomHalf (k - j) * ((Nat.choose (k - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
          ((2 : ℝ) ^ (k - 2 * j)) * (sqNorm3 x) ^ j) *
        ((2 * (j : ℝ)) * (2 * ((k - 2 * j : ℕ) : ℝ) + 2 * (j : ℝ) + 1) *
          (dot3 a x) ^ (k - 2 * j) * (sqNorm3 a) ^ (j - 1)) =
        -(if j = 0 then 0 else A (j - 1)) := by
      cases j with
      | zero => simp
      | succ r =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hr_le : 2 * (r + 1) ≤ k := hj2
        dsimp only [A]
        simp only [hr_le, ↓reduceIte]
        have hkm : k - r = (k - (r + 1)) + 1 := by omega
        have hsub2 : k - 2 * r - 2 = k - 2 * (r + 1) := by omega
        have hpow2 : (2 : ℝ) ^ (k - 2 * r) = 4 * (2 : ℝ) ^ (k - 2 * (r + 1)) := by
          rw [show k - 2 * r = (k - 2 * (r + 1)) + 2 by omega, pow_add]; ring
        -- Exact binomial identity:
        -- `C(m+1, r) * (k - 2r) * (k - 2r - 1) = C(m, r+1) * (r + 1) * (m + 1)` where `m = k - (r + 1)`!
        set m : ℕ := k - (r + 1)
        have hchoose : ((Nat.choose (m + 1) r : ℕ) : ℝ) * ((k - 2 * r : ℕ) : ℝ) * (((k - 2 * r : ℕ) : ℝ) - 1) =
            ((Nat.choose m (r + 1) : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
          have h1 : Nat.choose (m + 1) r * (m + 1 - r) = Nat.choose (m + 1) (r + 1) * (r + 1) := by
            have := Nat.choose_succ_right_eq (m + 1) r; linarith
          have h2 : Nat.choose (m + 1) (r + 1) * (m - r) = (m + 1) * Nat.choose m (r + 1) := by
            -- Direct factorial proof: `C(m+1, r+1) * (m - r) = (m + 1) * C(m, r+1)`
            have hsym1 := Nat.choose_symm (show r + 1 ≤ m + 1 by omega)
            have hsym2 := Nat.choose_symm (show r + 1 ≤ m by omega)
            have hsm := Nat.choose_succ_right_eq (m + 1) (m - r - 1)
            have h_eq1 : m + 1 - (r + 1) = m - r := by omega
            have h_eq2 : m - (r + 1) = m - r - 1 := by omega
            have h_eq3 : m - r - 1 + 1 = m - r := by omega
            -- `C(m + 1, r + 1) * (m - r) = C(m + 1, m - r) * (m - r) = (m + 1) * C(m, m - r - 1) = (m + 1) * C(m, r + 1)`
            have hstep : Nat.choose (m + 1) (m - r) * (m - r) = (m + 1) * Nat.choose m (m - r - 1) := by
              have h := Nat.add_one_mul_choose_eq m (m - r - 1)
              rw [h_eq3] at h
              linarith
            rw [h_eq1] at hsym1; rw [h_eq2] at hsym2
            rw [← hsym1, hstep, hsym2]
          have hsub_a : m + 1 - r = k - 2 * r := by omega
          have hsub_b : m - r = k - 2 * r - 1 := by omega
          have hnat : Nat.choose (m + 1) r * (k - 2 * r) * (k - 2 * r - 1) =
              Nat.choose m (r + 1) * (r + 1) * (m + 1) := by
            calc Nat.choose (m + 1) r * (k - 2 * r) * (k - 2 * r - 1)
                = (Nat.choose (m + 1) r * (m + 1 - r)) * (m - r) := by rw [hsub_a, hsub_b]
              _ = (Nat.choose (m + 1) (r + 1) * (r + 1)) * (m - r) := by rw [h1]
              _ = (Nat.choose (m + 1) (r + 1) * (m - r)) * (r + 1) := by ring
              _ = ((m + 1) * Nat.choose m (r + 1)) * (r + 1) := by rw [h2]
              _ = Nat.choose m (r + 1) * (r + 1) * (m + 1) := by ring
          have hcast := congrArg (fun n : ℕ => (n : ℝ)) hnat
          have hpos : 1 ≤ k - 2 * r := by omega
          simp only [Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one] at hcast
          exact hcast
        rw [hkm, binomHalf_succ_ratio m, hsub2, hpow2]
        have h2m1 : 2 * ((k - 2 * (r + 1) : ℕ) : ℝ) + 2 * ((r + 1 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) + 1 := by
          have : k - 2 * (r + 1) + (r + 1) = m := by omega
          have h := congrArg (fun n : ℕ => (n : ℝ)) this
          push_cast at h ⊢; linarith
        rw [h2m1]
        have hm1_ne : (2 : ℝ) * (m : ℝ) + 2 ≠ 0 := by positivity
        have hpow_neg : (-1 : ℝ) ^ (r + 1) = -((-1 : ℝ) ^ r) := by rw [pow_succ]; ring
        rw [hpow_neg]
        -- Combine `hchoose` and `hm1_ne`
        have hkey : ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) *
            (((Nat.choose (m + 1) r : ℕ) : ℝ) * ((k - 2 * r : ℕ) : ℝ) * (((k - 2 * r : ℕ) : ℝ) - 1)) * 4 =
            ((Nat.choose m (r + 1) : ℕ) : ℝ) * (2 * ((r + 1 : ℕ) : ℝ)) * (2 * (m : ℝ) + 1) := by
          rw [hchoose]; push_cast; field_simp [hm1_ne]; ring
        linear_combination
          (binomHalf m * (-1 : ℝ) ^ r * (2 : ℝ) ^ (k - 2 * (r + 1)) *
            (dot3 a x) ^ (k - 2 * (r + 1)) * (sqNorm3 a) ^ r * (sqNorm3 x) ^ (r + 1)) * hkey
    rw [mul_add, hpart1, hpart2]; ring
  rw [Finset.sum_congr rfl hterm]
  -- Telescoping sum `∑ j=0..N, (A j - A (j-1)) = A N = 0` since `2 * (k / 2 + 1) > k`!
  have htele : ∀ N : ℕ, (∑ j ∈ Finset.range (N + 1), (A j - if j = 0 then 0 else A (j - 1))) = A N := by
    intro N; induction N with
    | zero => simp
    | succ n ihn => rw [Finset.sum_range_succ, ihn]; simp
  rw [htele (k / 2)]
  dsimp only [A]
  have hgt : ¬ (2 * (k / 2 + 1) ≤ k) := by omega
  simp [hgt]

/-! ## Section 4: Spherical Coordinates `s2pt`, Rotations & Gauss–Legendre `D`-Design -/

/-- Cylindrical-spherical parametrization of `S²`: `s2pt t θ = (√(1 - t²) cos θ, √(1 - t²) sin θ, t)`. -/
noncomputable def s2pt (t θ : ℝ) : Fin 3 → ℝ :=
  ![Real.sqrt (1 - t ^ 2) * Real.cos θ, Real.sqrt (1 - t ^ 2) * Real.sin θ, t]

lemma sqNorm3_s2pt {t : ℝ} (ht1 : -1 ≤ t) (ht2 : t ≤ 1) (θ : ℝ) :
    sqNorm3 (s2pt t θ) = 1 := by
  unfold sqNorm3 s2pt
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith
  calc (Real.sqrt (1 - t ^ 2) * Real.cos θ) ^ 2 + (Real.sqrt (1 - t ^ 2) * Real.sin θ) ^ 2 + t ^ 2
      = (Real.sqrt (1 - t ^ 2)) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) + t ^ 2 := by ring
    _ = (1 - t ^ 2) * 1 + t ^ 2 := by rw [Real.sq_sqrt h1t, Real.cos_sq_add_sin_sq]
    _ = 1 := by ring

/-- Rotation around the `z`-axis by angle `θ`. -/
noncomputable def rotZ (θ : ℝ) (a : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 0 * Real.cos θ - a 1 * Real.sin θ, a 0 * Real.sin θ + a 1 * Real.cos θ, a 2]

lemma rotZ_s2pt_zero (t θ : ℝ) : rotZ θ (s2pt t 0) = s2pt t θ := by
  ext i; fin_cases i <;> simp [rotZ, s2pt]

lemma sqNorm3_rotZ (θ : ℝ) (a : Fin 3 → ℝ) : sqNorm3 (rotZ θ a) = sqNorm3 a := by
  unfold sqNorm3 rotZ
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have hcs := Real.cos_sq_add_sin_sq θ
  nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]

lemma dot3_rotZ (θ : ℝ) (a x : Fin 3 → ℝ) : dot3 (rotZ θ a) x = dot3 a (rotZ (-θ) x) := by
  unfold dot3 rotZ
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Real.cos_neg, Real.sin_neg]
  ring

lemma solidZonal_rotZ (k : ℕ) (θ : ℝ) (a x : Fin 3 → ℝ) :
    solidZonal k (rotZ θ a) x = solidZonal k a (rotZ (-θ) x) := by
  unfold solidZonal
  rw [dot3_rotZ, sqNorm3_rotZ, sqNorm3_rotZ]

/-- Azimuthal grid angle `2π s / (D + 1)`. -/
noncomputable def azAngle (D : ℕ) (s : Fin (D + 1)) : ℝ :=
  2 * Real.pi * (s.val : ℝ) / ((D + 1 : ℕ) : ℝ)

/-- Complex roots-of-unity sum `∑_{s=0}^D exp(i m θ_s) = 0` for `1 ≤ |m| ≤ D`. -/
lemma sum_exp_azAngle_zero (D : ℕ) {m : ℤ} (hm0 : m ≠ 0) (hmD : m.natAbs ≤ D) :
    ∑ s : Fin (D + 1), Complex.exp (Complex.I * (m : ℂ) * (azAngle D s : ℂ)) = 0 := by
  let ζ : ℂ := Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi / ((D + 1 : ℕ) : ℝ) : ℝ) : ℂ))
  have hterm : ∀ s : Fin (D + 1),
      Complex.exp (Complex.I * (m : ℂ) * (azAngle D s : ℂ)) = ζ ^ s.val := fun s => by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul]; congr 1
    unfold azAngle; push_cast; ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ k) (D + 1)]
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨n, hn⟩
    have hmul : (m : ℂ) * (2 * Real.pi / ((D + 1 : ℕ) : ℝ) : ℝ) = n * (2 * Real.pi) := by
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos))) Complex.I_ne_zero
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have : Complex.I * ((m : ℂ) * ((2 * Real.pi / ((D + 1 : ℕ) : ℝ) : ℝ) : ℂ)) =
          Complex.I * ((n : ℂ) * (2 * Real.pi)) := by
        calc Complex.I * ((m : ℂ) * ((2 * Real.pi / ((D + 1 : ℕ) : ℝ) : ℝ) : ℂ))
            = (n : ℂ) * (2 * Real.pi * Complex.I) := by simpa [mul_assoc] using hn
          _ = Complex.I * ((n : ℂ) * (2 * Real.pi)) := by ring
      exact mul_left_cancel₀ hI this
    have hreal : (m : ℝ) * (2 * Real.pi / ((D + 1 : ℕ) : ℝ)) = (n : ℝ) * (2 * Real.pi) := by
      exact_mod_cast hmul
    have h2pi_ne : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero (ne_of_gt Real.pi_pos)
    have hD1_ne : ((D + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hdiv : (m : ℝ) = (n : ℝ) * ((D + 1 : ℕ) : ℝ) := by
      have : (m : ℝ) / ((D + 1 : ℕ) : ℝ) = (n : ℝ) := by
        apply mul_right_cancel₀ h2pi_ne
        linarith [show (m : ℝ) * (2 * Real.pi / ((D + 1 : ℕ) : ℝ)) = (m : ℝ) / ((D + 1 : ℕ) : ℝ) * (2 * Real.pi) by ring]
      exact (div_eq_iff hD1_ne).mp this
    have hint : m = n * ((D + 1 : ℕ) : ℤ) := by exact_mod_cast hdiv
    have hdvd : ((D + 1 : ℕ) : ℤ) ∣ m := ⟨n, by linarith⟩
    have habs_dvd : D + 1 ∣ m.natAbs := Int.natCast_dvd.mp hdvd
    have hm_pos : 0 < m.natAbs := Int.natAbs_pos.mpr hm0
    have hle := Nat.le_of_dvd hm_pos habs_dvd
    omega
  have hζ_pow : ζ ^ (D + 1) = 1 := by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul]
    rw [Complex.exp_eq_one_iff]
    refine ⟨m, ?_⟩
    have hD1_ne : ((D + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero D)
    push_cast; field_simp [hD1_ne]
  have hgeom := geom_sum_mul ζ (D + 1)
  rw [hζ_pow, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)

/-- Exact algebraic identity: for `g(t) = (1 - t²)^j t^{k - 2j}` and `f(a) = (a₀² + a₁²)^j a₂^{k - 2j}`,
    `((1 - t²) g'(t))' + k(k + 1) g(t) = Δ f (√(1 - t²), 0, t)` for all `t ∈ (-1, 1)`! -/
lemma axisym_monomial_laplacian_eq_legendre_ode (k j : ℕ) (hj : 2 * j ≤ k) {t : ℝ}
    (ht1 : -1 < t) (ht2 : t < 1) :
    let g : ℝ[X] := (1 - X ^ 2) ^ j * X ^ (k - 2 * j)
    let f : (Fin 3 → ℝ) → ℝ := fun a => (a 0 ^ 2 + a 1 ^ 2) ^ j * (a 2) ^ (k - 2 * j)
    (Polynomial.derivative ((1 - X ^ 2) * Polynomial.derivative g) +
      Polynomial.C ((k : ℝ) * ((k : ℝ) + 1)) * g).eval t =
    laplacian3D f (s2pt t 0) := by
  intro g f
  set p : ℕ := k - 2 * j
  have hk_eq : k = 2 * j + p := by omega
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  have hsq_s2 : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (le_of_lt h1t)
  -- Compute LHS explicitly by polynomial differentiation
  have hLHS : (Polynomial.derivative ((1 - X ^ 2) * Polynomial.derivative g) +
      Polynomial.C ((k : ℝ) * ((k : ℝ) + 1)) * g).eval t =
      4 * (j : ℝ) ^ 2 * (1 - t ^ 2) ^ (j - 1) * t ^ p +
      (p : ℝ) * ((p : ℝ) - 1) * (1 - t ^ 2) ^ j * t ^ (p - 2) := by
    have hdg : Polynomial.derivative g =
        Polynomial.C (-2 * (j : ℝ)) * (1 - X ^ 2) ^ (j - 1) * X ^ (p + 1) +
        Polynomial.C (p : ℝ) * (1 - X ^ 2) ^ j * X ^ (p - 1) := by
      dsimp only [g]
      rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_pow]
      simp only [Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_pow,
        Polynomial.derivative_X, zero_sub, mul_one, Nat.cast_ofNat, pow_one, C_neg, C_mul,
        C_ofNat]
      have h1 : (X : ℝ[X]) ^ (p + 1) = X * X ^ p := by rw [pow_succ']
      rw [h1]; ring
    have h1dg : (1 - X ^ 2) * Polynomial.derivative g =
        Polynomial.C (-2 * (j : ℝ)) * (1 - X ^ 2) ^ j * X ^ (p + 1) +
        Polynomial.C (p : ℝ) * (1 - X ^ 2) ^ (j + 1) * X ^ (p - 1) := by
      rw [hdg, mul_add]
      congr 1
      · cases j with
        | zero => simp
        | succ m => simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring
      · rw [pow_succ]; ring
    have hd2 : Polynomial.derivative ((1 - X ^ 2) * Polynomial.derivative g) =
        Polynomial.C (4 * (j : ℝ) ^ 2) * (1 - X ^ 2) ^ (j - 1) * X ^ (p + 2) +
        Polynomial.C (-2 * (j : ℝ) * ((p : ℝ) + 1) - 2 * (p : ℝ) * ((j : ℝ) + 1)) * (1 - X ^ 2) ^ j * X ^ p +
        Polynomial.C ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) * (1 - X ^ 2) ^ (j + 1) * X ^ (p - 2) := by
      rw [h1dg, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_mul,
          Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_C,
          Polynomial.derivative_C, Polynomial.derivative_pow, Polynomial.derivative_pow,
          Polynomial.derivative_pow, Polynomial.derivative_pow]
      simp only [Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_pow,
        Polynomial.derivative_X, zero_sub, zero_mul, zero_add, mul_one, Nat.cast_ofNat, pow_one,
        Nat.add_sub_cancel]
      have hp2 : p - 1 - 1 = p - 2 := by omega
      have hXp2 : (X : ℝ[X]) ^ (p + 2) = X * X ^ (p + 1) := by rw [pow_succ']
      have hXp1 : (X : ℝ[X]) ^ p = X * X ^ (p - 1) ∨ p = 0 := by
        cases p with
        | zero => exact Or.inr rfl
        | succ m => exact Or.inl (by simp [pow_succ'])
      rw [hp2, hXp2]
      rcases hXp1 with hX | hp0
      · -- Note `X * X^(p-1) = X^p`
        have hC1 : Polynomial.C (-2 * (j : ℝ) * ((p : ℝ) + 1) - 2 * (p : ℝ) * ((j : ℝ) + 1)) =
            Polynomial.C (-2 * (j : ℝ)) * Polynomial.C ((p : ℝ) + 1) +
            Polynomial.C (p : ℝ) * Polynomial.C (-2 * ((j : ℝ) + 1)) := by
          simp only [← map_mul, ← map_add]; congr 1; ring
        have hC2 : Polynomial.C (4 * (j : ℝ) ^ 2) =
            Polynomial.C (-2 * (j : ℝ)) * (Polynomial.C (j : ℝ) * Polynomial.C (-2)) := by
          simp only [← map_mul]; congr 1; ring
        have hC3 : Polynomial.C ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) =
            Polynomial.C (p : ℝ) * Polynomial.C ((p - 1 : ℕ) : ℝ) := map_mul _ _ _
        have hC2_neg : -(Polynomial.C (2 : ℝ) * (X : ℝ[X]) ^ (2 - 1)) = Polynomial.C (-2 : ℝ) * X := by
          simp only [show 2 - 1 = 1 by rfl, pow_one, map_neg]; ring
        have hC2_cast : Polynomial.C ((j + 1 : ℕ) : ℝ) * Polynomial.C (-2 : ℝ) = Polynomial.C (-2 * ((j : ℝ) + 1)) := by
          rw [← map_mul]; push_cast; ring
        have hCp1 : Polynomial.C ((p + 1 : ℕ) : ℝ) = Polynomial.C ((p : ℝ) + 1) := by push_cast; rfl
        rw [hC1, hC2, hC3, hC2_neg, hCp1]
        linear_combination
          Polynomial.C (p : ℝ) * (1 - X ^ 2) ^ j * (Polynomial.C ((j + 1 : ℕ) : ℝ) * Polynomial.C (-2 : ℝ)) * hX.symm +
          Polynomial.C (p : ℝ) * (1 - X ^ 2) ^ j * X ^ p * hC2_cast
      · rw [hp0]
        have hC2_neg : -(Polynomial.C (2 : ℝ) * (X : ℝ[X]) ^ (2 - 1)) = Polynomial.C (-2 : ℝ) * X := by
          simp only [show 2 - 1 = 1 by rfl, pow_one, map_neg]; ring
        have hC4 : Polynomial.C (4 * (j : ℝ) ^ 2) = Polynomial.C (-2 * (j : ℝ)) * Polynomial.C (j : ℝ) * Polynomial.C (-2 : ℝ) := by
          simp only [← map_mul]; congr 1; ring
        rw [hC2_neg, hC4]
        simp only [Nat.cast_zero, zero_mul, mul_zero, sub_zero, zero_add, add_zero, pow_zero,
          Polynomial.C_0, map_one, Polynomial.C_eq_natCast, Nat.cast_one, one_mul, mul_one]
        ring
    rw [Polynomial.eval_add, hd2]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, g]
    have hp_cast : (p : ℝ) * ((p - 1 : ℕ) : ℝ) = (p : ℝ) * ((p : ℝ) - 1) := by
      cases p with
      | zero => simp
      | succ m => push_cast; ring
    have hjt : (j : ℝ) ^ 2 * (1 - t ^ 2) ^ (j - 1) * t ^ (p + 2) =
        (j : ℝ) ^ 2 * (1 - t ^ 2) ^ (j - 1) * t ^ p - (j : ℝ) ^ 2 * (1 - t ^ 2) ^ j * t ^ p := by
      cases j with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        rw [show p + 2 = p + 1 + 1 by omega, pow_succ, pow_succ, pow_succ (1 - t ^ 2) m]
        ring
    have hpt : (p : ℝ) * ((p : ℝ) - 1) * (1 - t ^ 2) ^ (j + 1) * t ^ (p - 2) =
        (p : ℝ) * ((p : ℝ) - 1) * (1 - t ^ 2) ^ j * t ^ (p - 2) -
        (p : ℝ) * ((p : ℝ) - 1) * (1 - t ^ 2) ^ j * t ^ p := by
      cases p with
      | zero => simp
      | succ m =>
        cases m with
        | zero => simp
        | succ r =>
          simp only [show r + 1 + 1 - 2 = r by omega]
          rw [pow_succ (1 - t ^ 2) j, pow_succ t (r + 1), pow_succ t r]
          ring
    have hk_cast : (k : ℝ) = 2 * (j : ℝ) + (p : ℝ) := by exact_mod_cast hk_eq
    rw [hp_cast]
    linear_combination 4 * hjt + hpt +
      ((1 - t ^ 2) ^ j * t ^ p * (2 * (j : ℝ) + (p : ℝ) + (k : ℝ) + 1)) * hk_cast
  -- Compute RHS = `laplacian3D f (s2pt t 0)` explicitly!
  have hRHS : laplacian3D f (s2pt t 0) =
      4 * (j : ℝ) ^ 2 * (1 - t ^ 2) ^ (j - 1) * t ^ p +
      (p : ℝ) * ((p : ℝ) - 1) * (1 - t ^ 2) ^ j * t ^ (p - 2) := by
    let u := s2pt t 0
    have hu0 : u 0 = Real.sqrt (1 - t ^ 2) := by simp [u, s2pt]
    have hu1 : u 1 = 0 := by simp [u, s2pt]
    have hu2 : u 2 = t := by simp [u, s2pt]
    have hgrad : ∀ (w : Fin 3 → ℝ) (i : Fin 3),
        grad3D f w i =
          match i with
          | 0 => 2 * (j : ℝ) * w 0 * (w 0 ^ 2 + w 1 ^ 2) ^ (j - 1) * (w 2) ^ p
          | 1 => 2 * (j : ℝ) * w 1 * (w 0 ^ 2 + w 1 ^ 2) ^ (j - 1) * (w 2) ^ p
          | 2 => (w 0 ^ 2 + w 1 ^ 2) ^ j * ((p : ℝ) * (w 2) ^ (p - 1)) := by
      intro w i; unfold grad3D f; fin_cases i
      · change deriv (fun s => (Function.update w 0 s 0 ^ 2 + Function.update w 0 s 1 ^ 2) ^ j *
            Function.update w 0 s 2 ^ p) (w 0) = _
        have h1 : HasDerivAt (fun s => (s ^ 2 + w 1 ^ 2) ^ j * (w 2) ^ p)
            (((j : ℝ) * (w 0 ^ 2 + w 1 ^ 2) ^ (j - 1) * (2 * w 0)) * (w 2) ^ p) (w 0) :=
          ((((hasDerivAt_pow 2 (w 0)).add (hasDerivAt_const (w 0) (w 1 ^ 2))).congr_deriv (by simp)).pow j).mul_const _
        have hfn : (fun s => (Function.update w 0 s 0 ^ 2 + Function.update w 0 s 1 ^ 2) ^ j *
            Function.update w 0 s 2 ^ p) = (fun s => (s ^ 2 + w 1 ^ 2) ^ j * (w 2) ^ p) := by
          ext s; simp [Function.update]
        rw [hfn, h1.deriv]; ring
      · change deriv (fun s => (Function.update w 1 s 0 ^ 2 + Function.update w 1 s 1 ^ 2) ^ j *
            Function.update w 1 s 2 ^ p) (w 1) = _
        have h1 : HasDerivAt (fun s => (w 0 ^ 2 + s ^ 2) ^ j * (w 2) ^ p)
            (((j : ℝ) * (w 0 ^ 2 + w 1 ^ 2) ^ (j - 1) * (2 * w 1)) * (w 2) ^ p) (w 1) :=
          ((((hasDerivAt_const (w 1) (w 0 ^ 2)).add (hasDerivAt_pow 2 (w 1))).congr_deriv (by simp)).pow j).mul_const _
        have hfn : (fun s => (Function.update w 1 s 0 ^ 2 + Function.update w 1 s 1 ^ 2) ^ j *
            Function.update w 1 s 2 ^ p) = (fun s => (w 0 ^ 2 + s ^ 2) ^ j * (w 2) ^ p) := by
          ext s; simp [Function.update]
        rw [hfn, h1.deriv]; ring
      · change deriv (fun s => (Function.update w 2 s 0 ^ 2 + Function.update w 2 s 1 ^ 2) ^ j *
            Function.update w 2 s 2 ^ p) (w 2) = _
        have h1 : HasDerivAt (fun s => (w 0 ^ 2 + w 1 ^ 2) ^ j * s ^ p)
            ((w 0 ^ 2 + w 1 ^ 2) ^ j * ((p : ℝ) * w 2 ^ (p - 1))) (w 2) :=
          (hasDerivAt_pow p (w 2)).const_mul _
        have hfn : (fun s => (Function.update w 2 s 0 ^ 2 + Function.update w 2 s 1 ^ 2) ^ j *
            Function.update w 2 s 2 ^ p) = (fun s => (w 0 ^ 2 + w 1 ^ 2) ^ j * s ^ p) := by
          ext s; simp [Function.update]
        rw [hfn, h1.deriv]
    have hh0 : hess3D f u 0 0 =
        2 * (j : ℝ) * (1 - t ^ 2) ^ (j - 1) * t ^ p +
        4 * (j : ℝ) * ((j - 1 : ℕ) : ℝ) * (1 - t ^ 2) ^ (j - 2) * (1 - t ^ 2) * t ^ p := by
      unfold hess3D; simp only [Matrix.of_apply]
      have hfn : (fun s => grad3D f (Function.update u 0 s) 0) =
          (fun s => (2 * (j : ℝ) * s) * (s ^ 2 + u 1 ^ 2) ^ (j - 1) * (u 2) ^ p) := by
        ext s; rw [hgrad]; simp [Function.update]
      rw [hfn]
      have ha : HasDerivAt (fun s => 2 * (j : ℝ) * s) (2 * (j : ℝ)) (u 0) := by
        simpa using (hasDerivAt_id (u 0)).const_mul (2 * (j : ℝ))
      have hb : HasDerivAt (fun s => (s ^ 2 + u 1 ^ 2) ^ (j - 1))
          (((j - 1 : ℕ) : ℝ) * (u 0 ^ 2 + u 1 ^ 2) ^ (j - 1 - 1) * (2 * u 0)) (u 0) :=
        (((hasDerivAt_pow 2 (u 0)).add (hasDerivAt_const (u 0) (u 1 ^ 2))).congr_deriv (by simp)).pow (j - 1)
      have htot_d : deriv (fun s => (2 * (j : ℝ) * s) * (s ^ 2 + u 1 ^ 2) ^ (j - 1) * (u 2) ^ p) (u 0) = _ :=
        ((ha.mul hb).mul_const (u 2 ^ p)).deriv
      rw [htot_d, hu0, hu1, hu2, show j - 1 - 1 = j - 2 by omega]
      have hsq2 : Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - t ^ 2) = 1 - t ^ 2 := Real.mul_self_sqrt (le_of_lt h1t)
      rw [hsq_s2]; ring_nf; rw [hsq_s2]; ring
    have hh1 : hess3D f u 1 1 = 2 * (j : ℝ) * (1 - t ^ 2) ^ (j - 1) * t ^ p := by
      unfold hess3D; simp only [Matrix.of_apply]
      have hfn : (fun s => grad3D f (Function.update u 1 s) 1) =
          (fun s => (2 * (j : ℝ) * s) * (u 0 ^ 2 + s ^ 2) ^ (j - 1) * (u 2) ^ p) := by
        ext s; rw [hgrad]; simp [Function.update]
      rw [hfn]
      have ha : HasDerivAt (fun s => 2 * (j : ℝ) * s) (2 * (j : ℝ)) (u 1) := by
        simpa using (hasDerivAt_id (u 1)).const_mul (2 * (j : ℝ))
      have hb : HasDerivAt (fun s => (u 0 ^ 2 + s ^ 2) ^ (j - 1))
          (((j - 1 : ℕ) : ℝ) * (u 0 ^ 2 + u 1 ^ 2) ^ (j - 1 - 1) * (2 * u 1)) (u 1) :=
        (((hasDerivAt_const (u 1) (u 0 ^ 2)).add (hasDerivAt_pow 2 (u 1))).congr_deriv (by simp)).pow (j - 1)
      have htot_d : deriv (fun s => (2 * (j : ℝ) * s) * (u 0 ^ 2 + s ^ 2) ^ (j - 1) * (u 2) ^ p) (u 1) = _ :=
        ((ha.mul hb).mul_const (u 2 ^ p)).deriv
      rw [htot_d, hu0, hu1, hu2, hsq_s2]
      ring
    have hh2 : hess3D f u 2 2 = (p : ℝ) * ((p : ℝ) - 1) * (1 - t ^ 2) ^ j * t ^ (p - 2) := by
      unfold hess3D; simp only [Matrix.of_apply]
      have hfn : (fun s => grad3D f (Function.update u 2 s) 2) =
          (fun s => (u 0 ^ 2 + u 1 ^ 2) ^ j * ((p : ℝ) * s ^ (p - 1))) := by
        ext s; rw [hgrad]; simp [Function.update]
      rw [hfn]
      have htot := ((hasDerivAt_pow (p - 1) (u 2)).const_mul (p : ℝ)).const_mul ((u 0 ^ 2 + u 1 ^ 2) ^ j)
      rw [htot.deriv, hu0, hu1, hu2, hsq_s2, show p - 1 - 1 = p - 2 by omega]
      have hp_cast : (p : ℝ) * ((p - 1 : ℕ) : ℝ) = (p : ℝ) * ((p : ℝ) - 1) := by
        cases p with
        | zero => simp
        | succ m => push_cast; ring
      linear_combination ((1 - t ^ 2) ^ j * t ^ (p - 2)) * hp_cast
    unfold laplacian3D
    rw [Fin.sum_univ_three]
    change hess3D f u 0 0 + hess3D f u 1 1 + hess3D f u 2 2 = _
    rw [hh0, hh1, hh2]
    have hj_comb : (j : ℝ) * ((j - 1 : ℕ) : ℝ) * (1 - t ^ 2) ^ (j - 2) * (1 - t ^ 2) =
        (j : ℝ) * ((j : ℝ) - 1) * (1 - t ^ 2) ^ (j - 1) := by
      cases j with
      | zero => simp
      | succ m =>
        cases m with
        | zero => simp
        | succ r =>
          simp only [Nat.add_sub_cancel, show r + 1 + 1 - 2 = r by omega]
          push_cast; rw [pow_succ]; ring
    linear_combination 4 * t ^ p * hj_comb
  rw [hLHS, hRHS]

/-- Azimuthal DFT average of `solidZonal k (rotZ θ_s a) x` collapses to an axisymmetric polynomial
    in `(a₀² + a₁², a₂)` for every `k ≤ D`! -/
lemma solidZonal_zonalAvg_axisym (D k : ℕ) (hkD : k ≤ D) (x : Fin 3 → ℝ) :
    ∃ c : ℕ → ℝ, ∀ a : Fin 3 → ℝ,
      ((D + 1 : ℕ) : ℝ)⁻¹ * ∑ s : Fin (D + 1), solidZonal k (rotZ (azAngle D s) a) x =
      ∑ j ∈ Finset.range (k / 2 + 1), c j * (a 0 ^ 2 + a 1 ^ 2) ^ j * (a 2) ^ (k - 2 * j) := by
  -- Express `dot3 (rotZ θ a) x` using `z = a 0 + I * a 1`, `w = x 0 - I * x 1`:
  -- `dot3 (rotZ θ a) x = ((w/2) * exp(I θ) * z + (w̄/2) * exp(-I θ) * z̄ + x 2 * a 2).re` (in fact real!).
  let w : ℂ := ((x 0 : ℂ) - (x 1 : ℂ) * Complex.I) / 2
  let wbar : ℂ := ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I) / 2
  have hdot_c : ∀ (θ : ℝ) (a : Fin 3 → ℝ),
      ((dot3 (rotZ θ a) x : ℝ) : ℂ) =
        w * Complex.exp (Complex.I * (θ : ℂ)) * ((a 0 : ℂ) + (a 1 : ℂ) * Complex.I) +
        wbar * Complex.exp (-(Complex.I * (θ : ℂ))) * ((a 0 : ℂ) - (a 1 : ℂ) * Complex.I) +
        ((x 2 : ℂ) * (a 2 : ℂ)) := by
    intro θ a
    unfold dot3 rotZ
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have hpos : Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]; simp
    have hneg : Complex.exp (-(Complex.I * (θ : ℂ))) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
      rw [show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I]; simp [sub_eq_add_neg]
    rw [hpos, hneg]
    dsimp only [w, wbar]
    push_cast
    ring_nf
    simp only [Complex.I_sq]; ring
  -- Expand `(dot3 (rotZ θ_s a) x)^p` averaged over `s ∈ Fin (D + 1)` for any `p ≤ D`!
  have hpow_avg : ∀ (p : ℕ), p ≤ D →
      ∃ d : ℕ → ℝ, ∀ a : Fin 3 → ℝ,
        ((D + 1 : ℕ) : ℝ)⁻¹ * ∑ s : Fin (D + 1), (dot3 (rotZ (azAngle D s) a) x) ^ p =
        ∑ r ∈ Finset.range (p / 2 + 1), d r * (a 0 ^ 2 + a 1 ^ 2) ^ r * (a 2) ^ (p - 2 * r) := by
    intro p hpD
    -- Trinomial expansion of `(A + B + C)^p = ∑_{u=0}^p C(p, u) C^{p-u} ∑_{v=0}^u C(u, v) A^v B^{u-v}`
    let d (r : ℕ) : ℝ :=
      ((Nat.choose p (2 * r) : ℕ) : ℝ) * ((Nat.choose (2 * r) r : ℕ) : ℝ) *
        (x 2) ^ (p - 2 * r) * (w ^ r * wbar ^ r).re
    refine ⟨d, fun a => ?_⟩
    set z : ℂ := (a 0 : ℂ) + (a 1 : ℂ) * Complex.I
    set zbar : ℂ := (a 0 : ℂ) - (a 1 : ℂ) * Complex.I
    have hzz : z * zbar = ((a 0 ^ 2 + a 1 ^ 2 : ℝ) : ℂ) := by
      dsimp only [z, zbar]; push_cast; ring_nf; simp [Complex.I_sq]
    have hsum_c : (∑ s : Fin (D + 1), ((dot3 (rotZ (azAngle D s) a) x : ℝ) : ℂ) ^ p) =
        ((D + 1 : ℕ) : ℂ) * ∑ r ∈ Finset.range (p / 2 + 1),
          (((Nat.choose p (2 * r) : ℕ) : ℂ) * ((Nat.choose (2 * r) r : ℕ) : ℂ) *
            ((x 2 : ℂ) ^ (p - 2 * r)) * (w ^ r * wbar ^ r) *
            ((a 0 ^ 2 + a 1 ^ 2 : ℝ) : ℂ) ^ r * ((a 2 : ℂ) ^ (p - 2 * r))) := by
      have hexp : ∀ s : Fin (D + 1),
          ((dot3 (rotZ (azAngle D s) a) x : ℝ) : ℂ) ^ p =
          ∑ u ∈ Finset.range (p + 1), ∑ v ∈ Finset.range (u + 1),
            ((Nat.choose p u : ℕ) : ℂ) * ((Nat.choose u v : ℕ) : ℂ) *
            ((x 2 : ℂ) * (a 2 : ℂ)) ^ (p - u) *
            (w ^ v * wbar ^ (u - v) * z ^ v * zbar ^ (u - v)) *
            Complex.exp (Complex.I * (((v : ℤ) - ((u - v : ℕ) : ℤ) : ℤ) : ℂ) * (azAngle D s : ℂ)) := by
        intro s
        rw [hdot_c (azAngle D s) a, add_pow]
        apply Finset.sum_congr rfl; intro u _
        rw [add_pow, Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro v hv
        have hvu : v ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
        have he1 : (Complex.exp (Complex.I * (azAngle D s : ℂ))) ^ v *
            (Complex.exp (-(Complex.I * (azAngle D s : ℂ)))) ^ (u - v) =
            Complex.exp (Complex.I * (((v : ℤ) - ((u - v : ℕ) : ℤ) : ℤ) : ℂ) * (azAngle D s : ℂ)) := by
          rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
          congr 1; push_cast; ring
        have hmul1 : (w * Complex.exp (Complex.I * (azAngle D s : ℂ)) * z) ^ v =
            w ^ v * z ^ v * (Complex.exp (Complex.I * (azAngle D s : ℂ))) ^ v := by ring
        have hmul2 : (wbar * Complex.exp (-(Complex.I * (azAngle D s : ℂ))) * zbar) ^ (u - v) =
            wbar ^ (u - v) * zbar ^ (u - v) * (Complex.exp (-(Complex.I * (azAngle D s : ℂ)))) ^ (u - v) := by ring
        rw [hmul1, hmul2]
        linear_combination (((Nat.choose p u : ℕ) : ℂ) * ((Nat.choose u v : ℕ) : ℂ) *
          ((x 2 : ℂ) * (a 2 : ℂ)) ^ (p - u) * (w ^ v * wbar ^ (u - v) * z ^ v * zbar ^ (u - v))) * he1
      simp_rw [hexp]
      rw [Finset.sum_comm]
      have hinner : ∀ u ∈ Finset.range (p + 1),
          (∑ s : Fin (D + 1), ∑ v ∈ Finset.range (u + 1),
            ((Nat.choose p u : ℕ) : ℂ) * ((Nat.choose u v : ℕ) : ℂ) *
            ((x 2 : ℂ) * (a 2 : ℂ)) ^ (p - u) *
            (w ^ v * wbar ^ (u - v) * z ^ v * zbar ^ (u - v)) *
            Complex.exp (Complex.I * (((v : ℤ) - ((u - v : ℕ) : ℤ) : ℤ) : ℂ) * (azAngle D s : ℂ))) =
          if Even u then
            ((D + 1 : ℕ) : ℂ) *
              (((Nat.choose p u : ℕ) : ℂ) * ((Nat.choose u (u / 2) : ℕ) : ℂ) *
                ((x 2 : ℂ) ^ (p - u)) * (w ^ (u / 2) * wbar ^ (u / 2)) *
                ((a 0 ^ 2 + a 1 ^ 2 : ℝ) : ℂ) ^ (u / 2) * ((a 2 : ℂ) ^ (p - u)))
          else 0 := by
        intro u hu
        have hup : u ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
        rw [Finset.sum_comm]
        have hv_term : ∀ v ∈ Finset.range (u + 1),
            (∑ s : Fin (D + 1),
              ((Nat.choose p u : ℕ) : ℂ) * ((Nat.choose u v : ℕ) : ℂ) *
              ((x 2 : ℂ) * (a 2 : ℂ)) ^ (p - u) *
              (w ^ v * wbar ^ (u - v) * z ^ v * zbar ^ (u - v)) *
              Complex.exp (Complex.I * (((v : ℤ) - ((u - v : ℕ) : ℤ) : ℤ) : ℂ) * (azAngle D s : ℂ))) =
            if 2 * v = u then
              ((D + 1 : ℕ) : ℂ) *
                (((Nat.choose p u : ℕ) : ℂ) * ((Nat.choose u v : ℕ) : ℂ) *
                  ((x 2 : ℂ) ^ (p - u)) * (w ^ v * wbar ^ v) *
                  ((a 0 ^ 2 + a 1 ^ 2 : ℝ) : ℂ) ^ v * ((a 2 : ℂ) ^ (p - u)))
            else 0 := by
          intro v hv
          have hvu : v ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
          rw [← Finset.mul_sum]
          set m : ℤ := (v : ℤ) - ((u - v : ℕ) : ℤ)
          by_cases hm0 : m = 0
          · have h2v : 2 * v = u := by omega
            have huv : u - v = v := by omega
            simp only [h2v, ↓reduceIte, hm0, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, huv]
            rw [mul_pow, ← hzz, mul_pow]; ring
          · have hnot : ¬ (2 * v = u) := by omega
            simp only [hnot, ↓reduceIte]
            have hmD : m.natAbs ≤ D := by omega
            rw [sum_exp_azAngle_zero D hm0 hmD, mul_zero]
        rw [Finset.sum_congr rfl hv_term]
        split_ifs with heven
        · rcases heven with ⟨r, hr⟩
          have hr_eq : u / 2 = r := by omega
          rw [Finset.sum_eq_single r]
          · rw [hr_eq, hr]; simp only [show 2 * r = r + r by omega, ↓reduceIte]
          · intro v _ hvr; simp [show ¬ (2 * v = u) by omega]
          · intro hr_not; exact absurd (Finset.mem_range.mpr (by omega)) hr_not
        · apply Finset.sum_eq_zero; intro v _
          have hnot : ¬ (2 * v = u) := fun h => heven ⟨v, by omega⟩
          simp [hnot]
      rw [Finset.sum_congr rfl hinner, Finset.mul_sum]
      -- Reindex even `u ∈ range (p + 1)` by `u = 2 * r`, `r ∈ range (p / 2 + 1)`
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij' (fun u => u / 2) (fun r => 2 * r) ?_ ?_ ?_ ?_ ?_
      · intro u hu; simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢; omega
      · intro r hr; simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
        exact ⟨by omega, ⟨r, by ring⟩⟩
      · intro u hu; simp only [Finset.mem_filter] at hu
        rcases hu.2 with ⟨r, hr⟩; omega
      · intro r _; omega
      · intro u hu; simp only [Finset.mem_filter] at hu
        rcases hu.2 with ⟨r, hr⟩
        have hdiv : u / 2 = r := by omega
        rw [hdiv, show u = 2 * r by omega]
    -- Take real parts of `hsum_c` and divide by `D + 1`!
    have hre := congrArg Complex.re hsum_c
    have hLHS_re : (∑ s : Fin (D + 1), ((dot3 (rotZ (azAngle D s) a) x : ℝ) : ℂ) ^ p).re =
        ∑ s : Fin (D + 1), (dot3 (rotZ (azAngle D s) a) x) ^ p := by
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl; intro s _
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have hRHS_re : (((D + 1 : ℕ) : ℂ) * ∑ r ∈ Finset.range (p / 2 + 1),
          (((Nat.choose p (2 * r) : ℕ) : ℂ) * ((Nat.choose (2 * r) r : ℕ) : ℂ) *
            ((x 2 : ℂ) ^ (p - 2 * r)) * (w ^ r * wbar ^ r) *
            ((a 0 ^ 2 + a 1 ^ 2 : ℝ) : ℂ) ^ r * ((a 2 : ℂ) ^ (p - 2 * r)))).re =
        ((D + 1 : ℕ) : ℝ) * ∑ r ∈ Finset.range (p / 2 + 1),
          d r * (a 0 ^ 2 + a 1 ^ 2) ^ r * (a 2) ^ (p - 2 * r) := by
      rw [show ((D + 1 : ℕ) : ℂ) = (((D + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.re_ofReal_mul, Complex.re_sum]
      congr 1
      apply Finset.sum_congr rfl; intro r _
      have hfac : ((Nat.choose p (2 * r) : ℕ) : ℂ) * ((Nat.choose (2 * r) r : ℕ) : ℂ) *
            ((x 2 : ℂ) ^ (p - 2 * r)) * (w ^ r * wbar ^ r) *
            ((a 0 ^ 2 + a 1 ^ 2 : ℝ) : ℂ) ^ r * ((a 2 : ℂ) ^ (p - 2 * r)) =
          ((((Nat.choose p (2 * r) : ℕ) : ℝ) * ((Nat.choose (2 * r) r : ℕ) : ℝ) *
            (x 2) ^ (p - 2 * r) * (a 0 ^ 2 + a 1 ^ 2) ^ r * (a 2) ^ (p - 2 * r) : ℝ) : ℂ) *
            (w ^ r * wbar ^ r) := by
        push_cast; ring
      rw [hfac, Complex.re_ofReal_mul]; dsimp only [d]; ring
    rw [hLHS_re, hRHS_re] at hre
    rw [hre, ← mul_assoc, inv_mul_cancel₀ (by positivity : ((D + 1 : ℕ) : ℝ) ≠ 0), one_mul]
  -- Now apply `hpow_avg` to each `j`-term of `solidZonal k (rotZ θ_s a) x`, expanding `(a₀² + a₁² + a₂²)^j`!
  choose d_pow hd_pow using fun (j : Fin (k / 2 + 1)) => hpow_avg (k - 2 * j.val) (by omega)
  let c (m : ℕ) : ℝ :=
    ∑ j : Fin (k / 2 + 1), ∑ r ∈ Finset.range ((k - 2 * j.val) / 2 + 1),
      ∑ q ∈ Finset.range (j.val + 1),
        if r + q = m then
          binomHalf (k - j.val) * ((Nat.choose (k - j.val) j.val : ℕ) : ℝ) * ((-1 : ℝ) ^ j.val) *
            ((2 : ℝ) ^ (k - 2 * j.val)) * (sqNorm3 x) ^ j.val *
            d_pow j r * ((Nat.choose j.val q : ℕ) : ℝ)
        else 0
  refine ⟨c, fun a => ?_⟩
  have h1 : ((D + 1 : ℕ) : ℝ)⁻¹ * ∑ s : Fin (D + 1), solidZonal k (rotZ (azAngle D s) a) x =
      ∑ j : Fin (k / 2 + 1),
        (binomHalf (k - j.val) * ((Nat.choose (k - j.val) j.val : ℕ) : ℝ) * ((-1 : ℝ) ^ j.val) *
          ((2 : ℝ) ^ (k - 2 * j.val)) * (sqNorm3 a) ^ j.val * (sqNorm3 x) ^ j.val) *
        (((D + 1 : ℕ) : ℝ)⁻¹ * ∑ s : Fin (D + 1), (dot3 (rotZ (azAngle D s) a) x) ^ (k - 2 * j.val)) := by
    unfold solidZonal
    rw [Finset.sum_comm, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro j _
    simp_rw [sqNorm3_rotZ]
    have hpull : (∑ s : Fin (D + 1),
        binomHalf (k - j.val) * ((Nat.choose (k - j.val) j.val : ℕ) : ℝ) * ((-1 : ℝ) ^ j.val) *
          ((2 : ℝ) ^ (k - 2 * j.val)) * (dot3 (rotZ (azAngle D s) a) x) ^ (k - 2 * j.val) *
          (sqNorm3 a) ^ j.val * (sqNorm3 x) ^ j.val) =
        (binomHalf (k - j.val) * ((Nat.choose (k - j.val) j.val : ℕ) : ℝ) * ((-1 : ℝ) ^ j.val) *
          ((2 : ℝ) ^ (k - 2 * j.val)) * (sqNorm3 a) ^ j.val * (sqNorm3 x) ^ j.val) *
        (∑ s : Fin (D + 1), (dot3 (rotZ (azAngle D s) a) x) ^ (k - 2 * j.val)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring
    rw [hpull]; ring
  rw [h1]
  simp_rw [hd_pow]
  -- Expand `(sqNorm3 a)^j = ((a 0^2 + a 1^2) + a 2^2)^j = ∑_{q=0}^j C(j, q) (a 0^2 + a 1^2)^q (a 2)^{2(j-q)}`
  have hsq_exp : ∀ n : ℕ, (sqNorm3 a) ^ n =
      ∑ q ∈ Finset.range (n + 1), ((Nat.choose n q : ℕ) : ℝ) * (a 0 ^ 2 + a 1 ^ 2) ^ q * (a 2) ^ (2 * (n - q)) := by
    intro n
    have h : sqNorm3 a = (a 0 ^ 2 + a 1 ^ 2) + (a 2) ^ 2 := by unfold sqNorm3; ring
    rw [h, add_pow]
    apply Finset.sum_congr rfl; intro q _
    rw [← pow_mul]; ring
  -- Collect by `m = r + q ∈ range (k / 2 + 1)`
  have hLHS2 : (∑ j : Fin (k / 2 + 1),
      (binomHalf (k - j.val) * ((Nat.choose (k - j.val) j.val : ℕ) : ℝ) * ((-1 : ℝ) ^ j.val) *
        ((2 : ℝ) ^ (k - 2 * j.val)) * (sqNorm3 a) ^ j.val * (sqNorm3 x) ^ j.val) *
      (∑ r ∈ Finset.range ((k - 2 * j.val) / 2 + 1),
        d_pow j r * (a 0 ^ 2 + a 1 ^ 2) ^ r * (a 2) ^ (k - 2 * j.val - 2 * r))) =
      ∑ j : Fin (k / 2 + 1), ∑ r ∈ Finset.range ((k - 2 * j.val) / 2 + 1),
        ∑ q ∈ Finset.range (j.val + 1),
          (binomHalf (k - j.val) * ((Nat.choose (k - j.val) j.val : ℕ) : ℝ) * ((-1 : ℝ) ^ j.val) *
            ((2 : ℝ) ^ (k - 2 * j.val)) * (sqNorm3 x) ^ j.val *
            d_pow j r * ((Nat.choose j.val q : ℕ) : ℝ)) *
          (a 0 ^ 2 + a 1 ^ 2) ^ (r + q) * (a 2) ^ (k - 2 * (r + q)) := by
    apply Finset.sum_congr rfl; intro j _
    rw [hsq_exp j.val, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r hr
    have hr_le : 2 * r ≤ k - 2 * j.val := by rw [Finset.mem_range] at hr; omega
    have hpull : (binomHalf (k - j.val) * ((Nat.choose (k - j.val) j.val : ℕ) : ℝ) * ((-1 : ℝ) ^ j.val) *
        ((2 : ℝ) ^ (k - 2 * j.val)) *
        (∑ q ∈ Finset.range (j.val + 1),
          ((Nat.choose j.val q : ℕ) : ℝ) * (a 0 ^ 2 + a 1 ^ 2) ^ q * (a 2) ^ (2 * (j.val - q))) *
        (sqNorm3 x) ^ j.val) *
        (d_pow j r * (a 0 ^ 2 + a 1 ^ 2) ^ r * (a 2) ^ (k - 2 * j.val - 2 * r)) =
        ∑ q ∈ Finset.range (j.val + 1),
          (binomHalf (k - j.val) * ((Nat.choose (k - j.val) j.val : ℕ) : ℝ) * ((-1 : ℝ) ^ j.val) *
            ((2 : ℝ) ^ (k - 2 * j.val)) * (sqNorm3 x) ^ j.val *
            d_pow j r * ((Nat.choose j.val q : ℕ) : ℝ)) *
          ((a 0 ^ 2 + a 1 ^ 2) ^ r * (a 0 ^ 2 + a 1 ^ 2) ^ q) *
          ((a 2) ^ (2 * (j.val - q)) * (a 2) ^ (k - 2 * j.val - 2 * r)) := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro q _; ring
    rw [hpull]
    apply Finset.sum_congr rfl; intro q hq
    have hqj : q ≤ j.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    have hj2 : 2 * j.val ≤ k := by omega
    rw [← pow_add, ← pow_add, show 2 * (j.val - q) + (k - 2 * j.val - 2 * r) = k - 2 * (r + q) by omega]
  rw [hLHS2]
  -- Swap `m` into the outer sum using `Finset.sum_ite_eq'`
  have hRHS2 : (∑ m ∈ Finset.range (k / 2 + 1), c m * (a 0 ^ 2 + a 1 ^ 2) ^ m * (a 2) ^ (k - 2 * m)) =
      ∑ j : Fin (k / 2 + 1), ∑ r ∈ Finset.range ((k - 2 * j.val) / 2 + 1),
        ∑ q ∈ Finset.range (j.val + 1),
          ∑ m ∈ Finset.range (k / 2 + 1),
            if r + q = m then
              (binomHalf (k - j.val) * ((Nat.choose (k - j.val) j.val : ℕ) : ℝ) * ((-1 : ℝ) ^ j.val) *
                ((2 : ℝ) ^ (k - 2 * j.val)) * (sqNorm3 x) ^ j.val *
                d_pow j r * ((Nat.choose j.val q : ℕ) : ℝ)) *
              (a 0 ^ 2 + a 1 ^ 2) ^ m * (a 2) ^ (k - 2 * m)
            else 0 := by
    dsimp only [c]
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    rw [Finset.sum_comm]
  rw [hRHS2]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro r hr
  apply Finset.sum_congr rfl; intro q hq
  have hmem : r + q ∈ Finset.range (k / 2 + 1) := by
    rw [Finset.mem_range] at hr hq ⊢; omega
  rw [Finset.sum_ite_eq (Finset.range (k / 2 + 1)) (r + q)]
  simp [hmem]

/-- **Gauss–Legendre Spherical `D`-Design Theorem**:
    For every `D ≥ 1`, let `K = D / 2 + 1` and `M = D + 1`. There exist `K` strictly increasing
    latitudes `t_a ∈ (-1, 1)` and strictly positive weights `w_a > 0` such that the `K * M` points
    `s2pt (t_a) (azAngle D s)` on `S²` with weights `w_a / (D + 1) > 0` annihilate
    `solidZonal k · x` for EVERY `1 ≤ k ≤ D` and EVERY `x ∈ ℝ³`! -/
theorem gauss_legendre_spherical_design (D : ℕ) (hD : 1 ≤ D) :
    ∃ (t w : Fin (D / 2 + 1) → ℝ),
      StrictMono t ∧
      (∀ a, t a ∈ Set.Ioo (-1 : ℝ) 1) ∧
      (∀ a, 0 < w a) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ D → ∀ x : Fin 3 → ℝ,
        ∑ p : Fin (D / 2 + 1) × Fin (D + 1),
          (w p.1 / ((D + 1 : ℕ) : ℝ)) * solidZonal k (s2pt (t p.1) (azAngle D p.2)) x = 0) := by
  obtain ⟨t, w, ht_mono, ht_Ioo, hw_pos, hquad⟩ := gaussLegendre_quadrature (D / 2 + 1) (by omega)
  refine ⟨t, w, ht_mono, ht_Ioo, hw_pos, fun k hk1 hkD x => ?_⟩
  obtain ⟨c, hc⟩ := solidZonal_zonalAvg_axisym D k hkD x
  -- Build polynomial `q : ℝ[X] := ∑_{j=0}^{k/2} C(c j) * (1 - X^2)^j * X^{k - 2j}`
  let q : ℝ[X] := ∑ j ∈ Finset.range (k / 2 + 1),
    Polynomial.C (c j) * ((1 - X ^ 2) ^ j * X ^ (k - 2 * j))
  -- 1. `q.natDegree ≤ k < 2 * (D / 2 + 1)`
  have hq_deg : q.natDegree < 2 * (D / 2 + 1) := by
    have hle : q.natDegree ≤ k := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
      have hj2 : 2 * j ≤ k := by rw [Finset.mem_range] at hj; omega
      calc (Polynomial.C (c j) * ((1 - X ^ 2 : ℝ[X]) ^ j * X ^ (k - 2 * j))).natDegree
          ≤ ((1 - X ^ 2 : ℝ[X]) ^ j * X ^ (k - 2 * j)).natDegree := Polynomial.natDegree_C_mul_le _ _
        _ ≤ ((1 - X ^ 2 : ℝ[X]) ^ j).natDegree + (X ^ (k - 2 * j) : ℝ[X]).natDegree := Polynomial.natDegree_mul_le
        _ ≤ j * (1 - X ^ 2 : ℝ[X]).natDegree + (k - 2 * j) := by
              rw [Polynomial.natDegree_X_pow]
              exact Nat.add_le_add_right Polynomial.natDegree_pow_le _
        _ = j * 2 + (k - 2 * j) := by
              have hdeg2 : (1 - X ^ 2 : ℝ[X]).natDegree = 2 := by compute_degree!
              rw [hdeg2]
        _ = k := by omega
    omega
  -- 2. For every `u ∈ (-1, 1)`, `q.eval u = zonalAvg D k (s2pt u 0) x`
  have hq_eval : ∀ u : ℝ, -1 ≤ u → u ≤ 1 →
      q.eval u = ((D + 1 : ℕ) : ℝ)⁻¹ * ∑ s : Fin (D + 1), solidZonal k (s2pt u (azAngle D s)) x := by
    intro u hu1 hu2
    have hsq : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by nlinarith)
    have havg := hc (s2pt u 0)
    simp_rw [rotZ_s2pt_zero] at havg
    rw [havg]
    dsimp only [q]
    rw [← Polynomial.coe_evalRingHom, map_sum]; simp only [Polynomial.coe_evalRingHom]
    apply Finset.sum_congr rfl; intro j _
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, s2pt, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.cos_zero, Real.sin_zero,
      mul_one, mul_zero, zero_pow two_ne_zero, add_zero, hsq]
    ring
  -- 3. `q` satisfies Legendre's ODE because `zonalAvg` is 3D harmonic!
  have hode : Polynomial.derivative ((1 - X ^ 2) * Polynomial.derivative q) +
      Polynomial.C ((k : ℝ) * ((k : ℝ) + 1)) * q = 0 := by
    let R : ℝ[X] := Polynomial.derivative ((1 - X ^ 2) * Polynomial.derivative q) +
      Polynomial.C ((k : ℝ) * ((k : ℝ) + 1)) * q
    by_contra hR_ne
    have hR_zero : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, R.eval u = 0 := by
      intro u hu
      -- Express `R.eval u` as sum of `c j * laplacian3D f_j (s2pt u 0) = laplacian3D P (s2pt u 0) = 0`!
      have hR_eq : R = ∑ j ∈ Finset.range (k / 2 + 1), Polynomial.C (c j) *
          (Polynomial.derivative ((1 - X ^ 2) * Polynomial.derivative ((1 - X ^ 2) ^ j * X ^ (k - 2 * j))) +
            Polynomial.C ((k : ℝ) * ((k : ℝ) + 1)) * ((1 - X ^ 2) ^ j * X ^ (k - 2 * j))) := by
        dsimp only [R, q]
        rw [Polynomial.derivative_sum, Finset.mul_sum, Polynomial.derivative_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        rw [Polynomial.derivative_C_mul,
            show (1 - X ^ 2) * (Polynomial.C (c j) * Polynomial.derivative ((1 - X ^ 2) ^ j * X ^ (k - 2 * j))) =
              Polynomial.C (c j) * ((1 - X ^ 2) * Polynomial.derivative ((1 - X ^ 2) ^ j * X ^ (k - 2 * j))) by ring,
            Polynomial.derivative_C_mul]
        ring
      rw [hR_eq, ← Polynomial.coe_evalRingHom, map_sum]; simp only [Polynomial.coe_evalRingHom]
      have hterm : ∀ j ∈ Finset.range (k / 2 + 1),
          (Polynomial.C (c j) *
            (Polynomial.derivative ((1 - X ^ 2) * Polynomial.derivative ((1 - X ^ 2) ^ j * X ^ (k - 2 * j))) +
              Polynomial.C ((k : ℝ) * ((k : ℝ) + 1)) * ((1 - X ^ 2) ^ j * X ^ (k - 2 * j)))).eval u =
          c j * laplacian3D (fun a => (a 0 ^ 2 + a 1 ^ 2) ^ j * (a 2) ^ (k - 2 * j)) (s2pt u 0) := by
        intro j hj
        have hj2 : 2 * j ≤ k := by rw [Finset.mem_range] at hj; omega
        rw [Polynomial.eval_mul, Polynomial.eval_C,
            axisym_monomial_laplacian_eq_legendre_ode k j hj2 hu.1 hu.2]
      rw [Finset.sum_congr rfl hterm]
      -- Match with `laplacian3D (zonalAvg D k · x) (s2pt u 0) = 0`!
      have hsm_f : ∀ j ∈ Finset.range (k / 2 + 1),
          IsSmoothC2 (fun a : Fin 3 → ℝ => (a 0 ^ 2 + a 1 ^ 2) ^ j * (a 2) ^ (k - 2 * j)) := fun j _ =>
        isSmoothC2_mul (isSmoothC2_pow (isSmoothC2_add (isSmoothC2_pow (isSmoothC2_coord 0) 2)
          (isSmoothC2_pow (isSmoothC2_coord 1) 2)) j) (isSmoothC2_pow (isSmoothC2_coord 2) _)
      have hsum_lap : ∑ j ∈ Finset.range (k / 2 + 1),
          c j * laplacian3D (fun a => (a 0 ^ 2 + a 1 ^ 2) ^ j * (a 2) ^ (k - 2 * j)) (s2pt u 0) =
          laplacian3D (fun a => ∑ j ∈ Finset.range (k / 2 + 1),
            c j * (a 0 ^ 2 + a 1 ^ 2) ^ j * (a 2) ^ (k - 2 * j)) (s2pt u 0) := by
        have hfun : (fun a : Fin 3 → ℝ => ∑ j ∈ Finset.range (k / 2 + 1),
            c j * (a 0 ^ 2 + a 1 ^ 2) ^ j * (a 2) ^ (k - 2 * j)) =
            (fun a => ∑ j ∈ Finset.range (k / 2 + 1),
              c j * ((a 0 ^ 2 + a 1 ^ 2) ^ j * (a 2) ^ (k - 2 * j))) := by
          ext a; apply Finset.sum_congr rfl; intro j _; ring
        rw [hfun, laplacian3D_sum _ _ (fun j hj => isSmoothC2_const_mul _ (hsm_f j hj))]
        apply Finset.sum_congr rfl; intro j hj
        rw [laplacian3D_const_mul _ (hsm_f j hj)]
      rw [hsum_lap]
      have hfun_eq : (fun a : Fin 3 → ℝ => ∑ j ∈ Finset.range (k / 2 + 1),
          c j * (a 0 ^ 2 + a 1 ^ 2) ^ j * (a 2) ^ (k - 2 * j)) =
          (fun a => ((D + 1 : ℕ) : ℝ)⁻¹ * ∑ s : Fin (D + 1), solidZonal k a (rotZ (-azAngle D s) x)) := by
        ext a; rw [← hc a]; congr 1; apply Finset.sum_congr rfl; intro s _; exact solidZonal_rotZ k _ a x
      rw [hfun_eq]
      have hsm_s : ∀ s ∈ (Finset.univ : Finset (Fin (D + 1))),
          IsSmoothC2 (fun a => solidZonal k a (rotZ (-azAngle D s) x)) := fun s _ => by
        have : (fun a => solidZonal k a (rotZ (-azAngle D s) x)) =
            (fun a => solidZonal k (rotZ (-azAngle D s) x) a) := funext fun a => solidZonal_symm k a _
        rw [this]; exact isSmoothC2_solidZonal k _
      rw [laplacian3D_const_mul _ (isSmoothC2_sum _ _ hsm_s), laplacian3D_sum _ _ hsm_s]
      simp [solidZonal_harmonic_a]
    have hfin : (R.roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
    have hinf : (Set.Ioo (-1 : ℝ) 1).Infinite := Set.Ioo_infinite (by norm_num)
    have hsub : Set.Ioo (-1 : ℝ) 1 ⊆ (R.roots.toFinset : Set ℝ) := fun u hu => by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hR_ne, Polynomial.IsRoot.def]
      exact hR_zero u hu
    exact hinf (hfin.subset hsub)
  -- 4. Combine `polyInt q = 0` with `hquad q hq_deg`!
  have hint0 : ∑ a : Fin (D / 2 + 1), w a * q.eval (t a) = 0 := by
    rw [← hquad q hq_deg]; exact polyInt_eq_zero_of_legendre_ode k hk1 q hode
  rw [Fintype.sum_prod_type]
  calc ∑ a : Fin (D / 2 + 1), ∑ s : Fin (D + 1),
        w a / ((D + 1 : ℕ) : ℝ) * solidZonal k (s2pt (t a) (azAngle D s)) x
      = ∑ a : Fin (D / 2 + 1), w a *
          (((D + 1 : ℕ) : ℝ)⁻¹ * ∑ s : Fin (D + 1), solidZonal k (s2pt (t a) (azAngle D s)) x) := by
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro s _; rw [div_eq_mul_inv]; ring
    _ = ∑ a : Fin (D / 2 + 1), w a * q.eval (t a) := by
          apply Finset.sum_congr rfl; intro a _
          rw [hq_eval (t a) (le_of_lt (ht_Ioo a).1) (le_of_lt (ht_Ioo a).2)]
    _ = 0 := hint0

/-! ## Section 5: Linear Independence of Harmonic Degrees on `S²`, Fourier Rep & `planeTerm` Span -/

/-- Euler's identity for a `C²` homogeneous degree-`d` function `Y`:
    `∑ i, a i * grad3D Y a i = d * Y a`. -/
lemma euler_homog_grad {Y : (Fin 3 → ℝ) → ℝ} (hY : IsSmoothC2 Y) (d : ℕ)
    (hhom : ∀ (r : ℝ) (a : Fin 3 → ℝ), Y (r • a) = r ^ d * Y a) (a : Fin 3 → ℝ) :
    ∑ i : Fin 3, a i * grad3D Y a i = (d : ℝ) * Y a := by
  -- 1D derivative of `g(r) = Y (r • a) = r^d * Y a` at `r = 1` via 3-step chain rule
  have h1 : HasDerivAt (fun r : ℝ => Y (r • a)) ((d : ℝ) * Y a) 1 := by
    have hfun : (fun r : ℝ => Y (r • a)) = (fun r : ℝ => r ^ d * Y a) := funext fun r => hhom r a
    rw [hfun]
    simpa using (hasDerivAt_pow d (1 : ℝ)).mul_const (Y a)
  -- Also compute derivative of `r ↦ Y (r • a)` via `HasFDerivAt` on `Fin 3 → ℝ`!
  -- Actually, construct the exact 3-step telescoping difference quotient directly using `hY.hasDeriv1`
  -- + continuity of `grad3D Y`!
  have h2 : HasDerivAt (fun r : ℝ => Y (r • a)) (∑ i : Fin 3, a i * grad3D Y a i) 1 := by
    -- Rewrite `r • a = ![r * a 0, r * a 1, r * a 2]` and use MVT on each coordinate step!
    rw [hasDerivAt_iff_tendsto_slope]
    have hlim : Filter.Tendsto (fun r : ℝ => (r - 1)⁻¹ * (Y (r • a) - Y a)) (nhdsWithin 1 {(1 : ℝ)}ᶜ)
        (nhds (∑ i : Fin 3, a i * grad3D Y a i)) := by
      -- Decompose `Y (r • a) - Y a` into 3 coordinate steps `p0 → p1 → p2 → p3`!
      let p0 : Fin 3 → ℝ := a
      let p1 (r : ℝ) : Fin 3 → ℝ := Function.update a 0 (r * a 0)
      let p2 (r : ℝ) : Fin 3 → ℝ := Function.update (p1 r) 1 (r * a 1)
      let p3 (r : ℝ) : Fin 3 → ℝ := Function.update (p2 r) 2 (r * a 2)
      have hp3 : ∀ r, p3 r = r • a := fun r => by
        ext i; fin_cases i <;> simp [p3, p2, p1, Function.update]
      have hstep : ∀ (f : ℝ → Fin 3 → ℝ) (i : Fin 3),
          Filter.Tendsto f (nhdsWithin 1 {(1 : ℝ)}ᶜ) (nhds a) →
          (∀ r, f r i = a i) →
          Filter.Tendsto (fun r : ℝ => (r - 1)⁻¹ * (Y (Function.update (f r) i (r * a i)) - Y (f r)))
            (nhdsWithin 1 {(1 : ℝ)}ᶜ) (nhds (a i * grad3D Y a i)) := by
        intro f i hf_tend hf_i
        have hstep_val : ∀ r : ℝ, ∃ c : ℝ, c ∈ Set.uIcc (a i) (r * a i) ∧
            Y (Function.update (f r) i (r * a i)) - Y (f r) =
              grad3D Y (Function.update (f r) i c) i * ((r - 1) * a i) := by
          intro r
          by_cases hsame : r * a i = a i
          · refine ⟨a i, by simp [hsame], ?_⟩
            have hupd : Function.update (f r) i (r * a i) = f r := by
              rw [hsame, ← hf_i r, Function.update_eq_self]
            rw [hupd, sub_self, show (r - 1) * a i = r * a i - a i by ring, hsame, sub_self, mul_zero]
          · let φ : ℝ → ℝ := fun s => Y (Function.update (f r) i s)
            have hφ_deriv : ∀ s, HasDerivAt φ (grad3D Y (Function.update (f r) i s) i) s := fun s => by
              have h := hY.hasDeriv1 (Function.update (f r) i s) i
              simpa [φ, Function.update_idem, Function.update_self] using h
            rcases lt_or_gt_of_ne hsame with hlt | hgt
            · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ _ hlt
                (fun s _ => (hφ_deriv s).continuousAt.continuousWithinAt)
                (fun s _ => hφ_deriv s)
              refine ⟨c, Set.Icc_subset_uIcc' (Set.Ioo_subset_Icc_self hc_mem), ?_⟩
              have hsub_ne : a i - r * a i ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
              have hphi_ai : φ (a i) = Y (f r) := by dsimp only [φ]; rw [← hf_i r, Function.update_eq_self]
              rw [hphi_ai] at hc_eq
              have hmul := (eq_div_iff hsub_ne).mp hc_eq
              dsimp only [φ] at hmul; linarith
            · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ _ hgt
                (fun s _ => (hφ_deriv s).continuousAt.continuousWithinAt)
                (fun s _ => hφ_deriv s)
              refine ⟨c, Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hc_mem), ?_⟩
              have hsub_ne : r * a i - a i ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
              have hphi_ai : φ (a i) = Y (f r) := by dsimp only [φ]; rw [← hf_i r, Function.update_eq_self]
              rw [hphi_ai] at hc_eq
              have hmul := (eq_div_iff hsub_ne).mp hc_eq
              dsimp only [φ] at hmul; linarith
        choose c hc_mem hc_eq using hstep_val
        have heq : ∀ᶠ r in nhdsWithin (1 : ℝ) {(1 : ℝ)}ᶜ,
            (r - 1)⁻¹ * (Y (Function.update (f r) i (r * a i)) - Y (f r)) =
              a i * grad3D Y (Function.update (f r) i (c r)) i := by
          filter_upwards [self_mem_nhdsWithin] with r hr
          have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr
          rw [hc_eq r]; field_simp [hr1]
        rw [Filter.tendsto_congr' heq]
        have hc_tend : Filter.Tendsto c (nhdsWithin 1 {(1 : ℝ)}ᶜ) (nhds (a i)) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le
            (g := fun r => min (a i) (r * a i)) (h := fun r => max (a i) (r * a i)) ?_ ?_
            (fun r => (Set.mem_Icc.mp (hc_mem r)).1)
            (fun r => (Set.mem_Icc.mp (hc_mem r)).2)
          · have hmul : Filter.Tendsto (fun r : ℝ => r * a i) (nhdsWithin 1 {(1 : ℝ)}ᶜ) (nhds (1 * a i)) :=
              (continuous_id.mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            simpa using (tendsto_const_nhds (x := a i)).min hmul
          · have hmul : Filter.Tendsto (fun r : ℝ => r * a i) (nhdsWithin 1 {(1 : ℝ)}ᶜ) (nhds (1 * a i)) :=
              (continuous_id.mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            simpa using (tendsto_const_nhds (x := a i)).max hmul
        have hupd_tend : Filter.Tendsto (fun r => Function.update (f r) i (c r))
            (nhdsWithin 1 {(1 : ℝ)}ᶜ) (nhds a) := by
          rw [tendsto_pi_nhds]; intro m
          by_cases hmi : m = i
          · subst hmi; simpa [Function.update_self] using hc_tend
          · simp only [Function.update_of_ne hmi]
            exact (tendsto_pi_nhds.mp hf_tend) m
        exact tendsto_const_nhds.mul ((hY.cont1 i).continuousAt.tendsto.comp hupd_tend)
      have hp0_t : Filter.Tendsto (fun _ : ℝ => p0) (nhdsWithin 1 {(1 : ℝ)}ᶜ) (nhds a) := tendsto_const_nhds
      have hmul_t : ∀ i : Fin 3, Filter.Tendsto (fun r : ℝ => r * a i) (nhdsWithin 1 {(1 : ℝ)}ᶜ) (nhds (a i)) := fun i => by
        have h : Filter.Tendsto (fun r : ℝ => r * a i) (nhdsWithin 1 {(1 : ℝ)}ᶜ) (nhds (1 * a i)) :=
          ((continuous_id.mul continuous_const).continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
        rwa [one_mul] at h
      have hp1_t : Filter.Tendsto p1 (nhdsWithin 1 {(1 : ℝ)}ᶜ) (nhds a) := by
        rw [tendsto_pi_nhds]; intro m; fin_cases m
        · simpa [p1, Function.update] using hmul_t 0
        · simp [p1, Function.update]
        · simp [p1, Function.update]
      have hp2_t : Filter.Tendsto p2 (nhdsWithin 1 {(1 : ℝ)}ᶜ) (nhds a) := by
        rw [tendsto_pi_nhds]; intro m; fin_cases m
        · simpa [p2, p1, Function.update] using hmul_t 0
        · simpa [p2, p1, Function.update] using hmul_t 1
        · simp [p2, p1, Function.update]
      have ht0 := hstep (fun _ => p0) 0 hp0_t (fun _ => rfl)
      have ht1 := hstep p1 1 hp1_t (fun _ => by simp [p1, Function.update])
      have ht2 := hstep p2 2 hp2_t (fun _ => by simp [p2, p1, Function.update])
      have htot := (ht0.add ht1).add ht2
      rw [Fin.sum_univ_three]
      refine htot.congr fun r => ?_
      have heq3 : Function.update (p2 r) 2 (r * a 2) = r • a := hp3 r
      rw [heq3]; dsimp only [p0, p1, p2]; ring
    refine hlim.congr fun r => ?_; simp [slope_def_field, one_smul, div_eq_inv_mul]
  exact h2.unique h1

/-- Exact Laplacian of `‖a‖^{2r} * Y(a)` for a `C²` homogeneous degree-`d` harmonic function `Y`:
    `Δ(‖a‖^{2r} Y) = 2r(2r + 2d + 1) ‖a‖^{2(r-1)} Y` (and `0` for `r = 0`)! -/
lemma laplacian3D_sqNorm3_pow_mul {Y : (Fin 3 → ℝ) → ℝ} (hY : IsSmoothC2 Y) (d : ℕ)
    (hhom : ∀ (s : ℝ) (a : Fin 3 → ℝ), Y (s • a) = s ^ d * Y a)
    (hharm : ∀ a, laplacian3D Y a = 0) (r : ℕ) (a : Fin 3 → ℝ) :
    laplacian3D (fun z => (sqNorm3 z) ^ r * Y z) a =
      if r = 0 then 0 else (2 * (r : ℝ)) * (2 * (r : ℝ) + 2 * (d : ℝ) + 1) * (sqNorm3 a) ^ (r - 1) * Y a := by
  cases r with
  | zero =>
    simp only [pow_zero, one_mul, ↓reduceIte]
    exact hharm a
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hdv : ∀ (w : Fin 3 → ℝ) (i : Fin 3),
        HasDerivAt (fun s => sqNorm3 (Function.update w i s)) (2 * w i) (w i) := by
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
    have hgrad : ∀ (w : Fin 3 → ℝ) (i : Fin 3),
        grad3D (fun z => (sqNorm3 z) ^ (m + 1) * Y z) w i =
          (2 * ((m + 1 : ℕ) : ℝ)) * w i * (sqNorm3 w) ^ m * Y w +
          (sqNorm3 w) ^ (m + 1) * grad3D Y w i := by
      intro w i
      have h1 : HasDerivAt (fun s => (sqNorm3 (Function.update w i s)) ^ (m + 1))
          (((m + 1 : ℕ) : ℝ) * (sqNorm3 w) ^ m * (2 * w i)) (w i) := by
        have h := (hdv w i).pow (m + 1)
        simp only [Function.update_eq_self, Nat.add_sub_cancel] at h
        exact h.congr_deriv (by ring)
      have hmul := h1.mul (hY.hasDeriv1 w i)
      simp only [Function.update_eq_self] at hmul
      have hmul_d : deriv (fun s => (sqNorm3 (Function.update w i s)) ^ (m + 1) * Y (Function.update w i s)) (w i) = _ :=
        hmul.deriv
      change deriv (fun s => sqNorm3 (Function.update w i s) ^ (m + 1) * Y (Function.update w i s)) (w i) = _; rw [hmul_d]; ring
    have hhess : ∀ i : Fin 3,
        hess3D (fun z => (sqNorm3 z) ^ (m + 1) * Y z) a i i =
          (2 * ((m + 1 : ℕ) : ℝ)) * (sqNorm3 a) ^ m * Y a +
          4 * ((m + 1 : ℕ) : ℝ) * (m : ℝ) * (a i) ^ 2 * (sqNorm3 a) ^ (m - 1) * Y a +
          4 * ((m + 1 : ℕ) : ℝ) * (a i * grad3D Y a i) * (sqNorm3 a) ^ m +
          (sqNorm3 a) ^ (m + 1) * hess3D Y a i i := by
      intro i
      change deriv (fun s => grad3D (fun z => sqNorm3 z ^ (m + 1) * Y z) (Function.update a i s) i) (a i) = _
      simp_rw [hgrad]
      have h1a : HasDerivAt (fun s => 2 * ((m + 1 : ℕ) : ℝ) * Function.update a i s i)
          (2 * ((m + 1 : ℕ) : ℝ)) (a i) := by
        simpa [Function.update] using (hasDerivAt_id (a i)).const_mul (2 * ((m + 1 : ℕ) : ℝ))
      have h1b : HasDerivAt (fun s => (sqNorm3 (Function.update a i s)) ^ m)
          ((m : ℝ) * (sqNorm3 a) ^ (m - 1) * (2 * a i)) (a i) := by
        have h := (hdv a i).pow m
        simp only [Function.update_eq_self] at h
        exact h.congr_deriv (by ring)
      have h1 := (h1a.mul h1b).mul (hY.hasDeriv1 a i)
      have h2a : HasDerivAt (fun s => (sqNorm3 (Function.update a i s)) ^ (m + 1))
          (((m + 1 : ℕ) : ℝ) * (sqNorm3 a) ^ m * (2 * a i)) (a i) := by
        have h := (hdv a i).pow (m + 1)
        simp only [Function.update_eq_self, Nat.add_sub_cancel] at h
        exact h.congr_deriv (by ring)
      have h2 := h2a.mul (hY.hasDeriv2 a i i)
      have htot := h1.add h2
      simp only [Function.update_eq_self] at htot
      have htot_d : deriv (fun s => (2 * ((m + 1 : ℕ) : ℝ)) * Function.update a i s i *
          (sqNorm3 (Function.update a i s)) ^ m * Y (Function.update a i s) +
          (sqNorm3 (Function.update a i s)) ^ (m + 1) * grad3D Y (Function.update a i s) i) (a i) = _ :=
        htot.deriv
      rw [htot_d]; simp only [Pi.mul_apply, Function.update_eq_self]; ring
    unfold laplacian3D
    simp_rw [hhess, Fin.sum_univ_three]
    have heuler : a 0 * grad3D Y a 0 + a 1 * grad3D Y a 1 + a 2 * grad3D Y a 2 = (d : ℝ) * Y a := by
      simpa [Fin.sum_univ_three] using euler_homog_grad hY d hhom a
    have hlap0 : hess3D Y a 0 0 + hess3D Y a 1 1 + hess3D Y a 2 2 = 0 := by
      simpa [laplacian3D, Fin.sum_univ_three] using hharm a
    have hsq3 : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = sqNorm3 a := rfl
    have hmv : (m : ℝ) * sqNorm3 a * (sqNorm3 a) ^ (m - 1) = (m : ℝ) * (sqNorm3 a) ^ m := by
      cases m with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring
    calc
        (2 * ((m + 1 : ℕ) : ℝ) * sqNorm3 a ^ m * Y a +
          4 * ((m + 1 : ℕ) : ℝ) * (m : ℝ) * a 0 ^ 2 * sqNorm3 a ^ (m - 1) * Y a +
          4 * ((m + 1 : ℕ) : ℝ) * (a 0 * grad3D Y a 0) * sqNorm3 a ^ m +
          sqNorm3 a ^ (m + 1) * hess3D Y a 0 0) +
        (2 * ((m + 1 : ℕ) : ℝ) * sqNorm3 a ^ m * Y a +
          4 * ((m + 1 : ℕ) : ℝ) * (m : ℝ) * a 1 ^ 2 * sqNorm3 a ^ (m - 1) * Y a +
          4 * ((m + 1 : ℕ) : ℝ) * (a 1 * grad3D Y a 1) * sqNorm3 a ^ m +
          sqNorm3 a ^ (m + 1) * hess3D Y a 1 1) +
        (2 * ((m + 1 : ℕ) : ℝ) * sqNorm3 a ^ m * Y a +
          4 * ((m + 1 : ℕ) : ℝ) * (m : ℝ) * a 2 ^ 2 * sqNorm3 a ^ (m - 1) * Y a +
          4 * ((m + 1 : ℕ) : ℝ) * (a 2 * grad3D Y a 2) * sqNorm3 a ^ m +
          sqNorm3 a ^ (m + 1) * hess3D Y a 2 2)
        = 6 * ((m + 1 : ℕ) : ℝ) * sqNorm3 a ^ m * Y a +
          4 * ((m + 1 : ℕ) : ℝ) * ((m : ℝ) * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * sqNorm3 a ^ (m - 1)) * Y a +
          4 * ((m + 1 : ℕ) : ℝ) * (a 0 * grad3D Y a 0 + a 1 * grad3D Y a 1 + a 2 * grad3D Y a 2) * sqNorm3 a ^ m +
          sqNorm3 a ^ (m + 1) * (hess3D Y a 0 0 + hess3D Y a 1 1 + hess3D Y a 2 2) := by ring
      _ = 6 * ((m + 1 : ℕ) : ℝ) * sqNorm3 a ^ m * Y a +
          4 * ((m + 1 : ℕ) : ℝ) * ((m : ℝ) * sqNorm3 a ^ m) * Y a +
          4 * ((m + 1 : ℕ) : ℝ) * ((d : ℝ) * Y a) * sqNorm3 a ^ m +
          sqNorm3 a ^ (m + 1) * 0 := by rw [hsq3, hmv, heuler, hlap0]
      _ = 2 * ((m + 1 : ℕ) : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) + 2 * (d : ℝ) + 1) * sqNorm3 a ^ m * Y a := by
          push_cast; ring

/-- **Linear Independence of Spherical Harmonic Degrees on `S²`**:
    If `Y_k` (`1 ≤ k ≤ D`) are `C²`, homogeneous of degree `k`, and 3D harmonic (`Δ Y_k = 0`),
    and `∑_{k=1}^D Y_k(a) = 0` for every `a ∈ S²`, then `Y_k(a) = 0` for EVERY `1 ≤ k ≤ D` and `a ∈ ℝ³`! -/
theorem harmonic_sum_zero_on_S2 (D : ℕ) (Y : ℕ → (Fin 3 → ℝ) → ℝ)
    (hsm : ∀ k ∈ Finset.Icc 1 D, IsSmoothC2 (Y k))
    (hhom : ∀ k ∈ Finset.Icc 1 D, ∀ (r : ℝ) (a : Fin 3 → ℝ), Y k (r • a) = r ^ k * Y k a)
    (hharm : ∀ k ∈ Finset.Icc 1 D, ∀ a, laplacian3D (Y k) a = 0)
    (hzero : ∀ a : Fin 3 → ℝ, sqNorm3 a = 1 → ∑ k ∈ Finset.Icc 1 D, Y k a = 0) :
    ∀ k ∈ Finset.Icc 1 D, ∀ a : Fin 3 → ℝ, Y k a = 0 := by
  -- Helper: any finite sum `∑_{j=0}^M c_j * ‖a‖^{2(M - j)} * Z_j(a) ≡ 0` with `c_j > 0`,
  -- `Z_j` homogeneous harmonic of degree `d_j`, implies `Z_j ≡ 0` for all `j ≤ M`!
  have hparity : ∀ (p : ℕ) (M : ℕ) (Z : ℕ → (Fin 3 → ℝ) → ℝ),
      (∀ j ≤ M, IsSmoothC2 (Z j)) →
      (∀ j ≤ M, ∀ (r : ℝ) (a : Fin 3 → ℝ), Z j (r • a) = r ^ (2 * j + p) * Z j a) →
      (∀ j ≤ M, ∀ a, laplacian3D (Z j) a = 0) →
      (∀ a : Fin 3 → ℝ, sqNorm3 a = 1 → ∑ j ∈ Finset.range (M + 1), Z j a = 0) →
      ∀ j ≤ M, ∀ a : Fin 3 → ℝ, Z j a = 0 := by
    intro p M
    induction M with
    | zero =>
      intro Z _ hZhom _ hZ0 j hj a
      have hj0 : j = 0 := by omega
      subst hj0
      by_cases ha : a = 0
      · subst ha
        cases p with
        | zero =>
          -- `sqNorm3 ![1, 0, 0] = 1` gives `Z 0 ![1, 0, 0] = 0`, and homogeneity degree 0 gives `Z 0 0 = Z 0 (0 • ![1, 0, 0]) = 0^0 * Z 0 ![1, 0, 0] = 0`!
          have h1 : sqNorm3 (![1, 0, 0] : Fin 3 → ℝ) = 1 := by unfold sqNorm3; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; norm_num
          have h0 := hZ0 ![1, 0, 0] h1
          simp only [zero_add, Finset.sum_range_one] at h0
          have hhom0 := hZhom 0 le_rfl 0 ![1, 0, 0]
          simpa using hhom0.trans (by rw [h0, mul_zero])
        | succ q =>
          have hhom0 := hZhom 0 le_rfl 0 0
          simpa [zero_pow (Nat.succ_ne_zero q)] using hhom0
      · let r : ℝ := Real.sqrt (sqNorm3 a)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr (sqNorm3_pos_of_ne_zero ha)
        have hu_sq : sqNorm3 (r⁻¹ • a) = 1 := by
          have h1 : sqNorm3 (r⁻¹ • a) = r⁻¹ ^ 2 * sqNorm3 a := by
            unfold sqNorm3; simp only [Pi.smul_apply, smul_eq_mul]; ring
          rw [h1, inv_pow, Real.sq_sqrt (sqNorm3_nonneg a), inv_mul_cancel₀ (ne_of_gt (sqNorm3_pos_of_ne_zero ha))]
        have hZu := hZ0 (r⁻¹ • a) hu_sq
        simp only [zero_add, Finset.sum_range_one] at hZu
        have heq : a = r • (r⁻¹ • a) := by
          rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hr_pos), one_smul]
        rw [heq, hZhom 0 le_rfl r (r⁻¹ • a), hZu, mul_zero]
    | succ M ih =>
      intro Z hZsm hZhom hZharm hZ0
      -- Homogenize to degree `2*(M+1) + p`: `P(a) := ∑_{j=0}^{M+1} (sqNorm3 a)^{M + 1 - j} * Z j a = 0` everywhere!
      have hP0 : ∀ a : Fin 3 → ℝ,
          ∑ j ∈ Finset.range (M + 2), (sqNorm3 a) ^ (M + 1 - j) * Z j a = 0 := by
        intro a
        by_cases ha : a = 0
        · subst ha
          apply Finset.sum_eq_zero; intro j hj
          have hj_le : j ≤ M + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsq0 : sqNorm3 (0 : Fin 3 → ℝ) = 0 := by unfold sqNorm3; simp only [Pi.zero_apply]; norm_num
          by_cases htop : j = M + 1
          · subst htop
            have hhom0 := hZhom (M + 1) le_rfl 0 0
            rw [zero_smul, zero_pow (by omega : 2 * (M + 1) + p ≠ 0), zero_mul] at hhom0
            rw [hhom0, mul_zero]
          · rw [hsq0, zero_pow (by omega : M + 1 - j ≠ 0), zero_mul]
        · let r : ℝ := Real.sqrt (sqNorm3 a)
          have hr_pos : 0 < r := Real.sqrt_pos.mpr (sqNorm3_pos_of_ne_zero ha)
          let u : Fin 3 → ℝ := r⁻¹ • a
          have hu_sq : sqNorm3 u = 1 := by
            have h1 : sqNorm3 u = r⁻¹ ^ 2 * sqNorm3 a := by
              unfold sqNorm3 u; simp only [Pi.smul_apply, smul_eq_mul]; ring
            rw [h1, inv_pow, Real.sq_sqrt (sqNorm3_nonneg a), inv_mul_cancel₀ (ne_of_gt (sqNorm3_pos_of_ne_zero ha))]
          have ha_eq : a = r • u := by
            dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hr_pos), one_smul]
          have hsq_r : sqNorm3 a = r ^ 2 := (Real.sq_sqrt (sqNorm3_nonneg a)).symm
          calc ∑ j ∈ Finset.range (M + 2), (sqNorm3 a) ^ (M + 1 - j) * Z j a
              = ∑ j ∈ Finset.range (M + 2), r ^ (2 * (M + 1) + p) * Z j u := by
                  apply Finset.sum_congr rfl; intro j hj
                  have hj_le : j ≤ M + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                  conv_lhs => rw [hsq_r, ha_eq, hZhom j hj_le r u]
                  rw [← pow_mul, ← mul_assoc, ← pow_add]
                  congr 2; omega
            _ = r ^ (2 * (M + 1) + p) * ∑ j ∈ Finset.range (M + 2), Z j u := by rw [← Finset.mul_sum]
            _ = 0 := by rw [hZ0 u hu_sq, mul_zero]
      -- Apply `laplacian3D` to `P ≡ 0`: kills `j = M + 1` and multiplies `j ≤ M` by `c_j > 0`!
      let c (j : ℕ) : ℝ :=
        (2 * ((M + 1 - j : ℕ) : ℝ)) * (2 * ((M + 1 - j : ℕ) : ℝ) + 2 * ((2 * j + p : ℕ) : ℝ) + 1)
      have hc_pos : ∀ j ≤ M, 0 < c j := fun j hj => by
        dsimp only [c]
        have h1 : (0 : ℝ) < ((M + 1 - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        positivity
      let Z' (j : ℕ) (a : Fin 3 → ℝ) : ℝ := c j * Z j a
      have hZ'_0 : ∀ a : Fin 3 → ℝ, sqNorm3 a = 1 → ∑ j ∈ Finset.range (M + 1), Z' j a = 0 := by
        intro a ha
        have hlapP : laplacian3D (fun z => ∑ j ∈ Finset.range (M + 2), (sqNorm3 z) ^ (M + 1 - j) * Z j z) a = 0 := by
          have hfun : (fun z => ∑ j ∈ Finset.range (M + 2), (sqNorm3 z) ^ (M + 1 - j) * Z j z) = (fun _ => 0) :=
            funext hP0
          rw [hfun]; unfold laplacian3D hess3D grad3D; simp [deriv_const]
        have hsmP : ∀ j ∈ Finset.range (M + 2), IsSmoothC2 (fun z => (sqNorm3 z) ^ (M + 1 - j) * Z j z) :=
          fun j hj => isSmoothC2_mul (isSmoothC2_pow isSmoothC2_sqNorm3 _) (hZsm j (by rw [Finset.mem_range] at hj; omega))
        rw [laplacian3D_sum _ _ hsmP, Finset.sum_range_succ] at hlapP
        have htop0 : laplacian3D (fun z => (sqNorm3 z) ^ (M + 1 - (M + 1)) * Z (M + 1) z) a = 0 := by
          rw [laplacian3D_sqNorm3_pow_mul (hZsm (M + 1) le_rfl) _ (hZhom (M + 1) le_rfl) (hZharm (M + 1) le_rfl)]
          simp
        rw [htop0, add_zero] at hlapP
        rw [← hlapP]
        apply Finset.sum_congr rfl; intro j hj
        have hj_le : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [laplacian3D_sqNorm3_pow_mul (hZsm j (by omega)) _ (hZhom j (by omega)) (hZharm j (by omega))]
        have hne0 : M + 1 - j ≠ 0 := by omega
        simp only [hne0, ↓reduceIte, ha, one_pow, mul_one]
        dsimp only [Z', c]
      have hZ'_all := ih Z'
        (fun j hj => isSmoothC2_const_mul _ (hZsm j (by omega)))
        (fun j hj r a => by dsimp only [Z']; rw [hZhom j (by omega) r a]; ring)
        (fun j hj a => by dsimp only [Z']; rw [laplacian3D_const_mul _ (hZsm j (by omega)), hZharm j (by omega), mul_zero])
        hZ'_0
      have hZ_lo : ∀ j ≤ M, ∀ a, Z j a = 0 := fun j hj a =>
        (mul_eq_zero.mp (hZ'_all j hj a)).resolve_left (ne_of_gt (hc_pos j hj))
      intro j hj a
      by_cases htop : j = M + 1
      · subst htop
        have h := hP0 a
        rw [Finset.sum_range_succ] at h
        have hlo0 : ∑ i ∈ Finset.range (M + 1), (sqNorm3 a) ^ (M + 1 - i) * Z i a = 0 :=
          Finset.sum_eq_zero fun i hi => by
            rw [hZ_lo i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) a, mul_zero]
        rw [hlo0, zero_add, Nat.sub_self, pow_zero, one_mul] at h
        exact h
      · exact hZ_lo j (by omega) a
  -- Separate even (`p = 0`) and odd (`p = 1`) parts via `a ↦ -a`!
  let Zeven (j : ℕ) (a : Fin 3 → ℝ) : ℝ := if 2 * j ∈ Finset.Icc 1 D then Y (2 * j) a else 0
  let Zodd (j : ℕ) (a : Fin 3 → ℝ) : ℝ := if 2 * j + 1 ∈ Finset.Icc 1 D then Y (2 * j + 1) a else 0
  have hneg_even : ∀ a : Fin 3 → ℝ, sqNorm3 a = 1 →
      ∑ j ∈ Finset.range (D / 2 + 1), Zeven j a = 0 := by
    intro a ha
    have ha_neg : sqNorm3 (-a) = 1 := by
      have : sqNorm3 (-a) = sqNorm3 a := by unfold sqNorm3; simp
      rw [this, ha]
    have h1 := hzero a ha
    have h2 := hzero (-a) ha_neg
    have h2' : ∑ k ∈ Finset.Icc 1 D, Y k (-a) = ∑ k ∈ Finset.Icc 1 D, (-1 : ℝ) ^ k * Y k a := by
      apply Finset.sum_congr rfl; intro k hk
      have := hhom k hk (-1) a
      simpa using this
    rw [h2'] at h2
    have hsum : ∑ k ∈ Finset.Icc 1 D, (1 + (-1 : ℝ) ^ k) * Y k a = 0 := by
      have : ∑ k ∈ Finset.Icc 1 D, (1 + (-1 : ℝ) ^ k) * Y k a =
          (∑ k ∈ Finset.Icc 1 D, Y k a) + (∑ k ∈ Finset.Icc 1 D, (-1 : ℝ) ^ k * Y k a) := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro k _; ring
      rw [this, h1, h2, add_zero]
    have hmatch : ∑ k ∈ Finset.Icc 1 D, (1 + (-1 : ℝ) ^ k) * Y k a =
        2 * ∑ j ∈ Finset.range (D / 2 + 1), Zeven j a := by
      rw [Finset.mul_sum]
      have hterm : ∀ k ∈ Finset.Icc 1 D, (1 + (-1 : ℝ) ^ k) * Y k a =
          if Even k then 2 * Y k a else 0 := by
        intro k _; split_ifs with he
        · rw [he.neg_one_pow]; ring
        · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hZ_filt : ∑ j ∈ Finset.range (D / 2 + 1), 2 * Zeven j a =
          ∑ j ∈ (Finset.range (D / 2 + 1)).filter (fun j => 2 * j ∈ Finset.Icc 1 D), 2 * Y (2 * j) a := by
        rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro j _
        dsimp only [Zeven]; split_ifs <;> ring
      rw [hZ_filt]
      refine Finset.sum_nbij' (fun k => k / 2) (fun j => 2 * j) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hk ⊢
        rcases hk.2 with ⟨r, hr⟩; omega
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hj ⊢
        exact ⟨hj.2, ⟨j, by ring⟩⟩
      · intro k hk; simp only [Finset.mem_filter] at hk; rcases hk.2 with ⟨r, hr⟩; omega
      · intro j _; omega
      · intro k hk; simp only [Finset.mem_filter] at hk; rcases hk.2 with ⟨r, hr⟩
        rw [show 2 * (k / 2) = k by omega]
    linarith
  have hneg_odd : ∀ a : Fin 3 → ℝ, sqNorm3 a = 1 →
      ∑ j ∈ Finset.range (D / 2 + 1), Zodd j a = 0 := by
    intro a ha
    have ha_neg : sqNorm3 (-a) = 1 := by
      have : sqNorm3 (-a) = sqNorm3 a := by unfold sqNorm3; simp
      rw [this, ha]
    have h1 := hzero a ha
    have h2 := hzero (-a) ha_neg
    have h2' : ∑ k ∈ Finset.Icc 1 D, Y k (-a) = ∑ k ∈ Finset.Icc 1 D, (-1 : ℝ) ^ k * Y k a := by
      apply Finset.sum_congr rfl; intro k hk
      have := hhom k hk (-1) a
      simpa using this
    rw [h2'] at h2
    have hsum : ∑ k ∈ Finset.Icc 1 D, (1 - (-1 : ℝ) ^ k) * Y k a = 0 := by
      have : ∑ k ∈ Finset.Icc 1 D, (1 - (-1 : ℝ) ^ k) * Y k a =
          (∑ k ∈ Finset.Icc 1 D, Y k a) - (∑ k ∈ Finset.Icc 1 D, (-1 : ℝ) ^ k * Y k a) := by
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro k _; ring
      rw [this, h1, h2, sub_self]
    have hmatch : ∑ k ∈ Finset.Icc 1 D, (1 - (-1 : ℝ) ^ k) * Y k a =
        2 * ∑ j ∈ Finset.range (D / 2 + 1), Zodd j a := by
      rw [Finset.mul_sum]
      have hterm : ∀ k ∈ Finset.Icc 1 D, (1 - (-1 : ℝ) ^ k) * Y k a =
          if Odd k then 2 * Y k a else 0 := by
        intro k _; split_ifs with ho
        · rw [ho.neg_one_pow]; ring
        · rw [(Nat.not_odd_iff_even.mp ho).neg_one_pow]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hZ_filt : ∑ j ∈ Finset.range (D / 2 + 1), 2 * Zodd j a =
          ∑ j ∈ (Finset.range (D / 2 + 1)).filter (fun j => 2 * j + 1 ∈ Finset.Icc 1 D), 2 * Y (2 * j + 1) a := by
        rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro j _
        dsimp only [Zodd]; split_ifs <;> ring
      rw [hZ_filt]
      refine Finset.sum_nbij' (fun k => k / 2) (fun j => 2 * j + 1) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hk ⊢
        rcases hk.2 with ⟨r, hr⟩; omega
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hj ⊢
        exact ⟨hj.2, ⟨j, by ring⟩⟩
      · intro k hk; simp only [Finset.mem_filter] at hk; rcases hk.2 with ⟨r, hr⟩; omega
      · intro j _; omega
      · intro k hk; simp only [Finset.mem_filter] at hk; rcases hk.2 with ⟨r, hr⟩
        rw [show 2 * (k / 2) + 1 = k by omega]
    linarith
  have hZe0 := hparity 0 (D / 2) Zeven
    (fun j _ => by dsimp only [Zeven]; split_ifs with h; exact hsm _ h; exact isSmoothC2_const 0)
    (fun j _ r a => by dsimp only [Zeven]; split_ifs with h; simpa using hhom _ h r a; simp)
    (fun j _ a => by dsimp only [Zeven]; split_ifs with h; exact hharm _ h a; unfold laplacian3D hess3D grad3D; simp [deriv_const])
    hneg_even
  have hZo0 := hparity 1 (D / 2) Zodd
    (fun j _ => by dsimp only [Zodd]; split_ifs with h; exact hsm _ h; exact isSmoothC2_const 0)
    (fun j _ r a => by dsimp only [Zodd]; split_ifs with h; exact hhom _ h r a; simp)
    (fun j _ a => by dsimp only [Zodd]; split_ifs with h; exact hharm _ h a; unfold laplacian3D hess3D grad3D; simp [deriv_const])
    hneg_odd
  intro k hk a
  have hk_range := Finset.mem_Icc.mp hk
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · have h := hZe0 j (by omega) a
    dsimp only [Zeven] at h
    rw [show 2 * j = k by omega] at h
    simpa [hk] using h
  · have h := hZo0 j (by omega) a
    dsimp only [Zodd] at h
    rw [show 2 * j + 1 = k by omega] at h
    simpa [hk] using h

/-- Predicate: `f : (Fin 3 → ℝ) → ℂ` admits a spherical Fourier representation of degree `≤ d`
    matching the exact signature of `spherical_submersion_dual_injective`. -/
def HasSphericalFourierRep (d : ℕ) (f : (Fin 3 → ℝ) → ℂ) : Prop :=
  ∃ q : ℤ → Polynomial ℂ,
    (∀ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), (q m).natDegree ≤ d - m.natAbs) ∧
    (∀ t : ℝ, -1 < t → t < 1 → ∀ θ : ℝ,
      f (s2pt t θ) = ∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
        (((1 - t ^ 2) ^ ((m.natAbs : ℝ) / 2) : ℝ) : ℂ) * (q m).eval (t : ℂ) *
          Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)))

private lemma rpow_half_natAbs_succ_pos {t : ℝ} (h1t : 0 < 1 - t ^ 2) (n : ℕ) :
    Real.sqrt (1 - t ^ 2) * (1 - t ^ 2) ^ ((n : ℝ) / 2) = (1 - t ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add h1t]; congr 1; push_cast; ring

private lemma rpow_half_natAbs_pred_pos {t : ℝ} (h1t : 0 < 1 - t ^ 2) (n : ℕ) :
    Real.sqrt (1 - t ^ 2) * (1 - t ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2) =
      (1 - t ^ 2) ^ ((n : ℝ) / 2) * (1 - t ^ 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add h1t, ← Real.rpow_add_one (ne_of_gt h1t)]
  congr 1; push_cast; ring

lemma hasSphericalFourierRep_const (d : ℕ) (c : ℂ) :
    HasSphericalFourierRep d (fun _ => c) := by
  refine ⟨fun m => if m = 0 then Polynomial.C c else 0, fun m _ => ?_, fun t _ _ θ => ?_⟩
  · dsimp only; split_ifs <;> simp
  · rw [Finset.sum_eq_single (0 : ℤ)]
    · simp
    · intro m _ hm; simp [hm]
    · intro h0; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h0

lemma hasSphericalFourierRep_add {d : ℕ} {f g : (Fin 3 → ℝ) → ℂ}
    (hf : HasSphericalFourierRep d f) (hg : HasSphericalFourierRep d g) :
    HasSphericalFourierRep d (fun a => f a + g a) := by
  obtain ⟨qf, hqf_deg, hqf_eq⟩ := hf
  obtain ⟨qg, hqg_deg, hqg_eq⟩ := hg
  refine ⟨fun m => qf m + qg m, fun m hm =>
    le_trans (Polynomial.natDegree_add_le _ _) (max_le (hqf_deg m hm) (hqg_deg m hm)),
    fun t ht1 ht2 θ => ?_⟩
  dsimp only
  rw [hqf_eq t ht1 ht2 θ, hqg_eq t ht1 ht2 θ, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro m _
  simp only [Polynomial.eval_add]; ring

lemma hasSphericalFourierRep_const_mul {d : ℕ} (c : ℂ) {f : (Fin 3 → ℝ) → ℂ}
    (hf : HasSphericalFourierRep d f) :
    HasSphericalFourierRep d (fun a => c * f a) := by
  obtain ⟨qf, hqf_deg, hqf_eq⟩ := hf
  refine ⟨fun m => Polynomial.C c * qf m, fun m hm =>
    le_trans (Polynomial.natDegree_C_mul_le _ _) (hqf_deg m hm), fun t ht1 ht2 θ => ?_⟩
  dsimp only
  rw [hqf_eq t ht1 ht2 θ, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro m _
  simp only [Polynomial.eval_mul, Polynomial.eval_C]; ring

lemma hasSphericalFourierRep_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) {f : (Fin 3 → ℝ) → ℂ}
    (hf : HasSphericalFourierRep d₁ f) : HasSphericalFourierRep d₂ f := by
  obtain ⟨q, hq_deg, hq_eq⟩ := hf
  refine ⟨fun m => if m ∈ Finset.Icc (-(d₁ : ℤ)) (d₁ : ℤ) then q m else 0, fun m hm => ?_, fun t ht1 ht2 θ => ?_⟩
  · dsimp only; split_ifs with hm1
    · exact le_trans (hq_deg m hm1) (by omega)
    · simp
  · rw [hq_eq t ht1 ht2 θ]
    have hsub : Finset.Icc (-(d₁ : ℤ)) (d₁ : ℤ) ⊆ Finset.Icc (-(d₂ : ℤ)) (d₂ : ℤ) :=
      Finset.Icc_subset_Icc (by omega) (by omega)
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl; intro m hm; simp [hm]
    · intro m _ hnot; simp [hnot]

lemma hasSphericalFourierRep_mul_coord2 {d : ℕ} {f : (Fin 3 → ℝ) → ℂ}
    (hf : HasSphericalFourierRep d f) :
    HasSphericalFourierRep (d + 1) (fun a => (a 2 : ℂ) * f a) := by
  obtain ⟨q, hq_deg, hq_eq⟩ := hf
  refine ⟨fun m => if m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ) then Polynomial.X * q m else 0,
    fun m _ => ?_, fun t ht1 ht2 θ => ?_⟩
  · dsimp only; split_ifs with hm
    · calc (Polynomial.X * q m).natDegree ≤ Polynomial.X.natDegree + (q m).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 1 + (d - m.natAbs) := by rw [Polynomial.natDegree_X]; exact Nat.add_le_add_left (hq_deg m hm) 1
        _ = d + 1 - m.natAbs := by
              have hle : m.natAbs ≤ d := by rw [Finset.mem_Icc] at hm; omega
              omega
    · simp
  · dsimp only; rw [hq_eq t ht1 ht2 θ, Finset.mul_sum]
    have hsub : Finset.Icc (-(d : ℤ)) (d : ℤ) ⊆ Finset.Icc (-((d + 1 : ℕ) : ℤ)) ((d + 1 : ℕ) : ℤ) :=
      Finset.Icc_subset_Icc (by omega) (by omega)
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl; intro m hm
      simp only [hm, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_X, s2pt, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    · intro m _ hnot; simp [hnot]

private lemma hasSphericalFourierRep_mul_z {d : ℕ} {f : (Fin 3 → ℝ) → ℂ}
    (hf : HasSphericalFourierRep d f) :
    HasSphericalFourierRep (d + 1) (fun a => ((a 0 : ℂ) + (a 1 : ℂ) * Complex.I) * f a) := by
  obtain ⟨q, hq_deg, hq_eq⟩ := hf
  -- Multiplying by `√(1 - t²) e^{iθ}` shifts `m ↦ m + 1` (i.e. new `m` comes from old `m - 1`)!
  let q' (m : ℤ) : Polynomial ℂ :=
    if m - 1 ∈ Finset.Icc (-(d : ℤ)) (d : ℤ) then
      if 0 ≤ m - 1 then q (m - 1) else (1 - Polynomial.X ^ 2) * q (m - 1)
    else 0
  refine ⟨q', fun m _ => ?_, fun t ht1 ht2 θ => ?_⟩
  · dsimp only [q']
    split_ifs with hm hnn
    · have hle : (m - 1).natAbs ≤ d := by rw [Finset.mem_Icc] at hm; omega
      have habs : m.natAbs = (m - 1).natAbs + 1 := by omega
      have := hq_deg (m - 1) hm
      omega
    · have hle : (m - 1).natAbs ≤ d := by rw [Finset.mem_Icc] at hm; omega
      have habs : (m - 1).natAbs = m.natAbs + 1 := by omega
      have hdeg2 : (1 - Polynomial.X ^ 2 : Polynomial ℂ).natDegree ≤ 2 := by
        calc (1 - Polynomial.X ^ 2 : Polynomial ℂ).natDegree
            ≤ max (1 : Polynomial ℂ).natDegree (Polynomial.X ^ 2 : Polynomial ℂ).natDegree :=
              Polynomial.natDegree_sub_le _ _
          _ ≤ 2 := by simp
      have := hq_deg (m - 1) hm
      calc ((1 - Polynomial.X ^ 2) * q (m - 1)).natDegree
          ≤ (1 - Polynomial.X ^ 2 : Polynomial ℂ).natDegree + (q (m - 1)).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 2 + (d - (m - 1).natAbs) := Nat.add_le_add hdeg2 this
        _ ≤ d + 1 - m.natAbs := by omega
    · simp
  · have h1t : 0 < 1 - t ^ 2 := by nlinarith
    have hz : ((s2pt t θ 0 : ℝ) : ℂ) + ((s2pt t θ 1 : ℝ) : ℂ) * Complex.I =
        ((Real.sqrt (1 - t ^ 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
      unfold s2pt
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
      rw [mul_comm Complex.I, Complex.exp_mul_I]; push_cast; ring
    dsimp only; rw [hz, hq_eq t ht1 ht2 θ, Finset.mul_sum]
    have hshift :
        (∑ m ∈ Finset.Icc (-((d + 1 : ℕ) : ℤ)) ((d + 1 : ℕ) : ℤ),
          (((1 - t ^ 2) ^ ((m.natAbs : ℝ) / 2) : ℝ) : ℂ) * (q' m).eval (t : ℂ) *
            Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) =
        ∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
          (((1 - t ^ 2) ^ (((k + 1).natAbs : ℝ) / 2) : ℝ) : ℂ) * (q' (k + 1)).eval (t : ℂ) *
            Complex.exp (Complex.I * ((k + 1 : ℤ) : ℂ) * (θ : ℂ)) := by
      have hsub : Finset.Icc (-(d : ℤ) + 1) ((d : ℤ) + 1) ⊆
          Finset.Icc (-((d + 1 : ℕ) : ℤ)) ((d + 1 : ℕ) : ℤ) :=
        Finset.Icc_subset_Icc (by omega) (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_nbij' (fun m => m - 1) (fun k => k + 1) ?_ ?_ ?_ ?_ ?_
        · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
        · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
        · intro m _; omega
        · intro k _; omega
        · intro m _; simp
      · intro m _ hnot
        have hm1 : m - 1 ∉ Finset.Icc (-(d : ℤ)) (d : ℤ) := by
          rw [Finset.mem_Icc] at hnot ⊢; omega
        have hq0 : q' m = 0 := if_neg hm1
        rw [hq0, Polynomial.eval_zero, mul_zero, zero_mul]
    rw [hshift]
    apply Finset.sum_congr rfl; intro k hk
    dsimp only [q']
    simp only [add_sub_cancel_right, hk, ↓reduceIte]
    have hexp : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
        Complex.exp (Complex.I * ((k + 1 : ℤ) : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    split_ifs with hnn
    · have habs : (k + 1).natAbs = k.natAbs + 1 := by omega
      rw [habs, ← rpow_half_natAbs_succ_pos h1t k.natAbs, Complex.ofReal_mul]
      linear_combination (((Real.sqrt (1 - t ^ 2) : ℝ) : ℂ) *
        (((1 - t ^ 2) ^ ((k.natAbs : ℝ) / 2) : ℝ) : ℂ) * (q k).eval (t : ℂ)) * hexp
    · have hneg : k.natAbs = (k + 1).natAbs + 1 := by omega
      rw [hneg]
      have hrad : Real.sqrt (1 - t ^ 2) * (1 - t ^ 2) ^ ((((k + 1).natAbs + 1 : ℕ) : ℝ) / 2) =
          (1 - t ^ 2) ^ (((k + 1).natAbs : ℝ) / 2) * (1 - t ^ 2) :=
        rpow_half_natAbs_pred_pos h1t (k + 1).natAbs
      have heval : ((1 - Polynomial.X ^ 2) * q k).eval (t : ℂ) = ((1 - t ^ 2 : ℝ) : ℂ) * (q k).eval (t : ℂ) := by
        simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X]
      rw [heval]
      calc (((Real.sqrt (1 - t ^ 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
            ((((1 - t ^ 2) ^ ((((k + 1).natAbs + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * (q k).eval (t : ℂ) *
              Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)))
          = (((Real.sqrt (1 - t ^ 2) * (1 - t ^ 2) ^ ((((k + 1).natAbs + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ)) *
              (q k).eval (t : ℂ) *
              (Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) := by
                push_cast; ring
        _ = ((((1 - t ^ 2) ^ (((k + 1).natAbs : ℝ) / 2) * (1 - t ^ 2) : ℝ) : ℂ)) *
              (q k).eval (t : ℂ) * Complex.exp (Complex.I * ((k + 1 : ℤ) : ℂ) * (θ : ℂ)) := by
                rw [hrad, hexp]
        _ = (((1 - t ^ 2) ^ (((k + 1).natAbs : ℝ) / 2) : ℝ) : ℂ) *
              (((1 - t ^ 2 : ℝ) : ℂ) * (q k).eval (t : ℂ)) *
              Complex.exp (Complex.I * ((k + 1 : ℤ) : ℂ) * (θ : ℂ)) := by push_cast; ring

private lemma hasSphericalFourierRep_mul_zbar {d : ℕ} {f : (Fin 3 → ℝ) → ℂ}
    (hf : HasSphericalFourierRep d f) :
    HasSphericalFourierRep (d + 1) (fun a => ((a 0 : ℂ) - (a 1 : ℂ) * Complex.I) * f a) := by
  obtain ⟨q, hq_deg, hq_eq⟩ := hf
  -- Multiplying by `√(1 - t²) e^{-iθ}` shifts `m ↦ m - 1` (i.e. new `m` comes from old `m + 1`)!
  let q' (m : ℤ) : Polynomial ℂ :=
    if m + 1 ∈ Finset.Icc (-(d : ℤ)) (d : ℤ) then
      if m + 1 ≤ 0 then q (m + 1) else (1 - Polynomial.X ^ 2) * q (m + 1)
    else 0
  refine ⟨q', fun m _ => ?_, fun t ht1 ht2 θ => ?_⟩
  · dsimp only [q']
    split_ifs with hm hnp
    · have hle : (m + 1).natAbs ≤ d := by rw [Finset.mem_Icc] at hm; omega
      have habs : m.natAbs = (m + 1).natAbs + 1 := by omega
      have := hq_deg (m + 1) hm
      omega
    · have hle : (m + 1).natAbs ≤ d := by rw [Finset.mem_Icc] at hm; omega
      have habs : (m + 1).natAbs = m.natAbs + 1 := by omega
      have hdeg2 : (1 - Polynomial.X ^ 2 : Polynomial ℂ).natDegree ≤ 2 := by
        calc (1 - Polynomial.X ^ 2 : Polynomial ℂ).natDegree
            ≤ max (1 : Polynomial ℂ).natDegree (Polynomial.X ^ 2 : Polynomial ℂ).natDegree :=
              Polynomial.natDegree_sub_le _ _
          _ ≤ 2 := by simp
      have := hq_deg (m + 1) hm
      calc ((1 - Polynomial.X ^ 2) * q (m + 1)).natDegree
          ≤ (1 - Polynomial.X ^ 2 : Polynomial ℂ).natDegree + (q (m + 1)).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 2 + (d - (m + 1).natAbs) := Nat.add_le_add hdeg2 this
        _ ≤ d + 1 - m.natAbs := by omega
    · simp
  · have h1t : 0 < 1 - t ^ 2 := by nlinarith
    have hz : ((s2pt t θ 0 : ℝ) : ℂ) - ((s2pt t θ 1 : ℝ) : ℂ) * Complex.I =
        ((Real.sqrt (1 - t ^ 2) : ℝ) : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ))) := by
      unfold s2pt
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
      rw [show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I]; push_cast; simp [Real.cos_neg, Real.sin_neg]; ring
    dsimp only; rw [hz, hq_eq t ht1 ht2 θ, Finset.mul_sum]
    have hshift :
        (∑ m ∈ Finset.Icc (-((d + 1 : ℕ) : ℤ)) ((d + 1 : ℕ) : ℤ),
          (((1 - t ^ 2) ^ ((m.natAbs : ℝ) / 2) : ℝ) : ℂ) * (q' m).eval (t : ℂ) *
            Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) =
        ∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
          (((1 - t ^ 2) ^ (((k - 1).natAbs : ℝ) / 2) : ℝ) : ℂ) * (q' (k - 1)).eval (t : ℂ) *
            Complex.exp (Complex.I * ((k - 1 : ℤ) : ℂ) * (θ : ℂ)) := by
      have hsub : Finset.Icc (-(d : ℤ) - 1) ((d : ℤ) - 1) ⊆
          Finset.Icc (-((d + 1 : ℕ) : ℤ)) ((d + 1 : ℕ) : ℤ) :=
        Finset.Icc_subset_Icc (by omega) (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_nbij' (fun m => m + 1) (fun k => k - 1) ?_ ?_ ?_ ?_ ?_
        · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
        · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
        · intro m _; omega
        · intro k _; omega
        · intro m _; simp
      · intro m _ hnot
        have hm1 : m + 1 ∉ Finset.Icc (-(d : ℤ)) (d : ℤ) := by
          rw [Finset.mem_Icc] at hnot ⊢; omega
        have hq0 : q' m = 0 := if_neg hm1
        rw [hq0, Polynomial.eval_zero, mul_zero, zero_mul]
    rw [hshift]
    apply Finset.sum_congr rfl; intro k hk
    dsimp only [q']
    simp only [sub_add_cancel, hk, ↓reduceIte]
    have hexp : Complex.exp (-(Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
        Complex.exp (Complex.I * ((k - 1 : ℤ) : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    split_ifs with hnp
    · have habs : (k - 1).natAbs = k.natAbs + 1 := by omega
      rw [habs, ← rpow_half_natAbs_succ_pos h1t k.natAbs, Complex.ofReal_mul]
      linear_combination (((Real.sqrt (1 - t ^ 2) : ℝ) : ℂ) *
        (((1 - t ^ 2) ^ ((k.natAbs : ℝ) / 2) : ℝ) : ℂ) * (q k).eval (t : ℂ)) * hexp
    · have hpos : k.natAbs = (k - 1).natAbs + 1 := by omega
      rw [hpos]
      have hrad : Real.sqrt (1 - t ^ 2) * (1 - t ^ 2) ^ ((((k - 1).natAbs + 1 : ℕ) : ℝ) / 2) =
          (1 - t ^ 2) ^ (((k - 1).natAbs : ℝ) / 2) * (1 - t ^ 2) :=
        rpow_half_natAbs_pred_pos h1t (k - 1).natAbs
      have heval : ((1 - Polynomial.X ^ 2) * q k).eval (t : ℂ) = ((1 - t ^ 2 : ℝ) : ℂ) * (q k).eval (t : ℂ) := by
        simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X]
      rw [heval]
      calc (((Real.sqrt (1 - t ^ 2) : ℝ) : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)))) *
            ((((1 - t ^ 2) ^ ((((k - 1).natAbs + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * (q k).eval (t : ℂ) *
              Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)))
          = (((Real.sqrt (1 - t ^ 2) * (1 - t ^ 2) ^ ((((k - 1).natAbs + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ)) *
              (q k).eval (t : ℂ) *
              (Complex.exp (-(Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) := by
                push_cast; ring
        _ = ((((1 - t ^ 2) ^ (((k - 1).natAbs : ℝ) / 2) * (1 - t ^ 2) : ℝ) : ℂ)) *
              (q k).eval (t : ℂ) * Complex.exp (Complex.I * ((k - 1 : ℤ) : ℂ) * (θ : ℂ)) := by
                rw [hrad, hexp]
        _ = (((1 - t ^ 2) ^ (((k - 1).natAbs : ℝ) / 2) : ℝ) : ℂ) *
              (((1 - t ^ 2 : ℝ) : ℂ) * (q k).eval (t : ℂ)) *
              Complex.exp (Complex.I * ((k - 1 : ℤ) : ℂ) * (θ : ℂ)) := by push_cast; ring

lemma hasSphericalFourierRep_mul_coord0 {d : ℕ} {f : (Fin 3 → ℝ) → ℂ}
    (hf : HasSphericalFourierRep d f) :
    HasSphericalFourierRep (d + 1) (fun a => (a 0 : ℂ) * f a) := by
  have hfun : (fun a : Fin 3 → ℝ => (a 0 : ℂ) * f a) =
      (fun a => ((1 / 2 : ℂ) * (((a 0 : ℂ) + (a 1 : ℂ) * Complex.I) * f a)) +
                ((1 / 2 : ℂ) * (((a 0 : ℂ) - (a 1 : ℂ) * Complex.I) * f a))) := by
    ext a; ring
  rw [hfun]
  exact hasSphericalFourierRep_add
    (hasSphericalFourierRep_const_mul _ (hasSphericalFourierRep_mul_z hf))
    (hasSphericalFourierRep_const_mul _ (hasSphericalFourierRep_mul_zbar hf))

lemma hasSphericalFourierRep_mul_coord1 {d : ℕ} {f : (Fin 3 → ℝ) → ℂ}
    (hf : HasSphericalFourierRep d f) :
    HasSphericalFourierRep (d + 1) (fun a => (a 1 : ℂ) * f a) := by
  have hfun : (fun a : Fin 3 → ℝ => (a 1 : ℂ) * f a) =
      (fun a => ((-Complex.I / 2 : ℂ) * (((a 0 : ℂ) + (a 1 : ℂ) * Complex.I) * f a)) +
                ((Complex.I / 2 : ℂ) * (((a 0 : ℂ) - (a 1 : ℂ) * Complex.I) * f a))) := by
    ext a; ring_nf; simp [Complex.I_sq]
  rw [hfun]
  exact hasSphericalFourierRep_add
    (hasSphericalFourierRep_const_mul _ (hasSphericalFourierRep_mul_z hf))
    (hasSphericalFourierRep_const_mul _ (hasSphericalFourierRep_mul_zbar hf))

lemma hasSphericalFourierRep_mul_dot3 {d : ℕ} (x : Fin 3 → ℝ) {f : (Fin 3 → ℝ) → ℂ}
    (hf : HasSphericalFourierRep d f) :
    HasSphericalFourierRep (d + 1) (fun a => (dot3 a x : ℂ) * f a) := by
  have hfun : (fun a : Fin 3 → ℝ => (dot3 a x : ℂ) * f a) =
      (fun a => ((x 0 : ℂ) * ((a 0 : ℂ) * f a) + (x 1 : ℂ) * ((a 1 : ℂ) * f a)) +
                (x 2 : ℂ) * ((a 2 : ℂ) * f a)) := by
    ext a; unfold dot3; push_cast; ring
  rw [hfun]
  exact hasSphericalFourierRep_add
    (hasSphericalFourierRep_add
      (hasSphericalFourierRep_const_mul _ (hasSphericalFourierRep_mul_coord0 hf))
      (hasSphericalFourierRep_const_mul _ (hasSphericalFourierRep_mul_coord1 hf)))
    (hasSphericalFourierRep_const_mul _ (hasSphericalFourierRep_mul_coord2 hf))

/-- Every `a ↦ (solidZonal k a x : ℂ)` admits a spherical Fourier representation of degree `≤ k`! -/
theorem hasSphericalFourierRep_solidZonal (k : ℕ) (x : Fin 3 → ℝ) :
    HasSphericalFourierRep k (fun a => (solidZonal k a x : ℂ)) := by
  have hpow : ∀ p : ℕ, HasSphericalFourierRep p (fun a => ((dot3 a x) ^ p : ℂ)) := by
    intro p; induction p with
    | zero => simpa using hasSphericalFourierRep_const 0 1
    | succ m ihm =>
      have hfun : (fun a : Fin 3 → ℝ => ((dot3 a x) ^ (m + 1) : ℂ)) =
          (fun a => (dot3 a x : ℂ) * ((dot3 a x) ^ m : ℂ)) := by
        ext a; rw [pow_succ]; push_cast; ring
      rw [hfun]; exact hasSphericalFourierRep_mul_dot3 x ihm
  -- On `s2pt t θ`, `sqNorm3 (s2pt t θ) = 1`, so `solidZonal k (s2pt t θ) x` equals the `sqNorm3`-free sum!
  let f0 (a : Fin 3 → ℝ) : ℂ :=
    ∑ j ∈ Finset.range (k / 2 + 1),
      ((binomHalf (k - j) * ((Nat.choose (k - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
        ((2 : ℝ) ^ (k - 2 * j)) * (sqNorm3 x) ^ j : ℝ) : ℂ) * ((dot3 a x) ^ (k - 2 * j) : ℂ)
  have hf0 : HasSphericalFourierRep k f0 := by
    dsimp only [f0]
    suffices ∀ S : Finset ℕ, (∀ j ∈ S, 2 * j ≤ k) →
        HasSphericalFourierRep k (fun a => ∑ j ∈ S,
          ((binomHalf (k - j) * ((Nat.choose (k - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
            ((2 : ℝ) ^ (k - 2 * j)) * (sqNorm3 x) ^ j : ℝ) : ℂ) * ((dot3 a x) ^ (k - 2 * j) : ℂ)) by
      exact this _ (fun j hj => by rw [Finset.mem_range] at hj; omega)
    intro S hS
    classical
    induction S using Finset.induction_on with
    | empty => simpa using hasSphericalFourierRep_const k 0
    | @insert j T hjT ih =>
      have hfun : (fun a => ∑ i ∈ insert j T,
            ((binomHalf (k - i) * ((Nat.choose (k - i) i : ℕ) : ℝ) * ((-1 : ℝ) ^ i) *
              ((2 : ℝ) ^ (k - 2 * i)) * (sqNorm3 x) ^ i : ℝ) : ℂ) * ((dot3 a x) ^ (k - 2 * i) : ℂ)) =
          (fun a =>
            ((binomHalf (k - j) * ((Nat.choose (k - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
              ((2 : ℝ) ^ (k - 2 * j)) * (sqNorm3 x) ^ j : ℝ) : ℂ) * ((dot3 a x) ^ (k - 2 * j) : ℂ) +
            ∑ i ∈ T,
              ((binomHalf (k - i) * ((Nat.choose (k - i) i : ℕ) : ℝ) * ((-1 : ℝ) ^ i) *
                ((2 : ℝ) ^ (k - 2 * i)) * (sqNorm3 x) ^ i : ℝ) : ℂ) * ((dot3 a x) ^ (k - 2 * i) : ℂ)) := by
        ext a; exact Finset.sum_insert hjT
      rw [hfun]
      exact hasSphericalFourierRep_add
        (hasSphericalFourierRep_const_mul _ (hasSphericalFourierRep_mono (by omega) (hpow (k - 2 * j))))
        (ih fun i hi => hS i (Finset.mem_insert_of_mem hi))
  obtain ⟨q, hq_deg, hq_eq⟩ := hf0
  refine ⟨q, hq_deg, fun t ht1 ht2 θ => ?_⟩
  rw [← hq_eq t ht1 ht2 θ]
  unfold solidZonal; dsimp only [f0]
  rw [sqNorm3_s2pt (le_of_lt ht1) (le_of_lt ht2) θ]
  push_cast
  apply Finset.sum_congr rfl; intro j _; ring

/-- **Span Membership of `planeTerm k`**:
    For every `k ≥ 1`, `planeTerm k` is an explicit finite `ℝ`-linear combination of
    `x ↦ solidZonal k a_s x` with `sqNorm3 a_s = 1` (`2k + 1` points on `S¹_xy` or `S¹_yz`)! -/
theorem planeTerm_in_span_solidZonal (k : ℕ) (hk : 1 ≤ k) :
    ∃ (N : ℕ) (a : Fin N → Fin 3 → ℝ) (c : Fin N → ℝ),
      (∀ s, sqNorm3 (a s) = 1) ∧
      (∀ x : Fin 3 → ℝ, planeTerm k (x 0) (x 1) (x 2) = ∑ s : Fin N, c s * solidZonal k (a s) x) := by
  -- Use `M = 2 * k + 1` equally spaced points `θ_s = azAngle (2k) s = 2π s / (2k + 1)`!
  -- Zero aliasing: `|±k + 2r - p| ≤ 2k < 2k + 1`!
  let M : ℕ := 2 * k + 1
  let θ (s : Fin M) : ℝ := azAngle (2 * k) s
  have hinv_pos : 0 < binomHalf k := binomHalf_pos k
  have hM_pos : (0 : ℝ) < (M : ℝ) := by dsimp only [M]; positivity
  -- Core 2D identity on any `(u, v) ∈ ℝ²`:
  -- `∑_{s=0}^{2k} cos(k θ_s + π/4) * (u cos θ_s + v sin θ_s)^p = 0` for `p < k`,
  -- and `= (M / 2^k) * Re(phase * (u + I * v)^k)` for `p = k`!
  have hcore : ∀ (u v : ℝ) (p : ℕ), p ≤ k →
      (∑ s : Fin M, Real.cos ((k : ℝ) * θ s + Real.pi / 4) * (u * Real.cos (θ s) + v * Real.sin (θ s)) ^ p) =
      if p = k then ((M : ℝ) / (2 : ℝ) ^ k) * (phase * ((u : ℂ) + (v : ℂ) * Complex.I) ^ k).re else 0 := by
    intro u v p hp
    set w : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
    set wbar : ℂ := (u : ℂ) - (v : ℂ) * Complex.I
    have huv : ∀ s : Fin M, ((u * Real.cos (θ s) + v * Real.sin (θ s) : ℝ) : ℂ) =
        (wbar * Complex.exp (Complex.I * (θ s : ℂ)) + w * Complex.exp (-(Complex.I * (θ s : ℂ)))) / 2 := by
      intro s
      have hp1 : Complex.exp (Complex.I * (θ s : ℂ)) = (Real.cos (θ s) : ℂ) + (Real.sin (θ s) : ℂ) * Complex.I := by
        rw [mul_comm, Complex.exp_mul_I]; simp
      have hn1 : Complex.exp (-(Complex.I * (θ s : ℂ))) = (Real.cos (θ s) : ℂ) - (Real.sin (θ s) : ℂ) * Complex.I := by
        rw [show -(Complex.I * (θ s : ℂ)) = ((-θ s : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_mul_I]; simp [sub_eq_add_neg]
      rw [hp1, hn1]; dsimp only [w, wbar]; push_cast; ring_nf; simp [Complex.I_sq]
    have hcos_k : ∀ s : Fin M, (Real.cos ((k : ℝ) * θ s + Real.pi / 4) : ℂ) =
        (Complex.exp (Complex.I * ((k : ℤ) : ℂ) * (θ s : ℂ)) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) +
         Complex.exp (Complex.I * (-(k : ℤ) : ℂ) * (θ s : ℂ)) * Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)))) / 2 := by
      intro s
      have h1 : Complex.exp (Complex.I * ((k : ℤ) : ℂ) * (θ s : ℂ)) *
          Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
          Complex.exp ((((k : ℝ) * θ s + Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have h2 : Complex.exp (Complex.I * (-(k : ℤ) : ℂ) * (θ s : ℂ)) *
          Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) =
          Complex.exp ((-(((k : ℝ) * θ s + Real.pi / 4 : ℝ)) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]
      ring
    have hphase_eq : phase = Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := by
      unfold phase
      rw [Complex.ofReal_div, Complex.ofReal_ofNat, mul_comm Complex.I, Complex.exp_mul_I]
    have hphase_conj : Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) = starRingEnd ℂ phase := by
      rw [hphase_eq, ← Complex.exp_conj]; congr 1; rw [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
    have hsum_c : (∑ s : Fin M, (Real.cos ((k : ℝ) * θ s + Real.pi / 4) : ℂ) *
          ((u * Real.cos (θ s) + v * Real.sin (θ s) : ℝ) : ℂ) ^ p) =
        if p = k then
          (((M : ℝ) / (2 : ℝ) ^ k : ℝ) : ℂ) * ((phase * w ^ k + starRingEnd ℂ (phase * w ^ k)) / 2)
        else 0 := by
      have hexp : ∀ s : Fin M,
          (Real.cos ((k : ℝ) * θ s + Real.pi / 4) : ℂ) *
            ((u * Real.cos (θ s) + v * Real.sin (θ s) : ℝ) : ℂ) ^ p =
          ((2 : ℂ) ^ (p + 1))⁻¹ * ∑ r ∈ Finset.range (p + 1),
            ((Nat.choose p r : ℕ) : ℂ) * wbar ^ r * w ^ (p - r) *
            (Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((((k : ℤ) + 2 * (r : ℤ) - (p : ℤ)) : ℤ) : ℂ) * (θ s : ℂ)) +
             Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) *
                Complex.exp (Complex.I * (((-(k : ℤ) + 2 * (r : ℤ) - (p : ℤ)) : ℤ) : ℂ) * (θ s : ℂ))) := by
        intro s
        rw [hcos_k s, huv s, div_pow, add_pow]
        have hpull2 : ((Complex.exp (Complex.I * ((k : ℤ) : ℂ) * (θ s : ℂ)) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) +
            Complex.exp (Complex.I * (-(k : ℤ) : ℂ) * (θ s : ℂ)) * Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)))) / 2) *
            ((∑ r ∈ Finset.range (p + 1),
              (wbar * Complex.exp (Complex.I * (θ s : ℂ))) ^ r *
              (w * Complex.exp (-(Complex.I * (θ s : ℂ)))) ^ (p - r) * ↑(p.choose r)) / (2 : ℂ) ^ p) =
            ((2 : ℂ) ^ (p + 1))⁻¹ * ∑ r ∈ Finset.range (p + 1),
              (Complex.exp (Complex.I * ((k : ℤ) : ℂ) * (θ s : ℂ)) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) +
                Complex.exp (Complex.I * (-(k : ℤ) : ℂ) * (θ s : ℂ)) * Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)))) *
              ((wbar * Complex.exp (Complex.I * (θ s : ℂ))) ^ r *
                (w * Complex.exp (-(Complex.I * (θ s : ℂ)))) ^ (p - r) * ↑(p.choose r)) := by
          have h2p : ((2 : ℂ) ^ (p + 1))⁻¹ = (2 : ℂ)⁻¹ * ((2 : ℂ) ^ p)⁻¹ := by
            rw [pow_succ', mul_inv]
          rw [h2p]; simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro r _; ring
        rw [hpull2]; congr 1
        apply Finset.sum_congr rfl; intro r hr
        have hrp : r ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have he1 : Complex.exp (Complex.I * ((k : ℤ) : ℂ) * (θ s : ℂ)) *
            ((Complex.exp (Complex.I * (θ s : ℂ))) ^ r * (Complex.exp (-(Complex.I * (θ s : ℂ)))) ^ (p - r)) =
            Complex.exp (Complex.I * ((((k : ℤ) + 2 * (r : ℤ) - (p : ℤ)) : ℤ) : ℂ) * (θ s : ℂ)) := by
          rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
          congr 1; push_cast [Nat.cast_sub hrp]; ring
        have he2 : Complex.exp (Complex.I * (-(k : ℤ) : ℂ) * (θ s : ℂ)) *
            ((Complex.exp (Complex.I * (θ s : ℂ))) ^ r * (Complex.exp (-(Complex.I * (θ s : ℂ)))) ^ (p - r)) =
            Complex.exp (Complex.I * (((-(k : ℤ) + 2 * (r : ℤ) - (p : ℤ)) : ℤ) : ℂ) * (θ s : ℂ)) := by
          rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
          congr 1; push_cast [Nat.cast_sub hrp]; ring
        rw [mul_pow, mul_pow]
        linear_combination
          ((Nat.choose p r : ℕ) : ℂ) * wbar ^ r * w ^ (p - r) *
            Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) * he1 +
          ((Nat.choose p r : ℕ) : ℂ) * wbar ^ r * w ^ (p - r) *
            Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) * he2
      simp_rw [hexp, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ r ∈ Finset.range (p + 1),
          (∑ s : Fin M, ((Nat.choose p r : ℕ) : ℂ) * wbar ^ r * w ^ (p - r) *
            (Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((((k : ℤ) + 2 * (r : ℤ) - (p : ℤ)) : ℤ) : ℂ) * (θ s : ℂ)) +
             Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) *
                Complex.exp (Complex.I * (((-(k : ℤ) + 2 * (r : ℤ) - (p : ℤ)) : ℤ) : ℂ) * (θ s : ℂ)))) =
          (if p = k ∧ r = 0 then ((M : ℕ) : ℂ) * (w ^ k * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) else 0) +
          (if p = k ∧ r = k then ((M : ℕ) : ℂ) * (wbar ^ k * Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)))) else 0) := by
        intro r hr
        have hrp : r ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        set m1 : ℤ := (k : ℤ) + 2 * (r : ℤ) - (p : ℤ)
        set m2 : ℤ := -(k : ℤ) + 2 * (r : ℤ) - (p : ℤ)
        have hm1_sum : ∑ s : Fin M, Complex.exp (Complex.I * (m1 : ℂ) * (θ s : ℂ)) =
            if p = k ∧ r = 0 then ((M : ℕ) : ℂ) else 0 := by
          by_cases h1 : p = k ∧ r = 0
          · rcases h1 with ⟨rfl, rfl⟩
            have : m1 = 0 := by omega
            simp [this, M]
          · simp only [h1, ↓reduceIte]
            exact sum_exp_azAngle_zero (2 * k) (by omega) (by omega)
        have hm2_sum : ∑ s : Fin M, Complex.exp (Complex.I * (m2 : ℂ) * (θ s : ℂ)) =
            if p = k ∧ r = k then ((M : ℕ) : ℂ) else 0 := by
          by_cases h2 : p = k ∧ r = k
          · rcases h2 with ⟨rfl, rfl⟩
            have : m2 = 0 := by omega
            simp [this, M]
          · simp only [h2, ↓reduceIte]
            exact sum_exp_azAngle_zero (2 * k) (by omega) (by omega)
        rw [hm1_sum, hm2_sum]
        by_cases hpk : p = k
        · subst p
          by_cases hr0 : r = 0
          · subst hr0; simp [show (0 : ℕ) ≠ k by omega]; ring
          · by_cases hrk : r = k
            · subst hrk; simp [hr0]; ring
            · simp [hr0, hrk]
        · simp [hpk]
      rw [Finset.sum_congr rfl hterm]
      by_cases hpk : p = k
      · subst p
        simp only [true_and, Finset.sum_add_distrib]
        have h0mem : (0 : ℕ) ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
        have hkmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_ite_eq' (Finset.range (k + 1)) 0,
            Finset.sum_ite_eq' (Finset.range (k + 1)) k]
        simp only [h0mem, hkmem, ↓reduceIte]
        have hwbar : wbar = starRingEnd ℂ w := by dsimp only [w, wbar]; simp [sub_eq_add_neg]
        have hstar : starRingEnd ℂ (phase * w ^ k) = starRingEnd ℂ phase * wbar ^ k := by
          rw [map_mul, map_pow, hwbar]
        rw [hstar, hphase_conj, ← hphase_eq]
        push_cast
        rw [pow_succ']
        have h2k : ((2 : ℂ) ^ k) ≠ 0 := pow_ne_zero k two_ne_zero
        field_simp [h2k]
      · simp [hpk]
    -- Take real parts of `hsum_c`!
    have hre := congrArg Complex.re hsum_c
    have hLHS_re : (∑ s : Fin M, (Real.cos ((k : ℝ) * θ s + Real.pi / 4) : ℂ) *
          ((u * Real.cos (θ s) + v * Real.sin (θ s) : ℝ) : ℂ) ^ p).re =
        ∑ s : Fin M, Real.cos ((k : ℝ) * θ s + Real.pi / 4) * (u * Real.cos (θ s) + v * Real.sin (θ s)) ^ p := by
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl; intro s _
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hLHS_re] at hre
    rw [hre]
    split_ifs with hpk
    · have hhalf : ((phase * w ^ k + starRingEnd ℂ (phase * w ^ k)) / 2).re = (phase * w ^ k).re := by
        rw [Complex.add_conj]
        have h : ((2 * (phase * w ^ k).re : ℝ) : ℂ) / 2 = ((phase * w ^ k).re : ℂ) := by
          rw [Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
        rw [h, Complex.ofReal_re]
      rw [Complex.re_ofReal_mul, hhalf]
    · simp
  -- Now define `a` on `S¹_xy` (if `Even k`) or `S¹_yz` (if `¬ Even k`) and weights `c s`!
  let a : Fin M → Fin 3 → ℝ := fun s =>
    if Even k then ![Real.cos (θ s), Real.sin (θ s), 0]
    else ![0, Real.cos (θ s), Real.sin (θ s)]
  have ha_S2 : ∀ s : Fin M, sqNorm3 (a s) = 1 := fun s => by
    unfold sqNorm3; dsimp only [a]; split_ifs
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, zero_pow two_ne_zero, add_zero]
      exact Real.cos_sq_add_sin_sq (θ s)
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, zero_pow two_ne_zero, zero_add]
      exact Real.cos_sq_add_sin_sq (θ s)
  let scale : ℝ := binomHalf k * (M : ℝ)
  have hscale_ne : scale ≠ 0 := mul_ne_zero (ne_of_gt hinv_pos) (ne_of_gt hM_pos)
  let c : Fin M → ℝ := fun s => scale⁻¹ * Real.cos ((k : ℝ) * θ s + Real.pi / 4)
  refine ⟨M, a, c, ha_S2, fun x => ?_⟩
  -- Compute `∑ s, cos(k θ_s + π/4) * solidZonal k (a s) x = scale * planeTerm k (x 0) (x 1) (x 2)`!
  have hsum_solid : ∑ s : Fin M, Real.cos ((k : ℝ) * θ s + Real.pi / 4) * solidZonal k (a s) x =
      scale * planeTerm k (x 0) (x 1) (x 2) := by
    unfold solidZonal
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    -- Every `j ≥ 1` term has `k - 2j < k`, so `hcore` kills it (`= 0`)! Only `j = 0` survives!
    have hdot_eval : ∀ s : Fin M, dot3 (a s) x =
        if Even k then x 0 * Real.cos (θ s) + x 1 * Real.sin (θ s)
        else x 1 * Real.cos (θ s) + x 2 * Real.sin (θ s) := fun s => by
      unfold dot3; dsimp only [a]; split_ifs <;>
        simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;> ring
    have hj_term : ∀ j ∈ Finset.range (k / 2 + 1),
        (∑ s : Fin M, Real.cos ((k : ℝ) * θ s + Real.pi / 4) *
          (binomHalf (k - j) * ((Nat.choose (k - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
            ((2 : ℝ) ^ (k - 2 * j)) * (dot3 (a s) x) ^ (k - 2 * j) * (sqNorm3 (a s)) ^ j * (sqNorm3 x) ^ j)) =
        if j = 0 then scale * planeTerm k (x 0) (x 1) (x 2) else 0 := by
      intro j hj
      have hj2 : 2 * j ≤ k := by rw [Finset.mem_range] at hj; omega
      have hpull : (∑ s : Fin M, Real.cos ((k : ℝ) * θ s + Real.pi / 4) *
            (binomHalf (k - j) * ((Nat.choose (k - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
              ((2 : ℝ) ^ (k - 2 * j)) * (dot3 (a s) x) ^ (k - 2 * j) * (sqNorm3 (a s)) ^ j * (sqNorm3 x) ^ j)) =
          (binomHalf (k - j) * ((Nat.choose (k - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
            ((2 : ℝ) ^ (k - 2 * j)) * (sqNorm3 x) ^ j) *
          (∑ s : Fin M, Real.cos ((k : ℝ) * θ s + Real.pi / 4) * (dot3 (a s) x) ^ (k - 2 * j)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro s _
        rw [ha_S2 s, one_pow, mul_one]; ring
      rw [hpull]
      simp_rw [hdot_eval]
      unfold planeTerm
      by_cases he : Even k
      · simp only [he, ↓reduceIte]
        rw [hcore (x 0) (x 1) (k - 2 * j) (by omega)]
        by_cases hj0 : j = 0
        · subst hj0
          simp only [Nat.mul_zero, Nat.sub_zero, ↓reduceIte, Nat.choose_zero_right, Nat.cast_one,
            pow_zero, mul_one]
          dsimp only [scale]
          have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
          field_simp [h2k]
        · have hne : k - 2 * j ≠ k := by omega
          simp [hj0, hne]
      · simp only [he, ↓reduceIte]
        rw [hcore (x 1) (x 2) (k - 2 * j) (by omega)]
        by_cases hj0 : j = 0
        · subst hj0
          simp only [Nat.mul_zero, Nat.sub_zero, ↓reduceIte, Nat.choose_zero_right, Nat.cast_one,
            pow_zero, mul_one]
          dsimp only [scale]
          have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
          field_simp [h2k]
        · have hne : k - 2 * j ≠ k := by omega
          simp [hj0, hne]
    rw [Finset.sum_congr rfl hj_term, Finset.sum_ite_eq' (Finset.range (k / 2 + 1)) 0]
    simp
  have hsum_c : ∑ s : Fin M, c s * solidZonal k (a s) x =
      scale⁻¹ * ∑ s : Fin M, Real.cos ((k : ℝ) * θ s + Real.pi / 4) * solidZonal k (a s) x := by
    dsimp only [c]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring
  rw [hsum_c, hsum_solid, ← mul_assoc, inv_mul_cancel₀ hscale_ne, one_mul]

end MaxwellPositive

