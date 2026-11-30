# Explicit Spherical $D$-Design Submersion & Positive Maxwell Equilibria on $S^2$

> **Main Theorem.** For $n$ strictly positive point charges confined to the unit sphere $S^2 \subset \mathbb{R}^3$, the maximum number $M^+_{S^2}(n)$ of isolated, strictly nondegenerate electrostatic equilibria satisfies
> $$M^+_{S^2}(n) \ge \left(\frac{2\sqrt{2}}{3} - o(1)\right) n^{3/2} \approx 0.942809\, n^{3/2},$$
> improving Kintali's August 2026 superlinear positive-charge lower bound $(3.596 \times 10^{-4} - o(1))\, n^{3/2}$ by a factor of **$> 2{,}621\times$**.
> Non-asymptotically, for every $D \ge 3$, $n(D) = (\lfloor D/2 \rfloor + 1)(D+1)$ positive charges on $S^2$ yield at least $N(D) = \frac{1}{3} D(D-1)(D-2)$ nondegenerate equilibria in the open unit ball $B^3$ (and for every $n \ge 8 = n(3)$, $M^+_{S^2}(n) \ge N(D(n))$), strictly overtaking the $10n$ linear slope of Arathoon–Ball–Kvalheim (July 2026, arXiv:2607.27197) already at **$D = 21$ ($n = 242$ positive charges: $N(21) = 2{,}660 > 2{,}420$)** — over $3 \times 10^6$ times earlier than Kintali's crossover ($\approx 7.73 \times 10^8$).

**Author:** Ivan Besevic (ESIEE-IT, France — `ivan.besevic@edu.esiee-it.fr`, ORCID `0009-0004-4124-1465`)
**License:** MIT License

---

## Key Ingredients

1. **Theorem 1 — Unified Closed-Form Nested Complex-Plane Harmonic Lattice** (`lean/MaxwellPositive/ComplexHarmonicLattice.lean`):
   For every $d \ge 3$, both alternating scale harmonics
   $$H_d^{\mathrm{odd}}(x,y,z) = \operatorname{Re}\bigl(e^{i\pi/4}(x+iy)^{d-1}\bigr) + \operatorname{Re}\bigl(e^{i\pi/4}(y+iz)^d\bigr),$$
   $$H_d^{\mathrm{even}}(x,y,z) = \operatorname{Re}\bigl(e^{i\pi/4}(x+iy)^d\bigr) + \operatorname{Re}\bigl(e^{i\pi/4}(y+iz)^{d-1}\bigr)$$
   are 3D harmonic ($\Delta \equiv 0$) and admit $(d-2)(d-1)$ explicit, closed-form, pairwise distinct critical points with unified 4-line $3 \times 3$ Hessian determinant
   $$\det \operatorname{Hess} H_d^{\mathrm{odd/even}}(p_{j,k}) = \mp \frac{(d-1)(d-2)\, M_{j,k}^3\, y_{j,k}}{\|w_1\|^2 \|w_2\|^2} \neq 0.$$
   Nesting alternating planes across $d = 3, \dots, D$ yields $N(D) = \frac{1}{3} D(D-1)(D-2) \sim \frac{1}{3} D^3$ nondegenerate critical points (**$\approx 327.7\times$ denser** than Kintali's 12-wave packet).

2. **Theorem 2 — Explicit Spherical $D$-Design Submersion on $S^2$** (`lean/MaxwellPositive/SphericalSubmersion.lean`):
   At the $(\lfloor D/2 \rfloor + 1)(D+1) = \frac{1}{2} D^2 + O(D)$-point strictly positive Gauss–Legendre spherical $D$-design on $S^2$, the differential of the degree-$D$ spherical moment map with respect to $(\delta w, \delta t, \delta\theta)$ on $S^2$ has full rank $(D+1)^2 - 1$ for every $D \ge 1$ (**$4\times$ fewer charges** than a strength-$2D$ quadrature, yielding a $4^{3/2} = 8\times$ asymptotic boost; $327.73 \times 8 \approx 2{,}621.83\times$). Proved in 12 lines via exact mod-$(D+1)$ DFT pair decoupling and Hermite double-root counting.

---

## Independent Machine Verification & Scope

### 1. Lean 4.36.0 Formalization (Zero `sorry`, Zero `native_decide`, Standard Axioms Only)

```bash
cd lean
lake exe cache get
lake build MaxwellPositive
lake env lean check_axioms.lean
```

Modules in `lean/MaxwellPositive/`:
- `ComplexHarmonicLattice.lean` — Unified `Hpq` / `Hd` (odd) / `HdEven` (even) formalization: exact first AND all 9 second partial derivatives via `HasDerivAt`, analytic 3D harmonicity (`laplacian_Hd_zero`, `laplacian_HdEven_zero`), distinctness, vanishing gradient, and strict nondegeneracy (`det Hess ≠ 0`) for all $d \ge 3$ on both parities, plus the exact algebraic rescaling identity `nestedH_rescale` for $H^{(D)}$.
- `SphericalSubmersion.lean` — mod-$(D+1)$ DFT decoupling, simple & Hermite double-root counting, and dual injectivity (`spherical_submersion_dual_injective`) for all $D \ge 1$.
- `AsymptoticBound.lean` — $n(3) = 8$, exact $\frac{1}{3}D(D-1)(D-2)$ summation, $N(D) > 10\,n(D)$ for all $D \ge 21$, both subsequence and all-$n$ limits $N(D(n))/n^{3/2} \to \frac{2\sqrt{2}}{3}$, and $> 2{,}621\times$ comparison against Kintali (2026).
- `Coulomb3D.lean` — Literal 3D Coulomb potential $V(x) = \sum_{j=1}^n w_j / \|x - a_j\|$ (`coulombPotential`), exact first & second derivatives (`hasDerivAt_coulombPotential`, `hasDerivAt_coulombPotentialGrad`), harmonicity (`coulombKernel_harmonic`), Kelvin inversion (`kelvinInv_nondeg_eq`), quantitative $C^2$ multipole remainder bounds (`kernelRem3D_c2_bounds`), and 3D Banach-contraction persistence (`banach_persistence_3d`, `smooth_banach_persistence_local`).
- `GaussLegendreDesign.lean` — Pure-algebraic Gauss–Legendre quadrature with strictly positive weights, exact spherical $D$-design on $S^2$ (`gauss_legendre_spherical_design`), harmonic linear independence on $S^2$ (`harmonic_sum_zero_on_S2`), spherical Fourier representation of `solidZonal`, and exact `solidZonal` span decomposition of `planeTerm`.
- `CoulombEndToEnd.lean` — **Complete end-to-end 3D Coulomb formalization of the Main Theorem** directly on `coulombPotential`: finite-dimensional duality + Mathlib IFT submersion (`positive_s2_realize_nestedH`, including pairwise distinct charge sites `Function.Injective a`), multi-shell Banach persistence with strict radial separation (`coulomb_positive_s2_equilibria`, `coulomb_positive_s2_beats_linear`), single-charge monotonicity on $S^2$ (`coulomb_add_one_charge_monotonicity`, `coulomb_add_charges_monotonicity`), formal $\mathbb{N}_\infty$-valued supremum `maxPositiveS2Equilibria` (avoiding any unproved finiteness assumption), all-$n \ge 8$ realization (`coulomb_positive_s2_equilibria_all_n`, `maxPositiveS2Equilibria_ge`), and the unified headline theorem **`coulomb_positive_s2_main_theorem`** combining all finite-$D$, all-$n \ge 8$, $2\sqrt{2}/3$ asymptotic limit, $10n$ crossover, and $> 2{,}621\times$ claims.

### 2. Pure-Rust Certifier (`pandsysroots 0.34.0` + 768/1024-bit Pandrosion V31 + 3D Krawczyk)

```bash
cd rust
cargo test --release -- --nocapture
cargo run --release
```

Independently certifies in **448 ms** (zero `f64`/`libm` trust in Krawczyk bounds, $B^3$ inclusion, or Morse signs):
- **Odd & even scale harmonics $H_d^{\mathrm{odd}}, H_d^{\mathrm{even}}$ ($d = 3, 4, 5, 6$)** via `pandsysroots 0.34.0` + exact integer Laplacian check + 256-bit dyadic interval Hessian sign: `2/2`, `6/6`, `12/12`, `20/20` real simple roots (`complete = true`) for both parities.
- **Explicit exact-rational positive $S^2$ Coulomb realizations** (`data/witness_D{4,5,6}_n{15,18,28}.json`), with every charge position an exact rational Pythagorean quadruple $X_j^2 + Y_j^2 + Z_j^2 = W_j^2$ identically in $\mathbb{Z}$ ($\|a_j\|^2 = 1$ with **zero** error) and every equilibrium box rigorously certified inside $B^3$ ($\|x\|^2 < 1$):
  - $D=4, n=15$ on $S^2$ (768-bit): **8/8** equilibria certified (`c1=4, c2=4`), $\max \|x\| < 1.21 \times 10^{-5} < 1$, $\max \|M\|_\infty = 5.65 \times 10^{-102}$.
  - $D=5, n=18$ on $S^2$ (768-bit): **20/20** equilibria certified (`c1=12, c2=8`), $\max \|x\| < 1.32 \times 10^{-5} < 1$, $\max \|M\|_\infty = 5.57 \times 10^{-81}$.
  - $D=6, n=28$ on $S^2$ (1024-bit): **40/40** equilibria certified (`c1=20, c2=20`), $\max \|x\| < 2.77 \times 10^{-6} < 1$, $\max \|M\|_\infty = 6.28 \times 10^{-39}$.

---

## Repository Layout

- `paper/Maxwell_Positive_Asymptotics.tex` & `.pdf` — Complete self-contained manuscript.
- `lean/` — Lean 4.36.0 + Mathlib4 formalization and axiom audit.
- `rust/` — Pure-Rust certifier (`pandsysroots 0.34.0` + Pandrosion V31 dyadic Krawczyk).
- `data/` — Exact-rational Pythagorean-quadruple ($X_j^2 + Y_j^2 + Z_j^2 = W_j^2$) positive $S^2$ Coulomb witnesses for $D=4,5,6$.
- `scripts/generate_s2_witnesses.py` — High-precision stereographic witness generator (`mpmath`).
- `.github/workflows/ci.yml` — Continuous integration verifying both Lean 4 and Rust.
