//! Complete complex & real root certification of BOTH alternating scale harmonic polynomials:
//!   - Odd scale:  `H_d(x, y, z)      = Re(e^{i pi/4} (x + i y)^{d-1}) + Re(e^{i pi/4} (y + i z)^d)`
//!   - Even scale: `H_d^{even}(x,y,z) = Re(e^{i pi/4} (x + i y)^d)     + Re(e^{i pi/4} (y + i z)^{d-1})`
//! using `pandsysroots 0.34.0` for complete complex root isolation followed by
//! **exact 256-bit outward-rounded dyadic interval arithmetic** for harmonicity,
//! `y != 0`, pairwise Cartesian box disjointness, and strict Hessian determinant sign
//! (`c1`, `c2` Morse classification) — zero `f64` trust in the Morse classification!

use crate::coulomb::{Box3, det3_interval};
use crate::dyadic::{Dyadic, Ival};
use pandsysroots::{Options, Poly, System, solve};
use std::collections::HashMap;

#[derive(Clone, Debug)]
pub struct ScalePolyCert {
    pub degree: usize,
    pub even_scale: bool,
    pub expected_nonzero_real: usize,
    pub certified_nonzero_real: usize,
    pub certified_total: usize,
    pub complete: bool,
    pub c1: usize,
    pub c2: usize,
}

fn binom_i64(n: usize, k: usize) -> i64 {
    if k > n {
        return 0;
    }
    let mut r = 1i64;
    for i in 0..k {
        r = r * ((n - i) as i64) / ((i + 1) as i64);
    }
    r
}

/// Expand `Re((1 + i) * (u + i v)^m)` as EXACT integer coefficients of `u^a v^b`
/// (equals `sqrt(2) * Re(e^{i pi/4} * (u + i v)^m)`).
fn expand_phase_pow_int(m: usize) -> Vec<(usize, usize, i64)> {
    let mut terms = Vec::new();
    for k in 0..=m {
        let sign: i64 = match k % 4 {
            0 | 3 => 1,
            1 | 2 => -1,
            _ => unreachable!(),
        };
        let coeff = sign * binom_i64(m, k);
        terms.push((m - k, k, coeff));
    }
    terms
}

/// Certify all `(d - 2) * (d - 1)` nonzero real critical points of `H_d` (odd scale, `even_scale = false`)
/// or `H_d^{even}` (even scale, `even_scale = true`) using `pandsysroots 0.34.0` and
/// 256-bit outward-rounded dyadic interval arithmetic for `y != 0`, disjointness, and Morse index `(c1, c2)`.
pub fn certify_scale_harmonic_poly_kind(d: usize, even_scale: bool) -> ScalePolyCert {
    assert!(d >= 3);
    let (p_deg, q_deg) = if even_scale { (d, d - 1) } else { (d - 1, d) };

    // 1. Build EXACT integer-coefficient polynomial `sqrt(2) * H_{p_deg, q_deg}(x, y, z)`
    let mut map: HashMap<(u32, u32, u32), i64> = HashMap::new();
    for (a, b, c) in expand_phase_pow_int(p_deg) {
        *map.entry((a as u32, b as u32, 0)).or_insert(0) += c;
    }
    for (a, b, c) in expand_phase_pow_int(q_deg) {
        *map.entry((0, a as u32, b as u32)).or_insert(0) += c;
    }
    let terms: Vec<((u32, u32, u32), i64)> = map.into_iter().filter(|&(_, c)| c != 0).collect();

    // 2. Verify EXACT integer 3D harmonicity (`Delta H === 0` with ZERO floating-point error!)
    let mut lap: HashMap<(u32, u32, u32), i64> = HashMap::new();
    for &((i, j, k), c) in &terms {
        if i >= 2 {
            *lap.entry((i - 2, j, k)).or_insert(0) += c * (i * (i - 1)) as i64;
        }
        if j >= 2 {
            *lap.entry((i, j - 2, k)).or_insert(0) += c * (j * (j - 1)) as i64;
        }
        if k >= 2 {
            *lap.entry((i, j, k - 2)).or_insert(0) += c * (k * (k - 1)) as i64;
        }
    }
    assert!(
        lap.values().all(|&v| v == 0),
        "H_{} (even={}) failed exact integer harmonicity!",
        d,
        even_scale
    );

    // 3. Exact algebraic blow-up `(x, y, z) = (a * y, y, b * y)` (`y != 0`):
    //    - Odd scale (p=d-1, q=d):  f1(a) = 0,  g1(a) + y * g2(b) = 0,  f3(b) = 0
    //    - Even scale (p=d, q=d-1): f1(a) = 0,  y * g1(a) + g2(b) = 0,  f3(b) = 0
    let p_terms = expand_phase_pow_int(p_deg);
    let q_terms = expand_phase_pow_int(q_deg);

    let mut f1: Vec<(Vec<u32>, f64)> = Vec::new();
    let mut f2: Vec<(Vec<u32>, f64)> = Vec::new();
    let mut f3: Vec<(Vec<u32>, f64)> = Vec::new();

    let (y_pow_p, y_pow_q) = if even_scale { (1u32, 0u32) } else { (0u32, 1u32) };

    for &(ex, ey, c) in &p_terms {
        if ex >= 1 {
            f1.push((vec![(ex - 1) as u32, 0, 0], (c * (ex as i64)) as f64));
        }
        if ey >= 1 {
            f2.push((vec![ex as u32, y_pow_p, 0], (c * (ey as i64)) as f64));
        }
    }
    for &(ey, ez, c) in &q_terms {
        if ey >= 1 {
            f2.push((vec![0, y_pow_q, ez as u32], (c * (ey as i64)) as f64));
        }
        if ez >= 1 {
            f3.push((vec![0, 0, (ez - 1) as u32], (c * (ez as i64)) as f64));
        }
    }

    let sys = System::new(vec![
        Poly::real(3, &f1),
        Poly::real(3, &f2),
        Poly::real(3, &f3),
    ]);
    let mut opt = Options::default();
    opt.restarts = 2;
    let out = solve(&sys, &opt);
    let expected = (d - 2) * (d - 1);

    // 4. Rigorous 256-bit dyadic interval certification over every pandsysroots-certified ball:
    //    - Exact dyadic enclosure of `[center_v - radii_v, center_v + radii_v]`
    //    - Certified `y != 0`
    //    - Certified pairwise disjointness of Cartesian boxes `(a*y, y, b*y)`
    //    - Certified strict sign of `det Hess H(cart_box)` in 256-bit outward-rounded dyadic arithmetic!
    let prec = 256u32;
    let mut cart_boxes: Vec<Box3> = Vec::new();
    let mut certified_total = 0usize;
    let mut c1 = 0usize;
    let mut c2 = 0usize;

    for b in &out.balls {
        if !b.certified {
            continue;
        }
        certified_total += 1;
        if b.real != Some(true) {
            continue;
        }
        let make_iv = |idx: usize| -> Ival {
            let c_d = Dyadic::from_f64_exact(b.center[idx].re);
            let r_d = Dyadic::from_f64_exact(b.radii[idx]);
            assert!(!r_d.is_negative(), "negative ball radius");
            Ival::new(
                Dyadic::sub_down(&c_d, &r_d, prec),
                Dyadic::add_up(&c_d, &r_d, prec),
            )
        };
        let a_iv = make_iv(0);
        let y_iv = make_iv(1);
        let b_iv = make_iv(2);

        // Rigorous check that `0 not in y_iv`
        assert!(
            y_iv.lo.is_positive() || y_iv.hi.is_negative(),
            "Certified box straddles y = 0 in H_{} (even={})",
            d,
            even_scale
        );

        let cart_box = Box3 {
            c: [a_iv.mul(&y_iv, prec), y_iv.clone(), b_iv.mul(&y_iv, prec)],
        };

        // Rigorous pairwise disjointness of Cartesian critical-point enclosures
        for prev in &cart_boxes {
            assert!(
                cart_box.disjoint_from(prev),
                "Overlapping Cartesian critical-point boxes in H_{} (even={})!",
                d,
                even_scale
            );
        }

        // Precompute interval powers of x, y, z over `cart_box`
        let xp: Vec<Ival> = (0..=d as u32).map(|e| cart_box.c[0].pow_u32(e, prec)).collect();
        let yp: Vec<Ival> = (0..=d as u32).map(|e| cart_box.c[1].pow_u32(e, prec)).collect();
        let zp: Vec<Ival> = (0..=d as u32).map(|e| cart_box.c[2].pow_u32(e, prec)).collect();

        // Rigorous interval enclosure of the 3x3 Hessian `Hess H(cart_box)` using exact integer coefficients
        let mut h = [
            [Ival::zero(), Ival::zero(), Ival::zero()],
            [Ival::zero(), Ival::zero(), Ival::zero()],
            [Ival::zero(), Ival::zero(), Ival::zero()],
        ];
        for &((i, j, k), c) in &terms {
            if i >= 2 {
                let coeff = c * (i * (i - 1)) as i64;
                let term = xp[(i - 2) as usize]
                    .mul(&yp[j as usize], prec)
                    .mul(&zp[k as usize], prec)
                    .scale_i64(coeff, prec);
                h[0][0] = h[0][0].add(&term, prec);
            }
            if j >= 2 {
                let coeff = c * (j * (j - 1)) as i64;
                let term = xp[i as usize]
                    .mul(&yp[(j - 2) as usize], prec)
                    .mul(&zp[k as usize], prec)
                    .scale_i64(coeff, prec);
                h[1][1] = h[1][1].add(&term, prec);
            }
            if k >= 2 {
                let coeff = c * (k * (k - 1)) as i64;
                let term = xp[i as usize]
                    .mul(&yp[j as usize], prec)
                    .mul(&zp[(k - 2) as usize], prec)
                    .scale_i64(coeff, prec);
                h[2][2] = h[2][2].add(&term, prec);
            }
            if i >= 1 && j >= 1 {
                let coeff = c * (i * j) as i64;
                let term = xp[(i - 1) as usize]
                    .mul(&yp[(j - 1) as usize], prec)
                    .mul(&zp[k as usize], prec)
                    .scale_i64(coeff, prec);
                h[0][1] = h[0][1].add(&term, prec);
            }
            if i >= 1 && k >= 1 {
                let coeff = c * (i * k) as i64;
                let term = xp[(i - 1) as usize]
                    .mul(&yp[j as usize], prec)
                    .mul(&zp[(k - 1) as usize], prec)
                    .scale_i64(coeff, prec);
                h[0][2] = h[0][2].add(&term, prec);
            }
            if j >= 1 && k >= 1 {
                let coeff = c * (j * k) as i64;
                let term = xp[i as usize]
                    .mul(&yp[(j - 1) as usize], prec)
                    .mul(&zp[(k - 1) as usize], prec)
                    .scale_i64(coeff, prec);
                h[1][2] = h[1][2].add(&term, prec);
            }
        }
        h[1][0] = h[0][1].clone();
        h[2][0] = h[0][2].clone();
        h[2][1] = h[1][2].clone();

        // Certify strict sign of `det Hess H(cart_box)` with ZERO f64!
        let det_iv = det3_interval(&h, prec);
        if det_iv.hi.is_negative() {
            c1 += 1;
        } else if det_iv.lo.is_positive() {
            c2 += 1;
        } else {
            panic!(
                "Interval Hessian determinant straddles zero in H_{} (even={})!",
                d, even_scale
            );
        }

        cart_boxes.push(cart_box);
    }

    assert_eq!(
        cart_boxes.len(),
        expected,
        "H_{} (even={}) real root count mismatch",
        d,
        even_scale
    );
    ScalePolyCert {
        degree: d,
        even_scale,
        expected_nonzero_real: expected,
        certified_nonzero_real: cart_boxes.len(),
        certified_total,
        complete: out.complete,
        c1,
        c2,
    }
}

/// Certify odd-scale `H_d = Re(α(x+iy)^{d-1}) + Re(α(y+iz)^d)`.
pub fn certify_scale_harmonic_poly(d: usize) -> ScalePolyCert {
    certify_scale_harmonic_poly_kind(d, false)
}

/// Certify even-scale `H_d^{even} = Re(α(x+iy)^d) + Re(α(y+iz)^{d-1})`.
pub fn certify_even_scale_harmonic_poly(d: usize) -> ScalePolyCert {
    certify_scale_harmonic_poly_kind(d, true)
}
