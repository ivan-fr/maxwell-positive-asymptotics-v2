pub mod coulomb;
pub mod dyadic;
pub mod harmonic_cert;

use coulomb::{build_exact_s2_charges, certify_critical_point, CertifiedRoot};
use dyadic::{Dyadic, Ival};
use rayon::prelude::*;
use serde::Deserialize;

#[derive(Deserialize)]
pub struct EquilibriumEntry {
    pub scale: usize,
    pub x: String,
    pub y: String,
    pub z: String,
}

#[derive(Deserialize)]
pub struct WitnessFile {
    #[serde(rename = "D")]
    pub degree: usize,
    pub n_charges: usize,
    #[serde(rename = "K_latitudes")]
    pub k_latitudes: usize,
    #[serde(rename = "M_longitudes")]
    pub m_longitudes: usize,
    pub expected_inner: usize,
    pub dec_places: u32,
    pub exact_s2_pythagorean: bool,
    pub charges_s2_rational: Vec<(String, String, String, String, String)>,
    pub equilibria_100digits: Vec<EquilibriumEntry>,
}

pub struct WitnessCertReport {
    pub degree: usize,
    pub n_charges: usize,
    pub prec_bits: u32,
    pub certified_count: usize,
    pub c1: usize,
    pub c2: usize,
    pub min_q: f64,
    pub exact_s2_verified: bool,
    pub all_in_open_unit_ball: bool,
    pub max_eq_norm_hi: f64,
    pub max_contraction: f64,
    pub min_pole_dist: f64,
    pub max_box_rad: f64,
}

pub fn certify_s2_witness(json_str: &str, prec: u32) -> WitnessCertReport {
    let w: WitnessFile = serde_json::from_str(json_str).expect("valid witness JSON");
    assert!(w.exact_s2_pythagorean, "Witness must use exact Pythagorean S^2 rationals");
    assert_eq!(w.charges_s2_rational.len(), w.n_charges);
    assert_eq!(w.equilibria_100digits.len(), w.expected_inner);
    assert_eq!(w.n_charges, (w.degree / 2 + 1) * (w.degree + 1));
    assert_eq!(w.expected_inner, w.degree * (w.degree - 1) * (w.degree - 2) / 3);

    // 1. Build exact-rational S^2 charges & verify X^2 + Y^2 + Z^2 == W^2 identically in Z,
    //    strict positivity q_j > 0, and pairwise distinctness!
    let charges = build_exact_s2_charges(&w.charges_s2_rational, w.dec_places, prec);

    let mut min_q = f64::INFINITY;
    for i in 0..charges.len() {
        assert!(charges[i].q.lo.is_positive(), "Charge {} not positive!", i);
        let qf = charges[i].q.lo.to_f64_approx();
        if qf < min_q {
            min_q = qf;
        }
        for j in (i + 1)..charges.len() {
            let sep = (0..3).any(|c| {
                charges[i].pos[c].hi < charges[j].pos[c].lo
                    || charges[j].pos[c].hi < charges[i].pos[c].lo
            });
            assert!(sep, "Charges {} and {} not certified distinct!", i, j);
        }
    }

    // 2. Certify all N(D) = D(D-1)(D-2)/3 critical points in parallel via Pandrosion V31 + 3D Krawczyk!
    let certified: Vec<CertifiedRoot> = w
        .equilibria_100digits
        .par_iter()
        .map(|eq| {
            let center = [
                Ival::parse_decimal_to_dyadic(&eq.x, prec),
                Ival::parse_decimal_to_dyadic(&eq.y, prec),
                Ival::parse_decimal_to_dyadic(&eq.z, prec),
            ];
            certify_critical_point(&center, &charges, prec)
        })
        .collect();

    // 3. Certify EVERY equilibrium box lies strictly inside the open unit ball B^3 (`||x||^2 < 1`),
    //    using outward-rounded dyadic interval arithmetic (zero f64 in the assertion)!
    let mut max_eq_norm_hi = 0.0f64;
    for (idx, r) in certified.iter().enumerate() {
        let norm2 = r.box3.c[0]
            .sqr(prec)
            .add(&r.box3.c[1].sqr(prec), prec)
            .add(&r.box3.c[2].sqr(prec), prec);
        assert!(
            norm2.hi < Dyadic::one(),
            "Certified equilibrium box {} is NOT strictly inside open unit ball B^3!",
            idx
        );
        let norm_hi_approx = norm2.hi.to_f64_approx().sqrt();
        if norm_hi_approx > max_eq_norm_hi {
            max_eq_norm_hi = norm_hi_approx;
        }
    }

    // 4. Certify pairwise disjointness of all certified boxes!
    for i in 0..certified.len() {
        for j in (i + 1)..certified.len() {
            assert!(
                certified[i].box3.disjoint_from(&certified[j].box3),
                "Certified boxes {} and {} overlap!",
                i,
                j
            );
        }
    }

    let c1 = certified.iter().filter(|r| r.morse_index == 1).count();
    let c2 = certified.iter().filter(|r| r.morse_index == 2).count();
    let max_contraction = certified
        .iter()
        .map(|r| r.contraction_inf_norm)
        .fold(0.0f64, f64::max);
    let min_pole_dist = certified
        .iter()
        .map(|r| r.min_pole_dist)
        .fold(f64::INFINITY, f64::min);
    let max_box_rad = certified
        .iter()
        .map(|r| r.radius.to_f64_approx())
        .fold(0.0f64, f64::max);

    WitnessCertReport {
        degree: w.degree,
        n_charges: w.n_charges,
        prec_bits: prec,
        certified_count: certified.len(),
        c1,
        c2,
        min_q,
        exact_s2_verified: true,
        all_in_open_unit_ball: true,
        max_eq_norm_hi,
        max_contraction,
        min_pole_dist,
        max_box_rad,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::harmonic_cert::{certify_even_scale_harmonic_poly, certify_scale_harmonic_poly};

    #[test]
    fn certify_scale_harmonics_odd_and_even_with_pandsysroots() {
        for d in 3..=6 {
            let r_odd = certify_scale_harmonic_poly(d);
            assert_eq!(r_odd.certified_nonzero_real, (d - 2) * (d - 1));
            assert!(r_odd.complete, "H_{}^odd must be certified complete", d);

            let r_even = certify_even_scale_harmonic_poly(d);
            assert_eq!(r_even.certified_nonzero_real, (d - 2) * (d - 1));
            assert!(r_even.complete, "H_{}^even must be certified complete", d);
        }
    }

    #[test]
    fn certify_s2_coulomb_d4_n15_8_equilibria() {
        let rep = certify_s2_witness(include_str!("../../data/witness_D4_n15.json"), 768);
        assert_eq!(rep.certified_count, 8);
        assert!(rep.exact_s2_verified);
        assert!(rep.all_in_open_unit_ball);
        assert!(rep.max_contraction < 1e-10);
    }

    #[test]
    fn certify_s2_coulomb_d5_n18_20_equilibria() {
        let rep = certify_s2_witness(include_str!("../../data/witness_D5_n18.json"), 768);
        assert_eq!(rep.certified_count, 20);
        assert!(rep.exact_s2_verified);
        assert!(rep.all_in_open_unit_ball);
        assert!(rep.max_contraction < 1e-10);
    }

    #[test]
    fn certify_s2_coulomb_d6_n28_40_equilibria() {
        let rep = certify_s2_witness(include_str!("../../data/witness_D6_n28.json"), 1024);
        assert_eq!(rep.certified_count, 40);
        assert!(rep.exact_s2_verified);
        assert!(rep.all_in_open_unit_ball);
        assert!(rep.max_contraction < 1e-10);
    }
}
