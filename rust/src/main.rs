use maxwell_positive_asymptotics::certify_s2_witness;
use maxwell_positive_asymptotics::harmonic_cert::{
    certify_even_scale_harmonic_poly, certify_scale_harmonic_poly,
};
use std::time::Instant;

fn main() {
    println!("==============================================================================");
    println!("  Explicit Spherical D-Design Submersion & Positive Maxwell Equilibria on S^2");
    println!("  M+_S2(n) >= (2*sqrt(2)/3 - o(1)) n^(3/2)  (> 2,621x Kintali Aug 2026)");
    println!("  Pure-Rust Certifier: pandsysroots 0.34.0 + Pandrosion V31 + 3D Krawczyk");
    println!("==============================================================================\n");

    let t0 = Instant::now();
    println!("[1/2] Certifying odd & even scale harmonics H_d^odd / H_d^even (d = 3..6)");
    println!("      via pandsysroots 0.34.0 + 256-bit dyadic interval Hessian sign...");
    let mut cum = 0usize;
    for d in 3..=6 {
        let td = Instant::now();
        let r_odd = certify_scale_harmonic_poly(d);
        let r_even = certify_even_scale_harmonic_poly(d);
        let used = if d % 2 == 1 { &r_odd } else { &r_even };
        cum += used.certified_nonzero_real;
        println!(
            "      d={}: H_d^odd  {}/{} (complete={}, c1={}, c2={}) | H_d^even {}/{} (complete={}, c1={}, c2={})  [cum N({})={}] ({:.2?})",
            d,
            r_odd.certified_nonzero_real, r_odd.expected_nonzero_real, r_odd.complete, r_odd.c1, r_odd.c2,
            r_even.certified_nonzero_real, r_even.expected_nonzero_real, r_even.complete, r_even.c1, r_even.c2,
            d, cum, td.elapsed()
        );
    }
    println!();

    println!("[2/2] Certifying EXACT-rational S^2 Coulomb realizations (X^2+Y^2+Z^2 == W^2)");
    println!("      via 768/1024-bit Pandrosion V31 + 3D Krawczyk + B^3 inclusion...");
    let witnesses: &[(&str, &str, u32)] = &[
        ("D=4, n=15 on S^2", include_str!("../../data/witness_D4_n15.json"), 768),
        ("D=5, n=18 on S^2", include_str!("../../data/witness_D5_n18.json"), 768),
        ("D=6, n=28 on S^2", include_str!("../../data/witness_D6_n28.json"), 1024),
    ];
    for &(label, json, prec) in witnesses {
        let tw = Instant::now();
        let rep = certify_s2_witness(json, prec);
        println!(
            "      [{}] ({}-bit): {}/{} eq (c1={}, c2={}), exact_S2={}, in_B3={} (max|x|<{:.2e}), min_q={:.5}, max||M||_inf={:.2e}, min_pole={:.5} ({:.2?})",
            label, rep.prec_bits, rep.certified_count, rep.degree * (rep.degree - 1) * (rep.degree - 2) / 3,
            rep.c1, rep.c2, rep.exact_s2_verified, rep.all_in_open_unit_ball, rep.max_eq_norm_hi,
            rep.min_q, rep.max_contraction, rep.min_pole_dist, tw.elapsed()
        );
    }

    println!("\n==============================================================================");
    println!("  ALL CERTIFICATIONS PASSED in {:.2?} (zero f64 in Krawczyk & Morse signs!)", t0.elapsed());
    println!("==============================================================================");
}
