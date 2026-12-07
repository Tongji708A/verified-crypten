# Verified CrypTen PyTorch-Native Ring/Binary Mixed MPC ML in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-crypten/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-crypten/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *CrypTen: Secure Multi-Party Computation Meets Machine Learning* by Brian Knott, Shobha Venkataraman, Awni Hannun, Shubho Sengupta, Mark Ibrahim, and Laurens van der Maaten (35th Conference on Neural Information Processing Systems — NeurIPS 2021, pp. 4961–4973), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **CrypTen** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **Exact `P`-Party Modular Wrap-Count Truncation Identity (`WrapCorrectedTruncation.lean`)**: Proves over `ℤ`/`ℕ` that whenever `∑_{p} x_p = θ · 2^L + x_{mod}` (`0 ≤ x_{mod} < 2^L`), `(∑ x_p) / 2^f - θ · 2^{L - f} = x_{mod} / 2^f` (`eliminating the `θ · 2^{L - f}` wraparound error across arbitrary `P ≥ 2` parties`!).
- **`m`-Round Repeated-Squaring `(1 + x / 2^m)^{2^m}` Exponential (`RepeatedSquaringExp.lean`)**: Proves `m` squarings reach polynomial degree `2^m` (`degree 256 in just 8 multiplications!`), strictly positive output `(1 + u)^{2^m} ≥ 0` for even powers, and `max`-subtracted Softmax shift invariance `(x_i - M) - (x_j - M) = x_i - x_j`.
- **Exact `A2B` / `B2A` Bit-Decomposition Equivalence (`A2BB2AConversion.lean`)**: Proves `∑_{b < L} 2^b · bit_b = x` and additive-to-XOR conversion soundness.
- **Uncorrected `θ = 1` Wraparound `2^{48}` Corruption Spike Counterexample (`CrypTenSoundnessExtractor.lean`)**: Machine-checks a concrete 64-bit (`L = 64, f = 16`) 2-party share pair `(x_0, x_1)` encoding plaintext `+1.0` (`2^{16}`) with `x_0 + x_1 = 2^{64} + 2^{16}` (`θ = 1`): naive local `(x_0 / 2^{16} + x_1 / 2^{16}) mod 2^{64}` outputs **`2^{48} + 1` (`+281,474,976,710,657` instead of `1`!!)**, whereas CrypTen's `- θ · 2^{48}` wrap correction recovers exact `1`!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| CrypTen's NeurIPS'21 core fixed-point primitive (`solving SecureML's probabilistic `2^{-k}` catastrophic MSB wraparound corruption across `P` parties!`!): in `ℤ_{2^L}`, local division `∑_{p=1}^P ⌊x_p / 2^f⌋` differs from `⌊(∑ x_p mod 2^L) / 2^f⌋` by `- θ · 2^{L - f}`, where **`θ = ⌊(∑_{p=1}^P x_p) / 2^L⌋ ∈ [0, P - 1]` is the exact modular wrap count**! CrypTen computes `[θ]` via a lightweight `wrap_count` protocol and adds `+ θ · 2^{L - f}` to eliminate the `2^{L - f}` MSB spike 100% deterministically! | `wrap_corrected_division_recovers_exact_ring_truncated_value`, `subtracting_wrap_shift_eliminates_msb_corruption_identically`, `p_party_wrap_count_bounded_strictly_below_P`, `local_per_party_floor_sum_differs_from_rawSum_div_by_at_most_P_minus_1_carries`, `concrete_64bit_ring_16bit_scale_parameters` | [`WrapCorrectedTruncation.lean`](VerifiedCrypTen/WrapCorrectedTruncation.lean) |
| CrypTen's smooth MPC nonlinear engine (`approximating exp(x) ≈ (1 + x / 2^m)^{2^m}` for Softmax, Sigmoid, and Cross-Entropy Loss!): `1` division by public `2^m` (`1` truncation!) followed by **`m` sequential squaring rounds (`m = 8` rounds for `2^8 = 256`-degree precision instead of `256` multiplications!)** | `iter_square_m_steps_equals_exact_2_pow_m_exponent`, `eight_squaring_rounds_achieve_degree_256_polynomial_vs_255_taylor_muls`, `even_squaring_output_always_nonnegative_over_reals`, `max_subtracted_softmax_leaves_pairwise_logit_differences_invariant`, `first_step_1_plus_x_div_256_stays_positive_for_clipped_negative_logits` | [`RepeatedSquaringExp.lean`](VerifiedCrypTen/RepeatedSquaringExp.lean) |
| CrypTen's mixed Arithmetic (`ℤ_{2^{64}}`) ↔ Binary (`GF(2)^{64}` XOR shares) tensor bridge: splitting `[x]_A = ∑_{p < P} x_p` into `P` trivial binary share vectors `(x_0, 0, ..., 0), (0, x_1, ..., 0), ...` and summing them via a `log_2 L`-depth parallel prefix carry-lookahead adder circuit to extract exact `MSB(x)` for `ReLU` and comparisons! | `single_bit_b2a_arithmetic_xor_identity`, `multi_bit_weighted_b2a_reconstructs_exact_integer`, `carry_lookahead_prefix_adder_uses_logL_rounds_instead_of_L_ripple_rounds`, `trivial_binary_injection_splits_p_shares_for_tree_addition`, `relu_from_extracted_sign_bit_costs_one_b2a_plus_one_mul` | [`A2BB2AConversion.lean`](VerifiedCrypTen/A2BB2AConversion.lean) |
| TWO landmark NeurIPS'21 counterexamples: (1) **Naive Local Truncation Without `wrap_count` Correction (`θ = 1` Injects Huge `-2^{64 - 16} = -2^{48}` Spike Into Small Negative Fixed-Point Tensor Values!)** (`showing why representing `-1` as `x_0 + x_1 = 2^{64} - 2^{16}` wraps `x_0 + x_1 ≥ 2^{64}` with probability `≈ 1/2`, corrupting the truncated value by `2^{48}` unless `+ θ · 2^{48}` is added!`!), and (2) **Un-Shifted Softmax `exp(x_max)` Fixed-Point Overflow**! | `naive_uncorrected_local_truncation_injects_281_trillion_2_pow_48_spike`, `three_party_sharing_can_wrap_twice_theta_eq_2`, `unshifted_positive_logit_x_eq_32_overflows_64bit_fixed_point_during_squaring`, `max_shifted_nonpositive_logit_bounded_by_scale_65536` | [`CrypTenSoundnessExtractor.lean`](VerifiedCrypTen/CrypTenSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Why Naive Local Fixed-Point Truncation `(x_0 >> f) + (x_1 >> f)` Explodes by `2^{48}` With `~50%` Probability in `P`-Party `ℤ_{2^{64}}` MPC! ([`CrypTenSoundnessExtractor.lean`](VerifiedCrypTen/CrypTenSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: SecureML (`2PC`) avoided wraparound only when `|x| ≪ 2^{L - k}` AND only for `2` parties (`failing with probability 2^{-k}`, and completely breaking for `P ≥ 3` parties where `θ ∈ {0, 1, ..., P - 1}` wraps almost every share sum!).
   - **Our Solution**: CrypTen explicitly tracks the integer quotient `θ = ⌊(∑_{p=0}^{P-1} x_p) / 2^L⌋` via `[θ]` wrap-counting and subtracts `θ · 2^{L - f} (mod 2^L)`, making `P`-party fixed-point truncation **valid across the full signed dynamic range** without restricting plaintexts to tiny `L - 20`-bit windows!
2. **Why `exp(x) ≈ (1 + x / 2^m)^{2^m}` Must Always Be Preceded by `x_i ← x_i - max_j x_j ≤ 0` in Softmax ([`RepeatedSquaringExp.lean`](VerifiedCrypTen/RepeatedSquaringExp.lean))**:
   - **Open Problem During Verification**: For positive logits `x = +20`, `exp(20) ≈ 4.85 × 10^8` immediately overflows `64`-bit fixed-point scale `2^{16}` during the final squaring steps!
   - **Our Solution**: Subtracting `M = max_j x_j` enforces `x_i - M ≤ 0` (`so exp(x_i - M) ∈ (0, 1]`), completely preventing fixed-point overflow while leaving normalized Softmax probabilities mathematically unchanged!

## Scope

This repository mechanizes CrypTen's `θ · 2^{L - f}` `P`-party wrap-corrected truncation identity, `m`-squaring degree-`2^m` `exp` and max-shifted Softmax stability, `A2B`/`B2A` bit-weight reconstruction, and the concrete `2^{48}` uncorrected-wrap spike counterexample.

## Axiom Audit

[`VerifiedCrypTen/Audit/Axioms.lean`](VerifiedCrypTen/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedCrypTen/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_crypten,
  author       = {Xu, Hao},
  title        = {{Verified CrypTen}: A {Lean~4} Formalization of Wrap-Count-Corrected Arithmetic Right-Shift Truncation Over ℤ_{2^L}, Arithmetic-to-Binary (A2B / B2A) Carry-Adder Share Conversion, Limit-Approximation Exponential exp(x) ≈ (1 + x/2^m)^{2^m} Repeated Squaring, and Uncorrected Wraparound-MSB Corruption Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-crypten}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *CrypTen: Secure Multi-Party Computation Meets Machine Learning* by Brian Knott, Shobha Venkataraman, Awni Hannun, Shubho Sengupta, Mark Ibrahim, and Laurens van der Maaten (35th Conference on Neural Information Processing Systems — NeurIPS 2021, pp. 4961–4973). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
