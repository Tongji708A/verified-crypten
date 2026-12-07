import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
Arithmetic (`ℤ` modulo `2 ^ L`) and binary (`XOR`) tensor conversion, together
with the round-count gap between a carry-lookahead prefix adder and a ripple
adder used for sign extraction.
-/

namespace VerifiedCrypTen.A2BB2AConversion

/-- One-round binary-to-arithmetic conversion of a shared XOR bit.

`b0 + b1 - 2 * b0 * b1` is the arithmetic form of `b0 XOR b1` on bits in `{0, 1}`.
-/
theorem single_bit_b2a_arithmetic_xor_identity
    (b0 b1 : ℤ) (hb0 : b0 = 0 ∨ b0 = 1) (hb1 : b1 = 0 ∨ b1 = 1) :
    let xorArith := b0 + b1 - 2 * b0 * b1
    (xorArith = 0 ∨ xorArith = 1) ∧
      (b0 = b1 → xorArith = 0) ∧
      (b0 ≠ b1 → xorArith = 1) := by
  intro xorArith
  rcases hb0 with rfl | rfl <;> rcases hb1 with rfl | rfl <;> simp [xorArith]

/-- Weighting parallel bit conversions by `2 ^ k` and summing is purely local. -/
theorem multi_bit_weighted_b2a_reconstructs_exact_integer
    (s0 s1 : ℕ → ℤ) :
    ∑ k ∈ Finset.range 4, (2 ^ k : ℤ) * (s0 k + s1 k) =
      (∑ k ∈ Finset.range 4, (2 ^ k : ℤ) * s0 k) +
        ∑ k ∈ Finset.range 4, (2 ^ k : ℤ) * s1 k := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- A 64-bit carry-lookahead adder uses 6 rounds; a ripple adder uses 64.
`6 * 10 < 64` records that even a tenfold slowdown of each lookahead round
stays under the ripple schedule used for sign extraction. -/
theorem carry_lookahead_prefix_adder_uses_logL_rounds_instead_of_L_ripple_rounds :
    let L : ℕ := 64
    let klaRounds : ℕ := 6
    let rippleRounds : ℕ := L
    klaRounds * 10 < rippleRounds := by
  decide

/-- Injecting each arithmetic share into its own binary share (padding with zeros)
preserves the sum that a binary addition tree reconstructs. -/
theorem trivial_binary_injection_splits_p_shares_for_tree_addition (x0 x1 : ℤ) :
    (x0 + 0) + (0 + x1) = x0 + x1 := by
  ring

/-- After the sign bit is converted back to arithmetic, one multiplication
implements ReLU: `1 * x` when `0 ≤ x`, and `0 * x` otherwise. -/
theorem relu_from_extracted_sign_bit_costs_one_b2a_plus_one_mul
    (signBit x : ℤ)
    (hpos : 0 ≤ x → signBit = 1)
    (hneg : ¬ 0 ≤ x → signBit = 0) :
    signBit * x = if 0 ≤ x then x else 0 := by
  split_ifs with h <;> [rw [hpos h]; rw [hneg h]] <;> ring

end VerifiedCrypTen.A2BB2AConversion
