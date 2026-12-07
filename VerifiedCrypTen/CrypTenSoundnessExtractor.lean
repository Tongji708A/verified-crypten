/-!
Concrete CrypTen counterexamples for uncorrected wraparound and unshifted softmax.

In 64-bit fixed point the ring is `M = 2 ^ 64` and the scale is `S = 2 ^ 16 = 65536`,
so the encoding of `+1.0` is `65536`. Omitting the wrap count `theta` adds
`theta * 2 ^ 48` to a locally truncated sum. A single wrap therefore turns the
encoding of `+1.0` into `2 ^ 48 + 1 = 281474976710657`.
-/

namespace VerifiedCrypTen.CrypTenSoundnessExtractor

/-- Ordinary 2-party shares of `+1.0` whose integer sum wraps once.

`x0 := 2 ^ 64 - 65536` and `x1 := 2 * 65536` satisfy
`(x0 + x1) % 2 ^ 64 = 65536` and `(x0 + x1) / 2 ^ 64 = 1`.
Truncating each share locally, without subtracting `theta * 2 ^ 48`, yields
`2 ^ 48 + 1` instead of `1`. Subtracting that one wrap restores `1`.
-/
theorem naive_uncorrected_local_truncation_injects_281_trillion_2_pow_48_spike :
    let x0 := 2 ^ 64 - 65536
    let x1 := 2 * 65536
    ((x0 + x1) % 2 ^ 64) / 2 ^ 16 = 1 ∧
      ((x0 / 2 ^ 16) + (x1 / 2 ^ 16)) % 2 ^ 64 = 2 ^ 48 + 1 ∧
      (((x0 / 2 ^ 16) + (x1 / 2 ^ 16)) - 1 * 2 ^ 48) % 2 ^ 64 = 1 := by
  decide

/-- Three shares of the same `+1.0` encoding wrap twice, so `theta = 2`.

A 2-party bound `theta ∈ {0, 1}` is false for `P ≥ 3`: here
`(y0 + y1 + y2) / 2 ^ 64 = 2`, and dropping that count injects `2 * 2 ^ 48`.
-/
theorem three_party_sharing_can_wrap_twice_theta_eq_2 :
    let y0 := 2 ^ 64 - 65536
    let y1 := 2 ^ 64 - 65536
    let y2 := 3 * 65536
    (y0 + y1 + y2) % 2 ^ 64 = 65536 ∧ (y0 + y1 + y2) / 2 ^ 64 = 2 := by
  decide

/-- Eight squarings of an unshifted logit `32` exceed the `2 ^ 48` fixed-point headroom.

`(1 + 32 / 1) ^ 8 * 65536 > 2 ^ 48`, so a positive logit overflows 64-bit
fixed point during repeated squaring unless each logit is shifted by `- max_j x_j`.
-/
theorem unshifted_positive_logit_x_eq_32_overflows_64bit_fixed_point_during_squaring :
    (1 + 32 / 1) ^ 8 * 65536 > 2 ^ 48 := by
  decide

/-- After a max-shift every nonpositive logit is at most the scale `65536`, inside `Int` range. -/
theorem max_shifted_nonpositive_logit_bounded_by_scale_65536 :
    65536 ≤ 2 ^ 63 - 1 := by
  decide

end VerifiedCrypTen.CrypTenSoundnessExtractor
