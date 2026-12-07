import Mathlib.Tactic.Linarith

/-!
Exact `P`-party wrap-count-corrected fixed-point truncation.

In additive secret sharing over `2 ^ L = Q * S` with scale `S = 2 ^ f` and
`Q = 2 ^ (L - f)`, the integer sum of the shares decomposes as
`rawSum = theta * (Q * S) + xMod`. Dividing by the scale and subtracting
`theta * Q` recovers the truncation of the ring representative.
-/

namespace VerifiedCrypTen.WrapCorrectedTruncation

/-- Dividing the integer sum by the scale and accounting for the modular wrap
count `theta` recovers division of the ring representative by the scale. -/
theorem wrap_corrected_division_recovers_exact_ring_truncated_value
    (rawSum Q S : ℕ) (hQ : 0 < Q) (hS : 0 < S) :
    let M := Q * S
    let theta := rawSum / M
    let xMod := rawSum % M
    rawSum / S = theta * Q + xMod / S := by
  intro M theta xMod
  have _hM : 0 < M := Nat.mul_pos hQ hS
  have hdecomp : rawSum = xMod + S * (theta * Q) := by
    dsimp [theta, xMod, M]
    have h1 := Nat.div_add_mod rawSum (Q * S)
    have hmul :
        (Q * S) * (rawSum / (Q * S)) = S * ((rawSum / (Q * S)) * Q) := by
      nth_rw 1 [Nat.mul_comm Q S]
      rw [Nat.mul_assoc, Nat.mul_comm Q (rawSum / (Q * S))]
    calc
      rawSum = (Q * S) * (rawSum / (Q * S)) + rawSum % (Q * S) := h1.symm
      _ = rawSum % (Q * S) + (Q * S) * (rawSum / (Q * S)) := Nat.add_comm _ _
      _ = rawSum % (Q * S) + S * ((rawSum / (Q * S)) * Q) := by rw [hmul]
  rw [hdecomp, Nat.add_mul_div_left _ _ hS, Nat.add_comm]

/-- Subtracting `theta * Q` from `rawSum / S` cancels the MSB wrap term. -/
theorem subtracting_wrap_shift_eliminates_msb_corruption_identically
    (rawSum Q S : ℕ) (hQ : 0 < Q) (hS : 0 < S) :
    let M := Q * S
    let theta := rawSum / M
    let xMod := rawSum % M
    (rawSum / S) - theta * Q = xMod / S := by
  intro M theta xMod
  have h :=
    wrap_corrected_division_recovers_exact_ring_truncated_value rawSum Q S hQ hS
  dsimp [M, theta, xMod] at h ⊢
  rw [h, Nat.add_sub_cancel_left]

/-- Each of `P` shares lies in `0, …, M - 1`, so the wrap count is in `0, …, P - 1`. -/
theorem p_party_wrap_count_bounded_strictly_below_P
    (rawSum P M : ℕ) (hSum : rawSum < P * M) (hM : 0 < M) :
    rawSum / M < P := by
  have _hM : 0 < M := hM
  exact Nat.div_lt_of_lt_mul (by linarith [mul_comm P M])

/-- Summing per-party floors differs from the floor of the sum by at most one carry. -/
theorem local_per_party_floor_sum_differs_from_rawSum_div_by_at_most_P_minus_1_carries
    (x0 x1 S : ℕ) (hS : 0 < S) :
    (x0 / S + x1 / S) ≤ (x0 + x1) / S ∧
      (x0 + x1) / S ≤ (x0 / S + x1 / S) + 1 := by
  have h0 := Nat.div_add_mod x0 S
  have h1 := Nat.div_add_mod x1 S
  have hsum :
      x0 + x1 = (x0 % S + x1 % S) + S * (x0 / S + x1 / S) := by
    calc
      x0 + x1
          = (S * (x0 / S) + x0 % S) + x1 := by nth_rw 1 [← h0]
      _ = (S * (x0 / S) + x0 % S) + (S * (x1 / S) + x1 % S) := by nth_rw 1 [← h1]
      _ = (x0 % S + x1 % S) + (S * (x0 / S) + S * (x1 / S)) := by omega
      _ = (x0 % S + x1 % S) + S * (x0 / S + x1 / S) := by rw [← Nat.mul_add]
  have hdiv :
      (x0 + x1) / S = (x0 % S + x1 % S) / S + (x0 / S + x1 / S) := by
    rw [hsum, Nat.add_mul_div_left _ _ hS]
  have hlt : x0 % S + x1 % S < S * 2 := by
    have hm0 := Nat.mod_lt x0 hS
    have hm1 := Nat.mod_lt x1 hS
    have h := Nat.add_lt_add hm0 hm1
    have hSS : S + S = S * 2 := by rw [Nat.mul_comm, Nat.two_mul]
    omega
  have hcarry : (x0 % S + x1 % S) / S ≤ 1 :=
    Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt)
  have hleft :
      x0 / S + x1 / S ≤ (x0 % S + x1 % S) / S + (x0 / S + x1 / S) :=
    Nat.le_add_left _ _
  have hright :
      (x0 % S + x1 % S) / S + (x0 / S + x1 / S) ≤ (x0 / S + x1 / S) + 1 := by
    have hstep := Nat.add_le_add_right hcarry (x0 / S + x1 / S)
    simpa [Nat.add_comm] using hstep
  rw [hdiv]
  exact ⟨hleft, hright⟩

/-- Standard CrypTen parameters: a 64-bit ring with a 16-bit fixed-point scale. -/
theorem concrete_64bit_ring_16bit_scale_parameters :
    (2 ^ 48) * (2 ^ 16) = 2 ^ 64 := by
  decide

end VerifiedCrypTen.WrapCorrectedTruncation
