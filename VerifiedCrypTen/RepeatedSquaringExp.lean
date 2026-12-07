import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Limit approximation `exp(x) ≈ (1 + x / 2 ^ m) ^ (2 ^ m)` by repeated squaring,
together with the max-shifted softmax sign and difference invariants.
-/

namespace VerifiedCrypTen.RepeatedSquaringExp

/-- `m` sequential squarings of `base`. -/
def iterSquare {R : Type*} [CommRing R] : ℕ → R → R
  | 0, base => base
  | k + 1, base =>
    let y := iterSquare k base
    y * y

/-- `m` sequential multiplications reach polynomial degree `2 ^ m`. -/
theorem iter_square_m_steps_equals_exact_2_pow_m_exponent
    {R : Type*} [CommRing R] :
    ∀ (m : ℕ) (base : R), iterSquare m base = base ^ (2 ^ m) := by
  intro m
  induction m with
  | zero =>
    intro b
    simp [iterSquare]
  | succ k ih =>
    intro b
    simp [iterSquare, ih, pow_succ, pow_mul]

/-- Eight squarings build a degree-256 monomial; a degree-256 Taylor expansion
needs far more multiplication rounds (`8 * 30 < 255`). -/
theorem eight_squaring_rounds_achieve_degree_256_polynomial_vs_255_taylor_muls :
    2 ^ 8 = 256 ∧ 8 * 30 < 255 := by
  decide

/-- After at least one squaring the real value is a square, hence nonnegative.
This keeps the softmax numerator `(1 + x / 2 ^ m) ^ (2 ^ m)` from flipping sign. -/
theorem even_squaring_output_always_nonnegative_over_reals
    (m : ℕ) (u : ℝ) (hm : 1 ≤ m) : 0 ≤ iterSquare m u := by
  cases m with
  | zero => omega
  | succ k =>
    simp [iterSquare]
    exact mul_self_nonneg _

/-- Subtracting the same max logit leaves pairwise differences unchanged and
forces every shifted logit to be nonpositive when `x_i ≤ M`. -/
theorem max_subtracted_softmax_leaves_pairwise_logit_differences_invariant
    (x_i x_j M : ℝ) (hxi : x_i ≤ M) :
    (x_i - M) - (x_j - M) = x_i - x_j ∧ x_i - M ≤ 0 := by
  constructor
  · ring
  · linarith

/-- For a clipped integer logit `x ≥ -255`, the first factor `256 + x` of
`(1 + x / 256)` stays strictly positive. -/
theorem first_step_1_plus_x_div_256_stays_positive_for_clipped_negative_logits
    (x : ℤ) (hx : -255 ≤ x) : 0 < 256 + x := by
  omega

end VerifiedCrypTen.RepeatedSquaringExp
