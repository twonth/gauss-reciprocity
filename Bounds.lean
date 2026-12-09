import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.Basic

/-!
# Bounds

Part of the formalization of *Gauss's first proof of Quadratic Reciprocity,
remastered* by David B. Leep and Paul Pollack (paper/gauss-reciprocity.pdf).

Section 3, Lemma 3: the three estimates proving |k| < P.
-/

namespace Gauss

/-- If the initial root is rejected, a factor of the radicand divides it.
The other factor is strictly smaller than the induction prime. -/
theorem rejected_bound {x P d e : ℤ} (hx : 0 < x) (hd : 0 < d)
    (hdiv : d ∣ x) (he : e < P) (hP : 0 < P) : d * e < x * P := by
  have hdx := Int.le_of_dvd hx hdiv
  calc d * e < d * P := mul_lt_mul_of_pos_left he hd
       _ ≤ x * P := mul_le_mul_of_nonneg_right hdx hP.le

/-- The three estimates for the smaller parameter used in the induction. -/
theorem quotient_bounds {x₀ P A k : ℤ} (hx : 0 < x₀) (hP : x₀ < P)
    (cases :
      (4 * P * k = x₀^2 - A ∧ |A| < P^2) ∨
      (P * k = (x₀-P)^2 - A ∧ |A| < x₀*P) ∨
      (4 * P * k = (x₀-2*P)^2 - A ∧ |A| < x₀*P)) :
    |k| < P := by
  have hp : 0 < P := hx.trans hP
  have square : x₀^2 < P^2 := by nlinarith [mul_pos (sub_pos.mpr hP) (show 0 < P+x₀ by omega)]
  have margin : 0 < x₀ * (P-x₀) := mul_pos hx (sub_pos.mpr hP)
  rw [abs_lt]
  rcases cases with ⟨eq, bound⟩ | ⟨eq, bound⟩ | ⟨eq, bound⟩
  all_goals
    rw [abs_lt] at bound
    constructor
    · by_contra! h
      have := mul_le_mul_of_nonneg_left h hp.le
      nlinarith [sq_nonneg (x₀-P), sq_nonneg (x₀-2*P), sq_nonneg P]
    · by_contra! h
      have := mul_le_mul_of_nonneg_left h hp.le
      nlinarith [sq_nonneg (x₀-P), sq_nonneg (x₀-2*P), sq_nonneg P,
        mul_pos hp hx, mul_pos hp (sub_pos.mpr hP)]

end Gauss
