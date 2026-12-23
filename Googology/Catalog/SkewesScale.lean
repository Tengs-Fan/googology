import Googology.Catalog.ArrowScale
import Googology.Catalog.Skewes

/-!
# Skewes's number on the scale of towers

The decimal form of Skewes's bound is a tower of tens. The edge here places it on the tower of threes.
-/

namespace Googology

open ArrowBases

/-! ## A tower of tens below a value of tetration -/

/-- Three tens on top of an exponent stay below three more floors of a tower of threes, when the
tower is more than three times the exponent. The factor of three pays for base ten. -/
private theorem three_tens_lt {e w : ℕ} (he : e ≠ 0) (h : 3 * e + 1 ≤ arrow3 2 w) :
    10 ^ (10 ^ (10 ^ e)) < arrow3 2 (w + 3) := by
  have step {N v : ℕ} (hN : N ≠ 0) (h : 3 * N + 1 ≤ arrow3 2 v) :
      3 * 10 ^ N + 1 ≤ arrow3 2 (v + 1) := by
    rw [arrow3_two_succ]
    exact three_mul_ten_pow_succ_le hN h
  have last := step (ten_pow_ne_zero _) (step (ten_pow_ne_zero _) (step he h))
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans_lt last

/-- The bound is 10^(10^(10^1000)), and 1000 is far below 3↑↑3 = 7625597484987. -/
@[googol_edge] theorem skewesDecimal_lt_tetr3_six : skewesDecimal < tetr3 6 :=
  Nat.cast_lt.mpr (three_tens_lt (e := 1000) (w := 3) (by decide)
    (by rw [arrow3_two_three]; decide))

end Googology
