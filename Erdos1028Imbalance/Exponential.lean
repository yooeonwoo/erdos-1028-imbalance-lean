module

public import Erdos1028Imbalance.Signs

@[expose] public section
namespace Erdos1028.Signs

open Finset Real
variable {α : Type*} [DecidableEq α]

lemma exponential (c : α → ℝ) (hc : ∀ x, c x = 0 ∨ c x = 1) (t : ℝ) (A : Finset α) :
    mean A (fun S => exp (t * walk A c S)) ≤ exp (A.card * (t^2 / 2)) := by
  induction A using Finset.induction_on with
  | empty => simp [mean, walk]
  | @insert a A ha ih =>
    have hstep (z : ℝ) :
        (exp (t*(z - c a)) + exp (t*(z + c a))) / 2 =
        cosh (t * c a) * exp (t*z) := by
      rw [mul_sub, mul_add, sub_eq_add_neg, exp_add, exp_add, cosh_eq]
      ring
    have hb : cosh (t*c a) ≤ exp (t^2 / 2) := by
      rcases hc a with h | h
      · simp only [h, mul_zero, cosh_zero]
        exact one_le_exp (by positivity)
      · simpa [h] using cosh_le_exp_half_sq t
    rw [step ha c (fun z => exp (t*z))]
    simp only [hstep, mean_scale, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, exp_add]
    calc
      _ ≤ cosh (t*c a) * exp (A.card * (t^2/2)) :=
        mul_le_mul_of_nonneg_left ih (cosh_pos _).le
      _ ≤ _ := by simpa [mul_comm] using mul_le_mul_of_nonneg_right hb (exp_pos (A.card * (t^2/2))).le

end Erdos1028.Signs
