module

public import Erdos1028Imbalance.Signs

@[expose] public section
namespace Erdos1028.Signs

open Finset
variable {α : Type*} [DecidableEq α]

/-- The second and fourth moments of a sum of independent uniform signs. -/
lemma moments (c : α → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (A : Finset α) :
    mean A (fun S => walk A c S ^ 2) = A.card ∧
    mean A (fun S => walk A c S ^ 4) = 3 * (A.card : ℝ)^2 - 2 * A.card := by
  induction A using Finset.induction_on with
  | empty => simp [mean, walk]
  | @insert a A ha ih =>
    have h2 (z : ℝ) : ((z - c a)^2 + (z + c a)^2) / 2 = z^2 + 1 := by
      rcases hc a with h | h <;> rw [h] <;> ring
    have h4 (z : ℝ) : ((z - c a)^4 + (z + c a)^4) / 2 = z^4 + 6*z^2 + 1 := by
      rcases hc a with h | h <;> rw [h] <;> ring
    constructor
    · rw [step ha c (· ^ 2)]
      simp only [h2, mean_add, mean_const, ih.1, card_insert_of_notMem ha, Nat.cast_add,
        Nat.cast_one]
    · rw [step ha c (· ^ 4)]
      simp only [h4, mean_add, mean_scale, mean_const, ih.1, ih.2, card_insert_of_notMem ha,
        Nat.cast_add, Nat.cast_one]
      ring

/-- Split at twice the root-mean-square scale to bound the second moment by the first and fourth. -/
private lemma quartic (s z : ℝ) (hs : 0 ≤ s) :
    4*s^2*z^2 ≤ z^4 + 8*s^3*|z| := by
  have hz := abs_nonneg z
  have hsq := sq_abs z
  by_cases h : |z| ≤ 2*s
  · nlinarith [mul_nonneg (mul_nonneg (sq_nonneg s) hz) (sub_nonneg.mpr h), sq_nonneg (z^2),
      congrArg (fun t : ℝ => s^2*t) hsq]
  · have hh : 4*s^2 ≤ z^2 := by
      have hh := mul_self_le_mul_self (by positivity : 0 ≤ 2*s) (le_of_not_ge h)
      nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg z), mul_nonneg (pow_nonneg hs 3) hz]

lemma sqrt_le_mean_abs (c : α → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (A : Finset α) :
    Real.sqrt A.card ≤ 8 * mean A (fun S => |walk A c S|) := by
  let s := Real.sqrt A.card
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = A.card := Real.sq_sqrt (Nat.cast_nonneg _)
  have hm := mean_mono A (fun S _ => quartic s (walk A c S) hs)
  simp only [mean_scale, mean_add, (moments c hc A).1, (moments c hc A).2] at hm
  change s ≤ _
  by_cases h : s = 0
  · rw [h]
    have hn := mean_mono A (h := fun _ => 0) (fun S _ => abs_nonneg (walk A c S))
    rw [mean_const] at hn
    linarith
  have hpos : 0 < s^3 := pow_pos (lt_of_le_of_ne hs (Ne.symm h)) _
  apply le_of_mul_le_mul_left (a := s^3) _ hpos
  rw [← hs2] at hm
  nlinarith [sq_nonneg s]

end Erdos1028.Signs
