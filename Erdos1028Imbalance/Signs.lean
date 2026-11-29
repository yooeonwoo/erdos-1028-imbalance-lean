module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Tactic

@[expose] public section
namespace Erdos1028
namespace Signs

open Finset
variable {α : Type*}

noncomputable def mean (A : Finset α) (h : Finset α → ℝ) : ℝ :=
  (∑ S ∈ A.powerset, h S) / 2 ^ A.card

noncomputable def walk [DecidableEq α] (A : Finset α) (c : α → ℝ) (S : Finset α) : ℝ :=
  ∑ x ∈ A, if x ∈ S then c x else -c x

lemma mean_const (A : Finset α) (v : ℝ) : mean A (fun _ => v) = v := by
  simp [mean, card_powerset, mul_div_cancel_left₀]

lemma mean_add (A : Finset α) (h k : Finset α → ℝ) :
    mean A (fun S => h S + k S) = mean A h + mean A k := by
  simp [mean, sum_add_distrib, add_div]

lemma mean_scale (A : Finset α) (v : ℝ) (h : Finset α → ℝ) :
    mean A (fun S => v * h S) = v * mean A h := by
  simp [mean, ← mul_sum, mul_div_assoc]

lemma mean_sum {β : Type*} (A : Finset α) (B : Finset β) (h : β → Finset α → ℝ) :
    mean A (fun S => ∑ y ∈ B, h y S) = ∑ y ∈ B, mean A (h y) := by
  unfold mean
  rw [sum_comm, sum_div]

lemma mean_mono (A : Finset α) {h k : Finset α → ℝ}
    (hk : ∀ S ∈ A.powerset, h S ≤ k S) : mean A h ≤ mean A k := by
  exact div_le_div_of_nonneg_right (sum_le_sum hk) (by positivity)

lemma exists_le_mean (A : Finset α) (h : Finset α → ℝ) :
    ∃ S ∈ A.powerset, h S ≤ mean A h := by
  by_contra! hn
  have he := sum_lt_sum_of_nonempty (powerset_nonempty A) hn
  have hpos : (0 : ℝ) < 2 ^ A.card := by positivity
  have hle := (div_lt_div_iff_of_pos_right hpos).2 he
  change mean A (fun _ => mean A h) < mean A h at hle
  simp [mean_const] at hle

lemma exists_mean_le (A : Finset α) (h : Finset α → ℝ) :
    ∃ S ∈ A.powerset, mean A h ≤ h S := by
  by_contra! hn
  have he := sum_lt_sum_of_nonempty (powerset_nonempty A) hn
  have hpos : (0 : ℝ) < 2 ^ A.card := by positivity
  have hle := (div_lt_div_iff_of_pos_right hpos).2 he
  change mean A h < mean A (fun _ => mean A h) at hle
  simp [mean_const] at hle

/-- Split the uniform average according to the sign at a newly inserted coordinate. -/
lemma step [DecidableEq α] {a : α} {A : Finset α} (ha : a ∉ A) (c : α → ℝ) (h : ℝ → ℝ) :
    mean (insert a A) (fun S => h (walk (insert a A) c S)) =
      mean A (fun S => (h (walk A c S - c a) + h (walk A c S + c a)) / 2) := by
  unfold mean
  rw [sum_powerset_insert ha, card_insert_of_notMem ha, pow_succ, ← sum_add_distrib,
    ← sum_div, div_div, mul_comm (2 ^ A.card) 2]
  congr 1
  apply sum_congr rfl
  intro S hS
  have haS : a ∉ S := fun h => ha (mem_powerset.mp hS h)
  have hi : walk A c (insert a S) = walk A c S := by
    apply sum_congr rfl
    intro x hx
    simp [mem_insert, ne_of_mem_of_not_mem hx ha]
  have hw (T : Finset α) : walk (insert a A) c T = (if a ∈ T then c a else -c a) + walk A c T :=
    sum_insert ha
  simp only [hw, haS, ite_false, mem_insert_self, ite_true, hi, sub_eq_add_neg]
  rw [add_comm (-c a), add_comm (c a)]

end Signs
end Erdos1028
