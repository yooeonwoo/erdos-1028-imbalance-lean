module

public import Erdos1028Imbalance.Lower
public import Erdos1028Imbalance.Upper

@[expose] public section
open Filter Asymptotics
namespace Erdos1028

private lemma three_halves (n : ℕ) :
    (n : ℝ) ^ (3 / 2 : ℝ) = n * Real.sqrt n := by
  rw [show (3/2:ℝ) = 1+1/2 by norm_num, Real.rpow_add' (Nat.cast_nonneg _) (by norm_num),
    Real.rpow_one, Real.sqrt_eq_rpow]

theorem erdos_1028.variants.upper_bound :
    (fun n => (H n : ℝ)) ≪ (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  refine isBigO_iff.mpr ⟨2, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (H n)), three_halves,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg _))]
  simpa only [mul_assoc] using upper_numeric hn

theorem erdos_1028.variants.erdos_spencer :
    (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) ≪ (fun n => (H n : ℝ)) := by
  refine isBigO_iff.mpr ⟨576, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (H n)), three_halves,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg _))]
  exact lower_numeric hn

theorem erdos_1028.variants.lower_bound :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) / 4 ≤ (H n : ℝ) := by
  filter_upwards [eventually_ge_atTop 20736] with n hn
  have hs : (144:ℝ) ≤ Real.sqrt n := (Real.le_sqrt (by norm_num) (by positivity)).2 (by
    norm_num
    exact_mod_cast hn)
  have h := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n)
  linarith [lower_numeric (show 2 ≤ n by omega)]

theorem erdos_1028 :
    (fun n => (H n : ℝ)) =Θ[atTop]
      fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) := by
  exact ⟨erdos_1028.variants.upper_bound, erdos_1028.variants.erdos_spencer⟩

end Erdos1028
