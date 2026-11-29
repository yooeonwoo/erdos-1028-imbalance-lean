module

public import Erdos1028Imbalance.Moments
public import Erdos1028Imbalance.Cuts

@[expose] public section
namespace Erdos1028

open Finset Signs Real

private lemma attained (n : ℕ) : ∃ f : ℕ → ℕ → ℤ, (∀ x y, f x y = 1 ∨ f x y = -1) ∧
    ∀ X ⊆ Icc 1 n, imbalance f X ≤ (H n : ℤ) := by
  apply Nat.sInf_mem (s := {m : ℕ | ∃ f : ℕ → ℕ → ℤ, (∀ x y, f x y = 1 ∨ f x y = -1) ∧
    ∀ X ⊆ Icc 1 n, imbalance f X ≤ (m : ℤ)})
  let V := Icc 1 n
  let f := fun (_ _ : ℕ) => (1:ℤ)
  refine ⟨V.powerset.sup (fun X => (imbalance f X).toNat), f, fun _ _ => Or.inl rfl, ?_⟩
  intro X hx
  have h := le_sup (f := fun X => (imbalance f X).toNat) (mem_powerset.mpr hx)
  change imbalance f X ≤ ((V.powerset.sup (fun X => (imbalance f X).toNat) : ℕ) : ℤ)
  exact (Int.self_le_toNat _).trans (Int.ofNat_le.mpr h)

/-- Average the signed column discrepancies over row signs on the first half of the vertices. -/
lemma lower_numeric {n : ℕ} (hn : 2 ≤ n) :
    (n:ℝ)*sqrt n ≤ 576 * H n := by
  let m := n/2
  let V := Icc 1 n
  let A := Icc 1 m
  let B := Icc (m+1) n
  have ha : A ⊆ V := by intro x hx; simp [A, V] at *; omega
  have hb : B ⊆ V := by intro y hy; simp [B, V] at *; omega
  have ho : ∀ x ∈ A, ∀ y ∈ B, x < y := by
    intro x hx y hy
    simp [A, B] at *
    omega
  have hac : A.card = m := by simp [A, Nat.card_Icc]
  have hbc : m ≤ B.card := by simp only [B, Nat.card_Icc]; dsimp [m]; omega
  obtain ⟨f, hf, hm⟩ := attained n
  let z (y : ℕ) (S : Finset ℕ) := walk A (fun x => (f x y : ℝ)) S
  have hs (y : ℕ) : sqrt m ≤ 8 * mean A (fun S => |z y S|) := by
    rw [← hac]
    apply sqrt_le_mean_abs
    intro x
    rcases hf x y with h | h <;> simp [h]
  have hsum := sum_le_sum (s := B) (fun y _ => hs y)
  simp only [sum_const, nsmul_eq_mul, ← mul_sum, ← mean_sum] at hsum
  have hcut := mean_mono A (k := fun _ => (12:ℝ)*H n)
    (fun S _ => signed_columns hm ha hb ho S)
  rw [mean_const] at hcut
  have hm1 : (m:ℝ) * sqrt m ≤ B.card * sqrt m :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hbc) (sqrt_nonneg _)
  have hmb : (m:ℝ)*sqrt m ≤ 96 * H n := by
    change mean A (fun S => ∑ y ∈ B, |z y S|) ≤ _ at hcut
    linarith
  have hnm : n ≤ 3*m := by dsimp [m]; omega
  have hnr : (n:ℝ) ≤ 3*(m:ℝ) := by exact_mod_cast hnm
  have hsq : sqrt n ≤ 2*sqrt m := by
    nlinarith [sq_sqrt (Nat.cast_nonneg n), sq_sqrt (Nat.cast_nonneg m), sqrt_nonneg m,
      sqrt_nonneg n, Nat.cast_nonneg (α := ℝ) m]
  have hprod := mul_le_mul hnr hsq (sqrt_nonneg _) (by positivity)
  linarith

end Erdos1028
