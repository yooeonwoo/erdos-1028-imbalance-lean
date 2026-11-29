module

public import Erdos1028Imbalance.Exponential
public import Erdos1028Imbalance.Cuts

@[expose] public section
namespace Erdos1028

open Finset Signs Real

private def weight (X : Finset ℕ) (e : ℕ × ℕ) : ℝ :=
  if e.1 ∈ X ∧ e.2 ∈ X ∧ e.1 < e.2 then 1 else 0

private def coloring (S : Finset (ℕ × ℕ)) (x y : ℕ) : ℤ :=
  if (x,y) ∈ S then 1 else -1

private lemma walk_edges {X V : Finset ℕ} (hX : X ⊆ V) (S : Finset (ℕ × ℕ)) :
    walk (V ×ˢ V) (weight X) S = block (coloring S) X X := by
  unfold walk block
  rw [sum_product, sum_comm]
  have hr (x y : ℕ) : (if (x,y) ∈ S then weight X (x,y) else -weight X (x,y)) =
      if y ∈ X then if x ∈ X then if x < y then (coloring S x y : ℝ) else 0 else 0 else 0 := by
    by_cases hx : x ∈ X <;> by_cases hy : y ∈ X <;> by_cases hl : x < y <;>
      by_cases hs : (x,y) ∈ S <;> simp [weight, coloring, *]
  simp_rw [hr]
  simp only [← ite_sum_zero, ← sum_filter]
  have he : V.filter (· ∈ X) = X := by ext; simp; exact fun h => hX h
  rw [he]

/-- Minimize the sum of both exponential tails over every vertex subset. -/
private lemma good_coloring (V : Finset ℕ) (hn : 2 ≤ V.card) :
    ∃ S : Finset (ℕ × ℕ), ∀ X ⊆ V,
      (imbalance (coloring S) X : ℝ) ≤ 2 * V.card * sqrt V.card := by
  let E := V ×ˢ V
  let n : ℝ := V.card
  let t := (sqrt n)⁻¹
  let z (X : Finset ℕ) (S : Finset (ℕ × ℕ)) := walk E (weight X) S
  let cost (X : Finset ℕ) (S : Finset (ℕ × ℕ)) := exp (t*z X S) + exp ((-t)*z X S)
  have hn' : 2 ≤ n := by dsimp [n]; exact_mod_cast hn
  have hn0 : 0 < n := by linarith
  have hs := sqrt_pos.2 hn0
  have hsq := sq_sqrt hn0.le
  have ht : 0 < t := inv_pos.mpr hs
  have hc : (E.card : ℝ) * (t^2/2) = n/2 := by
    simp only [E, card_product, Nat.cast_mul, t, inv_pow, hsq]
    change n*n*(n⁻¹/2) = n/2
    field_simp
  have he (X : Finset ℕ) (u : ℝ) := exponential (weight X)
    (fun e => by unfold weight; split <;> simp) u E
  have hcost (X : Finset ℕ) : mean E (cost X) ≤ 2*exp (n/2) := by
    unfold cost
    rw [mean_add]
    have hp := he X t
    have hm := he X (-t)
    rw [hc] at hp
    rw [neg_sq, hc] at hm
    dsimp [z]
    linarith
  obtain ⟨S, _, hS⟩ := exists_le_mean E (fun S => ∑ X ∈ V.powerset, cost X S)
  rw [mean_sum] at hS
  have htotal : ∑ X ∈ V.powerset, cost X S ≤ exp (2*n) := calc
    _ ≤ ∑ X ∈ V.powerset, 2*exp (n/2) := hS.trans (sum_le_sum (fun X _ => hcost X))
    _ = (2:ℝ)^V.card * 2 * exp (n/2) := by simp [card_powerset, mul_assoc]
    _ ≤ exp 1 ^ V.card * exp 1 * exp (n/2) := by
      have htwo : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
      gcongr
    _ = exp (n+1+n/2) := by rw [← exp_nat_mul, ← exp_add, ← exp_add]; simp [n]
    _ ≤ _ := exp_le_exp.mpr (by linarith)
  refine ⟨S, fun X hX => ?_⟩
  have hsingle := single_le_sum (f := fun X => cost X S)
    (fun X _ => add_nonneg (exp_pos _).le (exp_pos _).le) (mem_powerset.mpr hX)
  have hu := hsingle.trans htotal
  have hp : t*z X S ≤ 2*n := exp_le_exp.mp (le_trans (le_add_of_nonneg_right (exp_pos _).le) hu)
  have hm : (-t)*z X S ≤ 2*n := exp_le_exp.mp (le_trans (le_add_of_nonneg_left (exp_pos _).le) hu)
  have ht' : t * (2*n*sqrt n) = 2*n := by dsimp [t]; field_simp
  rw [imbalance_real, ← walk_edges hX]
  change |z X S| ≤ 2*n*sqrt n
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left (a := t) _ ht
    rw [mul_neg, ht']
    linarith
  · apply le_of_mul_le_mul_left (a := t) _ ht
    rwa [ht']

lemma upper_numeric {n : ℕ} (hn : 2 ≤ n) :
    (H n : ℝ) ≤ 2 * n * sqrt n := by
  let V := Icc 1 n
  have hcard : V.card = n := by simp [V, Nat.card_Icc]
  obtain ⟨S, hS⟩ := good_coloring V (hcard ▸ hn)
  let T := 2 * (n:ℝ) * sqrt n
  have h : H n ≤ ⌊T⌋₊ := by
    apply Nat.sInf_le
    refine ⟨coloring S, fun x y => ?_, fun X hx => ?_⟩
    · unfold coloring
      split <;> simp
    · have hr := hS X hx
      rw [hcard] at hr
      have hpos : 0 ≤ imbalance (coloring S) X := abs_nonneg _
      have hnat : (imbalance (coloring S) X).toNat ≤ ⌊T⌋₊ := by
        apply Nat.le_floor
        have hid : (((imbalance (coloring S) X).toNat : ℤ) : ℝ) = (imbalance (coloring S) X : ℝ) := by rw [Int.toNat_of_nonneg hpos]
        rw [Int.cast_natCast] at hid
        rwa [hid]
      omega
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity : 0 ≤ 2 * (n:ℝ) * sqrt n))

end Erdos1028
