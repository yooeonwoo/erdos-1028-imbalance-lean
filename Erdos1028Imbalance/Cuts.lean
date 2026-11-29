module

public import Erdos1028Imbalance.Defs
public import Erdos1028Imbalance.Signs

@[expose] public section
namespace Erdos1028

open Finset Signs

noncomputable def block (f : ℕ → ℕ → ℤ) (U W : Finset ℕ) : ℝ :=
  ∑ y ∈ W, ∑ x ∈ U, if x < y then (f x y : ℝ) else 0

lemma imbalance_real (f : ℕ → ℕ → ℤ) (X : Finset ℕ) :
    (imbalance f X : ℝ) = |block f X X| := by
  simp only [imbalance, Int.cast_abs, Int.cast_sum, block]
  rw [sum_comm]
  simp [sum_filter]

/-- A rectangle is the difference between the triangle sum of the union and the two internal sums. -/
lemma cut_bound {V : Finset ℕ} {f : ℕ → ℕ → ℤ} {M : ℕ}
    (hm : ∀ X ⊆ V, imbalance f X ≤ (M : ℤ))
    {U W : Finset ℕ} (hu : U ⊆ V) (hw : W ⊆ V)
    (ho : ∀ x ∈ U, ∀ y ∈ W, x < y) :
    |∑ y ∈ W, ∑ x ∈ U, (f x y : ℝ)| ≤ 3*M := by
  have hd : Disjoint U W := disjoint_left.mpr (fun x hx hy => (ho x hx x hy).false)
  have he : block f U W = ∑ y ∈ W, ∑ x ∈ U, (f x y : ℝ) := by
    unfold block
    exact sum_congr rfl (fun y hy => sum_congr rfl (fun x hx => ite_eq_left (ho x hx y hy)))
  have hz : block f W U = 0 := by
    unfold block
    exact sum_eq_zero (fun x hx => sum_eq_zero (fun y hy => ite_eq_right (ho x hx y hy).not_gt))
  have hsplit : block f (U ∪ W) (U ∪ W) = block f U U + block f W U +
      (block f U W + block f W W) := by
    simp only [block, sum_union hd, sum_add_distrib]
  have h (X : Finset ℕ) (hx : X ⊆ V) : |block f X X| ≤ M := by
    rw [← imbalance_real]
    exact_mod_cast hm X hx
  have h1 := abs_le.mp (h U hu)
  have h2 := abs_le.mp (h W hw)
  have h3 := abs_le.mp (h _ (union_subset hu hw))
  rw [hsplit, hz, he] at h3
  apply abs_le.mpr
  constructor <;> linarith

lemma signed_columns {V A B : Finset ℕ} {f : ℕ → ℕ → ℤ} {M : ℕ}
    (hm : ∀ X ⊆ V, imbalance f X ≤ (M : ℤ)) (ha : A ⊆ V) (hb : B ⊆ V)
    (ho : ∀ x ∈ A, ∀ y ∈ B, x < y) (S : Finset ℕ) :
    ∑ y ∈ B, |walk A (fun x => (f x y : ℝ)) S| ≤ 12*M := by
  let z (y : ℕ) := walk A (fun x => (f x y : ℝ)) S
  have bound (W : Finset ℕ) (hw : W ⊆ B) : |∑ y ∈ W, z y| ≤ 6*M := by
    have cut (U : Finset ℕ) (hu : U ⊆ A) :=
      abs_le.mp (cut_bound hm (hu.trans ha) (hw.trans hb)
        (fun x hx y hy => ho x (hu hx) y (hw hy)))
    have h1 := cut (A.filter (· ∈ S)) (filter_subset ..)
    have h2 := cut (A.filter (· ∉ S)) (filter_subset ..)
    simp only [z, walk, sum_ite, sum_neg_distrib, sum_add_distrib]
    apply abs_le.mpr
    constructor <;> linarith
  have h1 := abs_le.mp (bound (B.filter (fun y => 0 ≤ z y)) (filter_subset ..))
  have h2 := abs_le.mp (bound (B.filter (fun y => ¬ 0 ≤ z y)) (filter_subset ..))
  change ∑ y ∈ B, |z y| ≤ _
  have hsign (y : ℕ) : |z y| = if 0 ≤ z y then z y else -z y := by
    split <;> rename_i h
    · exact abs_of_nonneg h
    · exact abs_of_neg (lt_of_not_ge h)
  simp only [hsign, sum_ite, sum_neg_distrib]
  linarith

end Erdos1028
