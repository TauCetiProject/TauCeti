/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SetFamily.VCDimSet
public import TauCeti.Statistics.Learning.Online.LittlestoneDim

/-!
# The VC dimension and the Littlestone dimension

The VC dimension of a class `H : Set (X → Bool)` of classifiers is `Set.vcDimSet` of the family
of the sets `{x | h x = true}` for `h ∈ H`. It is the supremum of the depths of shattered mistake
trees that carry just one instance per level. A nonempty shattered set `{x₀, ..., x_{d-1}}`
gives such a tree of depth `d` with instance `x_i` at level `i`. Conversely, the instances on
different levels of a shattered tree of this form are distinct and form a shattered set.

Allowing the instances to depend on earlier answers gives the Littlestone dimension, so it
is at least the VC dimension. The thresholds of
`TauCeti.Statistics.Learning.Online.Thresholds` show that the gap can be infinite.

## Main statements

* `Set.natCast_lt_vcDimSet_iff_exists_isShatteredTree_constant_on_levels`: the VC dimension
  exceeds `n` exactly when a tree constant on levels is shattered at depth `n + 1`.
* `Set.vcDimSet_eq_iSup_isShatteredTree_constant_on_levels`: the VC dimension as a supremum
  of depths.
* `Set.vcDimSet_le_littlestoneDim`: the VC dimension of a class is at most its Littlestone
  dimension.

## References

* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*, Cambridge University Press (2014), Theorem 21.9.
* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd ed., MIT
  Press (2018), Theorem 8.2.
-/

public section

namespace Set

variable {X : Type*}

/-- A shattered tree with just one instance per level below `d` witnesses a lower bound of
`d` on the VC dimension of the class. -/
theorem IsShatteredTree.le_vcDimSet_of_constant_on_levels {H : Set (X → Bool)} {d : ℕ}
    {t : List Bool → X} (ht : H.IsShatteredTree d t)
    (heq : ∀ l r : List Bool, l.length < d → l.length = r.length → t l = t r) :
    (d : ℕ∞) ≤ ((fun h : X → Bool ↦ {x | h x = true}) '' H).vcDimSet := by
  classical
  obtain ⟨-, x, hx⟩ := exists_isShatteredTree_constant_on_levels_iff.1 ⟨t, ht, heq⟩
  -- Every Boolean function on the levels factors through x, so the instances are distinct.
  have hinj : x.Injective := by
    refine Function.surjective_comp_right_iff_injective (γ := Bool) |>.1 fun y ↦ ?_
    obtain ⟨h, -, hy⟩ := hx y
    exact ⟨h, funext hy⟩
  have hcard : (Finset.univ.image x).card = d := by
    simp [Finset.card_image_of_injective _ hinj]
  refine (congrArg Nat.cast hcard.symm).trans_le (card_le_vcDimSet fun u _ ↦ ?_)
  obtain ⟨h, hh, hy⟩ := hx fun i ↦ decide (x i ∈ u)
  exact ⟨_, mem_image_of_mem _ hh, by simp [hy]⟩

/-- The VC dimension of a class exceeds `n` exactly when it shatters a tree of depth `n + 1`
with the same instance at all nodes on each level below `n + 1`. -/
theorem natCast_lt_vcDimSet_iff_exists_isShatteredTree_constant_on_levels
    {H : Set (X → Bool)} {n : ℕ} :
    (n : ℕ∞) < ((fun h : X → Bool ↦ {x | h x = true}) '' H).vcDimSet ↔
      ∃ t, H.IsShatteredTree (n + 1) t ∧
        ∀ l r : List Bool, l.length < n + 1 → l.length = r.length → t l = t r := by
  classical
  refine ⟨fun hn ↦ ?_, fun ⟨_, ht, heq⟩ ↦
    (Nat.cast_lt.2 n.lt_succ_self).trans_le (ht.le_vcDimSet_of_constant_on_levels heq)⟩
  obtain ⟨s, hcard, hs⟩ := natCast_lt_vcDimSet_iff.1 hn
  -- Enumerate s by levels. Choose a classifier whose trace on s consists exactly of
  -- the points at levels where y is true.
  let e := (Finset.equivFinOfCardEq hcard).symm
  let x : Fin (n + 1) → X := fun i ↦ e i
  have hx : x.Injective := Subtype.val_injective.comp e.injective
  refine exists_isShatteredTree_constant_on_levels_iff.2 ⟨⟨x 0⟩, x, fun y ↦ ?_⟩
  have hsub : (Finset.univ.filter fun i ↦ y i = true).image x ⊆ s :=
    Finset.image_subset_iff.2 fun i _ ↦ (e i).property
  obtain ⟨A, hA, hu⟩ := hs _ hsub
  obtain ⟨h, hh, rfl⟩ := (mem_image _ _ _).1 hA
  refine ⟨h, hh, fun i ↦ Bool.eq_iff_iff.2 ?_⟩
  simpa only [mem_ofPred_eq, hx.mem_finset_image, Finset.mem_filter, Finset.mem_univ, true_and]
    using hu (x i) (e i).property

/-- The VC dimension is the supremum of the depths of the shattered mistake trees whose
instances depend only on the level. This also holds on the empty type, where no tree exists. -/
theorem vcDimSet_eq_iSup_isShatteredTree_constant_on_levels (H : Set (X → Bool)) :
    ((fun h : X → Bool ↦ {x | h x = true}) '' H).vcDimSet =
      ⨆ (d : ℕ) (_ : ∃ t, H.IsShatteredTree d t ∧
        ∀ l r : List Bool, l.length < d → l.length = r.length → t l = t r), (d : ℕ∞) := by
  refine le_antisymm (ENat.forall_natCast_le_iff_le.1 fun d hd ↦ ?_)
    (iSup₂_le fun _ ⟨_, ht, heq⟩ ↦ ht.le_vcDimSet_of_constant_on_levels heq)
  cases d with
  | zero => simp
  | succ n =>
    have ht := natCast_lt_vcDimSet_iff_exists_isShatteredTree_constant_on_levels.1
      ((Nat.cast_lt.2 n.lt_succ_self).trans_le hd)
    exact le_iSup_of_le (n + 1) (le_iSup_of_le ht le_rfl)

/-- The VC dimension of a class, that of the family of the sets on which its members are `true`,
is at most its Littlestone dimension. -/
theorem vcDimSet_le_littlestoneDim (H : Set (X → Bool)) :
    ((fun h : X → Bool ↦ {x | h x = true}) '' H).vcDimSet ≤ H.littlestoneDim := by
  rw [vcDimSet_eq_iSup_isShatteredTree_constant_on_levels]
  exact iSup₂_le fun _ ⟨_, ht, _⟩ ↦ ht.le_littlestoneDim

end Set
