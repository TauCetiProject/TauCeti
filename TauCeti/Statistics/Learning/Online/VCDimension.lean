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
of the sets `{x | h x = true}` for `h ∈ H`. It is at most the Littlestone dimension of `H`: a
nonempty finite set `{x₀, ..., x_{d-1}}` shattered by that family gives a mistake tree of depth
`d`, shattered by `H`, whose nodes at depth `i` all carry `x_i`. The thresholds of
`TauCeti.Statistics.Learning.Online.Thresholds` show that the gap can be infinite.

## Main statements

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

/-- The VC dimension of a class, that of the family of the sets on which its members are `true`,
is at most its Littlestone dimension. -/
theorem vcDimSet_le_littlestoneDim (H : Set (X → Bool)) :
    ((fun h : X → Bool ↦ {x | h x = true}) '' H).vcDimSet ≤ H.littlestoneDim := by
  classical
  refine vcDimSet_le_iff.2 fun s hs ↦ ?_
  -- List `s` as `x 0, ..., x (d - 1)`. The labelling `y` is the trace of the image of the
  -- indices where `y` is `true`.
  let x : Fin s.card → X := fun i ↦ s.equivFin.symm i
  have hx : x.Injective := Subtype.val_injective.comp s.equivFin.symm.injective
  refine natCast_le_littlestoneDim_of_forall_exists H x fun y ↦ ?_
  have hsub : (Finset.univ.filter fun i ↦ y i = true).image x ⊆ s :=
    Finset.image_subset_iff.2 fun i _ ↦ (s.equivFin.symm i).property
  obtain ⟨A, hA, hu⟩ := hs _ hsub
  obtain ⟨h, hh, rfl⟩ := (mem_image _ _ _).1 hA
  refine ⟨h, hh, fun i ↦ Bool.eq_iff_iff.2 ?_⟩
  simpa only [mem_ofPred_eq, hx.mem_finset_image, Finset.mem_filter, Finset.mem_univ, true_and]
    using hu (x i) (s.equivFin.symm i).property

end Set
