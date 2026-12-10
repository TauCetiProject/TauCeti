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
finite set `{x₀, ..., x_{d-1}}` shattered by that family gives a mistake tree of depth `d`,
shattered by `H`, whose nodes at depth `i` all carry `x_i`.

The gap between the two dimensions can be infinite. The thresholds `x ↦ decide (x < a)` on `ℕ`
have VC dimension `1`, since no threshold is `false` at `x` and `true` at a larger `z`. But for
every depth `d` they shatter a binary search tree of depth `d`.

## Main definitions

* `TauCeti.natThresholds`: the class of the classifiers `x ↦ decide (x < a)` on `ℕ`, for `a : ℕ`.

## Main statements

* `Set.vcDimSet_le_littlestoneDim`: the VC dimension of a class is at most its Littlestone
  dimension.
* `TauCeti.exists_isShatteredTree_image_Ioc`: the thresholds `x ↦ decide (x < a)` with
  `k < a ≤ k + 2 ^ d` shatter a tree of depth `d`.
* `TauCeti.vcDimSet_natThresholds`: the thresholds on `ℕ` have VC dimension `1`.
* `TauCeti.littlestoneDim_natThresholds`: the thresholds on `ℕ` have Littlestone dimension `⊤`.

## References

* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*, Cambridge University Press (2014), Theorem 21.9 and Example 21.4.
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
  refine natCast_le_littlestoneDim_of_forall_exists x fun y ↦ ?_
  have hsub : (Finset.univ.filter fun i ↦ y i = true).image x ⊆ s :=
    Finset.image_subset_iff.2 fun i _ ↦ (s.equivFin.symm i).property
  obtain ⟨_, ⟨h, hh, rfl⟩, hu⟩ := hs _ hsub
  refine ⟨h, hh, fun i ↦ Bool.eq_iff_iff.2 ?_⟩
  simpa only [mem_ofPred_eq, hx.mem_finset_image, Finset.mem_filter, Finset.mem_univ, true_and]
    using hu (x i) (s.equivFin.symm i).property

end Set

namespace TauCeti

/-- The threshold classifiers `x ↦ decide (x < a)` on `ℕ`, one for each `a : ℕ`. -/
def natThresholds : Set (ℕ → Bool) :=
  Set.range fun a x ↦ decide (x < a)

/-- The members of `TauCeti.natThresholds` are the classifiers `x ↦ decide (x < a)`. -/
@[simp]
theorem mem_natThresholds {h : ℕ → Bool} :
    h ∈ natThresholds ↔ ∃ a, (fun x ↦ decide (x < a)) = h :=
  Iff.rfl

/-- The sets on which the thresholds are `true` are the initial segments `Set.Iio a`. -/
theorem image_natThresholds :
    (fun h : ℕ → Bool ↦ {x | h x = true}) '' natThresholds = Set.range Set.Iio := by
  rw [natThresholds, ← Set.range_comp]
  congr 1
  funext a
  ext x
  simp

/-- The thresholds on `ℕ` have VC dimension `1`: the family of the sets where they are `true` is
`Set.range Set.Iio`. -/
theorem vcDimSet_natThresholds :
    ((fun h : ℕ → Bool ↦ {x | h x = true}) '' natThresholds).vcDimSet = 1 := by
  rw [image_natThresholds, Set.vcDimSet_range_Iio]

/-- The thresholds `x ↦ decide (x < a)` with `k < a ≤ k + 2 ^ d` shatter a tree of depth `d`. -/
theorem exists_isShatteredTree_image_Ioc (d k : ℕ) :
    ∃ t, ((fun a x ↦ decide (x < a)) '' Set.Ioc k (k + 2 ^ d)).IsShatteredTree d t := by
  induction d generalizing k with
  | zero =>
    exact ⟨fun _ ↦ 0, Set.isShatteredTree_zero_iff.2 ⟨_, k + 1, ⟨by omega, by simp⟩, rfl⟩⟩
  | succ d ih =>
    -- Split at `k + 2 ^ d`: the label `false` keeps `a ≤ k + 2 ^ d`, the label `true` the rest.
    refine Set.exists_isShatteredTree_succ_iff.2 ⟨k + 2 ^ d, fun b ↦ ?_⟩
    cases b with
    | false =>
      obtain ⟨t, ht⟩ := ih k
      refine ⟨t, ht.mono ?_⟩
      rintro _ ⟨a, ⟨hka, hak⟩, rfl⟩
      exact ⟨⟨a, ⟨hka, by rw [pow_succ]; omega⟩, rfl⟩, decide_eq_false (by omega)⟩
    | true =>
      obtain ⟨t, ht⟩ := ih (k + 2 ^ d)
      refine ⟨t, ht.mono ?_⟩
      rintro _ ⟨a, ⟨hka, hak⟩, rfl⟩
      exact ⟨⟨a, ⟨by omega, by rw [pow_succ]; omega⟩, rfl⟩, decide_eq_true hka⟩

/-- The thresholds on `ℕ` have infinite Littlestone dimension: they shatter a binary search tree
of every depth. -/
theorem littlestoneDim_natThresholds : natThresholds.littlestoneDim = ⊤ :=
  Set.littlestoneDim_eq_top_iff.2 fun d ↦
    let ⟨t, ht⟩ := exists_isShatteredTree_image_Ioc d 0
    ⟨t, ht.mono fun _ ⟨a, _, ha⟩ ↦ mem_natThresholds.2 ⟨a, ha⟩⟩

end TauCeti
