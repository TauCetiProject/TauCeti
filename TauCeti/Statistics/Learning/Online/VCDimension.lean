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
every depth `d` they shatter the binary search tree on `{1, ..., 2 ^ d - 1}` with root
`2 ^ (d - 1)`.

## Main definitions

* `TauCeti.natThresholds`: the class of the classifiers `x ↦ decide (x < a)` on `ℕ`, for `a : ℕ`.

## Main statements

* `Set.natCast_le_littlestoneDim_of_forall_exists`: if `H` realizes every labelling of
  `d` instances, then its Littlestone dimension is at least `d`.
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

variable {X : Type*} {H : Set (X → Bool)}

/-- If every labelling `y` of the instances `x 0, ..., x (d - 1)` is realized by a member of `H`,
then the Littlestone dimension of `H` is at least `d`: `H` shatters the tree whose nodes at depth
`i` all carry `x i`. -/
theorem natCast_le_littlestoneDim_of_forall_exists {d : ℕ} (x : Fin d → X)
    (hx : ∀ y : Fin d → Bool, ∃ h ∈ H, ∀ i, h (x i) = y i) : (d : ℕ∞) ≤ H.littlestoneDim := by
  cases d with
  | zero => simp
  | succ n =>
    refine (IsShatteredTree.iff_forall (t := fun l ↦ x ⟨min l.length n, by omega⟩)).2
      (fun y ↦ ?_) |>.le_littlestoneDim
    obtain ⟨h, hh, hy⟩ := hx y
    refine ⟨h, hh, fun i ↦ ?_⟩
    have hi : (⟨min ((List.ofFn y).take i).length n, by omega⟩ : Fin (n + 1)) = i :=
      Fin.ext (by simp only [List.length_take, List.length_ofFn]; omega)
    rw [hi, hy]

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

/-- The thresholds on `ℕ` have VC dimension `1`: they shatter each one-point set, and for
`a < b` no threshold is `false` at `a` and `true` at `b`. -/
theorem vcDimSet_natThresholds :
    ((fun h : ℕ → Bool ↦ {x | h x = true}) '' natThresholds).vcDimSet = 1 := by
  rw [image_natThresholds]
  refine le_antisymm (Set.vcDimSet_le_iff.2 fun s hs ↦ ?_) ?_
  · -- A threshold that contains `b` contains each `a < b`.
    have key : ∀ a ∈ s, ∀ b ∈ s, ¬a < b := by
      intro a ha b hb hab
      obtain ⟨_, ⟨c, rfl⟩, hc⟩ := hs {b} (Finset.singleton_subset_iff.2 hb)
      have hbc : b < c := Set.mem_Iio.1 ((hc b hb).2 (Finset.mem_singleton_self b))
      exact hab.ne (Finset.mem_singleton.1 ((hc a ha).1 (Set.mem_Iio.2 (hab.trans hbc))))
    exact_mod_cast Finset.card_le_one.2 fun a ha b hb ↦
      le_antisymm (not_lt.1 (key b hb a ha)) (not_lt.1 (key a ha b hb))
  · have h0 : (({0} : Finset ℕ).card : ℕ∞) ≤ (Set.range Set.Iio).vcDimSet :=
      Set.le_vcDimSet fun u hu ↦ by
        rcases Finset.subset_singleton_iff.1 hu with rfl | rfl
        · exact ⟨Set.Iio 0, ⟨0, rfl⟩, by simp⟩
        · exact ⟨Set.Iio 1, ⟨1, rfl⟩, by simp⟩
    simpa using h0

/-- The thresholds `x ↦ decide (x < a)` with `k < a ≤ k + 2 ^ d` shatter a tree of depth `d`,
the binary search tree with root `k + 2 ^ (d - 1)`. -/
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
