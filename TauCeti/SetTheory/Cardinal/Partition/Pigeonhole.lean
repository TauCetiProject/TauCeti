/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Cardinal.Partition.Basic
public import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Pigeonhole

/-!
# Pigeonhole principles as partition relations

The infinite pigeonhole principle says that a map from a set of infinite cardinality `κ` to a
set of cardinality less than the cofinality of `κ` has a fibre of cardinality `κ`. In the language
of the partition calculus this is the relation `κ → (κ)¹_μ` for `μ < cf κ`; for regular `κ` the
condition is `μ < κ`. Its successor-cardinal instance `κ⁺ → (κ⁺)¹_κ` is the exponent-one case of
the Erdős–Rado theorem `ℶₙ(κ)⁺ → (κ⁺)ⁿ⁺¹_κ` and the base of its induction.

A second form concerns unboundedness rather than size: a map from a linear order to a type of
cardinality less than the cofinality of the order takes some value on a cofinal set. For the
countable ordinals and a countable type, this is the form used to make countably many choices
coherently along `ω₁`.

## Main results

* `Cardinal.partitionRel_one_of_lt_cof`: `κ → (κ)¹_μ` for infinite `κ` and `μ < cf κ`.
* `Cardinal.partitionRel_one_of_isRegular`: `κ → (κ)¹_μ` for regular `κ` and `μ < κ`.
* `Cardinal.partitionRel_succ_one`: `κ⁺ → (κ⁺)¹_κ` for infinite `κ`.
* `Cardinal.infinite_pigeonhole_set_lift`: a map from a set of cardinality at least `θ` to a type,
  in any universe, of cardinality less than `cf θ` has a fibre meeting the set in at least `θ`
  points.
* `Cardinal.exists_subset_le_mk_forall_apply_eq`: the same for finitely many coordinates of a
  family of functions at once.
* `Set.Finite.mk_biUnion_lt`: a finite union of sets of cardinality less than an infinite cardinal
  `c` has cardinality less than `c`.
* `TauCeti.exists_isCofinal_fiber`: a map from a linear order to a type of cardinality less than
  its cofinality has a cofinal fibre.
* `TauCeti.exists_isCofinal_fiber_Iio_omega_one`: a map from `Set.Iio ω₁` to a countable type has a
  cofinal fibre.

## References

* D. Marker, *Lectures on Infinitary Model Theory*, Lecture Notes in Logic 46 (2016): the proof of
  Theorem 5.5 (case `n = 0`) and the proof of Theorem 5.2.
-/

public section

universe u v w

open Cardinal Ordinal Set

namespace Cardinal

/-- **The pigeonhole principle for an infinite cardinal.** If `κ` is infinite and `μ < cf κ`,
then `κ → (κ)¹_μ`: every map from a set of cardinality `κ` to a set of cardinality at most `μ` has
a fibre of cardinality `κ`. -/
theorem partitionRel_one_of_lt_cof {κ μ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hμ : μ < κ.ord.cof) :
    PartitionRel κ κ 1 μ := by
  rw [partitionRel_one_iff]
  intro X D hX hD f
  obtain ⟨d, hd⟩ := infinite_pigeonhole_card f κ hX.ge hκ (hD.trans_lt hμ)
  exact ⟨f ⁻¹' {d}, hd, fun x hx y hy ↦ hx.trans hy.symm⟩

/-- **The pigeonhole principle for a regular cardinal.** If `κ` is regular and `μ < κ`, then
`κ → (κ)¹_μ`: every map from a set of cardinality `κ` to a set of cardinality at most `μ` has a
fibre of cardinality `κ`. -/
theorem partitionRel_one_of_isRegular {κ μ : Cardinal.{u}} (hκ : κ.IsRegular) (hμ : μ < κ) :
    PartitionRel κ κ 1 μ :=
  partitionRel_one_of_lt_cof hκ.aleph0_le (by rwa [hκ.cof_ord])

/-- **The pigeonhole principle for a successor cardinal**, `κ⁺ → (κ⁺)¹_κ` for infinite `κ`: every
map from a set of cardinality `κ⁺` to a set of cardinality at most `κ` has a fibre of cardinality
`κ⁺`. -/
theorem partitionRel_succ_one {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    PartitionRel (Order.succ κ) (Order.succ κ) 1 κ :=
  partitionRel_one_of_isRegular (isRegular_succ hκ) (Order.lt_succ κ)

/-- **The pigeonhole principle inside a set, for a codomain in any universe.** If `θ` is infinite,
`s` has cardinality at least `θ`, and the codomain of `f` has cardinality less than the cofinality
of `θ`, then some fibre of `f` meets `s` in a set of cardinality at least `θ`. -/
theorem infinite_pigeonhole_set_lift {β : Type u} {α : Type v} (f : β → α) {s : Set β}
    (θ : Cardinal.{u}) (hθ : θ ≤ #s) (h₁ : ℵ₀ ≤ θ) (h₂ : lift.{u} #α < lift.{v} θ.ord.cof) :
    ∃ a, θ ≤ #(s ∩ f ⁻¹' {a} : Set β) := by
  -- Colour `s` by the fibres of `f`, a colour type in the universe of `β`.
  set f' : s → α := f ∘ (↑)
  have hQ : #(Quotient (Setoid.ker f')) < θ.ord.cof :=
    lift_lt.1 <| (lift_mk_le_lift_mk_of_injective (Setoid.kerLift_injective f')).trans_lt h₂
  obtain ⟨q, hq⟩ := infinite_pigeonhole_card (Quotient.mk (Setoid.ker f')) θ hθ h₁ hQ
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
  refine ⟨f x, hq.trans ?_⟩
  rw [← mk_image_eq Subtype.val_injective]
  refine mk_le_mk_of_subset ?_
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y.property, Quotient.exact hy⟩

/-- **The pigeonhole principle for finitely many coordinates.** If `θ` is infinite, `s` has
cardinality at least `θ`, and `r` is a finite set of coordinates at each of which the values of
the functions `g x` range over a type of cardinality less than the cofinality of `θ`, then the
functions `g x` agree on `r` for all `x` in some subset of `s` of cardinality at least `θ`. -/
theorem exists_subset_le_mk_forall_apply_eq {β : Type u} {α : Type v} {γ : α → Type w}
    (g : β → ∀ a, γ a) {r : Set α} (hr : r.Finite) {s : Set β} (θ : Cardinal.{u}) (hθ : θ ≤ #s)
    (h₁ : ℵ₀ ≤ θ) (h₂ : ∀ a ∈ r, lift.{u} #(γ a) < lift.{w} θ.ord.cof) :
    ∃ t ⊆ s, θ ≤ #t ∧ ∀ x ∈ t, ∀ y ∈ t, ∀ a ∈ r, g x a = g y a := by
  induction r, hr using Set.Finite.induction_on with
  | empty => exact ⟨s, Subset.rfl, hθ, by simp⟩
  | @insert a r _ _ ih =>
    -- Make the coordinates in `r` constant, then the coordinate `a`.
    obtain ⟨t, hts, ht, htg⟩ := ih fun b hb ↦ h₂ b (mem_insert_of_mem a hb)
    obtain ⟨c, hc⟩ := infinite_pigeonhole_set_lift (fun x ↦ g x a) θ ht h₁ (h₂ a (mem_insert a r))
    refine ⟨_, inter_subset_left.trans hts, hc, fun x hx y hy b hb ↦ ?_⟩
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff] at hx hy
    obtain rfl | hb := mem_insert_iff.1 hb
    · exact hx.2.trans hy.2.symm
    · exact htg x hx.1 y hy.1 b hb

/-- **A finite union of small sets is small.** If `c` is infinite, a union of finitely many sets of
cardinality less than `c` has cardinality less than `c`. -/
theorem _root_.Set.Finite.mk_biUnion_lt {α : Type u} {β : Type v} {s : Set β} (hs : s.Finite)
    {t : β → Set α} {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) (h : ∀ b ∈ s, #(t b) < c) :
    #(⋃ b ∈ s, t b : Set α) < c := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa using aleph0_pos.trans_le hc
  | @insert b s _ _ ih =>
    rw [biUnion_insert]
    exact (mk_union_le _ _).trans_lt <| add_lt_of_lt hc (h b (mem_insert b s))
      (ih fun b' hb' ↦ h b' (mem_insert_of_mem b hb'))

end Cardinal

namespace TauCeti

/-- **The pigeonhole principle for cofinal sets.** A map from a linear order to a type of
cardinality less than the cofinality of the order takes some value on a cofinal set. -/
theorem exists_isCofinal_fiber {α : Type u} [LinearOrder α] {D : Type v} (f : α → D)
    (h : lift.{u} #D < lift.{v} (Order.cof α)) : ∃ d, IsCofinal (f ⁻¹' {d}) := by
  have hunion : IsCofinal (⋃₀ range fun d ↦ f ⁻¹' {d}) := by
    simp [← preimage_iUnion, iUnion_of_singleton]
  obtain ⟨_, ⟨d, rfl⟩, hd⟩ := isCofinal_of_isCofinal_sUnion hunion
    (lift_lt.1 (mk_range_le_lift.trans_lt h))
  exact ⟨d, hd⟩

/-- **The `ω₁`-pigeonhole principle.** A map from the countable ordinals to a countable type takes
some value on a cofinal set of countable ordinals: there is `d` such that every `β < ω₁` lies below
some `α < ω₁` with `f α = d`. -/
theorem exists_isCofinal_fiber_Iio_omega_one {D : Type v} [Countable D]
    (f : Iio (ω₁ : Ordinal.{u}) → D) : ∃ d, IsCofinal (f ⁻¹' {d}) :=
  exists_isCofinal_fiber f <| by simp

end TauCeti
