/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Cardinal.Partition.Basic
public import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.SetTheory.Cardinal.Pigeonhole
import TauCeti.SetTheory.Cardinal.Arithmetic
import TauCeti.SetTheory.Cardinal.OrderEmbedding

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
* `TauCeti.infinite_pigeonhole_set_lift`: a map from a set of cardinality at least `θ` to a type,
  in any universe, of cardinality less than `cf θ` has a fibre meeting the set in at least `θ`
  points.
* `TauCeti.exists_subset_le_mk_forall_apply_eq`: the same for finitely many coordinates of a
  family of functions at once.
* `TauCeti.exists_isCofinal_fiber`: a map from a linear order to a type of cardinality less than
  its cofinality has a cofinal fibre.
* `TauCeti.exists_isCofinal_fiber_Iio_omega_one`: a map from `Set.Iio ω₁` to a countable type has a
  cofinal fibre.
* `TauCeti.exists_orderEmbedding_fin_forall_lt_and_apply_eq`: a colouring of the increasing
  `n`-tuples of a linear order by fewer colours than its cofinality gives the same colour to two
  tuples from a given large set, one lying entirely below the other.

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

end Cardinal

namespace TauCeti

/-- **The pigeonhole principle inside a set, for a codomain in any universe.** If `θ` is infinite,
`s` has cardinality at least `θ`, and the codomain of `f` has cardinality less than the cofinality
of `θ`, then some fibre of `f` meets `s` in a set of cardinality at least `θ`. -/
theorem infinite_pigeonhole_set_lift {β : Type u} {α : Type v} (f : β → α) {s : Set β}
    (θ : Cardinal.{u}) (hθ : θ ≤ #s) (h₁ : ℵ₀ ≤ θ) (h₂ : lift.{u} #α < lift.{v} θ.ord.cof) :
    ∃ a, θ ≤ #(s ∩ f ⁻¹' {a} : Set β) := by
  -- Colour `s` as `f` does, with colours in the universe of `β`.
  obtain ⟨D, q, hqs, hD, hq⟩ :=
    exists_surjective_lift_mk_le_and_apply_eq_iff_apply_eq fun x : s ↦ f x
  obtain ⟨d, hd⟩ := infinite_pigeonhole_card q θ hθ h₁ (lift_lt.1 (hD.trans_lt h₂))
  obtain ⟨x, rfl⟩ := hqs d
  refine ⟨f x, hd.trans ?_⟩
  rw [← mk_image_eq Subtype.val_injective]
  refine mk_le_mk_of_subset ?_
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y.property, (hq y x).1 hy⟩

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

/-- **The pigeonhole principle for increasing tuples.** Let `H` be an infinite set in a linear order
`I` with fewer than `#H` points at or below any given point, and let `c` be a colouring of the
increasing `n`-tuples of `I` by fewer colours than the cofinality of `I`. Then some two tuples from
`H`, one lying entirely below the other, have the same colour. For instance, `I` can be the
well-order of type `κ.ord` for a regular cardinal `κ`, with `H` any set of `κ` points and fewer than
`κ` colours. -/
theorem exists_orderEmbedding_fin_forall_lt_and_apply_eq {I : Type u} [LinearOrder I] {H : Set I}
    (hH : ℵ₀ ≤ #H) (hIic : ∀ x : I, #(Iic x) < #H) {D : Type v} {n : ℕ} (c : (Fin n ↪o I) → D)
    (hD : lift.{u} #D < lift.{v} (Order.cof I)) :
    ∃ a b : Fin n ↪o I, (∀ k, a k ∈ H) ∧ (∀ k, b k ∈ H) ∧ (∀ i j, a i < b j) ∧ c a = c b := by
  choose s hsH hs using fun x ↦ exists_orderEmbedding_fin_forall_lt hH (hIic x) n
  -- Some colour is taken by the tuples `s x` for cofinally many `x`.
  obtain ⟨d, hd⟩ := exists_isCofinal_fiber (fun x ↦ c (s x)) hD
  obtain ⟨⟨z, -⟩⟩ : Nonempty H := mk_ne_zero_iff.1 (aleph0_pos.trans_le hH).ne'
  obtain ⟨x, hx, -⟩ := hd z
  have : Nonempty I := ⟨z⟩
  obtain ⟨m, hm⟩ := (Set.finite_range (s x)).bddAbove
  obtain ⟨y, hy, hmy⟩ := hd m
  exact ⟨s x, s y, hsH x, hsH y,
    fun i j ↦ (hm (mem_range_self i)).trans_lt (hmy.trans_lt (hs y j)), hx.trans hy.symm⟩

end TauCeti
