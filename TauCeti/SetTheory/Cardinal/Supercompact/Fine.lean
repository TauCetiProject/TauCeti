/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Cardinal.Measurable.Normal

/-!
# Fine and normal ultrafilters on the small subsets of a type

For a cardinal `κ` and a type `A`, the type `{s : Set A // #s < κ}` of the subsets of `A` with fewer
than `κ` elements is usually written `P_κ(A)`. An ultrafilter on it is *fine* when almost every
small set contains any given point of `A`, and *normal* when moreover every function that chooses an
element of almost every small set is constant almost everywhere. Normality is equivalent to
fineness together with closure under diagonal intersections `{s | ∀ a ∈ s, s ∈ f a}`.

If `A` has at least `κ` elements, a fine ultrafilter on `P_κ(A)` is never complete beyond `κ`, so it
is nonprincipal, and if it is `κ`-complete, with `κ` uncountable, then `κ` is measurable. If `A` has
fewer than `κ` elements, then the principal ultrafilter at the whole of `A` is normal.

An embedding `A ↪ B` induces the map `t ↦ e ⁻¹' t` from `P_κ(B)` to `P_κ(A)`, and images under this
map preserve fineness and normality. For a normal ultrafilter on an order whose points have fewer
than `κ` predecessors, the image under `a ↦ Set.Iio a` is normal.

Fine and normal `κ`-complete ultrafilters define strongly compact and supercompact cardinals.

## Main definitions

* `Ultrafilter.IsFine`: fine ultrafilters on the small subsets of a type.
* `Ultrafilter.IsNormalFine`: normal ultrafilters on the small subsets of a type.
* `Function.Embedding.preimageMkLT`: the map of small subsets induced by an embedding.

## Main results

* `Ultrafilter.isNormalFine_iff_diag_mem`: normality in terms of diagonal intersections.
* `Ultrafilter.IsFine.ne_pure`: a fine ultrafilter on `P_κ(A)` is nonprincipal if `κ ≤ #A`.
* `Ultrafilter.IsFine.isMeasurable`: a fine `κ`-complete ultrafilter makes `κ` measurable.
* `Ultrafilter.IsNormalFine.map_preimageMkLT`: normality passes along embeddings.
* `Ultrafilter.IsNormal.isNormalFine_map_Iio`: normal ultrafilters on an order give normal
  ultrafilters on its small subsets.

## References

* A. Kanamori and M. Magidor, *The evolution of large cardinal axioms in set theory*, §14, p. 185,
  and §15, p. 189.
* T. Jech, *Set Theory*, Chapter 20.
* A. Kanamori, *The Higher Infinite*, §22.
-/

public section

open Filter Cardinal Set

universe u

variable {κ : Cardinal.{u}} {A B : Type u}

/-- The map from the subsets of `B` with fewer than `κ` elements to those of `A` that takes the
preimage under an embedding of `A` into `B`. -/
def Function.Embedding.preimageMkLT (e : A ↪ B) (t : {t : Set B // #t < κ}) :
    {s : Set A // #s < κ} :=
  ⟨e ⁻¹' t, (mk_preimage_of_injective e t e.injective).trans_lt t.property⟩

@[simp]
theorem Function.Embedding.coe_preimageMkLT (e : A ↪ B) (t : {t : Set B // #t < κ}) :
    (e.preimageMkLT t : Set A) = e ⁻¹' t :=
  (rfl)

namespace Ultrafilter

/-- An ultrafilter on the subsets of `A` with fewer than `κ` elements is fine when every point of
`A` belongs to almost every small set. -/
@[mk_iff]
structure IsFine (U : Ultrafilter {s : Set A // #s < κ}) : Prop where
  /-- Every point belongs to almost every small set. -/
  eventually_mem (a : A) : ∀ᶠ s : {s : Set A // #s < κ} in U, a ∈ s.val

/-- An ultrafilter on the subsets of `A` with fewer than `κ` elements is normal when it is fine and
every function that chooses an element of almost every small set is almost everywhere constant.
Completeness is not part of the definition. -/
@[mk_iff]
structure IsNormalFine (U : Ultrafilter {s : Set A // #s < κ}) : Prop extends U.IsFine where
  /-- A function choosing an element of almost every small set is almost everywhere constant. -/
  exists_eventually_eq (g : {s : Set A // #s < κ} → A)
    (hg : ∀ᶠ s : {s : Set A // #s < κ} in U, g s ∈ s.val) : ∃ a, ∀ᶠ s in U, g s = a

/-- The principal ultrafilter at a small set `s` is fine exactly when `s` is everything. -/
@[simp]
theorem isFine_pure_iff {s : {s : Set A // #s < κ}} :
    (pure s : Ultrafilter {s : Set A // #s < κ}).IsFine ↔ s.val = Set.univ := by
  simp [isFine_iff, eq_univ_iff_forall]

/-- The principal ultrafilter at a small set `s` is normal exactly when `s` is everything. -/
@[simp]
theorem isNormalFine_pure_iff {s : {s : Set A // #s < κ}} :
    (pure s : Ultrafilter {s : Set A // #s < κ}).IsNormalFine ↔ s.val = Set.univ := by
  simp [isNormalFine_iff]

section

variable {U : Ultrafilter {s : Set A // #s < κ}}

/-- An ultrafilter on the small subsets of a type is normal exactly when it is fine and closed under
diagonal intersections. -/
theorem isNormalFine_iff_diag_mem :
    U.IsNormalFine ↔ U.IsFine ∧
      ∀ f : A → Set {s : Set A // #s < κ}, (∀ a, f a ∈ U) → {s | ∀ a ∈ s.val, s ∈ f a} ∈ U := by
  refine (isNormalFine_iff U).trans (and_congr_right fun _ ↦ ⟨fun h f hf ↦ ?_, fun h g hg ↦ ?_⟩)
  · by_contra hdiag
    have hc : ∀ᶠ s in U, ∃ a ∈ s.val, s ∉ f a := by
      filter_upwards [compl_mem_iff_notMem.mpr hdiag] with s hs
      simpa using hs
    have : Nonempty A := let ⟨_, a, _⟩ := hc.exists; ⟨a⟩
    choose! g hg using fun s (hs : ∃ a ∈ s.val, s ∉ f a) ↦ hs
    obtain ⟨a, ha⟩ := h g (hc.mono fun s hs ↦ (hg s hs).1)
    obtain ⟨s, ⟨hs, rfl⟩, hsf⟩ := ((hc.and ha).and (hf a)).exists
    exact (hg s hs).2 hsf
  · by_contra! hne
    obtain ⟨s, hs, hgs⟩ := U.nonempty_of_mem (U.inter_mem (h (fun a ↦ {s | g s ≠ a}) hne) hg)
    exact hs (g s) hgs rfl

/-- A normal ultrafilter is closed under diagonal intersections. -/
theorem IsNormalFine.diag_mem (hU : U.IsNormalFine) {f : A → Set {s : Set A // #s < κ}}
    (hf : ∀ a, f a ∈ U) : {s | ∀ a ∈ s.val, s ∈ f a} ∈ U :=
  (isNormalFine_iff_diag_mem.mp hU).2 f hf

/-- For a fine ultrafilter complete at `c`, almost every small set includes any given set with fewer
than `c` elements. -/
theorem IsFine.eventually_subset (hU : U.IsFine) {c : Cardinal.{u}}
    [CardinalInterFilter (U : Filter {s : Set A // #s < κ}) c] {t : Set A} (ht : #t < c) :
    ∀ᶠ s : {s : Set A // #s < κ} in U, t ⊆ s.val :=
  (eventually_cardinal_ball ht).mpr fun a _ ↦ hU.eventually_mem a

/-- If `A` has at least `κ` elements, a fine ultrafilter on the subsets of `A` with fewer than `κ`
elements is not complete at any cardinal above `κ`. -/
theorem IsFine.not_cardinalInterFilter (hU : U.IsFine) (hA : κ ≤ #A) {c : Cardinal.{u}}
    (hc : κ < c) : ¬ CardinalInterFilter (U : Filter {s : Set A // #s < κ}) c := by
  intro _
  obtain ⟨t, rfl⟩ := le_mk_iff_exists_set.mp hA
  obtain ⟨s, hs⟩ := (hU.eventually_subset hc).exists
  exact (mk_le_mk_of_subset hs).not_gt s.property

/-- If `A` has at least `κ` elements, a fine ultrafilter on the subsets of `A` with fewer than `κ`
elements is nonprincipal. -/
theorem IsFine.ne_pure (hU : U.IsFine) (hA : κ ≤ #A) (s : {s : Set A // #s < κ}) : U ≠ pure s := by
  rintro rfl
  exact hU.not_cardinalInterFilter hA (Order.lt_succ κ) inferInstance

/-- If `A` has at least `κ` elements, a fine `κ`-complete ultrafilter on the subsets of `A` with
fewer than `κ` elements has completeness exactly `κ`. -/
theorem IsFine.completeness_eq (hU : U.IsFine) (hA : κ ≤ #A)
    [CardinalInterFilter (U : Filter {s : Set A // #s < κ}) κ] : U.completeness = κ :=
  le_antisymm (le_of_not_gt fun h ↦ hU.not_cardinalInterFilter hA h
      U.cardinalInterFilter_completeness)
    ((U.cardinalInterFilter_iff_le_completeness (hU.ne_pure hA)).mp inferInstance)

/-- If `κ` is uncountable, `A` has at least `κ` elements, and the subsets of `A` with fewer than `κ`
elements carry a fine `κ`-complete ultrafilter, then `κ` is measurable. -/
theorem IsFine.isMeasurable (hU : U.IsFine) (hκ : ℵ₀ < κ) (hA : κ ≤ #A)
    [CardinalInterFilter (U : Filter {s : Set A // #s < κ}) κ] : κ.IsMeasurable := by
  have := CardinalInterFilter.toCountableInterFilter (U : Filter {s : Set A // #s < κ}) hκ
  exact hU.completeness_eq hA ▸ U.isMeasurable_completeness (hU.ne_pure hA)

end

section Map

variable {U : Ultrafilter {t : Set B // #t < κ}}

/-- Fineness passes to the image under the map of small subsets induced by an embedding. -/
theorem IsFine.map_preimageMkLT (hU : U.IsFine) (e : A ↪ B) : (U.map e.preimageMkLT).IsFine :=
  ⟨fun a ↦ mem_map.mpr (hU.eventually_mem (e a))⟩

/-- Normality passes to the image under the map of small subsets induced by an embedding. -/
theorem IsNormalFine.map_preimageMkLT (hU : U.IsNormalFine) (e : A ↪ B) :
    (U.map e.preimageMkLT).IsNormalFine := by
  refine ⟨hU.toIsFine.map_preimageMkLT e, fun g hg ↦ ?_⟩
  obtain ⟨b, hb⟩ := hU.exists_eventually_eq (fun t ↦ e (g (e.preimageMkLT t))) (mem_map.mp hg)
  obtain ⟨t, rfl⟩ := hb.exists
  exact ⟨_, mem_map.mpr (hb.mono fun _ h ↦ e.injective h)⟩

end Map

/-- Let `α` be an order in which every point has fewer than `κ` predecessors. The image of a normal
ultrafilter on `α` under the map `a ↦ Set.Iio a` is a normal ultrafilter on the subsets of `α` with
fewer than `κ` elements. -/
theorem IsNormal.isNormalFine_map_Iio {α : Type u} [Preorder α] {U : Ultrafilter α}
    (hU : U.IsNormal) (h : ∀ a : α, #(Iio a) < κ) :
    (U.map fun a ↦ (⟨Iio a, h a⟩ : {s : Set α // #s < κ})).IsNormalFine :=
  ⟨⟨fun a ↦ mem_map.mpr (hU.Ioi_mem a)⟩,
    fun _ hg ↦ (hU.exists_eventually_eq (mem_map.mp hg)).imp fun _ ↦ mem_map.mpr⟩

end Ultrafilter
