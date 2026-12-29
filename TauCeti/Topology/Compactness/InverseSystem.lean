/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.DirectedInverseSystem
public import Mathlib.Topology.Separation.Hausdorff
-- Non-public: the functors out of the index category that the unbundled data assemble into, and
-- Mathlib's limit theorems for them, occur only inside the proofs.
import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Topology.Category.TopCat.Limits.Konig

/-!
# Inverse limits of compact spaces are nonempty

An `InverseSystem f` over a preorder consists of types `X i` together with transition maps
`f h : X j → X i` for `i ≤ j`, composing along the order. A *compatible family*, or section, of
the system is an `x : ∀ i, X i` with `f h (x j) = x i` for every `i ≤ j`. The theorems here say
that such a family exists as soon as the index is directed and every `X i` is nonempty and
compact Hausdorff, and specialize that to the finite systems for which it is Kőnig's lemma.

The data stay unbundled: a family of transition maps and the two laws of `InverseSystem`, with
no functor and no category instance on the index. That is the shape such a system has when it
arises — the finite quotients of a profinite group and the maps between them, or the sets of
Sylow subgroups of those quotients — and a compatible family is then exactly a point of the
inverse limit, so these are the statements a construction of such a point applies directly. The
mathematics is Mathlib's Kőnig lemma for cofiltered systems and is not reproved here.

## Main statements

* `TauCeti.exists_forall_map_eq_of_compact_t2`: an inverse system of nonempty compact Hausdorff
  spaces over a directed index has a compatible family.
* `TauCeti.exists_forall_map_eq_of_finite`: the same for a system of nonempty finite types.
* `TauCeti.exists_forall_map_eq_and_eq_of_surjective`: in a system of finite types with surjective
  transition maps, every element of a single `X i` extends to a compatible family.
* `TauCeti.exists_forall_map_eq_of_codirected_of_finite`: the finite statement for a
  `DirectedSystem` over a codirected index, the form in which a system of finite quotients is
  usually written.
* `TauCeti.exists_forall_map_succ_eq_of_compact_t2`,
  `TauCeti.exists_forall_map_succ_eq_of_finite`: the sequential forms, where the system is given
  by its one-step maps `β k : S (k + 1) → S k`.
* `TauCeti.exists_forall_map_succ_eq_and_forall_eq_of_forall_mem_range`: a compatible family in
  a tower of `T1` spaces that lies levelwise in the range of a map from a tower of compact
  Hausdorff spaces lifts to a compatible family upstairs. For a levelwise surjective map this is
  the exactness of sequential inverse limits of compact Hausdorff spaces, in the form used for
  towers of compact modules.
* `TauCeti.exists_forall_map_succ_eq_and_forall_eq_of_forall_mem_range_of_finite_preimage`: the
  same lifting with no topology, when the fibres over the family are finite.

## References

* L. Ribes and P. Zalesskii, *Profinite Groups*, Proposition 1.1.4.
-/

public section

namespace TauCeti

section Directed

universe u w

variable {ι : Type u} [Preorder ι] [IsDirectedOrder ι] {X : ι → Type w}

open CategoryTheory in
/-- An inverse system of topological spaces, read as a functor `ιᵒᵖ ⥤ TopCat`. The spaces are
`ULift`ed into the universe `max w u` in which Mathlib's limit theorem expects them. -/
private def topCatFunctor [∀ i, TopologicalSpace (X i)] (f : ∀ ⦃i j⦄, i ≤ j → X j → X i)
    [InverseSystem f] (hf : ∀ ⦃i j⦄ (h : i ≤ j), Continuous (f h)) : ιᵒᵖ ⥤ TopCat.{max w u} where
  obj i := TopCat.of (ULift.{u} (X i.unop))
  map h := TopCat.ofHom ⟨fun x ↦ ULift.up (f (leOfHom h.unop) x.down),
    continuous_uliftUp.comp ((hf _).comp continuous_uliftDown)⟩
  map_id i := by ext x; exact InverseSystem.map_self (f := f) x.down
  map_comp g h := by ext x; exact (InverseSystem.map_map (f := f) _ _ x.down).symm

open CategoryTheory in
/-- **Inverse limits of nonempty compact Hausdorff spaces are nonempty.** Let `X` be a family of
nonempty compact Hausdorff spaces indexed by a directed preorder, forming an inverse system whose
transition maps `f h : X j → X i` are continuous. Then some family `x : ∀ i, X i` is compatible
with all of them. -/
theorem exists_forall_map_eq_of_compact_t2 [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, T2Space (X i)] [∀ i, Nonempty (X i)] (f : ∀ ⦃i j⦄, i ≤ j → X j → X i)
    [InverseSystem f] (hf : ∀ ⦃i j⦄ (h : i ≤ j), Continuous (f h)) :
    ∃ x : ∀ i, X i, ∀ ⦃i j⦄ (h : i ≤ j), f h (x j) = x i := by
  -- The index is directed, so `ιᵒᵖ` is cofiltered and Mathlib's Kőnig lemma for compact
  -- Hausdorff systems applies to the functor the data assemble into.
  have : ∀ i : ιᵒᵖ, Nonempty ((topCatFunctor f hf).obj i) :=
    fun i ↦ inferInstanceAs (Nonempty (ULift (X i.unop)))
  have : ∀ i : ιᵒᵖ, CompactSpace ((topCatFunctor f hf).obj i) :=
    fun i ↦ inferInstanceAs (CompactSpace (ULift (X i.unop)))
  have : ∀ i : ιᵒᵖ, T2Space ((topCatFunctor f hf).obj i) :=
    fun i ↦ inferInstanceAs (T2Space (ULift (X i.unop)))
  obtain ⟨⟨x, hx⟩⟩ := TopCat.nonempty_limitCone_of_compact_t2_cofiltered_system (topCatFunctor f hf)
  -- A point of the limit is a compatible family, once the `ULift` wrapper is removed.
  exact ⟨fun i ↦ (x (Opposite.op i)).down, fun i j h ↦ congrArg ULift.down (hx (homOfLE h).op)⟩

/-- **Kőnig's lemma for a directed index.** An inverse system of nonempty finite types over a
directed preorder has a compatible family. -/
theorem exists_forall_map_eq_of_finite [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (f : ∀ ⦃i j⦄, i ≤ j → X j → X i) [InverseSystem f] :
    ∃ x : ∀ i, X i, ∀ ⦃i j⦄ (h : i ≤ j), f h (x j) = x i := by
  let _ : ∀ i, TopologicalSpace (X i) := fun _ ↦ ⊥
  have : ∀ i, DiscreteTopology (X i) := fun _ ↦ ⟨rfl⟩
  exact exists_forall_map_eq_of_compact_t2 f fun _ _ _ ↦ continuous_of_discreteTopology

open CategoryTheory in
/-- An inverse system of types, read as a functor `ιᵒᵖ ⥤ Type w`. -/
private def typeFunctor (f : ∀ ⦃i j⦄, i ≤ j → X j → X i) [InverseSystem f] : ιᵒᵖ ⥤ Type w where
  obj i := X i.unop
  map h := ↾(f (leOfHom h.unop))
  map_id i := by ext x; exact InverseSystem.map_self (f := f) x
  map_comp g h := by ext x; exact (InverseSystem.map_map (f := f) _ _ x).symm

open CategoryTheory in
/-- **Kőnig's lemma for surjective systems.** In an inverse system of finite types over a directed
preorder whose transition maps are surjective, every element `y` of a single `X i` is the `i`-th
component of a compatible family. In particular the projections from the inverse limit to the
`X i` are surjective. -/
theorem exists_forall_map_eq_and_eq_of_surjective [∀ i, Finite (X i)]
    (f : ∀ ⦃i j⦄, i ≤ j → X j → X i) [InverseSystem f]
    (hf : ∀ ⦃i j⦄ (h : i ≤ j), Function.Surjective (f h)) {i : ι} (y : X i) :
    ∃ x : ∀ i, X i, (∀ ⦃i j⦄ (h : i ≤ j), f h (x j) = x i) ∧ x i = y := by
  -- Every `X j` is nonempty: it receives a map from `X k`, for a common upper bound `k` of `i`
  -- and `j`, and `X k` is nonempty because it maps onto `X i`, which contains `y`.
  have : ∀ j : ιᵒᵖ, Nonempty ((typeFunctor f).obj j) := fun j ↦ by
    obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j.unop
    obtain ⟨z, -⟩ := hf hik y
    exact ⟨f hjk z⟩
  have : ∀ j : ιᵒᵖ, Finite ((typeFunctor f).obj j) := fun j ↦ inferInstanceAs (Finite (X j.unop))
  obtain ⟨⟨x, hx⟩, hxy⟩ := (typeFunctor f).eval_section_surjective_of_surjective
    (fun _ _ h ↦ hf (leOfHom h.unop)) (Opposite.op i) y
  exact ⟨fun j ↦ x (Opposite.op j), fun _ _ h ↦ hx (homOfLE h).op, hxy⟩

end Directed

section Codirected

variable {ι : Type*} [Preorder ι] [IsCodirectedOrder ι] {X : ι → Type*}

/-- **Kőnig's lemma for a codirected index.** A `DirectedSystem` of nonempty finite types over a
codirected preorder has a compatible family. This is `exists_forall_map_eq_of_finite` read on the
order dual, and is the form taken by a system of finite quotients indexed by, say, the open
normal subgroups of a profinite group ordered by inclusion: there the maps run along the order
and the index is directed downwards. -/
theorem exists_forall_map_eq_of_codirected_of_finite [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (f : ∀ ⦃i j⦄, i ≤ j → X i → X j) [DirectedSystem X f] :
    ∃ x : ∀ i, X i, ∀ ⦃i j⦄ (h : i ≤ j), f h (x i) = x j := by
  let g : ∀ ⦃i j : ιᵒᵈ⦄, i ≤ j → X (OrderDual.ofDual j) → X (OrderDual.ofDual i) :=
    fun _ _ h ↦ f h
  have : InverseSystem g :=
    { map_self := fun _ x ↦ DirectedSystem.map_self (f := f) x
      map_map := fun _ _ _ hkj hji x ↦ DirectedSystem.map_map (f := f) hji hkj x }
  obtain ⟨x, hx⟩ := exists_forall_map_eq_of_finite g
  exact ⟨fun i ↦ x (OrderDual.toDual i), fun _ _ h ↦ hx (OrderDual.toDual_le_toDual.mpr h)⟩

end Codirected

section Sequence

variable {S : ℕ → Type*} (β : ∀ k, S (k + 1) → S k)

open CategoryTheory in
/-- **Sequential inverse limits of nonempty compact Hausdorff spaces are nonempty.** A sequence
of nonempty compact Hausdorff spaces `S k` with continuous one-step maps `β k : S (k + 1) → S k`
has a compatible family: some `s : ∀ k, S k` satisfies `β k (s (k + 1)) = s k` for every `k`. -/
theorem exists_forall_map_succ_eq_of_compact_t2 [∀ k, TopologicalSpace (S k)]
    [∀ k, CompactSpace (S k)] [∀ k, T2Space (S k)] [∀ k, Nonempty (S k)]
    (hβ : ∀ k, Continuous (β k)) : ∃ s : ∀ k, S k, ∀ k, β k (s (k + 1)) = s k := by
  -- The one-step maps assemble into a functor `ℕᵒᵖ ⥤ TopCat`. The index `ℕᵒᵖ` is cofiltered, so
  -- Mathlib's Kőnig lemma for compact Hausdorff systems gives a point of its limit.
  let F := Functor.ofOpSequence (X := fun k ↦ TopCat.of (S k)) fun k ↦ TopCat.ofHom ⟨β k, hβ k⟩
  have : ∀ k : ℕᵒᵖ, Nonempty (F.obj k) := fun k ↦ inferInstanceAs (Nonempty (S k.unop))
  have : ∀ k : ℕᵒᵖ, CompactSpace (F.obj k) := fun k ↦ inferInstanceAs (CompactSpace (S k.unop))
  have : ∀ k : ℕᵒᵖ, T2Space (F.obj k) := fun k ↦ inferInstanceAs (T2Space (S k.unop))
  obtain ⟨⟨s, hs⟩⟩ := TopCat.nonempty_limitCone_of_compact_t2_cofiltered_system F
  -- Along `k ≤ k + 1` the functor acts by the one-step map `β k`.
  refine ⟨fun k ↦ s (Opposite.op k), fun k ↦ ?_⟩
  have := hs (homOfLE (Nat.le_add_right k 1)).op
  rwa [Functor.ofOpSequence_map_homOfLE_succ] at this

/-- **Kőnig's lemma, sequential form.** A sequence of nonempty finite types `S k` with one-step
maps `β k : S (k + 1) → S k` has a compatible family: some `s : ∀ k, S k` satisfies
`β k (s (k + 1)) = s k` for every `k`. -/
theorem exists_forall_map_succ_eq_of_finite [∀ k, Finite (S k)] [∀ k, Nonempty (S k)] :
    ∃ s : ∀ k, S k, ∀ k, β k (s (k + 1)) = s k := by
  let _ : ∀ k, TopologicalSpace (S k) := fun _ ↦ ⊥
  have : ∀ k, DiscreteTopology (S k) := fun _ ↦ ⟨rfl⟩
  exact exists_forall_map_succ_eq_of_compact_t2 β fun _ ↦ continuous_of_discreteTopology

/-- **Compatible families lift along a map of towers once the fibres have one.** Let
`α k : A (k + 1) → A k` and `β k : B (k + 1) → B k` be towers of types, `g k : A k → B k` maps
commuting with the towers, and `b` a compatible family in the tower `B` with each `b k` in the
range of `g k`. The maps `α k` restrict to maps `γ k` between the nonempty fibres
`g k ⁻¹' {b k}`. If this tower of fibres has a compatible family, then `b` is the image of a
compatible family in the tower `A`. The lifting theorems below supply the compatible family of
fibres by Kőnig's lemma. -/
private theorem exists_forall_map_succ_eq_and_forall_eq_of_fibers {A B : ℕ → Type*}
    (α : ∀ k, A (k + 1) → A k) (β : ∀ k, B (k + 1) → B k) (g : ∀ k, A k → B k)
    (hsq : ∀ k (a : A (k + 1)), g k (α k a) = β k (g (k + 1) a))
    (b : ∀ k, B k) (hb : ∀ k, β k (b (k + 1)) = b k) (hgb : ∀ k, b k ∈ Set.range (g k))
    (hfib : ∀ [∀ k, Nonempty (g k ⁻¹' {b k})] (γ : ∀ k, g (k + 1) ⁻¹' {b (k + 1)} → g k ⁻¹' {b k}),
      (∀ k a, (γ k a : A k) = α k a) → ∃ s : ∀ k, g k ⁻¹' {b k}, ∀ k, γ k (s (k + 1)) = s k) :
    ∃ a : ∀ k, A k, (∀ k, α k (a (k + 1)) = a k) ∧ ∀ k, g k (a k) = b k := by
  have : ∀ k, Nonempty (g k ⁻¹' {b k}) := fun k ↦
    let ⟨a, ha⟩ := hgb k
    ⟨⟨a, ha⟩⟩
  obtain ⟨s, hs⟩ := hfib (fun k a ↦
    ⟨α k a.val, by simp [hsq, Set.mem_singleton_iff.mp a.property, hb]⟩) fun _ _ ↦ rfl
  exact ⟨fun k ↦ (s k).val, fun k ↦ congrArg Subtype.val (hs k), fun k ↦ (s k).property⟩

variable {A B : ℕ → Type*} [∀ k, TopologicalSpace (A k)] [∀ k, CompactSpace (A k)]
  [∀ k, T2Space (A k)] [∀ k, TopologicalSpace (B k)] [∀ k, T1Space (B k)]

/-- **Compatible families lift along a map of towers.** Let `α k : A (k + 1) → A k` be a tower of
compact Hausdorff spaces with continuous maps, `β k : B (k + 1) → B k` a tower of `T1` spaces, and
`g k : A k → B k` continuous maps commuting with the towers. Then a compatible family `b` in the
tower `B` with each `b k` in the range of `g k` is the image of a compatible family `a` in the
tower `A`. In particular, when every `g k` is surjective the induced map on sequential inverse
limits is surjective. The transition maps `α k` need not be surjective. -/
theorem exists_forall_map_succ_eq_and_forall_eq_of_forall_mem_range (α : ∀ k, A (k + 1) → A k)
    (β : ∀ k, B (k + 1) → B k) (g : ∀ k, A k → B k) (hα : ∀ k, Continuous (α k))
    (hg : ∀ k, Continuous (g k)) (hsq : ∀ k (a : A (k + 1)), g k (α k a) = β k (g (k + 1) a))
    (b : ∀ k, B k) (hb : ∀ k, β k (b (k + 1)) = b k) (hgb : ∀ k, b k ∈ Set.range (g k)) :
    ∃ a : ∀ k, A k, (∀ k, α k (a (k + 1)) = a k) ∧ ∀ k, g k (a k) = b k := by
  have : ∀ k, CompactSpace (g k ⁻¹' {b k}) := fun k ↦
    isCompact_iff_compactSpace.mp (isClosed_singleton.preimage (hg k)).isCompact
  -- The fibre tower consists of compact Hausdorff spaces with continuous restrictions of `α`.
  exact exists_forall_map_succ_eq_and_forall_eq_of_fibers α β g hsq b hb hgb fun γ hγ ↦
    exists_forall_map_succ_eq_of_compact_t2 (S := fun k ↦ g k ⁻¹' {b k}) γ fun k ↦
      continuous_induced_rng.2 <| ((hα k).comp continuous_subtypeVal).congr fun a ↦ (hγ k a).symm

end Sequence

/-- **Compatible families lift along a map of towers with finite fibres.** Let
`α k : A (k + 1) → A k` and `β k : B (k + 1) → B k` be towers of types and `g k : A k → B k` maps
commuting with the towers. Then a compatible family `b` in the tower `B` such that each fibre
`g k ⁻¹' {b k}` is finite and nonempty is the image of a compatible family `a` in the tower
`A`. -/
theorem exists_forall_map_succ_eq_and_forall_eq_of_forall_mem_range_of_finite_preimage
    {A B : ℕ → Type*} (α : ∀ k, A (k + 1) → A k) (β : ∀ k, B (k + 1) → B k) (g : ∀ k, A k → B k)
    (hsq : ∀ k (a : A (k + 1)), g k (α k a) = β k (g (k + 1) a))
    (b : ∀ k, B k) (hb : ∀ k, β k (b (k + 1)) = b k) (hgb : ∀ k, b k ∈ Set.range (g k))
    (hfin : ∀ k, (g k ⁻¹' {b k}).Finite) :
    ∃ a : ∀ k, A k, (∀ k, α k (a (k + 1)) = a k) ∧ ∀ k, g k (a k) = b k := by
  have : ∀ k, Finite (g k ⁻¹' {b k}) := fun k ↦ (hfin k).to_subtype
  exact exists_forall_map_succ_eq_and_forall_eq_of_fibers α β g hsq b hb hgb fun γ _ ↦
    exists_forall_map_succ_eq_of_finite (S := fun k ↦ g k ⁻¹' {b k}) γ

end TauCeti
