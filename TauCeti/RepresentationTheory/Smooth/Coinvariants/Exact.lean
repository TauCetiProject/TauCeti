/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import TauCeti.RepresentationTheory.Smooth.Abelian
public import TauCeti.RepresentationTheory.Smooth.Averaging
public import TauCeti.RepresentationTheory.Smooth.Coinvariants
public import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
public import TauCeti.Topology.Algebra.Group.Quotient.Basic
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Jacquet's lemma and exactness of coinvariants

Let the subgroup `N` of a topological group `G` be the union of a directed family of compact
subgroups `K i` whose pro-orders are invertible in the coefficient ring `A`. This is the case for
the unipotent radical of a parabolic subgroup of a `p`-adic reductive group if `p` is a unit in `A`.
**Jacquet's lemma** says that a vector `v` of a smooth representation dies in the coinvariants `V_N`
if and only if its average over some `K i` vanishes. As averages commute with intertwining maps, it
follows that for a normal subgroup `N` the functor of coinvariants is exact.

The invertibility hypothesis is necessary: for `N = ℤ/p` and `A = 𝔽_p`, taking coinvariants is not
left exact.

## Main results

* `Representation.mem_coinvariantsKer_comp_subtype_iff_exists_smoothAverage_eq_zero`: Jacquet's
  lemma.
* `Representation.IntertwiningMap.apply_mem_coinvariantsKer_iff_of_injective`: an injective map of
  smooth representations is injective on coinvariants.
* `Representation.IntertwiningMap.apply_mem_coinvariantsKer_iff_of_forall_isCompact`: the same for
  the coinvariants of the whole group, if its compact subsets lie in compact open subgroups of
  invertible pro-order.
* `TauCeti.SmoothRep.preservesHomology_quotientToCoinvariantsFunctor`,
  `TauCeti.SmoothRep.preservesFiniteLimits_quotientToCoinvariantsFunctor`: the functor of
  coinvariants is exact.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Propositions 3.2.1 and 3.2.3.
-/

public section

open CategoryTheory Limits

namespace Representation

variable {A G V W ι : Type*} [CommRing A] [Group G] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W] {N : Subgroup G} {K : ι → Subgroup G}

variable [TopologicalSpace G] [SeparatelyContinuousMul G] [∀ i, CompactSpace (K i)]

/-- **Jacquet's lemma.** Let `N` be the union of a directed family of compact subgroups `K i` of
pro-order invertible in `A`. A vector `v` of a smooth representation belongs to `V(N)`, the span of
the vectors `n v - v` for `n` in `N`, if and only if its average over some `K i` is zero. -/
theorem mem_coinvariantsKer_comp_subtype_iff_exists_smoothAverage_eq_zero
    [Nonempty ι] (ρ : Representation A G V) [IsSmooth ρ] (hK : Directed (· ≤ ·) K)
    (hN : N = ⨆ i, K i)
    (hA : ∀ i, TauCeti.HasUnitProOrder A (K i)) {v : V} :
    v ∈ Coinvariants.ker (ρ.comp N.subtype) ↔
      ∃ i, smoothAverage (ρ.comp (K i).subtype) (hA i) v = 0 := by
  rw [ρ.mem_coinvariantsKer_comp_subtype_iff_of_directed hK hN]
  exact exists_congr fun i ↦ by rw [← ker_smoothAverage _ (hA i), LinearMap.mem_ker]

/-- An injective map of smooth representations is injective on the coinvariants of a directed union
of compact subgroups of invertible pro-order: the preimage of `W(N)` is `V(N)`. -/
theorem IntertwiningMap.apply_mem_coinvariantsKer_iff_of_injective
    {ρ : Representation A G V} {σ : Representation A G W} [IsSmooth ρ] [IsSmooth σ]
    (f : ρ.IntertwiningMap σ) (hf : Function.Injective f) (hK : Directed (· ≤ ·) K)
    (hN : N = ⨆ i, K i) (hA : ∀ i, TauCeti.HasUnitProOrder A (K i)) {v : V} :
    f v ∈ Coinvariants.ker (σ.comp N.subtype) ↔ v ∈ Coinvariants.ker (ρ.comp N.subtype) := by
  cases isEmpty_or_nonempty ι
  · simp [coinvariantsKer_comp_subtype_eq_iSup _ hN, map_eq_zero_iff f hf]
  rw [mem_coinvariantsKer_comp_subtype_iff_exists_smoothAverage_eq_zero _ hK hN hA,
    mem_coinvariantsKer_comp_subtype_iff_exists_smoothAverage_eq_zero _ hK hN hA]
  refine exists_congr fun i ↦ ?_
  have h := map_smoothAverage (ρ.comp (K i).subtype) (hA i) (f.res (K i).subtype) v
  rw [IntertwiningMap.coe_res] at h
  rw [← h, map_eq_zero_iff f hf]

/-- An injective map to a smooth representation of `G` is injective on the coinvariants of `G`, if
every compact subset of `G` lies in a compact open subgroup of pro-order invertible in `A`. -/
theorem IntertwiningMap.apply_mem_coinvariantsKer_iff_of_forall_isCompact
    {A G V W : Type*} [CommRing A] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
    [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W] {ρ : Representation A G V}
    {σ : Representation A G W} [IsSmooth σ] (f : ρ.IntertwiningMap σ)
    (hf : Function.Injective f) (hG : ∀ C : Set G, IsCompact C →
      ∃ U : TauCeti.CompactOpenSubgroup G, TauCeti.HasUnitProOrder A U.toSubgroup ∧ C ⊆ U) {v : V} :
    f v ∈ Coinvariants.ker σ ↔ v ∈ Coinvariants.ker ρ := by
  have : IsSmooth ρ := .of_injective f hf
  let K (U : {U : TauCeti.CompactOpenSubgroup G // TauCeti.HasUnitProOrder A U.toSubgroup}) :
      Subgroup G := U.val.toSubgroup
  have (U : {U : TauCeti.CompactOpenSubgroup G // TauCeti.HasUnitProOrder A U.toSubgroup}) :
      CompactSpace (K U) := isCompact_iff_compactSpace.1 U.val.isCompact
  have hK : Directed (· ≤ ·) K := fun U V ↦ by
    obtain ⟨W, hW, h⟩ := hG _ (U.val.isCompact.union V.val.isCompact)
    exact ⟨⟨W, hW⟩, fun _ hx ↦ h (.inl hx), fun _ hx ↦ h (.inr hx)⟩
  have htop : ⊤ = ⨆ U, K U := (eq_top_iff.2 fun g _ ↦ by
    obtain ⟨W, hW, h⟩ := hG _ (isCompact_singleton (x := g))
    exact Subgroup.mem_iSup_of_mem ⟨W, hW⟩ (h rfl)).symm
  have h := f.apply_mem_coinvariantsKer_iff_of_injective hf hK htop (fun U ↦ U.property) (v := v)
  have hs : Function.Surjective (⊤ : Subgroup G).subtype := fun g ↦ ⟨⟨g, Subgroup.mem_top g⟩, rfl⟩
  rwa [coinvariantsKer_comp_of_surjective _ _ hs, coinvariantsKer_comp_of_surjective _ _ hs] at h

end Representation

namespace TauCeti.SmoothRep

open Representation

universe w u v

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {N : Subgroup G} [N.Normal]
  {ι : Type*} {K : ι → Subgroup G} [∀ i, CompactSpace (K i)]

/-- Taking `N`-coinvariants preserves injections if `N` is the union of a directed family of compact
subgroups of invertible pro-order. -/
theorem quotientToCoinvariantsFunctor_map_injective (hK : Directed (· ≤ ·) K) (hN : N = ⨆ i, K i)
    (hA : ∀ i, HasUnitProOrder A (K i)) {V W : SmoothRep.{w} A G} (f : V ⟶ W)
    (hf : Function.Injective f.hom.hom) :
    Function.Injective ((quotientToCoinvariantsFunctor A N).map f).hom.hom := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective (V.obj.ρ.comp N.subtype) x
  rw [quotientToCoinvariantsFunctor_map_hom_hom_apply_mk] at hx
  exact (Coinvariants.mk_eq_zero _).2 <|
    (f.hom.hom.apply_mem_coinvariantsKer_iff_of_injective hf hK hN hA).1 <|
      (Coinvariants.mk_eq_zero _).1 hx

/-- Taking `N`-coinvariants preserves monomorphisms if `N` is the union of a directed family of
compact subgroups of invertible pro-order. -/
theorem preservesMonomorphisms_quotientToCoinvariantsFunctor (hK : Directed (· ≤ ·) K)
    (hN : N = ⨆ i, K i) (hA : ∀ i, HasUnitProOrder A (K i)) :
    (quotientToCoinvariantsFunctor.{w} A N).PreservesMonomorphisms where
  preserves f _ := (mono_iff_injective _).2
    (quotientToCoinvariantsFunctor_map_injective hK hN hA f
      ((mono_iff_injective f).1 inferInstance))

/-- **Taking `N`-coinvariants is exact** if `N` is the union of a directed family of compact
subgroups of invertible pro-order: it preserves homology. -/
theorem preservesHomology_quotientToCoinvariantsFunctor (hK : Directed (· ≤ ·) K)
    (hN : N = ⨆ i, K i) (hA : ∀ i, HasUnitProOrder A (K i)) :
    (quotientToCoinvariantsFunctor.{w} A N).PreservesHomology :=
  have := preservesMonomorphisms_quotientToCoinvariantsFunctor.{w} hK hN hA
  Functor.preservesHomology_of_preservesMonos_and_cokernels _

/-- **Taking `N`-coinvariants is left exact** if `N` is the union of a directed family of compact
subgroups of invertible pro-order. -/
theorem preservesFiniteLimits_quotientToCoinvariantsFunctor (hK : Directed (· ≤ ·) K)
    (hN : N = ⨆ i, K i) (hA : ∀ i, HasUnitProOrder A (K i)) :
    PreservesFiniteLimits (quotientToCoinvariantsFunctor.{w} A N) :=
  have := preservesHomology_quotientToCoinvariantsFunctor.{w} hK hN hA
  Functor.preservesFiniteLimits_of_preservesHomology _

end TauCeti.SmoothRep
