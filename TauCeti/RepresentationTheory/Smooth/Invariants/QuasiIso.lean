/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Topology.Defs.Filter
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import TauCeti.RepresentationTheory.Smooth.Invariants.Exact
import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
import TauCeti.RepresentationTheory.Stabilizer

/-!
# Detecting isomorphisms and quasi-isomorphisms by invariants

Every vector of a smooth representation is fixed by an open subgroup. Hence a family of subgroups
such that every neighbourhood of `1` contains one of them detects the vectors of a smooth
representation. This file uses the detection to test, by the functors of invariants, whether a
morphism of smooth representations is an isomorphism and whether a morphism of complexes of smooth
representations is a quasi-isomorphism. The complexes may be unbounded and may have any shape.

Let `𝒦` be a set of subgroups of `G` such that every neighbourhood of `1` contains a member of `𝒦`.
A morphism `f` of smooth representations is an isomorphism as soon as `f^K` is an isomorphism for
every `K ∈ 𝒦`. If each `K ∈ 𝒦` is compact with invertible pro-order in the coefficient ring, the
functors `V ↦ V^K` are exact. Then a morphism of complexes of smooth representations is a
quasi-isomorphism exactly when its termwise `K`-invariants are a quasi-isomorphism for every
`K ∈ 𝒦`. This is Mathlib's `CategoryTheory.JointlyReflectIsomorphisms.quasiIso_iff` for the family
of functors `V ↦ V^K`.

## Main results

* `TauCeti.SmoothRep.jointlyFaithful_invariantsFunctor`: the functors of `K`-invariants for
  `K ∈ 𝒦` are jointly faithful.
* `TauCeti.SmoothRep.jointlyReflectIsomorphisms_invariantsFunctor`: a morphism of smooth
  representations that is an isomorphism on `K`-invariants for all `K ∈ 𝒦` is an isomorphism.
* `TauCeti.SmoothRep.quasiIso_iff_forall_quasiIso_invariantsFunctor`: a morphism of complexes of
  smooth representations is a quasi-isomorphism exactly when its termwise `K`-invariants are a
  quasi-isomorphism for all `K ∈ 𝒦`.
* `TauCeti.SmoothRep.quasiIso_iff_of_hasCofinalUnitProOrder`: if `G` has cofinal invertible
  pro-order in `A`, it suffices to test on the compact open subgroups of invertible pro-order.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Section V.4.
-/

public section

open CategoryTheory Limits Topology HomologicalComplex

universe w u v

namespace TauCeti

namespace SmoothRep

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {𝒦 : Set (Subgroup G)}

omit [SeparatelyContinuousMul G] in
/-- **Invariants are jointly faithful.** If every neighbourhood of `1` contains a member of the
family `𝒦` of subgroups, two morphisms of smooth representations that agree on `K`-invariants for
all `K ∈ 𝒦` are equal: each vector is fixed by a member of `𝒦`. -/
theorem jointlyFaithful_invariantsFunctor (h𝒦 : ∀ s ∈ 𝓝 (1 : G), ∃ K ∈ 𝒦, (K : Set G) ⊆ s) :
    JointlyFaithful fun K : 𝒦 ↦ invariantsFunctor.{w} A (K : Subgroup G) where
  map_injective {V _ f g} h := ObjectProperty.hom_ext _ <| Rep.hom_ext <| by
    ext v
    have hv := Representation.IsSmooth.isOpen_stabilizer (ρ := V.obj.ρ) v
    obtain ⟨K, hK, hKv⟩ := h𝒦 _ (hv.mem_nhds (Subgroup.one_mem _))
    let x : Representation.invariants (V.obj.ρ.comp K.subtype) :=
      ⟨v, Representation.mem_invariants_comp_subtype_iff.2 hKv⟩
    have hx := congrArg (fun φ ↦ Subtype.val (φ.hom x)) (h ⟨K, hK⟩)
    exact (coe_invariantsFunctor_map_hom_apply K f x).symm.trans
      (hx.trans (coe_invariantsFunctor_map_hom_apply K g x))

/-- **Isomorphisms are detected by invariants.** If every neighbourhood of `1` contains a member of
the family `𝒦` of subgroups, a morphism of smooth representations that induces an isomorphism on
`K`-invariants for all `K ∈ 𝒦` is an isomorphism. -/
theorem jointlyReflectIsomorphisms_invariantsFunctor
    (h𝒦 : ∀ s ∈ 𝓝 (1 : G), ∃ K ∈ 𝒦, (K : Set G) ⊆ s) :
    JointlyReflectIsomorphisms fun K : 𝒦 ↦ invariantsFunctor.{w} A (K : Subgroup G) :=
  (jointlyFaithful_invariantsFunctor h𝒦).jointlyReflectsIsomorphisms

/-- **Quasi-isomorphisms are detected by invariants.** Let every neighbourhood of `1` contain a
member of the family `𝒦` of subgroups, and let each member be compact with invertible pro-order in
`A`. A morphism `f` of complexes of smooth representations, of any shape and without boundedness
assumption, is a quasi-isomorphism exactly when its termwise `K`-invariants are a quasi-isomorphism
for every `K ∈ 𝒦`. -/
theorem quasiIso_iff_forall_quasiIso_invariantsFunctor
    (h𝒦 : ∀ s ∈ 𝓝 (1 : G), ∃ K ∈ 𝒦, (K : Set G) ⊆ s)
    (hc : ∀ K ∈ 𝒦, IsCompact (K : Set G)) (hU : ∀ K ∈ 𝒦, HasUnitProOrder A K)
    {J : Type*} {c : ComplexShape J} {C D : HomologicalComplex (SmoothRep.{w} A G) c}
    (f : C ⟶ D) :
    QuasiIso f ↔
      ∀ K ∈ 𝒦, QuasiIso (((invariantsFunctor A K).mapHomologicalComplex c).map f) := by
  have (K : 𝒦) : PreservesFiniteColimits (invariantsFunctor.{w} A (K : Subgroup G)) :=
    have : CompactSpace (K : Subgroup G) := isCompact_iff_compactSpace.1 (hc K K.property)
    preservesFiniteColimits_invariantsFunctor _ (hU K K.property)
  exact ((jointlyReflectIsomorphisms_invariantsFunctor h𝒦).quasiIso_iff f).trans Subtype.forall

/-- **Quasi-isomorphisms are detected on compact open subgroups.** If the compact open subgroups of
invertible pro-order in `A` are cofinal in `G`, a morphism of complexes of smooth representations
is a quasi-isomorphism exactly when its termwise `K`-invariants are a quasi-isomorphism for each of
these subgroups `K`. -/
theorem quasiIso_iff_of_hasCofinalUnitProOrder (hG : HasCofinalUnitProOrder A G)
    {J : Type*} {c : ComplexShape J} {C D : HomologicalComplex (SmoothRep.{w} A G) c}
    (f : C ⟶ D) :
    QuasiIso f ↔ ∀ K : Subgroup G, IsOpen (K : Set G) → IsCompact (K : Set G) →
      HasUnitProOrder A K →
        QuasiIso (((invariantsFunctor A K).mapHomologicalComplex c).map f) := by
  rw [quasiIso_iff_forall_quasiIso_invariantsFunctor
    (𝒦 := {K | IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧ HasUnitProOrder A K})
    (fun s hs ↦ ?_) (fun K hK ↦ hK.2.1) (fun K hK ↦ hK.2.2)]
  · exact ⟨fun h K h₁ h₂ h₃ ↦ h K ⟨h₁, h₂, h₃⟩, fun h K hK ↦ h K hK.1 hK.2.1 hK.2.2⟩
  · obtain ⟨K, hc, hu, hK⟩ := hasCofinalUnitProOrder_iff.1 hG s hs
    exact ⟨K.toSubgroup, ⟨K.isOpen, hc, hu⟩, hK⟩

end SmoothRep

end TauCeti
