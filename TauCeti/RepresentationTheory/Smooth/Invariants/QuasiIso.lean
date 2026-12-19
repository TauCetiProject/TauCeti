/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Topology.Defs.Filter
public import TauCeti.RepresentationTheory.Smooth.Invariants.Exact
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Homology.ShortComplex.QuasiIso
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
`K ∈ 𝒦`.

## Main results

* `TauCeti.SmoothRep.isIso_of_forall_isIso_invariantsFunctor_map`: a morphism of smooth
  representations that is an isomorphism on `K`-invariants for all `K ∈ 𝒦` is an isomorphism.
* `TauCeti.SmoothRep.shortComplex_quasiIso_of_forall`: the same test for a morphism of short
  complexes, when the functors of `K`-invariants preserve homology.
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
/-- Two vectors of a smooth representation are fixed by a common member of a family `𝒦` of
subgroups that is cofinal among the neighbourhoods of `1`. -/
theorem exists_le_stabilizer (h𝒦 : ∀ s ∈ 𝓝 (1 : G), ∃ K ∈ 𝒦, (K : Set G) ⊆ s)
    (V : SmoothRep.{w} A G) (v w : V.obj.V) :
    ∃ K ∈ 𝒦, K ≤ V.obj.ρ.stabilizer v ∧ K ≤ V.obj.ρ.stabilizer w := by
  have hv := Representation.IsSmooth.isOpen_stabilizer (ρ := V.obj.ρ) v
  have hw := Representation.IsSmooth.isOpen_stabilizer (ρ := V.obj.ρ) w
  have hs : (V.obj.ρ.stabilizer v : Set G) ∩ (V.obj.ρ.stabilizer w : Set G) ∈ 𝓝 (1 : G) :=
    Filter.inter_mem (hv.mem_nhds (Subgroup.one_mem _)) (hw.mem_nhds (Subgroup.one_mem _))
  obtain ⟨K, hK, hKs⟩ := h𝒦 _ hs
  exact ⟨K, hK, fun g hg ↦ (hKs hg).1, fun g hg ↦ (hKs hg).2⟩

/-- **Isomorphisms are detected by invariants.** If every neighbourhood of `1` contains a member of
the family `𝒦` of subgroups and a morphism `f` of smooth representations induces an isomorphism on
`K`-invariants for all `K ∈ 𝒦`, then `f` is an isomorphism. -/
theorem isIso_of_forall_isIso_invariantsFunctor_map
    (h𝒦 : ∀ s ∈ 𝓝 (1 : G), ∃ K ∈ 𝒦, (K : Set G) ⊆ s) {V W : SmoothRep.{w} A G} (f : V ⟶ W)
    (hf : ∀ K ∈ 𝒦, IsIso ((invariantsFunctor A K).map f)) : IsIso f := by
  have hinj : Function.Injective f.hom.hom := by
    intro v w hvw
    obtain ⟨K, hK, hv, hw⟩ := exists_le_stabilizer h𝒦 V v w
    have := hf K hK
    have hb := (ConcreteCategory.bijective_of_isIso ((invariantsFunctor A K).map f)).1
    let x : Representation.invariants (V.obj.ρ.comp K.subtype) :=
      ⟨v, Representation.mem_invariants_comp_subtype_iff.2 hv⟩
    let y : Representation.invariants (V.obj.ρ.comp K.subtype) :=
      ⟨w, Representation.mem_invariants_comp_subtype_iff.2 hw⟩
    have hxy : x = y := hb (Subtype.ext
      ((coe_invariantsFunctor_map_hom_apply K f x).trans
        (hvw.trans (coe_invariantsFunctor_map_hom_apply K f y).symm)))
    exact congrArg Subtype.val hxy
  have hsurj : Function.Surjective f.hom.hom := by
    intro w
    obtain ⟨K, hK, hw, -⟩ := exists_le_stabilizer h𝒦 W w w
    have := hf K hK
    have hb := (ConcreteCategory.bijective_of_isIso ((invariantsFunctor A K).map f)).2
    let x : Representation.invariants (W.obj.ρ.comp K.subtype) :=
      ⟨w, Representation.mem_invariants_comp_subtype_iff.2 hw⟩
    obtain ⟨y, hy⟩ := hb x
    let y' : Representation.invariants (V.obj.ρ.comp K.subtype) := y
    exact ⟨y'.val, (coe_invariantsFunctor_map_hom_apply K f y').symm.trans
      (congrArg Subtype.val hy)⟩
  have : Mono f := (mono_iff_injective f).2 hinj
  have : Epi f := (epi_iff_surjective f).2 hsurj
  exact Balanced.isIso_of_mono_of_epi f

/-- A morphism of short complexes of smooth representations is a quasi-isomorphism once its
`K`-invariants are, for all `K ∈ 𝒦`, where the functors of `K`-invariants preserve homology. -/
theorem shortComplex_quasiIso_of_forall
    (h𝒦 : ∀ s ∈ 𝓝 (1 : G), ∃ K ∈ 𝒦, (K : Set G) ⊆ s)
    (hF : ∀ K ∈ 𝒦, (invariantsFunctor.{w} A K).PreservesHomology)
    {S₁ S₂ : ShortComplex (SmoothRep.{w} A G)} (φ : S₁ ⟶ S₂)
    (h : ∀ K ∈ 𝒦, ShortComplex.QuasiIso ((invariantsFunctor A K).mapShortComplex.map φ)) :
    ShortComplex.QuasiIso φ := by
  have γ : ShortComplex.LeftHomologyMapData φ S₁.leftHomologyData S₂.leftHomologyData := default
  rw [γ.quasiIso_iff]
  refine isIso_of_forall_isIso_invariantsFunctor_map h𝒦 γ.φH fun K hK ↦ ?_
  have := hF K hK
  have hK' := h K hK
  rwa [(γ.map (invariantsFunctor A K)).quasiIso_iff,
    ShortComplex.LeftHomologyMapData.map_φH] at hK'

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
  have hF : ∀ K ∈ 𝒦, (invariantsFunctor.{w} A K).PreservesHomology := fun K hK ↦ by
    have : CompactSpace K := isCompact_iff_compactSpace.1 (hc K hK)
    exact preservesHomology_invariantsFunctor K (hU K hK)
  constructor
  · intro hf K hK
    have := hF K hK
    infer_instance
  · intro h
    refine ⟨fun i ↦ (quasiIsoAt_iff f i).2 ?_⟩
    exact shortComplex_quasiIso_of_forall h𝒦 hF _ fun K hK ↦
      (quasiIsoAt_iff _ i).1 ((h K hK).quasiIsoAt i)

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
