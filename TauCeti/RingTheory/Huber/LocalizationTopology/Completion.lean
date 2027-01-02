/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.LocalizationTopology.UniversalProperty
public import TauCeti.RingTheory.Huber.Completion.Basic
public import TauCeti.RingTheory.Localization.Completion
public import TauCeti.Topology.Algebra.UniformRing

import Mathlib.Topology.Algebra.Algebra
import TauCeti.RingTheory.Ideal.Maps

/-!
# The completion `A⟨T/s⟩`

The separated completion of `Aₛ` under `locTopology` is Wedhorn's `A⟨T/s⟩`. It is a Huber ring,
and the universal property of `LocalizationTopology.UniversalProperty` extends across it for
complete Hausdorff targets.

## Main definitions

* `locUniformSpace P T s S` : the uniformity `locTopology` determines, packaged so that
  `UniformSpace.Completion S` can be written down.
* `toCompletionLoc P T s S` : the structure map `A → A⟨T/s⟩`.
* `localizationUniform P T s S` : the pair `localization`, transported to the topology
  `locUniformSpace` induces, so that no statement about `A⟨T/s⟩` carries the transport.
* `completionLocalization P T s S` : the pair of definition `A⟨T/s⟩` carries.

## Main results

* `locUniformSpace_toTopologicalSpace`: the topology `locUniformSpace` induces is `locTopology`.
  This is what a proof rewrites against, so no body in this file needs exposing.
* `isOpen_map_algebraMap_locUniformSpace`: the image of an open ideal is open for the packaged
  uniformity on the localization.
* `locUniformSpace_congr`: presentations sharing a ring of definition share the uniformity, so
  the two completions `A⟨T/s⟩` are the same object.
* `toCompletionLoc_heq`: the two structure maps `A → A⟨T/s⟩` into them agree. This is what
  `locUniformSpace_congr` alone does not give — it identifies only the codomains — and it is what
  a statement about the maps *out of* `A⟨T/s⟩` needs before it can be carried between
  presentations. The maps out of it remain a further question.
* `locUniformSpace_congr_pairOfDefinition` and `toCompletionLoc_heq_pairOfDefinition`: the same
  two statements for two pairs of definition of `A` and one presentation `(T, s)`.
* `locUniformSpace_eq_of_eq_image_mul_left`: rescaling a presentation by a common factor leaves the
  uniformity alone.
* `subring_mem_nhds_zero_locUniformSpace`: a subring of `Aₛ` containing the image of `A₀` and the
  fractions `t/s` is a neighbourhood of zero.
* `isUniformAddGroup_locUniformSpace` and `isTopologicalRing_locUniformSpace`: the two companions
  of `locUniformSpace`. Since `locTopology` is not an instance, a statement about `A⟨T/s⟩` has to
  name its structures; these three declarations are what it names.
* `localizationUniform_ringOfDefinition`, `mem_localizationUniform_idealOfDefinition` and
  `localizationUniform_idealImage`, with `completionLocalization_ringOfDefinition` and
  `mem_completionLocalization_idealOfDefinition`: the completed pair's API, reducing to the
  concrete `D`, `J` and `locIdealImage`.
* `toCompletionLoc_mem_completionLocalization_ringOfDefinition` and
  `divBy_mem_completionLocalization_ringOfDefinition`: the image of `A₀` and each fraction `t/s`
  lie in the completed ring of definition.
* `toCompletionLoc_sub_mem_completionIdealImage`: an approximation of a point of `A⟨T/s⟩` from `Aₛ`
  can be corrected by an element of `locIdealImage` to one from `A`.
* `map_divBy_mul_toCompletionLoc` and `map_divBy_eq_iff`: clearing and characterising the image
  of a distinguished fraction `t/s` under a multiplicative or monoid homomorphism out of `A⟨T/s⟩`.
* `continuous_toCompletionLoc`: the structure map `A → A⟨T/s⟩` is continuous.
* `algebraMap_completion_eq_toCompletionLoc`: the structure map is the algebra map of the
  `A`-algebra `A⟨T/s⟩`.
* `isOpen_map_toCompletionLoc`: the structure map carries open ideals to ideals generating open
  ideals.
* `isHuberRing_completion_locTopology`: `A⟨T/s⟩` is a Huber ring — the completed pair above is a
  pair of definition for it.
* `isTateRing_completion_locTopology_of_isTopologicallyNilpotent`: a topologically nilpotent
  denominator becomes a pseudouniformiser, so the completed localization is Tate.
* `isTateRing_completion_locTopology_of_isTateRing`: over a Tate base the completed localization
  is Tate for every denominator.
* `subsingleton_completion_locTopology_of_eq_zero`: when the denominator is zero, the completed
  localization is trivial (`Subsingleton`).
* `existsUnique_continuous_ringHom_completion_locTopology_of_isBounded_submonoidClosure`: the
  universal property, for complete Hausdorff targets and an arbitrary numerator set.
* `existsUnique_continuous_ringHom_completion_locTopology`: its form for a finite numerator set,
  with each fraction sent to a power-bounded element.
* `existsUnique_continuous_ringHom_completion_of_continuous_algebraMap_of_isPowerBounded`: the
  extension to `A⟨T/s⟩` of a ring homomorphism out of `Aₛ`, for targets that need not be
  commutative.
* `completion_locTopology_ringHom_ext_of_continuous`: two continuous ring homomorphisms out of
  `A⟨T/s⟩` agreeing on `A` are equal, so a map out of `A⟨T/s⟩` is determined by its restriction to
  `A`. Unlike the universal property this needs no hypothesis on `s` or the fractions — those
  govern which maps exist, not when two agree — and its target need only be a semiring carrying a
  Hausdorff topology.
* `eq_id_of_comp_toCompletionLoc_eq_self` and `eq_comp_of_comp_toCompletionLoc_eq`: two
  corollaries of the previous item, saying that a continuous map compatible with the structure
  maps is forced to be the identity, respectively the composite. These are **not** the identity
  and composition laws for restriction maps: no restriction map is constructed here, and these
  are conditional uniqueness statements about whatever compatible maps happen to exist. The
  restriction maps and their laws are in
  `TauCeti.RingTheory.Huber.LocalizationTopology.Restriction`.

## Provenance

`A⟨T/s⟩` and its universal property are this repository's own, built on the localisation topology
of `LocalizationTopology.Basic`, which is the AINTLIB port — see that module's Provenance section
for the source file and commit.

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic], Proposition and Definition 5.51, §5.6
* `Mathlib.Topology.Algebra.Valued.ValuationTopology`, `Valued.mk'` — the model for the instance
  setup here. It layers `IsTopologicalAddGroup.rightUniformSpace` and
  `isUniformAddGroup_of_addCommGroup` on a topology built from a `RingSubgroupsBasis`, passing
  that topology positionally because it is not an instance; `locTopology` is in the same position.
-/

open Pointwise Topology

namespace TauCeti.Huber

open TauCeti.Localization

public section

variable {A : Type*} [CommRing A] [TopologicalSpace A]

namespace PairOfDefinition

/-! ### The completion `A⟨T/s⟩` -/

/-- **The canonical uniformity on `Aₛ`**, the one its topology determines.

`locTopology` is not an instance, so a consumer of the completion has to name the uniform structure
explicitly. This packages the construction, and it takes **three** declarations to state anything
about `A⟨T/s⟩`: `locUniformSpace` makes `UniformSpace.Completion S` well-formed,
`isUniformAddGroup_locUniformSpace` makes the completion an additive group, and
`isTopologicalRing_locUniformSpace` is what its ring structure is inferred from. The first two
alone do not suffice.

`locUniformSpace_toTopologicalSpace` is the characteristic property — the topology it induces is
`locTopology` — so the body is not exposed and a proof rewrites against that lemma instead.

It is *the* uniformity, not merely one compatible with the topology:
`IsUniformAddGroup.rightUniformSpace_eq` identifies it with any uniformity making `Aₛ` a uniform
additive group, so a consumer arriving with its own such structure rewrites rather than
transports. -/
@[instance_reducible]
noncomputable def locUniformSpace (P : PairOfDefinition A) (T : Set A) (s : A) (S : Type*)
    [CommRing S] [Algebra A S] [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S)
    [IsTopologicalRing A] : UniformSpace S :=
  letI tS := locTopology P T s S hden
  letI := isTopologicalRing_locTopology P T s S hden
  @IsTopologicalAddGroup.rightUniformSpace S _ tS _

/-- The topology `locUniformSpace` induces is `locTopology`. This is the characteristic property
of the packaged uniformity: it lets a statement made at one be rewritten to the other. -/
@[simp]
theorem locUniformSpace_toTopologicalSpace [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    (locUniformSpace P T s S hden).toTopologicalSpace = locTopology P T s S hden := (rfl)

/-- The image of an open ideal stays open under localization at the packaged uniformity. -/
theorem isOpen_map_algebraMap_locUniformSpace [IsTopologicalRing A]
    (P : PairOfDefinition A) (T : Set A) (s : A) (S : Type*) [CommRing S]
    [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) {J : Ideal A} (hJ : IsOpen (J : Set A)) :
    letI := locUniformSpace P T s S hden
    IsOpen (Ideal.map (algebraMap A S) J : Set S) := by
  have h := isOpen_map_algebraMap_locTopology P T s S hden hJ
  rwa [← locUniformSpace_toTopologicalSpace P T s S hden] at h

/-- `Aₛ` is a uniform additive group for `locUniformSpace`. The companion of `locUniformSpace`:
the two together are what `UniformSpace.Completion S` needs. -/
theorem isUniformAddGroup_locUniformSpace [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    @IsUniformAddGroup S (locUniformSpace P T s S hden) _ :=
  letI := isTopologicalRing_locTopology P T s S hden
  @isUniformAddGroup_of_addCommGroup _ _ (locTopology P T s S hden) _

/-- `Aₛ` is a topological ring for the topology `locUniformSpace` induces. Stated at that
topology rather than at `locTopology`, so that it applies where the packaged uniformity is in
scope. -/
theorem isTopologicalRing_locUniformSpace [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    IsTopologicalRing S :=
  isTopologicalRing_locTopology P T s S hden

/-- **A change of presentation with the same ring of definition leaves `locUniformSpace` alone.**
`restrictionRingHomOfSubset` is stated under `locUniformSpace`, so this identifies the rings such
a map runs between. It does not by itself identify any map; the structure maps *into* those rings
are identified by `toCompletionLoc_heq` below, and the restriction maps out of them are still
open. -/
theorem locUniformSpace_congr [IsTopologicalRing A] (P : PairOfDefinition A) (T T' : Set A)
    (s s' : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    [IsLocalization.Away s' S] (hden : HasDenominatorPower P T s S)
    (hden' : HasDenominatorPower P T' s' S) (h : locSubring P T' s' S = locSubring P T s S) :
    locUniformSpace P T' s' S hden' = locUniformSpace P T s S hden := by
  have htop : (locUniformSpace P T' s' S hden').toTopologicalSpace
      = (locUniformSpace P T s S hden).toTopologicalSpace := by
    rw [locUniformSpace_toTopologicalSpace, locUniformSpace_toTopologicalSpace]
    exact locTopology_congr P T T' s s' S hden hden' h
  rw [← @IsUniformAddGroup.rightUniformSpace_eq S (locUniformSpace P T' s' S hden') _
      (isUniformAddGroup_locUniformSpace P T' s' S hden'),
    ← @IsUniformAddGroup.rightUniformSpace_eq S (locUniformSpace P T s S hden) _
      (isUniformAddGroup_locUniformSpace P T s S hden)]
  congr 1
  exact proof_irrel_heq _ _

/-- **Rescaling a presentation leaves `locUniformSpace` alone**: `(u T, u s)` and `(T, s)` give `Aₛ`
the same uniformity. This is the uniform counterpart of `locSubring_eq_of_eq_image_mul_left`. -/
theorem locUniformSpace_eq_of_eq_image_mul_left [IsTopologicalRing A] (P : PairOfDefinition A)
    {T T' : Set A} {u s s' : A} (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    [IsLocalization.Away s' S] (hden : HasDenominatorPower P T s S)
    (hden' : HasDenominatorPower P T' s' S) (hT' : T' = (u * ·) '' T) (hs' : s' = u * s) :
    locUniformSpace P T' s' S hden' = locUniformSpace P T s S hden := by
  subst hs'
  exact locUniformSpace_congr P T T' s (u * s) S hden hden'
    (locSubring_eq_of_eq_image_mul_left P T T' u s S hT')

/-- **`locUniformSpace` does not depend on the pair of definition.** Two pairs of definition for
which `(T, s)` satisfies the standing hypothesis `HasDenominatorPower` give `Aₛ` the same
uniformity. When `T` spans an open ideal, `hasDenominatorPower_of_isOpen_span` supplies that
hypothesis for both pairs. This is the uniform counterpart of `locTopology_congr_pairOfDefinition`.

Compare `locUniformSpace_congr`, which instead fixes the pair of definition and changes the
presentation `(T, s)` to one with the same ring of definition. -/
theorem locUniformSpace_congr_pairOfDefinition [IsTopologicalRing A] (P P' : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) (hden' : HasDenominatorPower P' T s S) :
    locUniformSpace P T s S hden = locUniformSpace P' T s S hden' :=
  -- both are uniform additive group structures, so they agree once their topologies do; the
  -- topologies sit in the instance argument of `𝓝 0`, hence `+instances`
  (isUniformAddGroup_locUniformSpace P T s S hden).ext
    (isUniformAddGroup_locUniformSpace P' T s S hden') <| by
      simp +instances [locTopology_congr_pairOfDefinition P P' T s S hden hden']

/-- `Aₛ` is a Huber ring for the topology `locUniformSpace` induces. The third companion of
`locUniformSpace`, alongside the two above. A consumer working at the uniformity can reach the
`locTopology`-stated form by transporting along `locUniformSpace_toTopologicalSpace`; this
restates it so that it does not have to, which is what makes `powerBoundedSubring S` convenient to
name there. -/
theorem isHuberRing_locUniformSpace [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    IsHuberRing S :=
  isHuberRing_locTopology P T s S hden

/-- The image of a power-bounded element of `A` is power-bounded in `Aₛ`, at the uniformity's
topology. `isPowerBounded_algebraMap_of_isPowerBounded` states this at `locTopology`; this is the
same fact restated so that a consumer holding the uniformity need not transport along
`locUniformSpace_toTopologicalSpace` itself. -/
theorem isPowerBounded_algebraMap_of_isPowerBounded_locUniformSpace [IsTopologicalRing A]
    (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) {a : A} (ha : IsPowerBounded a) :
    letI := locUniformSpace P T s S hden
    IsPowerBounded (algebraMap A S a) :=
  isPowerBounded_algebraMap_of_isPowerBounded P T s S hden ha

/-- Each distinguished fraction `t/s` is power-bounded in `Aₛ`, at the uniformity's topology.
The `locUniformSpace` companion of `isPowerBounded_divBy`. -/
theorem isPowerBounded_divBy_locUniformSpace [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) {t : A} (ht : t ∈ T) :
    letI := locUniformSpace P T s S hden
    IsPowerBounded (divBy t s : S) :=
  isPowerBounded_divBy P T s S hden ht

/-- A subring of `Aₛ` containing the image of the ring of definition and the distinguished fractions
`t/s` is a neighbourhood of zero, at the uniformity's topology. -/
theorem subring_mem_nhds_zero_locUniformSpace [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) {R : Subring S}
    (hR : ∀ a ∈ P.ringOfDefinition, algebraMap A S a ∈ R) (hT : ∀ t ∈ T, divBy t s ∈ R) :
    letI := locUniformSpace P T s S hden
    (R : Set S) ∈ 𝓝 0 := by
  have h := P.isOpen_locSubring T s S hden
  rw [← P.locUniformSpace_toTopologicalSpace T s S hden] at h
  let _ := P.locUniformSpace T s S hden
  exact Filter.mem_of_superset (h.mem_nhds (zero_mem _))
    ((P.locSubring_le_iff T s S).mpr ⟨hR, hT⟩)

/-- **The structure map `A → A⟨T/s⟩`**, the localisation map followed by the completion map. This
is the canonical ring homomorphism the universal property extends. -/
noncomputable def toCompletionLoc [IsTopologicalRing A] (P : PairOfDefinition A) (T : Set A)
    (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    A →+* UniformSpace.Completion S :=
  letI := locUniformSpace P T s S hden
  letI := isUniformAddGroup_locUniformSpace P T s S hden
  letI := isTopologicalRing_locUniformSpace P T s S hden
  (UniformSpace.Completion.coeRingHom).comp (algebraMap A S)

/-- The structure map is the localisation map followed by the completion map. The body of
`toCompletionLoc` is not exported, so this is how a consumer computes with it. -/
@[simp]
theorem toCompletionLoc_apply [IsTopologicalRing A] (P : PairOfDefinition A) (T : Set A) (s : A)
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) (a : A) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    toCompletionLoc P T s S hden a = (algebraMap A S a : UniformSpace.Completion S) := (rfl)

/-- Any multiplicative homomorphism out of `A⟨T/s⟩` sends the cleared fraction `(t/s) · s` to the
image of `t`. -/
theorem map_divBy_mul_toCompletionLoc [IsTopologicalRing A] (P : PairOfDefinition A) (T : Set A)
    (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) (t : A) {B F : Type*} [Mul B] :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ∀ [FunLike F (UniformSpace.Completion S) B] [MulHomClass F (UniformSpace.Completion S) B]
      (φ : F),
      φ ((divBy t s : S) : UniformSpace.Completion S) * φ (toCompletionLoc P T s S hden s) =
        φ (toCompletionLoc P T s S hden t) := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  intro _ _ φ
  rw [← map_mul, toCompletionLoc_apply, toCompletionLoc_apply, ← UniformSpace.Completion.coe_mul,
    divBy_mul_algebraMap]

/-- Characterisation of the image of the distinguished fraction `t/s` under a monoid homomorphism
out of `A⟨T/s⟩`: since `s` maps to a unit, `φ(t/s) = y` iff `y · φ(s) = φ(t)`. -/
theorem map_divBy_eq_iff [IsTopologicalRing A] (P : PairOfDefinition A) (T : Set A) (s : A)
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) (t : A) {B F : Type*} [Monoid B] :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ∀ [FunLike F (UniformSpace.Completion S) B] [MonoidHomClass F (UniformSpace.Completion S) B]
      (φ : F) (y : B),
      φ ((divBy t s : S) : UniformSpace.Completion S) = y ↔
        y * φ (toCompletionLoc P T s S hden s) = φ (toCompletionLoc P T s S hden t) := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  intro _ _ φ y
  have hu : IsUnit (φ (toCompletionLoc P T s S hden s)) := by
    rw [toCompletionLoc_apply]
    exact ((IsLocalization.Away.algebraMap_isUnit (S := S) s).map
      UniformSpace.Completion.coeRingHom).map φ
  rw [← hu.mul_left_inj, map_divBy_mul_toCompletionLoc P T s S hden t φ, eq_comm]

/-- **The structure map `A → A⟨T/s⟩` carries open ideals to ideals generating open ideals.** Under
the induced map of adic spectra, preimages of rational subsets of `Spa(A, A⁺)` are therefore
rational subsets again. -/
theorem isOpen_map_toCompletionLoc [IsTopologicalRing A] (P : PairOfDefinition A) (T : Set A)
    (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) {J : Ideal A} (hJ : IsOpen (J : Set A)) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    IsOpen (J.map (toCompletionLoc P T s S hden) : Set (UniformSpace.Completion S)) := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  have _ := isHuberRing_locUniformSpace P T s S hden
  -- The body of `toCompletionLoc` is not exported, so unfold it through `toCompletionLoc_apply`
  -- into the localisation map followed by the completion map, and push `J` through each in turn.
  have hρ : toCompletionLoc P T s S hden =
      UniformSpace.Completion.coeRingHom.comp (algebraMap A S) :=
    RingHom.ext (toCompletionLoc_apply P T s S hden)
  rw [hρ, ← Ideal.map_map]
  exact isOpen_map_coeRingHom (isOpen_map_algebraMap_locUniformSpace P T s S hden hJ)

/-- **A change of presentation with the same ring of definition leaves the structure map alone.**
`locUniformSpace_congr` identifies the two completions; this identifies the two structure maps
`A → A⟨T/s⟩` into them, which is what a statement about maps out of `A⟨T/s⟩` needs before it can
be carried between presentations.

The conclusion is `HEq` rather than `=` because the type `UniformSpace.Completion S` mentions the
uniformity on `S`: the two structure maps do not share a codomain until `locUniformSpace_congr` is
applied. -/
theorem toCompletionLoc_heq [IsTopologicalRing A] (P : PairOfDefinition A) (T T' : Set A)
    (s s' : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    [IsLocalization.Away s' S] (hden : HasDenominatorPower P T s S)
    (hden' : HasDenominatorPower P T' s' S) (h : locSubring P T' s' S = locSubring P T s S) :
    HEq (toCompletionLoc P T' s' S hden') (toCompletionLoc P T s S hden) :=
  (algebraMap A S).completionCoe_comp_heq
    (locUniformSpace_congr P T T' s s' S hden hden' h) _ _ _ _

/-- **A change of pair of definition leaves the structure map alone.**
`locUniformSpace_congr_pairOfDefinition` identifies the two completions; this identifies the two
structure maps `A → A⟨T/s⟩` into them, which is what a statement about `A⟨T/s⟩` as an object
under `A` needs before it can be carried between pairs of definition.

As for `toCompletionLoc_heq`, the conclusion is `HEq` rather than `=` because the type
`UniformSpace.Completion S` mentions the uniformity on `S`. -/
theorem toCompletionLoc_heq_pairOfDefinition [IsTopologicalRing A] (P P' : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) (hden' : HasDenominatorPower P' T s S) :
    HEq (toCompletionLoc P T s S hden) (toCompletionLoc P' T s S hden') :=
  (algebraMap A S).completionCoe_comp_heq
    (locUniformSpace_congr_pairOfDefinition P P' T s S hden hden') _ _ _ _


/-- The localisation pair `localization`, transported along `locUniformSpace_toTopologicalSpace`
to the topology the packaged uniformity induces.

`localization` is stated at `locTopology` and the completion is taken at `locUniformSpace`. The
two topologies are equal, but not syntactically, so the transport has to be named: naming it here
keeps the cast out of every statement about `A⟨T/s⟩` below. -/
noncomputable def localizationUniform [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    PairOfDefinition S :=
  (locUniformSpace_toTopologicalSpace P T s S hden).symm ▸ localization P T s S hden

/-- The ring of definition of `localizationUniform` is `D`, as for `localization`: the transport
is along an equality of topologies and `ringOfDefinition` is a `Subring S`, which does not depend
on one. This is what makes the completed pair's API reduce to the concrete data. -/
@[simp]
theorem localizationUniform_ringOfDefinition [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    (localizationUniform P T s S hden).ringOfDefinition = locSubring P T s S :=
  localization_ringOfDefinition P T s S hden

/-- Membership in the ideal of definition of `localizationUniform` is membership in `J`, as for
`localization`. With `localizationUniform_ringOfDefinition` this reduces the completed pair's
characteristic lemmas to the concrete `D` and `J`. -/
@[simp]
theorem mem_localizationUniform_idealOfDefinition [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S)
    {x : letI := locUniformSpace P T s S hden;
      (localizationUniform P T s S hden).ringOfDefinition} :
    letI := locUniformSpace P T s S hden
    x ∈ (localizationUniform P T s S hden).idealOfDefinition ↔
      (⟨x, by rw [← localizationUniform_ringOfDefinition P T s S hden]; exact x.property⟩ :
        locSubring P T s S) ∈ locIdeal P T s S :=
  mem_localization_idealOfDefinition P T s S hden

/-- The images in `Aₛ` of the powers of the ideal of definition of `localizationUniform` are the
basic neighbourhoods `locIdealImage` of zero. Unlike the ideal of definition, whose type depends on
the ring of definition, `idealImage n` is an `AddSubgroup S`, so this is an equation rather than a
membership statement. With `coe_mem_completionIdealImage_iff` or `coe_completionIdealImage` it
computes the completed pair's neighbourhoods `completionIdealImage n` from `locIdealImage n`. -/
@[simp]
theorem localizationUniform_idealImage [IsTopologicalRing A] (P : PairOfDefinition A) (T : Set A)
    (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) (n : ℕ) :
    letI := locUniformSpace P T s S hden
    (localizationUniform P T s S hden).idealImage n = locIdealImage P T s S n := by
  let _ := locUniformSpace P T s S hden
  -- transport along `D = locSubring P T s S`, under which the ideal of definition is `J`
  let e := RingEquiv.subringCongr (localizationUniform_ringOfDefinition P T s S hden)
  have hJ : (localizationUniform P T s S hden).idealOfDefinition = (locIdeal P T s S).comap e :=
    Ideal.ext fun _ ↦ mem_localizationUniform_idealOfDefinition P T s S hden
  ext x
  simp only [mem_idealImage, hJ, ← Ideal.comap_pow_of_ringEquiv, Ideal.mem_comap,
    mem_locIdealImage_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨e y, hy, RingEquiv.coe_subringCongr_apply _ _⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨e.symm y, ?_, ?_⟩
    · simpa only [RingHom.coe_coe, e.apply_symm_apply] using hy
    · exact RingEquiv.coe_subringCongr_apply
        (localizationUniform_ringOfDefinition P T s S hden).symm y

/-- **Correcting an approximation from `Aₛ` by an element of `A`.** If `y ∈ Aₛ` lies within
`completionIdealImage m` of `x ∈ A⟨T/s⟩`, and the image of `a ∈ A` differs from `y` by an element of
the basic neighbourhood `locIdealImage P T s S m`, then the image of `a` in `A⟨T/s⟩` also lies
within `completionIdealImage m` of `x`. -/
theorem toCompletionLoc_sub_mem_completionIdealImage [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) {m : ℕ} :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ∀ {x : UniformSpace.Completion S} {y : S} {a : A},
      (y : UniformSpace.Completion S) - x ∈
        (localizationUniform P T s S hden).completionIdealImage m →
      algebraMap A S a - y ∈ locIdealImage P T s S m →
      toCompletionLoc P T s S hden a - x ∈
        (localizationUniform P T s S hden).completionIdealImage m := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  intro x y a hy ha
  rw [← localizationUniform_idealImage P T s S hden, ← coe_mem_completionIdealImage_iff] at ha
  -- `a - x = (a - y) + (y - x)`
  simpa [UniformSpace.Completion.coe_sub] using add_mem ha hy

/-- **The pair of definition on `A⟨T/s⟩`**, the completion of the pair `localization` carries on
`Aₛ`. This is the completed counterpart of `localization`, and it is what makes `A⟨T/s⟩` Huber.

Its ring of definition and ideal of definition are characterised by
`completionLocalization_ringOfDefinition` and `mem_completionLocalization_idealOfDefinition`,
which are how a consumer computes with it — the body is not exposed. -/
noncomputable def completionLocalization [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    PairOfDefinition (UniformSpace.Completion S) :=
  letI := locUniformSpace P T s S hden
  letI := isUniformAddGroup_locUniformSpace P T s S hden
  letI := isTopologicalRing_locUniformSpace P T s S hden
  (localizationUniform P T s S hden).completion

/-- The ring of definition of `completionLocalization` is the one `PairOfDefinition.completion`
supplies for the localisation pair: the closure of the image of `D`. -/
@[simp]
theorem completionLocalization_ringOfDefinition [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    (completionLocalization P T s S hden).ringOfDefinition =
      (localizationUniform P T s S hden).completionRingOfDefinition := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  exact PairOfDefinition.completion_ringOfDefinition _

/-- The structure map `A → A⟨T/s⟩` carries `A₀` into the ring of definition of `A⟨T/s⟩`. -/
theorem toCompletionLoc_mem_completionLocalization_ringOfDefinition [IsTopologicalRing A]
    (P : PairOfDefinition A) (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S]
    [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S) {a : A}
    (ha : a ∈ P.ringOfDefinition) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    toCompletionLoc P T s S hden a ∈ (completionLocalization P T s S hden).ringOfDefinition := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  rw [completionLocalization_ringOfDefinition, toCompletionLoc_apply,
    coe_mem_completionRingOfDefinition_iff, localizationUniform_ringOfDefinition]
  exact algebraMap_mem_locSubring P T s S ha

/-- Each fraction `t/s` with `t ∈ T` lies in the ring of definition of `A⟨T/s⟩`. -/
theorem divBy_mem_completionLocalization_ringOfDefinition [IsTopologicalRing A]
    (P : PairOfDefinition A) (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S]
    [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S) {t : A}
    (ht : t ∈ T) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ((divBy t s : S) : UniformSpace.Completion S) ∈
      (completionLocalization P T s S hden).ringOfDefinition := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  rw [completionLocalization_ringOfDefinition, coe_mem_completionRingOfDefinition_iff,
    localizationUniform_ringOfDefinition]
  exact divBy_mem_locSubring P T s S ht

/-- Membership in the ideal of definition of `A⟨T/s⟩` is membership in `J · D̂`.

Stated as a membership characterisation rather than an equation because the type of
`idealOfDefinition` depends on `ringOfDefinition`, which the opaque body of `completionLocalization`
does not expose — the same shape as `PairOfDefinition.mem_completion_idealOfDefinition`, which
this delegates to. -/
@[simp]
theorem mem_completionLocalization_idealOfDefinition [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ∀ {x : (completionLocalization P T s S hden).ringOfDefinition},
      x ∈ (completionLocalization P T s S hden).idealOfDefinition ↔
        (⟨x, by
            rw [← completionLocalization_ringOfDefinition P T s S hden]; exact x.property⟩ :
          (localizationUniform P T s S hden).completionRingOfDefinition)
            ∈ (localizationUniform P T s S hden).completionIdeal := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  intro x
  exact PairOfDefinition.mem_completion_idealOfDefinition (localizationUniform P T s S hden)

/-- **The structure map `A → A⟨T/s⟩` is continuous**: it is the continuous localisation map
followed by the completion map. -/
theorem continuous_toCompletionLoc [IsTopologicalRing A] (P : PairOfDefinition A) (T : Set A)
    (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    Continuous (toCompletionLoc P T s S hden) := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  have h : Continuous fun a : A ↦ ((algebraMap A S a : S) : UniformSpace.Completion S) :=
    (UniformSpace.Completion.continuous_coe (X := S)).comp
      (continuous_algebraMap_locTopology P T s S hden)
  exact h.congr fun a ↦ (toCompletionLoc_apply P T s S hden a).symm

/-- **`A⟨T/s⟩` is a Huber ring**: the separated completion of `Aₛ` under `locTopology` —
Wedhorn's `A⟨T/s⟩` — carries a pair of definition.

The statement introduces `locUniformSpace`, `isUniformAddGroup_locUniformSpace` and
`isTopologicalRing_locUniformSpace`, because `locTopology` is not an instance and
`UniformSpace.Completion S` is not well-formed without them. -/
theorem isHuberRing_completion_locTopology [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    IsHuberRing (UniformSpace.Completion S) :=
  letI := locUniformSpace P T s S hden
  letI := isUniformAddGroup_locUniformSpace P T s S hden
  letI := isTopologicalRing_locUniformSpace P T s S hden
  ⟨⟨completionLocalization P T s S hden⟩⟩

/-- The action of `A` on a localization piece `Aₛ` is continuous for the packaged uniformity
`locUniformSpace`. -/
theorem continuousSMul_locUniformSpace [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ContinuousSMul A S := by
  let _ := locUniformSpace P T s S hden
  let _ := isUniformAddGroup_locUniformSpace P T s S hden
  let _ := isTopologicalRing_locUniformSpace P T s S hden
  exact continuousSMul_of_algebraMap A S (by
    rw [locUniformSpace_toTopologicalSpace]
    exact continuous_algebraMap_locTopology P T s S hden)

/-- The algebra map of the `A`-algebra `A⟨T/s⟩`, the completion of `Aₛ`, is the structure map
`toCompletionLoc`. -/
theorem algebraMap_completion_eq_toCompletionLoc [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) (a : A) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := continuousSMul_locUniformSpace P T s S hden
    letI := uniformContinuousConstSMul_of_continuousConstSMul A S
    algebraMap A (UniformSpace.Completion S) a = toCompletionLoc P T s S hden a := by
  let _ := locUniformSpace P T s S hden
  let _ := isUniformAddGroup_locUniformSpace P T s S hden
  let _ := isTopologicalRing_locUniformSpace P T s S hden
  let _ := continuousSMul_locUniformSpace P T s S hden
  let _ := uniformContinuousConstSMul_of_continuousConstSMul A S
  exact (UniformSpace.Completion.algebraMap_def S A a).trans
    (toCompletionLoc_apply P T s S hden a).symm

/-- The action of `A` on the completion of a localization piece `Aₛ`, for the packaged uniformity
`locUniformSpace`, is continuous. -/
theorem continuousSMul_completion_locUniformSpace [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := continuousSMul_locUniformSpace P T s S hden
    letI := uniformContinuousConstSMul_of_continuousConstSMul A S
    ContinuousSMul A (UniformSpace.Completion S) := by
  let _ := locUniformSpace P T s S hden
  let _ := isUniformAddGroup_locUniformSpace P T s S hden
  let _ := isTopologicalRing_locUniformSpace P T s S hden
  let _ := continuousSMul_locUniformSpace P T s S hden
  let _ := uniformContinuousConstSMul_of_continuousConstSMul A S
  exact continuousSMul_of_algebraMap A (UniformSpace.Completion S) <|
    (continuous_toCompletionLoc P T s S hden).congr fun a ↦
      (algebraMap_completion_eq_toCompletionLoc P T s S hden a).symm

/-- A topologically nilpotent denominator becomes a pseudouniformiser in the completed
localization: it is inverted by localization and remains topologically nilpotent under the
continuous structure map. -/
theorem isPseudoUniformizer_toCompletionLoc [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S]
    [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S)
    (hs : IsTopologicallyNilpotent s) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    IsPseudoUniformizer (toCompletionLoc P T s S hden s) := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  rw [isPseudoUniformizer_iff]
  refine ⟨?_, hs.map (continuous_toCompletionLoc P T s S hden)⟩
  rw [toCompletionLoc_apply]
  exact (IsLocalization.Away.algebraMap_isUnit s).map UniformSpace.Completion.coeRingHom

/-- The completed localization at a topologically nilpotent denominator is a Tate ring. -/
theorem isTateRing_completion_locTopology_of_isTopologicallyNilpotent [IsTopologicalRing A]
    (P : PairOfDefinition A) (T : Set A) (s : A)
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) (hs : IsTopologicallyNilpotent s) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    IsTateRing (UniformSpace.Completion S) := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  let _ := isHuberRing_completion_locTopology P T s S hden
  exact ⟨⟨toCompletionLoc P T s S hden s,
    isPseudoUniformizer_toCompletionLoc P T s S hden hs⟩⟩

/-- **A rational localization of a Tate ring is Tate.** `A⟨T/s⟩` is a Tate ring whenever `A` is,
for every denominator `s`.

`isTateRing_completion_locTopology_of_isTopologicallyNilpotent` is the companion for a
topologically nilpotent denominator; it asks no Tate hypothesis of the base. -/
theorem isTateRing_completion_locTopology_of_isTateRing [IsTopologicalRing A] [IsTateRing A]
    (P : PairOfDefinition A) (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S]
    [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    IsTateRing (UniformSpace.Completion S) := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  have _ := isHuberRing_completion_locTopology P T s S hden
  -- the structure map is continuous, so `IsTateRing.of_continuous` carries the pseudouniformiser
  exact IsTateRing.of_continuous (A := A) (continuous_toCompletionLoc P T s S hden)

/-- If the denominator `s` is zero, the completed rational localisation `A⟨T/s⟩` is trivial
(`Subsingleton`). -/
theorem subsingleton_completion_locTopology_of_eq_zero [IsTopologicalRing A]
    (P : PairOfDefinition A) (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S]
    [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S) (hs : s = 0) :
    letI := locUniformSpace P T s S hden
    Subsingleton (UniformSpace.Completion S) := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  have _ : Subsingleton S :=
    IsLocalization.subsingleton (M := Submonoid.powers s) ⟨1, by simp [hs]⟩
  exact subsingleton_of_zero_eq_one <| by
    simpa only [UniformSpace.Completion.coe_zero, UniformSpace.Completion.coe_one] using
      congrArg (fun x : S ↦ (x : UniformSpace.Completion S)) (Subsingleton.elim 0 1)

/-- **Maps out of `A⟨T/s⟩` are determined on `A`.** Two continuous ring homomorphisms into a
semiring carrying a Hausdorff topology that agree after composing with the structure map
from `A` are equal.

This is `TauCeti.completion_localization_ringHom_ext_of_continuous` at `Submonoid.powers s`. The
bridge it crosses is the unexported body of `toCompletionLoc`, namely
`UniformSpace.Completion.coeRingHom.comp (algebraMap A S)`: reassociating that composition turns
`g.comp (toCompletionLoc …)` into `(g.comp coeRingHom).comp (algebraMap A S)`, which is the
hypothesis that lemma takes. Nothing is unfolded at the level of coercions — the argument stays
with bundled `RingHom`s throughout. Crossing the unexported body once here keeps it out of every
consumer. -/
theorem completion_locTopology_ringHom_ext_of_continuous [IsTopologicalRing A]
    (P : PairOfDefinition A) (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S]
    [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S)
    {B : Type*} [Semiring B] [TopologicalSpace B] [T2Space B] :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ∀ (g h : UniformSpace.Completion S →+* B), Continuous g → Continuous h →
      g.comp (toCompletionLoc P T s S hden) = h.comp (toCompletionLoc P T s S hden) → g = h := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  intro g h hg hh hcomp
  refine TauCeti.completion_localization_ringHom_ext_of_continuous (Submonoid.powers s) hg hh
    (RingHom.ext fun a ↦ ?_)
  exact congrArg (fun k : A →+* B ↦ k a) hcomp

/-- **The universal property of `A⟨T/s⟩`**, for complete Hausdorff targets and an arbitrary
numerator set `T`: a ring homomorphism `φ : A →+* B` continuous at zero, with `φ s` a unit and the
fractions `φ t / φ s`, `t ∈ T`, generating a bounded submonoid, extends to the completion in
exactly one continuous way.

The hypotheses are those of
`existsUnique_continuous_ringHom_locTopology_of_isBounded_submonoidClosure` together with `B`
complete and separated, which is what an extension across the completion requires. As there, the
condition on the fractions is sufficient and is not claimed to be necessary. -/
theorem existsUnique_continuous_ringHom_completion_locTopology_of_isBounded_submonoidClosure
    {B : Type*} [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [NonarchimedeanRing B]
    [CompleteSpace B] [T0Space B] [IsTopologicalRing A] (P : PairOfDefinition A) (T : Set A)
    (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) {φ : A →+* B} (hφ : ContinuousAt φ 0) (hs : IsUnit (φ s))
    (hpow : IsBounded (Submonoid.closure ((fun t ↦ φ t * ↑hs.unit⁻¹) '' T) : Set B)) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ∃! g : UniformSpace.Completion S →+* B,
      Continuous g ∧ g.comp (toCompletionLoc P T s S hden) = φ := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  obtain ⟨f, ⟨hfc, hfe⟩, _⟩ :=
    existsUnique_continuous_ringHom_locTopology_of_isBounded_submonoidClosure P T s S hden hφ hs
      hpow
  have hext : (UniformSpace.Completion.extensionHom f hfc).comp
      (toCompletionLoc P T s S hden) = φ := by
    ext a
    simpa [UniformSpace.Completion.extensionHom_coe, UniformSpace.Completion.coeRingHom] using
      congrArg (fun h => h a) hfe
  refine ⟨UniformSpace.Completion.extensionHom f hfc,
    ⟨UniformSpace.Completion.continuous_extension, hext⟩, fun g ⟨hgc, hge⟩ ↦ ?_⟩
  -- uniqueness is extensionality: both maps are continuous and agree after `toCompletionLoc`
  exact completion_locTopology_ringHom_ext_of_continuous P T s S hden g _ hgc
    UniformSpace.Completion.continuous_extension (hge.trans hext.symm)

/-- **The universal property of `A⟨T/s⟩`**, for complete Hausdorff targets and a finite numerator
set `T`: a ring homomorphism `φ : A →+* B` continuous at zero, with `φ s` a unit and each fraction
`φ t / φ s` power-bounded, extends to the completion in exactly one continuous way.

The hypotheses are those of `existsUnique_continuous_ringHom_locTopology` together with `B`
complete and separated, which is what an extension across the completion requires. As there, the
condition on the fractions is sufficient and is not claimed to be necessary. -/
theorem existsUnique_continuous_ringHom_completion_locTopology {B : Type*} [CommRing B]
    [UniformSpace B] [IsUniformAddGroup B] [NonarchimedeanRing B] [CompleteSpace B] [T0Space B]
    [IsTopologicalRing A] (P : PairOfDefinition A) (T : Finset A) (s : A) (S : Type*) [CommRing S]
    [Algebra A S] [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S) {φ : A →+* B}
    (hφ : ContinuousAt φ 0) (hs : IsUnit (φ s))
    (hpow : ∀ t ∈ T, IsPowerBounded (φ t * ↑hs.unit⁻¹)) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ∃! g : UniformSpace.Completion S →+* B,
      Continuous g ∧ g.comp (toCompletionLoc P T s S hden) = φ :=
  existsUnique_continuous_ringHom_completion_locTopology_of_isBounded_submonoidClosure P T s S
    hden hφ hs
    (isBounded_submonoidClosure (T.finite_toSet.image _) fun _ ⟨t, ht, h⟩ ↦ h ▸ hpow t ht)


/-- **Extension of a homomorphism of `Aₛ` to `A⟨T/s⟩`**, for complete Hausdorff targets, which need
not be commutative, and a finite numerator set `T`: a ring homomorphism `f : Aₛ →+* B` whose
restriction to `A` is continuous and which sends each fraction `t/s` to a power-bounded element
extends to the completion in exactly one continuous way. -/
theorem existsUnique_continuous_ringHom_completion_of_continuous_algebraMap_of_isPowerBounded
    {B : Type*} [Ring B] [UniformSpace B] [IsUniformAddGroup B] [NonarchimedeanRing B]
    [CompleteSpace B] [T0Space B] [IsTopologicalRing A] (P : PairOfDefinition A) (T : Finset A)
    (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) (f : S →+* B) (hf : Continuous (f.comp (algebraMap A S)))
    (hpow : ∀ t ∈ T, IsPowerBounded (f (divBy t s))) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ∃! g : UniformSpace.Completion S →+* B, Continuous g ∧ ∀ x : S, g x = f x := by
  have hfc := continuous_of_continuousAt_algebraMap_of_isPowerBounded P T s S hden f
    hf.continuousAt hpow
  rw [← locUniformSpace_toTopologicalSpace P T s S hden] at hfc
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  -- the map underlying `extensionHom` is by definition `Completion.extension`
  have hc : Continuous (UniformSpace.Completion.extensionHom f hfc) :=
    UniformSpace.Completion.continuous_extension
  refine ⟨_, ⟨hc, UniformSpace.Completion.extensionHom_coe f hfc⟩, fun g ⟨hg, hgf⟩ ↦ ?_⟩
  exact DFunLike.coe_injective <| UniformSpace.Completion.ext hg hc fun x ↦
    (hgf x).trans (UniformSpace.Completion.extensionHom_coe f hfc x).symm

/-- **The identity law.** A continuous ring endomorphism of `A⟨T/s⟩` fixing the structure map from
`A` is the identity, since the identity fixes it too.

As with the composition law below, this constructs no restriction map: it says that at most one
continuous endomorphism is compatible with the structure map, and names it. -/
theorem eq_id_of_comp_toCompletionLoc_eq_self [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A)
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ∀ (g : UniformSpace.Completion S →+* UniformSpace.Completion S), Continuous g →
      g.comp (toCompletionLoc P T s S hden) = toCompletionLoc P T s S hden →
      g = RingHom.id (UniformSpace.Completion S) := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  intro g hg hcomp
  refine completion_locTopology_ringHom_ext_of_continuous P T s S hden g (RingHom.id _) hg
    continuous_id ?_
  rw [RingHom.id_comp]
  exact hcomp

/-- **The composition law.** If `g` carries the structure map of `A⟨T/s⟩` to a map `φ'`, and `h`
carries `φ'` on to `φ''`, then any continuous `k` carrying the structure map to `φ''` is `h.comp g`.

Only the *source* is a completed localisation — that is where extensionality is applied — so the
middle and target objects are arbitrary topological semirings, with `φ'` and `φ''` the ring
homomorphisms out of `A` they are equipped with. In the intended instance these are the completed
localisations of two further presentations and their structure maps, but nothing here requires
that, and no restriction map is constructed: this is a uniqueness statement about maps compatible
with the structure maps, not the composition law for restriction maps. -/
theorem eq_comp_of_comp_toCompletionLoc_eq [IsTopologicalRing A] (P : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S)
    {B C : Type*} [Semiring B] [TopologicalSpace B] [Semiring C] [TopologicalSpace C] [T2Space C]
    (phi' : A →+* B) (phi'' : A →+* C) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ∀ (g : UniformSpace.Completion S →+* B), Continuous g →
      g.comp (toCompletionLoc P T s S hden) = phi' →
      ∀ (h : B →+* C), Continuous h → h.comp phi' = phi'' →
      ∀ (k : UniformSpace.Completion S →+* C), Continuous k →
      k.comp (toCompletionLoc P T s S hden) = phi'' →
      k = h.comp g := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  intro g hg hgc h hh hhc k hk hkc
  refine completion_locTopology_ringHom_ext_of_continuous P T s S hden k (h.comp g) hk
    (hh.comp hg) ?_
  rw [RingHom.comp_assoc, hgc, hhc]
  exact hkc

end PairOfDefinition

end

end TauCeti.Huber
