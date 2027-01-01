/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.AutModulus
public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Integral
public import TauCeti.RepresentationTheory.Smooth.CompactSupport
public import TauCeti.RepresentationTheory.Smooth.GeneralizedSteinberg
public import TauCeti.Topology.Algebra.Group.BigCell
import TauCeti.GroupTheory.TitsSystem.Parabolic.Classification
import TauCeti.GroupTheory.TitsSystem.Parabolic.Conjugate
import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.InvariantDistribution
import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Pushforward
import TauCeti.Topology.LocallyConstant.CompactSupport.Puncture

/-!
# The Steinberg representation on an open big cell

Let `G` be a topological group with a Tits system, and let `P = P_∅` be its Borel subgroup. Assume
that `G ⧸ P` is compact and that `P` has a complementary open big cell `P w N`
(`Subgroup.HasOpenBigCell`), for instance `G = GL₂(F)` for a nonarchimedean local field `F`. Then
the Tits system has exactly one simple reflection. The Steinberg representation `St` with
coefficients in an `R`-module `M` is the space of locally constant functions on `G ⧸ P` modulo the
constant functions. The space `G ⧸ P` is the one-point compactification of the cell `N w⁻¹ P`, so

`f ↦ (n ↦ f(n w⁻¹ P) - f(P))`

is an isomorphism of `St` with the test functions `C_c^∞(N, M)`. It carries the action of `N` to
left translation and that of an element `t` which normalizes `N`, and for which `w t w⁻¹` is in `P`,
to `φ ↦ φ(t⁻¹ · t)`.

Composing with integration against a Haar measure `μ` on `N` gives a linear map `λ : St → M`,

`λ(f) = ∫_N (f(n w⁻¹ P) - f(P)) dμ(n)`.

If `μ` takes an invertible value on some compact open subgroup of `N`, then `λ` is surjective and
its kernel is the span of the vectors `n v - v` for `n ∈ N`. So `λ` identifies the `N`-coinvariants
of `St` with `M`. An element `t` as above acts on them by the modulus of conjugation by `t` on `N`.

## Main definitions

* `TauCeti.TitsSystem.steinbergBigCellEquiv R M h`: the isomorphism of the restriction of `St` to
  `N` with the representation of `N` on `C_c^∞(N, M)` by left translation.
* `TauCeti.TitsSystem.steinbergIntegral M h μ`: the linear map `λ`.

## Main results

* `TauCeti.TitsSystem.subsingleton_simple_of_hasOpenBigCell`,
  `TauCeti.TitsSystem.nonempty_simple_of_hasOpenBigCell`: there is exactly one simple reflection.
* `TauCeti.TitsSystem.normalizer_le_standardParabolic_empty_of_hasOpenBigCell`: the normalizer of
  `N` is contained in `P`.
* `TauCeti.TitsSystem.steinbergBigCellEquiv_generalizedSteinberg_apply`: the action of `t` on
  `C_c^∞(N, M)`.
* `TauCeti.TitsSystem.steinbergIntegral_surjective`, `TauCeti.TitsSystem.ker_steinbergIntegral`:
  `λ` identifies the `N`-coinvariants of `St` with `M`.
* `TauCeti.TitsSystem.steinbergIntegral_generalizedSteinberg_apply`: the action of `t` on the
  coinvariants.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §8.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §9.
-/

public section

noncomputable section

open LocallyConstant Representation TopologicalSpace

namespace TauCeti.TitsSystem

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {T : TitsSystem G}
  {N : Subgroup G} {w : G} (h : (T.standardParabolic ∅).HasOpenBigCell N w)

omit [IsTopologicalGroup G] in
include h in
/-- If `P_∅` has a complementary open big cell, then every subgroup `P_J` with `J ≠ ∅` is the whole
group, since it contains `P_∅ w N`. -/
private theorem standardParabolic_eq_top_of_hasOpenBigCell {J : Set T.simple} (hJ : J.Nonempty) :
    T.standardParabolic J = ⊤ := by
  have hle := T.standardParabolic_monotone (Set.empty_subset J)
  obtain ⟨g, hgJ, hg⟩ := not_le_iff_exists_mem_notMem.1 <|
    mt (T.standardParabolic_le_standardParabolic_iff J ∅).1
      fun hJ' ↦ hJ.ne_empty (Set.subset_empty_iff.1 hJ')
  have hmem (p : T.standardParabolic ∅) := hle p.property
  have hN (n : N) := hle (h.le n.property)
  obtain ⟨p, n, rfl⟩ := h.exists_eq_of_notMem hg
  have hw : w ∈ T.standardParabolic J :=
    (Subgroup.mul_mem_cancel_left _ (hmem p)).1 ((Subgroup.mul_mem_cancel_right _ (hN n)).1 hgJ)
  refine eq_top_iff.2 fun x _ ↦ ?_
  by_cases hx : x ∈ T.standardParabolic ∅
  · exact hle hx
  · obtain ⟨p, n, rfl⟩ := h.exists_eq_of_notMem hx
    exact mul_mem (mul_mem (hmem p) hw) (hN n)

omit [IsTopologicalGroup G] in
include h in
/-- A Tits system for which `P_∅` has a complementary open big cell has at most one simple
reflection. -/
theorem subsingleton_simple_of_hasOpenBigCell : Subsingleton T.simple := ⟨fun s t ↦ by
  have key (u : T.simple) := standardParabolic_eq_top_of_hasOpenBigCell h (Set.singleton_nonempty u)
  exact Set.singleton_subset_singleton.1 <|
    (T.standardParabolic_le_standardParabolic_iff _ _).1 ((key s).trans (key t).symm).le⟩

omit [IsTopologicalGroup G] in
include h in
/-- A Tits system for which `P_∅` has a complementary open big cell has a simple reflection. -/
theorem nonempty_simple_of_hasOpenBigCell : Nonempty T.simple := by
  by_contra hT
  have : IsEmpty T.simple := not_nonempty_iff.1 hT
  refine h.mul_mul_notMem 1 1 ?_
  rw [← Set.univ_eq_empty_iff.2 this, T.standardParabolic_univ]
  exact Subgroup.mem_top _

omit [IsTopologicalGroup G] in
include h in
/-- For a complementary open big cell `P w N` of `P = P_∅`, the normalizer of `N` is contained
in `P`. -/
theorem normalizer_le_standardParabolic_empty_of_hasOpenBigCell :
    Subgroup.normalizer (N : Set G) ≤ T.standardParabolic ∅ := fun t ht ↦ by
  by_contra htP
  -- Otherwise the complement of `P` is `P t`, so `t` normalizes the Borel subgroup `P`.
  have key {x : G} (hx : x ∉ T.standardParabolic ∅) : x * t⁻¹ ∈ T.standardParabolic ∅ := by
    obtain ⟨p, n, rfl⟩ := h.exists_eq_of_notMem hx
    obtain ⟨p', n', hp'⟩ := h.exists_eq_of_notMem htP
    have hx' : (p : G) * w * n * t⁻¹ = p * (p' : G)⁻¹ * (t * (n'⁻¹ * n : N) * t⁻¹) := by
      rw [← hp', Subgroup.coe_mul, Subgroup.coe_inv]
      group
    rw [hx']
    exact mul_mem (mul_mem p.property (inv_mem p'.property))
      (h.le ((Subgroup.mem_normalizer_iff.1 ht _).1 (n'⁻¹ * n).property))
  have hconj := (T.conj_standardParabolic_le_iff ∅ ∅ t).1 fun p hp ↦
    key fun h' ↦ htP ((Subgroup.mul_mem_cancel_right _ hp).1 h')
  exact htP hconj.2

section Ring

variable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]

section Cell

/-- The parametrization `n ↦ n w⁻¹ P` of the big cell of `G ⧸ P`. -/
private def bigCell (T : TitsSystem G) (N : Subgroup G) (w : G) (n : N) :
    G ⧸ T.standardParabolic ∅ :=
  ((n * w⁻¹ : G) : G ⧸ _)

variable (T N w) in
private theorem bigCell_eq_comp_inv : bigCell T N w =
    (fun n : N ↦ (((w * n)⁻¹ : G) : G ⧸ T.standardParabolic ∅)) ∘ Homeomorph.inv N :=
  funext fun n ↦ by simp [bigCell]

include h

private theorem isOpenEmbedding_bigCell : Topology.IsOpenEmbedding (bigCell T N w) :=
  bigCell_eq_comp_inv T N w ▸ h.isOpenEmbedding_mk_inv.comp (Homeomorph.inv N).isOpenEmbedding

private theorem range_bigCell :
    Set.range (bigCell T N w) = {((1 : G) : G ⧸ T.standardParabolic ∅)}ᶜ := by
  rw [bigCell_eq_comp_inv, (Homeomorph.inv N).surjective.range_comp, h.range_mk_inv]

end Cell

variable [CompactSpace (G ⧸ T.subgroupB)]

/-- The linear map `f ↦ (n ↦ f(n w⁻¹ P) - f(P))` from locally constant functions on `G ⧸ P` to test
functions on `N`. -/
private def bigCellRestrict :
    LocallyConstant (G ⧸ T.standardParabolic ∅) M →ₗ[R] compactlySupported R N M :=
  punctureₗ R M (isOpenEmbedding_bigCell h).isEmbedding (range_bigCell h)

private theorem bigCellRestrict_apply (f : LocallyConstant (G ⧸ T.standardParabolic ∅) M) (n : N) :
    (bigCellRestrict h R M f).val n = f ((n * w⁻¹ : G) : G ⧸ _) - f ((1 : G) : G ⧸ _) :=
  punctureₗ_apply _ _ f n

/-- An element `g` of `P` fixes the base point of `G ⧸ P`. So it acts on the test function
`n ↦ f(n w⁻¹ P) - f(P)` through its action on the big cell. -/
private theorem bigCellRestrict_locallyConstantRep {g : G} (hg : g ∈ T.standardParabolic ∅)
    (f : LocallyConstant (G ⧸ T.standardParabolic ∅) M) {n n' : N}
    (hn : ((g⁻¹ * (n * w⁻¹) : G) : G ⧸ T.standardParabolic ∅) = (n' * w⁻¹ : G)) :
    (bigCellRestrict h R M (locallyConstantRep R _ _ M g f)).val n =
      (bigCellRestrict h R M f).val n' := by
  rw [bigCellRestrict_apply, bigCellRestrict_apply, locallyConstantRep_apply_mk, hn,
    locallyConstantRep_apply_mk_one_of_mem hg]

private theorem bigCellRestrict_surjective : Function.Surjective (bigCellRestrict h R M) :=
  have := h.isClosed
  punctureₗ_surjective (isOpenEmbedding_bigCell h).isEmbedding (range_bigCell h)

/-- The map `bigCellRestrict` intertwines the actions of `N`. -/
private def bigCellIntertwiningMap :
    IntertwiningMap ((locallyConstantRep R G (G ⧸ T.standardParabolic ∅) M).comp N.subtype)
      (compactlySupportedRep R N N M) where
  toLinearMap := bigCellRestrict h R M
  isIntertwining' n := LinearMap.ext fun f ↦ by
    ext x
    simp only [LinearMap.comp_apply, MonoidHom.comp_apply, Subgroup.subtype_apply,
      compactlySupportedRep_apply_coe]
    exact bigCellRestrict_locallyConstantRep h R M (h.le n.property) f (n' := n⁻¹ • x)
      (by simp [mul_assoc])

private theorem bigCellIntertwiningMap_apply
    (f : LocallyConstant (G ⧸ T.standardParabolic ∅) M) :
    bigCellIntertwiningMap h R M f = bigCellRestrict h R M f :=
  rfl

omit [CompactSpace (G ⧸ T.subgroupB)] in
private theorem generalizedSteinbergMk_res_surjective (N : Subgroup G) :
    Function.Surjective ((T.generalizedSteinbergMk R M ∅).res N.subtype) := by
  rw [IntertwiningMap.coe_res]
  exact generalizedSteinbergMk_surjective ∅

private theorem ker_generalizedSteinbergMk_res :
    ((T.generalizedSteinbergMk R M ∅).res N.subtype).ker = (bigCellIntertwiningMap h R M).ker :=
  have := subsingleton_simple_of_hasOpenBigCell h
  have := nonempty_simple_of_hasOpenBigCell h
  SetLike.ext fun f ↦ by
    rw [IntertwiningMap.mem_ker, IntertwiningMap.mem_ker, IntertwiningMap.coe_res,
      bigCellIntertwiningMap_apply, bigCellRestrict, punctureₗ_eq_zero_iff,
      generalizedSteinbergMk_empty_eq_zero_iff]

/-- **The Steinberg representation on the big cell.** Let `T` be a Tits system of `G` for which
`P = P_∅` has the open big cell `P w N`. The class of a locally
constant function `f` on `G ⧸ P` goes to the test function `n ↦ f(n w⁻¹ P) - f(P)` on `N`. This is
an isomorphism of the restriction of the Steinberg representation to `N` with left translation on
`C_c^∞(N, M)`. -/
def steinbergBigCellEquiv :
    Representation.Equiv ((T.generalizedSteinberg R M ∅).comp N.subtype)
      (compactlySupportedRep R N N M) :=
  IntertwiningMap.equivOfSurjectiveOfKerEq ((T.generalizedSteinbergMk R M ∅).res N.subtype)
    (bigCellIntertwiningMap h R M) (generalizedSteinbergMk_res_surjective R M N)
    (bigCellRestrict_surjective h R M) (ker_generalizedSteinbergMk_res h R M)

variable {R M}

private theorem steinbergBigCellEquiv_mk (f : LocallyConstant (G ⧸ T.standardParabolic ∅) M) :
    steinbergBigCellEquiv h R M (Submodule.Quotient.mk f) = bigCellRestrict h R M f := by
  have key := IntertwiningMap.equivOfSurjectiveOfKerEq_apply
    ((T.generalizedSteinbergMk R M ∅).res N.subtype)
    (bigCellIntertwiningMap h R M) (generalizedSteinbergMk_res_surjective R M N)
    (bigCellRestrict_surjective h R M) (ker_generalizedSteinbergMk_res h R M) f
  rwa [IntertwiningMap.coe_res, generalizedSteinbergMk_apply, bigCellIntertwiningMap_apply] at key

/-- The value of `steinbergBigCellEquiv` on the class of `f` is `n ↦ f(n w⁻¹ P) - f(P)`. -/
@[simp]
theorem steinbergBigCellEquiv_apply_mk (f : LocallyConstant (G ⧸ T.standardParabolic ∅) M)
    (n : N) :
    (steinbergBigCellEquiv h R M (Submodule.Quotient.mk f)).val n =
      f ((n * w⁻¹ : G) : G ⧸ _) - f ((1 : G) : G ⧸ _) := by
  rw [steinbergBigCellEquiv_mk, bigCellRestrict_apply]

/-- **The action of a torus on the big cell.** Let `t` be an element which normalizes `N`, for
which `w t w⁻¹` is in `P`. Under `steinbergBigCellEquiv`, it acts on `C_c^∞(N, M)` by
`φ ↦ (n ↦ φ(t⁻¹ n t))`. -/
theorem steinbergBigCellEquiv_generalizedSteinberg_apply {t : Subgroup.normalizer (N : Set G)}
    (hw : w * t * w⁻¹ ∈ T.standardParabolic ∅) (v) (n : N) :
    (steinbergBigCellEquiv h R M (T.generalizedSteinberg R M ∅ t v)).val n =
      (steinbergBigCellEquiv h R M v).val ((N.normalizerConj t).symm n) := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rw [generalizedSteinberg_apply_mk, steinbergBigCellEquiv_mk, steinbergBigCellEquiv_mk]
  refine bigCellRestrict_locallyConstantRep h R M
    (normalizer_le_standardParabolic_empty_of_hasOpenBigCell h t.property) f ?_
  -- Both sides are `t⁻¹ n w⁻¹ P`, since `w t w⁻¹` is in `P`.
  rw [QuotientGroup.eq, Subgroup.coe_normalizerConj_symm_apply, Subgroup.coe_inv]
  convert hw using 1
  group

end Ring

section Integral

variable {R : Type*} (M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
  [CompactSpace (G ⧸ T.subgroupB)]

/-- The linear map `λ(f) = ∫_N (f(n w⁻¹ P) - f(P)) dμ(n)` from the Steinberg representation to its
module of coefficients, for a Haar measure `μ` on `N`. -/
def steinbergIntegral (μ : HaarMeasureWithValues R N) :
    (LocallyConstant (G ⧸ T.standardParabolic ∅) M ⧸ T.steinbergRelations R M ∅) →ₗ[R] M :=
  μ.integral ∘ₗ (steinbergBigCellEquiv h R M).toLinearEquiv.toLinearMap

variable {M}

/-- Unfolding of `TauCeti.TitsSystem.steinbergIntegral`. -/
theorem steinbergIntegral_apply (μ : HaarMeasureWithValues R N) (v) :
    steinbergIntegral h M μ v = μ.integral (steinbergBigCellEquiv h R M v) :=
  (rfl)

/-- The linear map `λ` on the Steinberg representation is surjective if `μ` takes an invertible
value on a compact open subgroup. -/
theorem steinbergIntegral_surjective {μ : HaarMeasureWithValues R N} {U : OpenSubgroup N}
    (hU : IsCompact (U : Set N)) (hμ : IsUnit (μ (U.toCompactOpens hU))) :
    Function.Surjective (steinbergIntegral h M μ) :=
  have := h.t2Space
  (μ.toCompactOpensAddContent.integral_surjective_of_isUnit hμ).comp
    (steinbergBigCellEquiv h R M).surjective

/-- **The coinvariants of the Steinberg representation under the group `N` of the big cell.** If `μ`
takes an invertible value on a compact open subgroup, the kernel of the linear map `λ` is the span
of the vectors `n v - v` for `n ∈ N`. -/
theorem ker_steinbergIntegral {μ : HaarMeasureWithValues R N} {U : OpenSubgroup N}
    (hU : IsCompact (U : Set N)) (hμ : IsUnit (μ (U.toCompactOpens hU))) :
    LinearMap.ker (steinbergIntegral h M μ) =
      Coinvariants.ker ((T.generalizedSteinberg R M ∅).comp N.subtype) := by
  let e := steinbergBigCellEquiv h R M
  -- Both sides are the preimage of the kernel of the integral under `e`.
  rw [← e.symm.toIntertwiningMap.map_coinvariantsKer_of_surjective e.symm.surjective,
    ← μ.ker_integral_eq_coinvariantsKer hU hμ, steinbergIntegral, LinearMap.ker_comp,
    Representation.Equiv.toLinearMap_symm, Submodule.map_equiv_eq_comap_symm,
    LinearEquiv.symm_symm]

/-- **A torus acts on the coinvariants of the Steinberg representation by the modulus**: if `t`
normalizes `N` and `w t w⁻¹` is in `P`, then `λ(t v) = mod(t) λ(v)`, where `mod(t)` is
the modulus of `n ↦ t n t⁻¹` with values in `R`. -/
theorem steinbergIntegral_generalizedSteinberg_apply (μ : HaarMeasureWithValues R N)
    {U : OpenSubgroup N} (hU : IsCompact (U : Set N)) (hU' : HasUnitProOrder R U)
    {t : Subgroup.normalizer (N : Set G)} (hw : w * t * w⁻¹ ∈ T.standardParabolic ∅) (v) :
    steinbergIntegral h M μ (T.generalizedSteinberg R M ∅ t v) =
      (HaarMeasureWithValues.autModulus R hU hU' (N.normalizerConj t) : R) •
        steinbergIntegral h M μ v := by
  have := h.t2Space
  let φ : ContinuousAut N := N.normalizerConj t
  have key : steinbergBigCellEquiv h R M (T.generalizedSteinberg R M ∅ t v) =
      compactlySupported.comapₗ R M φ⁻¹.toHomeomorph.toCocompactMap
        (steinbergBigCellEquiv h R M v) :=
    compactlySupported.ext fun n ↦ by
      have hn : φ⁻¹.toHomeomorph.toCocompactMap n = (N.normalizerConj t).symm n :=
        Subtype.ext (by simp [φ])
      rw [compactlySupported.comapₗ_apply, hn,
        steinbergBigCellEquiv_generalizedSteinberg_apply h hw]
  rw [steinbergIntegral_apply, key, ← HaarMeasureWithValues.integral_pushforward,
    HaarMeasureWithValues.pushforward_inv_eq_smul hU hU',
    HaarMeasureWithValues.toCompactOpensAddContent_smul,
    CompactOpensAddContent.integral_smul_measure, steinbergIntegral_apply]

end Integral

end TauCeti.TitsSystem
