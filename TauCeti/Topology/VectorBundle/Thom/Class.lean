/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Local.Linear
public import TauCeti.AlgebraicTopology.Cohomology.ProdThomPair.Basic
public import TauCeti.Topology.Category.TopPair.ContinuousLinearEquiv
public import TauCeti.Topology.VectorBundle.EulerClass
public import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Thom classes of trivial and trivializable bundles

The trivial bundle `B × F → B` with finite-dimensional real fibre `F` of rank `r` has Thom pair
`(B × F, B × (F ∖ {0}))`, and the projection to the fibre is a map of pairs
`(B × F, B × (F ∖ {0})) ⟶ (F, F ∖ {0})` (`TauCeti.trivialThomPairMap`). Restricted to the fibre over
any point, it is the identity of `(F, F ∖ {0})`. So the pull-back `p^* u` of a class
`u ∈ Hʳ(F, F ∖ {0})` restricts to `u` on every fibre, and it is a Thom class
(`TauCeti.IsThomClass`) exactly when `u` generates `Hʳ(F, F ∖ {0})`, provided the base is nonempty
(`TauCeti.isThomClass_singularCohomologyMap_trivialThomPairMap_iff`).

With coefficients in a commutative ring `k`, the local cohomology `Hʳ(F, F ∖ {0}; k, k)` is one
copy of `k` (`TauCeti.singularCohomologyComplSingletonFinrankEquivSelf`), so it has a generator,
and every trivial bundle has a Thom class (`TauCeti.exists_isThomClass_trivial`). This is the local
model of the Thom isomorphism: a vector bundle is locally trivial, and an orientation selects a
compatible family of these local Thom classes.

A trivialization `e` of a real vector bundle `E` over the whole base is linear on the fibres, so it
gives an isomorphism of Thom pairs `(E, E₀) ≅ (B × F, B × (F ∖ {0}))`
(`Bundle.Trivialization.thomPairIso`), restricting on each fibre to the linear isomorphism
`E_b ≅ F` (`Bundle.Trivialization.fiberThomPairMap_comp_thomPairIso_hom`). Pulling back along it
identifies the Thom classes of `E` with those of the trivial bundle
(`Bundle.Trivialization.isThomClass_singularCohomologyMap_thomPairIso_hom_iff`), so a bundle with
a global trivialization has a Thom class (`Bundle.Trivialization.exists_isThomClass`). Any
trivialization pulls back to a global trivialization of the restriction of `E` to its base set, so
these restrictions have Thom classes (`Bundle.Trivialization.exists_isThomClass_pullback_baseSet`):
these are the local Thom classes over trivializing open sets that the Mayer–Vietoris argument of
Milnor and Stasheff (§10) glues to a Thom class of a general oriented bundle. The gluing over
finite trivializing covers is in `TauCeti.Topology.VectorBundle.MayerVietoris.Basic`.

The gluing works with the Thom pair `(E|_W, E₀|_W)` of the restriction of `E` to a subset `W` of
the base (`TauCeti.thomPairOver`). When `W` lies in the base set of a linear trivialization `e`,
the trivialization identifies this pair with the Thom pair `(W × F, W × (F ∖ {0}))` of the product
bundle (`Bundle.Trivialization.thomPairOverIso`), which on the fibre over `b ∈ W` is the
isomorphism of fibre pairs given by `e` at `b`
(`Bundle.Trivialization.fiberThomPairOverMap_comp_thomPairOverIso_hom`). Pulling back a class of
`(F, F ∖ {0})` along it gives classes over `W` with prescribed restrictions to the fibres
(`Bundle.Trivialization.exists_singularCohomology_thomPairOver_fiber`), and a class over `W` in the
top degree is determined by those restrictions
(`Bundle.Trivialization.singularCohomology_thomPairOver_ext`).
A continuous map `f : X → E` over `W`, nonzero off a set `S ⊆ X`, such as a section on `W`, is a
map of pairs `(X, X ∖ S) ⟶ (E|_W, E₀|_W)` (`TauCeti.thomPairOverMapOfNeZero`), which `e` reads as
its fibre coordinate `x ↦ (e (f x)).2` (`TauCeti.thomPairOverMapOfNeZero_comp_thomPairOverIso`);
for a section `s` this is `TauCeti.fiberCoord`.
In homology, a class of `(F, F ∖ {0})` read through `e` as a class of the fibre pair over `b`
has an image in `H_d(E|_W, E₀|_W)`, `d = dim F`, which does not change as `b` moves along a path in
`W` within the base set of `e` (in `Bundle.Trivialization`,
`singularHomologyMap_complZeroPairIso_inv_comp_fiberThomPairOverMap_eq_of_joinedIn`).

The Thom pair of the trivial bundle is that of the product bundle `B × F`
(`TauCeti.trivialThomPairIso`), whose cohomology is computed up to the rank in
`TauCeti.AlgebraicTopology.Cohomology.ProdThomPair.Basic`. With coefficients `Hom(C(-; R), M)` for
`k`-modules `R` and `M`, `R` projective, this gives the two facts about a trivializable bundle that
the gluing uses: `Hⁿ(E, E₀) = 0` for `n < r`
(`Bundle.Trivialization.isZero_singularCohomology_thomPair`), and a class of `Hʳ(E, E₀)`, for
instance a Thom class, is determined by its restrictions to the fibres
(`Bundle.Trivialization.singularCohomology_thomPair_ext`).

Two linear trivializations whose base sets contain `b` read a class of `(F, F ∖ {0})` as classes of
the fibre pair over `b` differing by the sign of the determinant of their coordinate change at `b`
(`Bundle.Trivialization.singularCohomologyMap_complZeroPairIso_hom_eq_sign_det_smul`): an invertible
linear map acts on `Hⁿ(F, F ∖ {0})` by the sign of its determinant. This is the transition rule
for the fibre classes of an oriented bundle. When `2 = 0` in the coefficients the sign is invisible,
and any two linear trivializations read a class of `(F, F ∖ {0})` as the same class of the fibre
pair (`Bundle.Trivialization.singularCohomologyMap_complZeroPairIso_hom_eq_of_two_eq_zero`). In
homology, the maps `Hₙ(E_b, E_b ∖ {0}) ⟶ Hₙ(F, F ∖ {0})` induced by the two trivializations differ
by the same sign
(`Bundle.Trivialization.singularHomologyMap_complZeroPairIso_hom_eq_sign_det_smul`).

## Main definitions and results

* `TauCeti.trivialThomPairMap`: the projection of the Thom pair of the trivial bundle onto the
  fibre pair `(F, F ∖ {0})`.
* `TauCeti.fiberThomPairMap_comp_trivialThomPairMap`: the projection restricts to the identity on
  every fibre.
* `TauCeti.isThomClass_singularCohomologyMap_trivialThomPairMap_iff`: the pull-back of a class of
  the fibre pair is a Thom class iff that class generates.
* `TauCeti.exists_isThomClass_trivial`: the trivial bundle has a Thom class with coefficients in
  any commutative ring.
* `Bundle.Trivialization.thomPairIso`: the isomorphism of Thom pairs given by a trivialization over
  the whole base.
* `Bundle.Trivialization.isThomClass_singularCohomologyMap_thomPairIso_hom_iff`: it identifies the
  Thom classes of the bundle with those of the trivial bundle.
* `Bundle.Trivialization.exists_isThomClass`: a bundle with a global trivialization has a Thom
  class.
* `Bundle.Trivialization.exists_isThomClass_pullback_baseSet`: the restriction of a bundle to the
  base set of any trivialization has a Thom class.
* `TauCeti.trivialThomPairIso`: the Thom pair of the trivial bundle is that of the product bundle.
* `Bundle.Trivialization.isZero_singularCohomology_thomPair`: the relative cohomology of the Thom
  pair of a trivializable bundle vanishes below the rank.
* `Bundle.Trivialization.singularCohomology_thomPair_ext`: a class of a trivializable bundle in
  degree the rank is determined by its restrictions to the fibres.
* `Bundle.Trivialization.thomPairOverIso`: over a subset of the base set of a linear
  trivialization, the Thom pair of the restriction is the Thom pair of a product bundle.
* `Bundle.Trivialization.exists_singularCohomology_thomPairOver_fiber`: local classes over a
  trivializing set with prescribed restrictions to the fibres.
* `Bundle.Trivialization.singularCohomology_thomPairOver_ext`: over a trivializing set, a class in
  the top degree is determined on the fibres.
* `TauCeti.fiberCoord`: the fibre coordinate `x ↦ (e (s x)).2` of a section `s` in a linear
  trivialization `e`, on a set `U` inside its base set.
* `TauCeti.thomPairOverMapOfNeZero`: a map into the total space over `W`, nonzero off a set `S`,
  as a map of pairs into the Thom pair of `E` over `W`.
* `TauCeti.thomPairOverMapOfNeZero_comp`: followed by the inclusion into the Thom pair of `E`, it
  is `TauCeti.thomPairMapOfNeZero`;
  `TauCeti.thomPairOverMapOfNeZero_comp_thomPairOverIso`: read in a linear trivialization `e`, it
  is the fibre coordinate of the map.
* `singularHomologyMap_complZeroPairIso_inv_comp_fiberThomPairOverMap_eq_of_joinedIn` (in
  `Bundle.Trivialization`): in homology, the fibre classes read through a trivialization are
  constant along paths in `W` within its base set.
* `Bundle.Trivialization.singularCohomologyMap_complZeroPairIso_hom_eq_sign_det_smul`: fibre classes
  read in two trivializations differ by the sign of the coordinate change.
* `Bundle.Trivialization.singularCohomologyMap_complZeroPairIso_hom_eq_of_two_eq_zero`: when
  `2 = 0` in the coefficients, fibre classes read in two trivializations agree.
* `Bundle.Trivialization.singularHomologyMap_complZeroPairIso_hom_eq_sign_det_smul`: the maps on
  the homology of the fibre pairs induced by two linear trivializations differ by the same sign.
* `TauCeti.fiberCohomologyEquivSelf`: with coefficients in a commutative ring `K`, the top-degree
  cohomology of a fibre pair `(E_b, E_b ∖ {0})` is a copy of `K`.
* `TauCeti.IsThomClass.ne_zero`: over a nonempty base, a Thom class with coefficients in a
  nontrivial ring is nonzero.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §10 (the Thom isomorphism, first for trivial bundles).
* A. Hatcher, *Vector Bundles and K-Theory*, §4.D (Thom classes).
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Module

universe w v u

namespace TauCeti

variable (B : Type w) [TopologicalSpace B] (F : Type w) {C : Type u} [Category.{v} C]
  [HasCoproducts.{w} C] [Abelian C] {R : C} {k : Type*} [Ring k] [Linear k C] {M : C}

section Projection

variable [TopologicalSpace F] [Zero F]

/-- The projection `(B × F, B × (F ∖ {0})) ⟶ (F, F ∖ {0})` of the Thom pair of the trivial bundle
onto its fibre pair. -/
def trivialThomPairMap :
    thomPair F (Bundle.Trivial B F) ⟶ TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F) :=
  TopPair.ofSubsetMap
    (TopCat.ofHom ⟨TotalSpace.trivialSnd B F,
      continuous_snd.comp (Bundle.Trivial.homeomorphProd B F).continuous⟩)
    fun _ hv ↦ mem_zeroSectionCompl.1 hv

@[simp]
theorem trivialThomPairMap_fst_apply (v : TotalSpace F (Bundle.Trivial B F)) :
    TopPair.Hom.fst (trivialThomPairMap B F) v = v.snd := by
  unfold trivialThomPairMap
  exact TopPair.ofSubsetMap_fst_apply _ _ _

/-- The projection of the Thom pair of the trivial bundle onto its fibre pair restricts to the
identity of `(F, F ∖ {0})` on the fibre over every point. -/
theorem fiberThomPairMap_comp_trivialThomPairMap (b : B) :
    fiberThomPairMap F (Bundle.Trivial B F) b ≫ trivialThomPairMap B F = 𝟙 _ := by
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun v ↦ ?_)
  exact (congrArg _ (fiberThomPairMap_fst_apply F _ b v)).trans (trivialThomPairMap_fst_apply B F _)

/-- The pull-back of a class `u ∈ Hⁿ(F, F ∖ {0})` along the projection of the Thom pair of the
trivial bundle restricts to `u` on the fibre over every point. -/
theorem singularCohomologyMap_fiberThomPairMap_trivialThomPairMap (b : B) {n : ℕ}
    (u : (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology R k M n) :
    TopPair.singularCohomologyMap (fiberThomPairMap F (Bundle.Trivial B F) b) n
        (TopPair.singularCohomologyMap (trivialThomPairMap B F) n u) = u := by
  rw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp,
    fiberThomPairMap_comp_trivialThomPairMap, TopPair.singularCohomologyMap_id,
    ConcreteCategory.id_apply]

end Projection

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Thom pair of the trivial bundle `Bundle.Trivial B F` is the Thom pair
`(B × F, B × (F ∖ {0}))` of the product bundle, through `Bundle.Trivial.homeomorphProd`. -/
def trivialThomPairIso :
    thomPair F (Bundle.Trivial B F) ≅ prodThomPair B F :=
  TopPair.ofSubsetIso (X := TopCat.of (TotalSpace F (Bundle.Trivial B F)))
    (Y := TopCat.of (B × F)) (Bundle.Trivial.homeomorphProd B F) fun v ↦ by
      simp [mem_zeroSectionCompl]

omit [NormedSpace ℝ F] in
@[simp]
theorem trivialThomPairIso_hom_fst_apply
    (v : TotalSpace F (Bundle.Trivial B F)) :
    TopPair.Hom.fst (trivialThomPairIso B F).hom v = (v.proj, v.snd) := by
  rw [trivialThomPairIso, TopPair.ofSubsetIso_hom]
  exact TopPair.ofSubsetMap_fst_apply _ _ _

omit [NormedSpace ℝ F] in
@[simp]
theorem trivialThomPairIso_inv_fst_apply (p : B × F) :
    TopPair.Hom.fst (trivialThomPairIso B F).inv p = TotalSpace.mk' F p.1 p.2 := by
  rw [trivialThomPairIso, TopPair.ofSubsetIso_inv]
  exact TopPair.ofSubsetMap_fst_apply _ _ _

omit [NormedSpace ℝ F] in
/-- The identification of the Thom pair of the trivial bundle with that of the product bundle
carries the fibre over `b` to the fibre over `b`. -/
@[reassoc (attr := simp)]
theorem fiberThomPairMap_comp_trivialThomPairIso_hom (b : B) :
    fiberThomPairMap F (Bundle.Trivial B F) b ≫ (trivialThomPairIso B F).hom =
      prodThomPairFiberMap F b := by
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun (x : F) ↦ ?_)
  exact (congrArg _ (fiberThomPairMap_fst_apply F _ b x)).trans
    ((trivialThomPairIso_hom_fst_apply B F _).trans (prodThomPairFiberMap_fst_apply F b x).symm)

/-- **Thom classes of the trivial bundle**: over a nonempty base, the pull-back of a class
`u ∈ Hʳ(F, F ∖ {0})`, for `r = finrank ℝ F`, along the projection of the Thom pair onto the fibre
pair is a Thom class of the trivial bundle exactly when `u` generates `Hʳ(F, F ∖ {0})` and `F` is
finite-dimensional. -/
theorem isThomClass_singularCohomologyMap_trivialThomPairMap_iff [Nonempty B]
    (u : (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology R k M
      (finrank ℝ F)) :
    IsThomClass F (Bundle.Trivial B F)
        (TopPair.singularCohomologyMap (trivialThomPairMap B F) _ u) ↔
      FiniteDimensional ℝ F ∧ Submodule.span k {u} = ⊤ := by
  simp only [isThomClass_iff, singularCohomologyMap_fiberThomPairMap_trivialThomPairMap]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ h (Classical.arbitrary B), fun h _ ↦ h⟩

/-- **The trivial bundle has a Thom class** with coefficients in any commutative ring `K`: the
pull-back of a generator of the local cohomology `Hʳ(F, F ∖ {0}; K, K) ≅ K` along the projection
onto the fibre pair. -/
theorem exists_isThomClass_trivial (K : Type w) [CommRing K] [FiniteDimensional ℝ F] :
    ∃ u : (thomPair F (Bundle.Trivial B F)).singularCohomology (ModuleCat.of K K) K
        (ModuleCat.of K K) (finrank ℝ F), IsThomClass F (Bundle.Trivial B F) u := by
  obtain ⟨u, hu⟩ := exists_span_singularCohomology_complSingleton_eq_top (k := K)
    (OpenPartialHomeomorph.refl F) (Set.mem_univ 0)
  exact ⟨TopPair.singularCohomologyMap (trivialThomPairMap B F) _ u,
    isThomClass_iff.2 ⟨inferInstance, fun b ↦ by
      rw [singularCohomologyMap_fiberThomPairMap_trivialThomPairMap B F b u]
      exact hu⟩⟩

end TauCeti

namespace Bundle.Trivialization

open TauCeti

section Geometry

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {B : Type w} [TopologicalSpace B] {F : Type w}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module 𝕜 (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  (e : Trivialization F (π F E)) [e.IsLinear 𝕜]

/-- A trivialization over the whole base, as an isomorphism `(E, E₀) ≅ (B × F, B × (F ∖ {0}))` of
the Thom pair of `E` with the Thom pair of the trivial bundle: it is linear on the fibres, so it
carries the nonzero vectors onto the nonzero vectors. -/
def thomPairIso (he : e.baseSet = Set.univ) :
    thomPair F E ≅ thomPair F (Bundle.Trivial B F) :=
  TopPair.ofSubsetIso (X := TopCat.of (TotalSpace F E))
    (Y := TopCat.of (TotalSpace F (Bundle.Trivial B F))) (e.homeomorphTrivial he) fun v ↦ by
      rw [mem_zeroSectionCompl, mem_zeroSectionCompl,
        homeomorphTrivial_apply_eq_continuousLinearEquivAt 𝕜]
      exact (map_ne_zero_iff _ (ContinuousLinearEquiv.injective _)).symm

@[simp]
theorem thomPairIso_hom_fst_apply (he : e.baseSet = Set.univ) (v : TotalSpace F E) :
    TopPair.Hom.fst (e.thomPairIso 𝕜 he).hom v = e.homeomorphTrivial he v := by
  rw [thomPairIso, TopPair.ofSubsetIso_hom]
  exact TopPair.ofSubsetMap_fst_apply _ _ _

@[simp]
theorem thomPairIso_inv_fst_apply (he : e.baseSet = Set.univ)
    (w : TotalSpace F (Bundle.Trivial B F)) :
    TopPair.Hom.fst (e.thomPairIso 𝕜 he).inv w = (e.homeomorphTrivial he).symm w := by
  rw [thomPairIso, TopPair.ofSubsetIso_inv]
  exact TopPair.ofSubsetMap_fst_apply _ _ _

/-- On the fibre over `b`, the isomorphism of Thom pairs given by a trivialization over the whole
base is the isomorphism of fibre pairs given by the trivialization at `b`. -/
theorem fiberThomPairMap_comp_thomPairIso_hom (he : e.baseSet = Set.univ) (b : B) :
    fiberThomPairMap F E b ≫ (e.thomPairIso 𝕜 he).hom =
      (e.continuousLinearEquivAt 𝕜 b (he ▸ Set.mem_univ b)).complZeroPairIso.hom ≫
        fiberThomPairMap F (Bundle.Trivial B F) b := by
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun (x : E b) ↦ ?_)
  -- Both sides send `x : E_b` to `(b, e x)`. The carriers of the pairs agree with `E_b`, `F` and
  -- the total spaces only up to unfolding, so first split each composite into its evaluations.
  change TopPair.Hom.fst (e.thomPairIso 𝕜 he).hom (TopPair.Hom.fst (fiberThomPairMap F E b) x) =
    TopPair.Hom.fst (fiberThomPairMap F (Bundle.Trivial B F) b)
      (TopPair.Hom.fst
        (e.continuousLinearEquivAt 𝕜 b (he ▸ Set.mem_univ b)).complZeroPairIso.hom x)
  simp only [fiberThomPairMap_fst_apply, thomPairIso_hom_fst_apply,
    homeomorphTrivial_apply_eq_continuousLinearEquivAt 𝕜,
    ContinuousLinearEquiv.complZeroPairIso_hom_fst_apply]
  -- `TotalSpace.mk'` is `TotalSpace.mk` with the fibre made explicit.
  rfl

end Geometry

section ThomPairOver

variable (R : Type*) [Semiring R] {B : Type w} [TopologicalSpace B] {F : Type w}
  [TopologicalSpace F] [AddCommMonoid F] [Module R F] {E : B → Type w}
  [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module R (E b)]
  (e : Trivialization F (π F E)) [e.IsLinear R] {W : Set B} (hW : W ⊆ e.baseSet)

/-- The map of pairs `(E|_W, E₀|_W) ⟶ (W × F, W × (F ∖ {0}))` given by a linear trivialization
whose base set contains `W`. -/
private def thomPairOverHom : thomPairOver F E W ⟶ prodThomPair W F :=
  TopPair.ofHom (TopCat.isoOfHomeo (e.preimageHomeomorph hW)).hom
    (TopCat.ofHom ⟨fun v ↦ ⟨e.preimageHomeomorph hW ⟨v.val, v.property.1⟩, by
      simpa [preimageHomeomorph_apply] using
        (e.snd_apply_ne_zero_iff R (hW v.property.1)).2 (mem_zeroSectionCompl.1 v.property.2)⟩,
      by fun_prop⟩) (by ext; rfl)

/-- Over a subset `W` of the base set of a linear trivialization `e`, the trivialization identifies
the Thom pair `(E|_W, E₀|_W)` of the restriction with the Thom pair `(W × F, W × (F ∖ {0}))` of the
product bundle. -/
def thomPairOverIso : thomPairOver F E W ≅ prodThomPair W F :=
  have : IsIso (TopPair.Hom.fst (e.thomPairOverHom R hW)) := (TopCat.isoOfHomeo _).isIso_hom
  have := TopPair.isIso_of_isIso_fst_of_surjective_snd (e.thomPairOverHom R hW) fun p ↦ by
    let v := (e.preimageHomeomorph hW).symm p.val
    have hv : e.preimageHomeomorph hW v = p.val := Homeomorph.apply_symm_apply _ _
    refine ⟨⟨v.val, v.property, mem_zeroSectionCompl.2 ((e.snd_apply_ne_zero_iff R
        (hW v.property)).1 ?_)⟩,
      Subtype.ext hv⟩
    simpa [preimageHomeomorph_apply, ← hv] using p.property
  asIso (e.thomPairOverHom R hW)

@[simp]
theorem thomPairOverIso_hom_fst_apply (v : π F E ⁻¹' W) :
    TopPair.Hom.fst (e.thomPairOverIso R hW).hom v = (⟨v.val.proj, v.property⟩, (e v).2) :=
  e.preimageHomeomorph_apply hW v

@[simp]
theorem thomPairOverIso_hom_snd_apply (v : (thomPairOver F E W).snd) :
    (TopPair.Hom.snd (e.thomPairOverIso R hW).hom v).val = (⟨v.val.proj, v.property.1⟩, (e v.val).2)
        :=
  e.preimageHomeomorph_apply hW ⟨v.val, v.property.1⟩

@[simp]
theorem thomPairOverIso_inv_fst_apply (p : W × F) :
    TopPair.Hom.fst (e.thomPairOverIso R hW).inv p = (e.preimageHomeomorph hW).symm p :=
  (e.preimageHomeomorph hW).eq_symm_apply.2
    ((TopPair.proj₁.mapIso (e.thomPairOverIso R hW)).inv_hom_id_apply p)

@[simp]
theorem thomPairOverIso_inv_snd_apply (p : (prodThomPair W F).snd) :
    (TopPair.Hom.snd (e.thomPairOverIso R hW).inv p).val = (e.preimageHomeomorph hW).symm p.val :=
  (congrArg Subtype.val ((TopPair.Hom.w_apply (e.thomPairOverIso R hW).inv p).trans
    (e.thomPairOverIso_inv_fst_apply R hW p.val)) :)

/-- The trivialization isomorphism `(E|_W, E₀|_W) ≅ (W × F, W × (F ∖ {0}))` commutes with the
projections `TauCeti.thomPairOverProj` and `TauCeti.prodThomPairProj` onto `W`. -/
@[reassoc]
theorem thomPairOverIso_hom_fst_comp_prodThomPairProj
    [∀ b, TopologicalSpace (E b)] [FiberBundle F E] :
    TopPair.Hom.fst (e.thomPairOverIso R hW).hom ≫ prodThomPairProj W F =
      thomPairOverProj F E W := by
  refine TopCat.ext fun v ↦ (TopCat.comp_app _ _ v).trans ?_
  exact (congrArg (prodThomPairProj W F) (e.thomPairOverIso_hom_fst_apply R hW v)).trans
    ((prodThomPairProj_apply F _).trans (thomPairOverProj_apply F E v).symm)

end ThomPairOver

section ThomPairOverFiber

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {B : Type w} [TopologicalSpace B] {F : Type w}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type w} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module 𝕜 (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  (e : Trivialization F (π F E)) [e.IsLinear 𝕜] {W : Set B} (hW : W ⊆ e.baseSet)

/-- On the fibre over a point `b ∈ W`, the identification of `(E|_W, E₀|_W)` with the Thom pair of
the product bundle `W × F` is the isomorphism of fibre pairs `(E_b, E_b ∖ {0}) ≅ (F, F ∖ {0})`
given by the trivialization at `b`. -/
@[reassoc]
theorem fiberThomPairOverMap_comp_thomPairOverIso_hom {b : B} (hb : b ∈ W) :
    fiberThomPairOverMap F E hb ≫ (e.thomPairOverIso 𝕜 hW).hom =
      (e.continuousLinearEquivAt 𝕜 b (hW hb)).complZeroPairIso.hom ≫
        prodThomPairFiberMap F (⟨b, hb⟩ : W) := by
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun (x : E b) ↦ ?_)
  -- Both sides send `x : E_b` to `(b, e x)`. The carriers of the pairs agree with `E_b`, `F` and
  -- the subspaces of the total space only up to unfolding, so first split each composite into
  -- its evaluations.
  change TopPair.Hom.fst (e.thomPairOverIso 𝕜 hW).hom
      (TopPair.Hom.fst (fiberThomPairOverMap F E hb) x) =
    TopPair.Hom.fst (prodThomPairFiberMap F (⟨b, hb⟩ : W))
      (TopPair.Hom.fst (e.continuousLinearEquivAt 𝕜 b (hW hb)).complZeroPairIso.hom x)
  rw [fiberThomPairOverMap_fst_apply, thomPairOverIso_hom_fst_apply,
    ContinuousLinearEquiv.complZeroPairIso_hom_fst_apply,
    prodThomPairFiberMap_fst_apply, continuousLinearEquivAt_apply]

/-- The inverse form of `Bundle.Trivialization.fiberThomPairOverMap_comp_thomPairOverIso_hom`: on
the fibre over `b ∈ W`, the identification of the Thom pair of `W × F` with `(E|_W, E₀|_W)` is the
inverse of the isomorphism of fibre pairs given by the trivialization at `b`. -/
@[reassoc]
theorem prodThomPairFiberMap_comp_thomPairOverIso_inv (b : W) :
    prodThomPairFiberMap F b ≫ (e.thomPairOverIso 𝕜 hW).inv =
      (e.continuousLinearEquivAt 𝕜 b (hW b.property)).complZeroPairIso.inv ≫
        fiberThomPairOverMap F E b.property := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp,
    e.fiberThomPairOverMap_comp_thomPairOverIso_hom 𝕜 hW b.property]

include hW in
/-- **Local classes over a trivializing set.** For `W` contained in the base set of a linear
trivialization, every class `g ∈ Hⁿ(F, F ∖ {0})` pulls back, along the trivialization followed by
the projection to the fibre, to a class of `Hⁿ(E|_W, E₀|_W)` whose restriction to the fibre pair
over each `b ∈ W` is the image of `g` under the isomorphism of fibre pairs
`(E_b, E_b ∖ {0}) ≅ (F, F ∖ {0})` given by the trivialization. For `g` a generator in degree
`dim F` these are local Thom classes. -/
theorem exists_singularCohomology_thomPairOver_fiber {C : Type u} [Category.{v} C]
    [HasCoproducts.{w} C] [Abelian C] {R : C} {k : Type*} [Ring k] [Linear k C] {M : C}
    {n : ℕ} (g : (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology R k M n) :
    ∃ u : (thomPairOver F E W).singularCohomology R k M n, ∀ b (hb : b ∈ W),
      TopPair.singularCohomologyMap (fiberThomPairOverMap F E hb) n u =
        TopPair.singularCohomologyMap
          (e.continuousLinearEquivAt 𝕜 b (hW hb)).complZeroPairIso.hom n g := by
  refine ⟨TopPair.singularCohomologyMap ((e.thomPairOverIso 𝕜 hW).hom ≫ prodThomPairSnd W F) n g,
    fun b hb ↦ ?_⟩
  rw [← TopPair.singularCohomologyMap_comp_apply,
    e.fiberThomPairOverMap_comp_thomPairOverIso_hom_assoc 𝕜 hW hb,
    prodThomPairFiberMap_comp_prodThomPairSnd, Category.comp_id]

end ThomPairOverFiber

section ThomPairOverFiberHomology

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : B → Type w} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  (e : Trivialization F (π F E)) [e.IsLinear ℝ] {C : Type u} [Category.{v} C]
  [HasCoproducts.{w} C] [Abelian C] (R : C)

/-- **Fibre classes read in a trivialization are constant along paths in its base set**: for
points `b` and `b'` joined by a path in `W` within the base set of a linear trivialization `e`, a
class of `H_d(F, F ∖ {0})`, `d = dim F`, read as a class of the fibre pair over `b` or over `b'`
through `e`, has the same image in `H_d(E|_W, E₀|_W)`. -/
theorem singularHomologyMap_complZeroPairIso_inv_comp_fiberThomPairOverMap_eq_of_joinedIn
    {W : Set B} {b b' : B} (h : JoinedIn (W ∩ e.baseSet) b b') (d : ℕ) (hd : finrank ℝ F = d) :
    TopPair.singularHomologyMap
        ((e.continuousLinearEquivAt ℝ b h.source_mem.2).complZeroPairIso.inv ≫
          fiberThomPairOverMap F E h.source_mem.1) R d =
      TopPair.singularHomologyMap
        ((e.continuousLinearEquivAt ℝ b' h.target_mem.2).complZeroPairIso.inv ≫
          fiberThomPairOverMap F E h.target_mem.1) R d := by
  have hW : W ∩ e.baseSet ⊆ e.baseSet := Set.inter_subset_right
  -- Over `W ∩ e.baseSet`, `e` reads both composites as fibre inclusions of the product bundle.
  have key {x : B} (hx : x ∈ W ∩ e.baseSet) :
      (e.continuousLinearEquivAt ℝ x hx.2).complZeroPairIso.inv ≫
          fiberThomPairOverMap F E hx.1 =
        prodThomPairFiberMap F (⟨x, hx⟩ : ↥(W ∩ e.baseSet)) ≫ (e.thomPairOverIso ℝ hW).inv ≫
          thomPairOverMap F E Set.inter_subset_left := by
    have hfib : (e.continuousLinearEquivAt ℝ x (hW hx)).complZeroPairIso.inv ≫
        fiberThomPairOverMap F E hx =
          prodThomPairFiberMap F ⟨x, hx⟩ ≫ (e.thomPairOverIso ℝ hW).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
        e.fiberThomPairOverMap_comp_thomPairOverIso_hom ℝ hW hx]
    rw [← fiberThomPairOverMap_comp_thomPairOverMap F E Set.inter_subset_left hx,
      reassoc_of% hfib]
  simp only [key h.source_mem, key h.target_mem, TopPair.singularHomologyMap_comp,
    singularHomologyMap_prodThomPairFiberMap_eq_of_joined R F d hd h.joined_subtype]

end ThomPairOverFiberHomology

section ThomPairOverExt

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : B → Type w} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  (e : Trivialization F (π F E)) [e.IsLinear ℝ] {W : Set B} (hW : W ⊆ e.baseSet)
  {K : Type*} [CommRing K] [Linear K (ModuleCat.{w} K)] {R' M' : ModuleCat.{w} K}
  [Module.Projective K R']

include hW in
/-- **Classes over a trivializing set in the top degree are determined on the fibres**: for `W`
contained in the base set of a linear trivialization, two classes of
`Hʳ(E|_W, E₀|_W; R, M)`, `r = dim F` and `R` projective, whose restrictions to the fibre pair
`(E_b, E_b ∖ {0})` over every point `b ∈ W` agree, are equal. -/
theorem singularCohomology_thomPairOver_ext
    {u v : (thomPairOver F E W).singularCohomology R' K M' (finrank ℝ F)}
    (h : ∀ b (hb : b ∈ W), TopPair.singularCohomologyMap (fiberThomPairOverMap F E hb) _ u =
      TopPair.singularCohomologyMap (fiberThomPairOverMap F E hb) _ v) : u = v := by
  let φ := e.thomPairOverIso ℝ hW
  -- Transport `u` and `v` to the product bundle and compare them there, fibre by fibre.
  have hφu (w : (thomPairOver F E W).singularCohomology R' K M' (finrank ℝ F)) :
      TopPair.singularCohomologyMap φ.hom _ (TopPair.singularCohomologyMap φ.inv _ w) = w := by
    simp [← TopPair.singularCohomologyMap_comp_apply]
  refine (hφu u).symm.trans ((congrArg _ (singularCohomology_prodThomPair_ext fun b ↦ ?_)).trans
    (hφu v))
  simp only [← TopPair.singularCohomologyMap_comp_apply, φ,
    e.prodThomPairFiberMap_comp_thomPairOverIso_inv ℝ hW b]
  simp only [TopPair.singularCohomologyMap_comp_apply, h b b.property]

end ThomPairOverExt

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R : C} {k : Type*} [Ring k]
  [Linear k C] {M : C} {E : B → Type w} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  (e : Trivialization F (π F E)) [e.IsLinear ℝ]

/-- **Thom classes of a trivializable bundle.** For a trivialization of `E` over the whole base,
the pull-back of a class `u` of the Thom pair of the trivial bundle `B × F` along the isomorphism
of Thom pairs `(E, E₀) ≅ (B × F, B × (F ∖ {0}))` is a Thom class of `E` exactly when `u` is a Thom
class of the trivial bundle. -/
theorem isThomClass_singularCohomologyMap_thomPairIso_hom_iff (he : e.baseSet = Set.univ)
    {u : (thomPair F (Bundle.Trivial B F)).singularCohomology R k M (finrank ℝ F)} :
    IsThomClass F E (TopPair.singularCohomologyMap (e.thomPairIso ℝ he).hom _ u) ↔
      IsThomClass F (Bundle.Trivial B F) u := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ hu.singularCohomologyMap _ id _
    (e.fiberThomPairMap_comp_thomPairIso_hom ℝ he)⟩
  -- Pull back along the inverse isomorphism, whose fibres are the inverse fibre isomorphisms.
  have h := hu.singularCohomologyMap (e.thomPairIso ℝ he).inv id
    (fun b ↦ (e.continuousLinearEquivAt ℝ b (he ▸ Set.mem_univ b)).complZeroPairIso.symm)
    fun b ↦ by
      dsimp only [id_eq]
      rw [Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc,
        ← e.fiberThomPairMap_comp_thomPairIso_hom ℝ he, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
  rwa [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp, Iso.inv_hom_id,
    TopPair.singularCohomologyMap_id, ConcreteCategory.id_apply] at h

variable [FiniteDimensional ℝ F]

/-- **A trivializable bundle has a Thom class** with coefficients in any commutative ring `K`: the
pull-back of a Thom class of the trivial bundle along a trivialization over the whole base. -/
theorem exists_isThomClass (he : e.baseSet = Set.univ) (K : Type w) [CommRing K] :
    ∃ u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K)
        (finrank ℝ F), IsThomClass F E u := by
  obtain ⟨u, hu⟩ := exists_isThomClass_trivial B F K
  exact ⟨_, (e.isThomClass_singularCohomologyMap_thomPairIso_hom_iff he).2 hu⟩

/-- **Local Thom classes.** Over the base set `U` of any trivialization, the restriction
`E|_U`, the pullback of `E` along the inclusion `U → B`, has a Thom class with coefficients in any
commutative ring `K`. -/
theorem exists_isThomClass_pullback_baseSet (K : Type w) [CommRing K] :
    ∃ u : (thomPair F ((⇑(ContinuousMap.subtypeVal e.baseSet)) *ᵖ E)).singularCohomology
        (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ F),
      IsThomClass F ((⇑(ContinuousMap.subtypeVal e.baseSet)) *ᵖ E) u :=
  (e.pullback (ContinuousMap.subtypeVal e.baseSet)).exists_isThomClass
    (Set.eq_univ_of_forall fun b ↦ b.property) K

section ProdThomPair

variable {K : Type*} [CommRing K] [Linear K (ModuleCat.{w} K)] (R' M' : ModuleCat.{w} K)
  [Module.Projective K R']

/-- **The relative cohomology of the Thom pair of a trivializable bundle vanishes below the
rank**: for a trivialization of `E` over the whole base, `Hⁿ(E, E₀; R, M) = 0` for
`n < dim F`. -/
theorem isZero_singularCohomology_thomPair (he : e.baseSet = Set.univ) {n : ℕ}
    (hn : n < finrank ℝ F) : IsZero ((thomPair F E).singularCohomology R' K M' n) :=
  (isZero_singularCohomology_prodThomPair R' M' B F hn).of_iso
    ((TopPair.singularCohomologyFunctor R' K M' n).mapIso
      (e.thomPairIso ℝ he ≪≫ trivialThomPairIso B F).op).symm

variable {R' M'} in
/-- **Classes of a trivializable bundle in the top degree are determined on the fibres**: for a
trivialization of `E` over the whole base, two classes of `Hʳ(E, E₀; R, M)`, `r = dim F`, whose
restrictions to the fibre pair `(E_b, E_b ∖ {0})` over every point `b` agree, are equal. In
particular a Thom class of `E` is determined by its restrictions to the fibres. -/
theorem singularCohomology_thomPair_ext (he : e.baseSet = Set.univ)
    {u v : (thomPair F E).singularCohomology R' K M' (finrank ℝ F)}
    (h : ∀ b, TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ u =
      TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ v) : u = v := by
  let φ := e.thomPairIso ℝ he ≪≫ trivialThomPairIso B F
  have hφ (b : B) : prodThomPairFiberMap F b ≫ φ.inv =
      (e.continuousLinearEquivAt ℝ b (he ▸ Set.mem_univ b)).complZeroPairIso.inv ≫
        fiberThomPairMap F E b := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, Iso.trans_hom, ← Category.assoc,
      e.fiberThomPairMap_comp_thomPairIso_hom ℝ he, Category.assoc,
      fiberThomPairMap_comp_trivialThomPairIso_hom]
  -- Transport `u` and `v` to the product bundle and compare them there, fibre by fibre.
  have hφu (w : (thomPair F E).singularCohomology R' K M' (finrank ℝ F)) :
      TopPair.singularCohomologyMap φ.hom _ (TopPair.singularCohomologyMap φ.inv _ w) = w := by
    rw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp, Iso.hom_inv_id,
      TopPair.singularCohomologyMap_id, ConcreteCategory.id_apply]
  refine (hφu u).symm.trans ((congrArg _ (singularCohomology_prodThomPair_ext fun b ↦ ?_)).trans
    (hφu v))
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← TopPair.singularCohomologyMap_comp, hφ, TopPair.singularCohomologyMap_comp,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, h b]

end ProdThomPair

section CoordChange

variable (e' : Trivialization F (π F E)) [e'.IsLinear ℝ] {K : Type*} [CommRing K]
  {R' : ModuleCat.{w} K} {M' : ModuleCat.{w} K} [Module.Projective K R']

/-- **Fibre classes read in two trivializations differ by the sign of the coordinate change**: for
linear trivializations `e` and `e'` whose base sets contain `b`, pulling back a class
`g ∈ Hⁿ(F, F ∖ {0}; R, M)` to the fibre pair `(E_b, E_b ∖ {0})` along `e'` gives the pull-back
along `e` multiplied by the sign of the determinant of the coordinate change from `e` to `e'` at
`b`. -/
theorem singularCohomologyMap_complZeroPairIso_hom_eq_sign_det_smul {b : B} (hb : b ∈ e.baseSet)
    (hb' : b ∈ e'.baseSet) {n : ℕ}
    (g : (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology R' K M' n) :
    TopPair.singularCohomologyMap (e'.continuousLinearEquivAt ℝ b hb').complZeroPairIso.hom n g =
      (SignType.sign (e.coordChangeL ℝ e' b : F →L[ℝ] F).det : ℤ) •
        TopPair.singularCohomologyMap
          (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom n g := by
  -- The fibre of `e'` at `b` is the fibre of `e` followed by the coordinate change.
  have h : (e.continuousLinearEquivAt ℝ b hb).symm.trans (e'.continuousLinearEquivAt ℝ b hb') =
      e.coordChangeL ℝ e' b := by
    rw [← e.continuousLinearEquivAt_trans_coordChangeL ℝ e' hb hb']
    ext
    simp [e.apply_mk_symm hb]
  rw [ContinuousLinearEquiv.singularCohomologyMap_complZeroPairIso_hom_eq_sign_det_smul
    (e.continuousLinearEquivAt ℝ b hb), h]

/-- **In characteristic two, fibre classes do not depend on the trivialization**: if `2 = 0` in
`K`, then for linear trivializations `e` and `e'` whose base sets contain `b`, pulling back a class
`g ∈ Hⁿ(F, F ∖ {0}; R, M)` to the fibre pair `(E_b, E_b ∖ {0})` along `e'` gives the pull-back
along `e`. The two differ by the sign of the determinant of the coordinate change, and `-1` acts
as `1` on a `K`-module. -/
theorem singularCohomologyMap_complZeroPairIso_hom_eq_of_two_eq_zero (h2 : (2 : K) = 0) {b : B}
    (hb : b ∈ e.baseSet) (hb' : b ∈ e'.baseSet) {n : ℕ}
    (g : (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology R' K M' n) :
    TopPair.singularCohomologyMap (e'.continuousLinearEquivAt ℝ b hb').complZeroPairIso.hom n g =
      TopPair.singularCohomologyMap
        (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom n g := by
  rw [e.singularCohomologyMap_complZeroPairIso_hom_eq_sign_det_smul e' hb hb']
  have hdet : (e.coordChangeL ℝ e' b : F →L[ℝ] F).det ≠ 0 :=
    -- `ContinuousLinearMap.det` is by definition the determinant of the underlying linear map.
    (LinearEquiv.isUnit_det' (e.coordChangeL ℝ e' b).toLinearEquiv).ne_zero
  rcases hdet.lt_or_gt with h | h
  · rw [sign_neg h, SignType.coe_neg_one, neg_one_zsmul, neg_eq_iff_add_eq_zero, ← two_smul K,
      h2, zero_smul]
  · rw [sign_pos h, SignType.coe_one, one_zsmul]

/-- **Fibre classes read in two trivializations differ by the sign of the coordinate change**, in
homology: for linear trivializations `e` and `e'` whose base sets contain `b`, the map
`Hₙ(E_b, E_b ∖ {0}) ⟶ Hₙ(F, F ∖ {0})` induced by `e'` is the one induced by `e`, multiplied by
the sign of the determinant of the coordinate change from `e` to `e'` at `b`. This is the homology
counterpart of `Bundle.Trivialization.singularCohomologyMap_complZeroPairIso_hom_eq_sign_det_smul`.
-/
theorem singularHomologyMap_complZeroPairIso_hom_eq_sign_det_smul {b : B} (hb : b ∈ e.baseSet)
    (hb' : b ∈ e'.baseSet) (R : C) (n : ℕ) :
    TopPair.singularHomologyMap (e'.continuousLinearEquivAt ℝ b hb').complZeroPairIso.hom R n =
      (SignType.sign (e.coordChangeL ℝ e' b : F →L[ℝ] F).det : ℤ) •
        TopPair.singularHomologyMap (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom R
          n := by
  have hf : Set.MapsTo (e.coordChangeL ℝ e' b : F →L[ℝ] F) ({0}ᶜ : Set F) {0}ᶜ :=
    (e.coordChangeL ℝ e' b).mapsTo_compl_zero
  -- The fibre of `e'` at `b` is the fibre of `e` followed by the coordinate change.
  have hcomp : (e'.continuousLinearEquivAt ℝ b hb').complZeroPairIso.hom =
      (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom ≫
        TopPair.ofSubsetMap (TopCat.ofHom
            (ContinuousMap.ofClass ((e.coordChangeL ℝ e' b : F →L[ℝ] F)))) hf := by
    rw [← e.continuousLinearEquivAt_trans_coordChangeL ℝ e' hb hb',
      ContinuousLinearEquiv.complZeroPairIso_trans, Iso.trans_hom]
    exact congrArg _ (ContinuousLinearEquiv.complZeroPairIso_hom _)
  rw [hcomp, TopPair.singularHomologyMap_comp, singularHomologyMap_continuousLinearMap_compl_zero,
    Preadditive.comp_zsmul, Category.comp_id]

end CoordChange

end Bundle.Trivialization

namespace TauCeti

open Set

section FiberCoord

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {s : ∀ b, E b} (hs : Continuous fun b ↦ TotalSpace.mk' F b (s b))
  (e : Trivialization F (π F E)) [e.IsLinear ℝ]

/-- The fibre coordinate `x ↦ (e (s x)).2` of a section `s` in a trivialization `e`, on a set `U`
inside the base set of `e`. -/
def fiberCoord {U : Set B} (hUe : U ⊆ e.baseSet) : C(U, F) :=
  ⟨fun x ↦ (e (TotalSpace.mk' F x.val (s x.val))).2,
    continuous_snd.comp ((e.continuousOn.comp_continuous (hs.comp continuous_subtypeVal)
      fun x ↦ e.mem_source.2 (hUe x.property)))⟩

omit [NormedSpace ℝ F] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E] [e.IsLinear ℝ] in
@[simp]
theorem fiberCoord_apply {U : Set B} (hUe : U ⊆ e.baseSet) (x : U) :
    fiberCoord hs e hUe x = (e (TotalSpace.mk' F x.val (s x.val))).2 :=
  (rfl)

omit [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- The fibre coordinate vanishes exactly where the section does. -/
theorem fiberCoord_eq_zero_iff {U : Set B} (hUe : U ⊆ e.baseSet) (x : U) :
    fiberCoord hs e hUe x = 0 ↔ s x.val = 0 :=
  e.snd_apply_eq_zero_iff ℝ (v := TotalSpace.mk' F x.val (s x.val)) (hUe x.property)

end FiberCoord

section ThomPairOverMapOfNeZero

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] {X : Type w} [TopologicalSpace X] (f : C(X, TotalSpace F E)) {W : Set B}
  (hfW : ∀ x, (f x).proj ∈ W) {S : Set X} (hS : ∀ x ∉ S, (f x).snd ≠ 0)

/-- A continuous map `f : X → E` lying over a set `W` of the base and nonzero off a set `S ⊆ X`,
as a map of pairs `(X, X ∖ S) ⟶ (E|_W, E₀|_W)` into the Thom pair of `E` over `W`. For a section
`s` restricted to `W`, this is `s` as a map of pairs into the Thom pair over `W`. -/
def thomPairOverMapOfNeZero : TopPair.ofSubset (Sᶜ : Set (TopCat.of X)) ⟶ thomPairOver F E W :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun x ↦ ⟨f x, hfW x⟩, f.continuous.subtype_mk _⟩)
    (TopCat.ofHom ⟨fun x ↦ ⟨f x.val, hfW x.val, mem_zeroSectionCompl.2 (hS x.val x.property)⟩,
      (f.continuous.comp continuous_subtypeVal).subtype_mk _⟩)
    (by ext; rfl)

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [∀ b, Module ℝ (E b)] in
@[simp]
theorem thomPairOverMapOfNeZero_fst_apply (x : (TopPair.ofSubset (Sᶜ : Set (TopCat.of X))).fst) :
    TopPair.Hom.fst (thomPairOverMapOfNeZero f hfW hS) x = ⟨f x, hfW x⟩ :=
  (rfl)

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [∀ b, Module ℝ (E b)] in
@[simp]
theorem thomPairOverMapOfNeZero_snd_apply (x : (TopPair.ofSubset (Sᶜ : Set (TopCat.of X))).snd) :
    TopPair.Hom.snd (thomPairOverMapOfNeZero f hfW hS) x =
      ⟨f x.val, hfW x.val, mem_zeroSectionCompl.2 (hS x.val x.property)⟩ :=
  (rfl)

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [∀ b, Module ℝ (E b)] in
/-- Followed by the inclusion of the Thom pair over `W` into the Thom pair of `E`, the map `f` is
the map of pairs `(X, X ∖ S) ⟶ (E, E₀)` it defines. -/
theorem thomPairOverMapOfNeZero_comp :
    thomPairOverMapOfNeZero f hfW hS ≫ thomPairOverMap F E (subset_univ W) ≫
        (thomPairOverUnivIso F E).hom =
      thomPairMapOfNeZero f hS :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ by
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, thomPairOverMapOfNeZero_fst_apply, thomPairOverMap_fst_apply,
      thomPairOverUnivIso_hom_fst_apply, thomPairMapOfNeZero_fst]
    rfl)

include hfW hS in
/-- Read in a linear trivialization `e` whose base set contains `W`, the fibre coordinate
`σ x = (e (f x)).2` of `f` is nonzero off `S`. -/
theorem mapsTo_compl_of_eq_trivialization_snd (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    (hW : W ⊆ e.baseSet) {σ : X → F} (hσ : ∀ x, σ x = (e (f x)).2) : MapsTo σ Sᶜ {0}ᶜ :=
  fun x hx h0 ↦ (e.snd_apply_ne_zero_iff ℝ (hW (hfW x))).2 (hS x hx)
    ((hσ x).symm.trans (mem_singleton_iff.1 h0))

/-- Read in a linear trivialization `e` whose base set contains `W`, the map `f` is its fibre
coordinate `σ x = (e (f x)).2`, as a map of pairs `(X, X ∖ S) ⟶ (F, F ∖ {0})`. -/
theorem thomPairOverMapOfNeZero_comp_thomPairOverIso (e : Trivialization F (π F E))
    [e.IsLinear ℝ] (hW : W ⊆ e.baseSet) (σ : C(X, F)) (hσ : ∀ x, σ x = (e (f x)).2) :
    thomPairOverMapOfNeZero f hfW hS ≫ (e.thomPairOverIso ℝ hW).hom ≫ prodThomPairSnd W F =
      TopPair.ofSubsetMap (TopCat.ofHom σ)
        (mapsTo_compl_of_eq_trivialization_snd f hfW hS e hW hσ) :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ by
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, thomPairOverMapOfNeZero_fst_apply,
      Trivialization.thomPairOverIso_hom_fst_apply, prodThomPairSnd_fst_apply]
    exact (hσ x).symm.trans (TopPair.ofSubsetMap_fst_apply (TopCat.ofHom σ) _ x).symm)

end ThomPairOverMapOfNeZero

section FiberCohomology

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

variable (F E) in
/-- The top-degree cohomology `Hʳ(E_b, E_b ∖ {0}; K, K)`, `r = dim F`, of a fibre pair is a copy of
the coefficient ring `K`, through the preferred trivialization at `b`. -/
def fiberCohomologyEquivSelf [FiniteDimensional ℝ F] (K : Type w) [CommRing K] (b : B) :
    (TopPair.ofSubset (X := TopCat.of (E b)) ({0}ᶜ : Set (E b))).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ F) ≃ₗ[K] K :=
  ((TopPair.singularCohomologyFunctor (ModuleCat.of K K) K (ModuleCat.of K K)
    (finrank ℝ F)).mapIso ((trivializationAt F E b).continuousLinearEquivAt ℝ b
      (mem_baseSet_trivializationAt F E b)).complZeroPairIso.op).toLinearEquiv.symm.trans
    (singularCohomologyComplSingletonFinrankEquivSelf (ModuleCat.of K K)
      (OpenPartialHomeomorph.refl F) (mem_univ (0 : F)))

/-- **A Thom class is nonzero** over a nonempty base, with coefficients in a nontrivial commutative
ring `K`: it restricts on every fibre to a generator of `Hʳ(E_b, E_b ∖ {0}; K, K) ≅ K`, `r = dim F`,
which is not zero. -/
theorem IsThomClass.ne_zero [Nonempty B] {K : Type w} [CommRing K] [Nontrivial K]
    {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ F)}
    (hu : IsThomClass F E u) : u ≠ 0 := by
  have := (isThomClass_iff.1 hu).1
  rintro rfl
  let b : B := Classical.arbitrary B
  have h := (isThomClass_iff.1 hu).2 b
  rw [map_zero, Submodule.span_singleton_eq_bot.2 rfl] at h
  -- The fibre pair cohomology is a copy of `K`, and `⊥ = ⊤` would make it trivial.
  have := (Submodule.subsingleton_iff K).1 (subsingleton_iff_bot_eq_top.1 h)
  exact not_subsingleton K (fiberCohomologyEquivSelf F E K b).surjective.subsingleton

end FiberCohomology

end TauCeti
