/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
public import TauCeti.RepresentationTheory.Smooth.Coinvariants
public import TauCeti.RepresentationTheory.Smooth.CompactInduction.Frobenius
public import TauCeti.RepresentationTheory.Smooth.Induction
public import TauCeti.RepresentationTheory.Smooth.Invariants.Inflation
public import TauCeti.RepresentationTheory.Smooth.Invariants.Representable
public import TauCeti.RepresentationTheory.Smooth.LocallyConstant
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.RepresentationTheory.Maschke
import TauCeti.RepresentationTheory.Smooth.Coinvariants.Exact
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Trivial
import TauCeti.RepresentationTheory.Smooth.Induction.Complement
import TauCeti.RepresentationTheory.Smooth.Invariants.Exact
import TauCeti.RepresentationTheory.Smooth.Res.Exact
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Projective and injective smooth representations

Let `G` be a topological group. This file gives the basic projective objects of the category
`SmoothRep A G` of smooth representations, and shows how projective and injective objects move
between `G` and a subgroup `H` or a quotient group.

* Smooth induction `Ind_H^G` preserves injective objects. If it is exact, for instance if `G` is
  locally profinite and `G ⧸ H` is compact, then restriction to `H` preserves projective objects.
* If `H` is open, then restriction to `H` preserves injective objects and `c-Ind_H^G` preserves
  projective objects.
* For a normal subgroup `N`, the functor of coinvariants `V ↦ V_N` preserves projective objects. If
  it is exact, then inflation from `G ⧸ N` preserves injective objects.
* For an open quotient map `φ : G → Q`, the functor of invariants `V ↦ V^{ker φ}` from smooth
  representations of `G` to those of `Q` preserves injective objects.
* The smooth part of an injective representation is injective among smooth representations.

If the order of a finite group `H` is invertible in `A`, then a smooth representation of `H` is
injective as soon as its underlying module is. Inducing from the trivial subgroup, it follows that
for a compact group `G` and an injective `A`-module `W` the locally constant functions `G → W` are
an injective object.

For an open subgroup `U` of `G` and a commutative ring `A`, the permutation representation
`A[G ⧸ U]` represents the functor of `U`-invariants, so it is projective exactly when taking
`U`-invariants preserves epimorphisms. This holds when `U` is compact of invertible pro-order in
`A` (`TauCeti.HasUnitProOrder A U`), for instance when `U` is pro-`p` and `p` is a unit in `A`.

## Main results

* `TauCeti.SmoothRep.preservesInjectiveObjects_smoothPart`: taking smooth vectors preserves
  injective objects.
* `TauCeti.SmoothRep.preservesInjectiveObjects_indFunctor`: smooth induction preserves injective
  objects.
* `TauCeti.SmoothRep.preservesProjectiveObjects_resFunctor`: restriction to a subgroup preserves
  projective objects if smooth induction preserves epimorphisms.
* `TauCeti.SmoothRep.preservesProjectiveObjects_quotientToCoinvariantsFunctor`: coinvariants
  preserve projective objects.
* `TauCeti.SmoothRep.preservesInjectiveObjects_kerInvariantsFunctor`: invariants under the kernel
  of an open quotient map preserve injective objects.
* `TauCeti.SmoothRep.preservesInjectiveObjects_resFunctor_of_isQuotientMap`,
  `TauCeti.SmoothRep.preservesInjectiveObjects_resFunctor_of_hasUnitProOrder`: inflation along a
  quotient map preserves injective objects if the coinvariants of the kernel preserve monomorphisms,
  for instance if the kernel is a directed union of compact subgroups of invertible pro-order.
* `TauCeti.SmoothRep.preservesInjectiveObjects_resFunctor`: restriction to an open subgroup
  preserves injective objects.
* `TauCeti.SmoothRep.preservesProjectiveObjects_cIndFunctor`: compact induction from an open
  subgroup preserves projective objects.
* `TauCeti.SmoothRep.projective_ofMulAction_quotient_iff`: `A[G ⧸ U]` is projective if and only if
  `V ↦ V^U` preserves epimorphisms.
* `Representation.exists_comp_eq_of_surjective_ofMulAction_quotient`: intertwining maps out of
  `A[G ⧸ U]` lift along surjections of smooth representations when `U` is compact open of invertible
  pro-order in `A`.
* `TauCeti.SmoothRep.projective_ofMulAction_quotient`,
  `TauCeti.SmoothRep.projective_cIndFunctor_trivial`: `A[G ⧸ U] ≅ c-Ind_U^G A` is projective
  when `U` is compact open of invertible pro-order in `A`.
* `TauCeti.SmoothRep.projective_trivial`: the trivial representation on `A` is projective when `G`
  is compact of invertible pro-order in `A`.
* `TauCeti.SmoothRep.injective_of_isUnit_natCard`: a smooth representation of a finite group of
  order invertible in `A` is an injective object if its underlying module is injective.
* `TauCeti.SmoothRep.injective_locallyConstantRep`: the locally constant functions on a compact
  group with values in an injective module are an injective object.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §3.3, Proposition 10(2), p. 17 (exactness of invariants).
* C. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §2.5, Proposition
  (Frobenius reciprocity for compact induction).
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Theorem I.5.1(iii) (compact inductions from open pro-`p` subgroups as
  generators, in the geometric setting).
-/

public section

open CategoryTheory Opposite Representation

universe u v w v'

namespace TauCeti.SmoothRep

variable {G : Type v} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- **The smooth part of an injective representation is injective** in the category of smooth
representations: taking smooth vectors is right adjoint to the inclusion, which preserves
monomorphisms. -/
instance preservesInjectiveObjects_smoothPart (A : Type u) [Ring A] :
    (smoothPart.{w} A G).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (smoothPartAdjunction A G)

section Subgroup

variable {A : Type u} [CommRing A] (H : Subgroup G)

/-- **Smooth induction preserves injective objects**, being right adjoint to restriction, which
preserves monomorphisms. -/
instance preservesInjectiveObjects_indFunctor :
    (indFunctor.{u, v, w} A H).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (resIndAdjunction.{u, v, w} A H)

/-- **Restriction to a subgroup `H` preserves projective objects** if smooth induction from `H`
preserves epimorphisms. For `G` locally profinite and `G ⧸ H` compact, this condition holds by
`TauCeti.SmoothRep.preservesHomology_indFunctor_of_compactSpace`. -/
instance preservesProjectiveObjects_resFunctor
    [(indFunctor.{u, v, w} A H).PreservesEpimorphisms] :
    (resFunctor.{max v w} A
      (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G)).PreservesProjectiveObjects :=
  Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
    (resIndAdjunction.{u, v, w} A H)

end Subgroup

section Quotient

variable {A : Type u} [CommRing A]

/-- **Coinvariants preserve projective objects**: the functor `V ↦ V_N` is left adjoint to inflation
from `G ⧸ N`, which preserves epimorphisms. -/
instance preservesProjectiveObjects_quotientToCoinvariantsFunctor (N : Subgroup G) [N.Normal] :
    (quotientToCoinvariantsFunctor.{w} A N).PreservesProjectiveObjects :=
  Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
    (quotientToCoinvariantsAdjunction.{w} A N)

/-- **Invariants under the kernel preserve injective objects**: for an open quotient map
`φ : G →ₜ* Q`, the functor `V ↦ V^{ker φ}` is right adjoint to inflation, which preserves
monomorphisms. -/
instance preservesInjectiveObjects_kerInvariantsFunctor {Q : Type v'} [Group Q]
    [TopologicalSpace Q] {φ : G →ₜ* Q} (hφ : IsOpenQuotientMap φ) :
    (kerInvariantsFunctor.{w} A φ hφ).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (resKerInvariantsAdjunction A φ hφ)

/-- **Inflation preserves injective objects** if the coinvariants of the kernel preserve
monomorphisms: for a quotient map `φ : G →ₜ* Q`, restriction along `φ` is right adjoint to
`V ↦ V_{ker φ}`. -/
theorem preservesInjectiveObjects_resFunctor_of_isQuotientMap {Q : Type v'} [Group Q]
    [TopologicalSpace Q] (φ : G →ₜ* Q) (hφ : Topology.IsQuotientMap φ)
    [(quotientToCoinvariantsFunctor.{w} A (φ : G →* Q).ker).PreservesMonomorphisms] :
    (resFunctor.{w} A φ).PreservesInjectiveObjects :=
  let e := ContinuousMulEquiv.quotientKerEquivOfSurjective (φ : G →* Q) hφ.isStrictMap hφ.surjective
  -- Up to the isomorphism `e : G ⧸ ker φ ≃ Q`, the map `φ` is the projection `G → G ⧸ ker φ`.
  have h : e.toContinuousMonoidHom.comp (QuotientTopGroup.mk (φ : G →* Q).ker) = φ :=
    ContinuousMonoidHom.ext fun x ↦
      ContinuousMulEquiv.quotientKerEquivOfSurjective_apply_mk (φ : G →* Q) hφ.isStrictMap
        hφ.surjective x
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms <|
    ((quotientToCoinvariantsAdjunction.{w} A (φ : G →* Q).ker).comp
      (resEquiv.{w} A e).symm.toAdjunction).ofNatIsoRight
        (resFunctorCompIso A _ _ ≪≫ resFunctorCongr A h)

/-- **Inflation preserves injective objects** if the kernel of the quotient map `φ` is the union of
a directed family of compact subgroups of invertible pro-order. This holds for the projection of a
parabolic subgroup of a `p`-adic reductive group onto its Levi quotient if `p` is a unit in `A`. -/
theorem preservesInjectiveObjects_resFunctor_of_hasUnitProOrder {Q : Type v'} [Group Q]
    [TopologicalSpace Q] (φ : G →ₜ* Q) (hφ : Topology.IsQuotientMap φ) {ι : Type*}
    {K : ι → Subgroup G} [∀ i, CompactSpace (K i)] (hK : Directed (· ≤ ·) K)
    (hN : (φ : G →* Q).ker = ⨆ i, K i) (hA : ∀ i, HasUnitProOrder A (K i)) :
    (resFunctor.{w} A φ).PreservesInjectiveObjects :=
  have := preservesMonomorphisms_quotientToCoinvariantsFunctor.{w} hK hN hA
  preservesInjectiveObjects_resFunctor_of_isQuotientMap φ hφ

end Quotient

section OpenSubgroup

variable {A : Type u} [Ring A] {H : Subgroup G}

/-- **Restriction to an open subgroup preserves injective objects**, being right adjoint to
compact induction, which preserves monomorphisms. -/
theorem preservesInjectiveObjects_resFunctor (hH : IsOpen (H : Set G)) :
    (resFunctor.{max v w} A
      (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G)).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (cIndResAdjunction.{u, v, w} hH)

/-- **Compact induction from an open subgroup preserves projective objects**, being left adjoint to
restriction, which preserves epimorphisms. -/
theorem preservesProjectiveObjects_cIndFunctor (hH : IsOpen (H : Set G)) :
    (cIndFunctor.{u, v, w} A H).PreservesProjectiveObjects :=
  Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
    (cIndResAdjunction.{u, v, w} hH)

end OpenSubgroup

section Permutation

variable {A : Type u} [CommRing A] (U : OpenSubgroup G)

/-- For an open subgroup `U`, the permutation representation `A[G ⧸ U]` is a projective smooth
representation **if and only if** the functor `V ↦ V^U` preserves epimorphisms. -/
theorem projective_ofMulAction_quotient_iff :
    Projective (SmoothRep.of (ofMulAction A G (G ⧸ (U : Subgroup G)))) ↔
      (invariantsFunctor.{max u v} A (U : Subgroup G)).PreservesEpimorphisms := by
  rw [← Functor.PreservesEpimorphisms.iso_iff (linearCoyonedaObjIsoInvariantsFunctor A U),
    Projective.projective_iff_preservesEpimorphisms_coyoneda_obj]
  -- The type-valued functor of morphisms is `linearCoyoneda` followed by the forgetful functor
  -- (`whiskering_linearCoyoneda`), which preserves and reflects epimorphisms.
  refine ⟨fun h : ((linearCoyoneda A _).obj _ ⋙ forget (ModuleCat A)).PreservesEpimorphisms ↦
    Functor.preservesEpimorphisms_of_preserves_of_reflects _ (forget (ModuleCat A)), fun _ ↦ ?_⟩
  exact inferInstanceAs
    ((linearCoyoneda A _).obj _ ⋙ forget (ModuleCat A)).PreservesEpimorphisms

variable [CompactSpace U]

/-- **Lifting out of a permutation representation at invertible pro-order**: for a compact open
subgroup `U` of invertible pro-order in `A`, an intertwining map from `A[G ⧸ U]` to a quotient of a
smooth representation lifts. The representations may lie in arbitrary universes. -/
theorem _root_.Representation.exists_comp_eq_of_surjective_ofMulAction_quotient
    (hU : HasUnitProOrder A U) {V W : Type*} [AddCommGroup V] [Module A V] [AddCommGroup W]
    [Module A W] {σ : Representation A G V} {τ : Representation A G W} [IsSmooth σ]
    (p : σ.IntertwiningMap τ) (hp : Function.Surjective p)
    (f : (ofMulAction A G (G ⧸ (U : Subgroup G))).IntertwiningMap τ) :
    ∃ g : (ofMulAction A G (G ⧸ (U : Subgroup G))).IntertwiningMap σ, p.comp g = f := by
  -- Instance search does not find this while elaborating the next line.
  have : IsSmooth (σ.comp (U : Subgroup G).subtype) := inferInstance
  obtain ⟨u, hu⟩ := IntertwiningMap.invariantsMap_surjective hU (p.res (U : Subgroup G).subtype)
    (by rwa [IntertwiningMap.coe_res]) (τ.ofMulActionQuotientMapEquiv (U : Subgroup G) f)
  refine ⟨(σ.ofMulActionQuotientMapEquiv (U : Subgroup G)).symm u,
    (τ.ofMulActionQuotientMapEquiv (U : Subgroup G)).injective (Subtype.ext ?_)⟩
  simpa using congrArg Subtype.val hu

/-- **Permutation representations at invertible pro-order are projective**: for a compact open
subgroup `U` of invertible pro-order in `A`, the smooth representation `A[G ⧸ U]` is projective. -/
theorem projective_ofMulAction_quotient (hU : HasUnitProOrder A U) :
    Projective (SmoothRep.of (ofMulAction A G (G ⧸ (U : Subgroup G)))) :=
  (projective_ofMulAction_quotient_iff U).2 <|
    preservesEpimorphisms_invariantsFunctor (U : Subgroup G) hU

/-- For a compact open subgroup `U` of invertible pro-order in `A`, the compact induction
`c-Ind_U^G A` of the trivial representation of `U` on `A` is a projective smooth representation.
It is isomorphic to `A[G ⧸ U]` by `TauCeti.SmoothRep.cIndTrivialIso`. The copy `ULift A` of `A`
places the module in the universe of the smooth representations of `G`. -/
theorem projective_cIndFunctor_trivial (hU : HasUnitProOrder A U) :
    Projective ((cIndFunctor.{u, v, max u v} A (U : Subgroup G)).obj
      (SmoothRep.of (trivial A (U : Subgroup G) (ULift.{v} A)))) :=
  .of_iso (cIndTrivialIso A U).symm (projective_ofMulAction_quotient U hU)

end Permutation

/-- For a compact group `G` of invertible pro-order in `A`, the trivial representation of `G` on `A`
is a projective smooth representation. The copy `ULift A` of `A` places the module in the universe
of the smooth representations of `G`. -/
theorem projective_trivial {A : Type u} [CommRing A] [CompactSpace G] (hG : HasUnitProOrder A G) :
    Projective (SmoothRep.of (trivial A G (ULift.{w} A)) : SmoothRep.{max u w} A G) where
  factors {E X} f e he := by
    obtain ⟨m, hm⟩ := e.hom.hom.invariantsMap_surjective hG ((epi_iff_surjective e).1 he)
      ((invariantsEquivTrivialHom X).symm f)
    refine ⟨invariantsEquivTrivialHom E m, ?_⟩
    rw [invariantsEquivTrivialHom_comp m e ((invariantsEquivTrivialHom X).symm f),
      LinearEquiv.apply_symm_apply]
    rw [← hm, IntertwiningMap.coe_invariantsMap_apply]

section InjectiveModule

variable {A : Type u} [CommRing A]

/-- **Maschke's theorem for smooth representations.** If the order of the finite group `H` is
invertible in `A`, then a smooth representation of `H` whose underlying `A`-module is injective is
an injective object. Over a field, the condition on the module always holds
(`Module.injective_of_isSemisimpleRing`). -/
theorem injective_of_isUnit_natCard {H : Type v} [Group H] [TopologicalSpace H]
    (hH : IsUnit (Nat.card H : A)) (V : SmoothRep.{w} A H) [Module.Injective A V.obj] :
    Injective V where
  factors g f _ := by
    obtain ⟨h, hh⟩ := IntertwiningMap.exists_comp_eq_of_injective hH f.hom.hom
      ((mono_iff_injective f).1 inferInstance) g.hom.hom
    exact ⟨ObjectProperty.homMk (Rep.ofHom h), ObjectProperty.hom_ext _ (Rep.hom_ext hh)⟩

/-- For a compact group `K`, the representation smoothly induced from the trivial representation of
the trivial subgroup on `W` is the representation of `K` on the locally constant functions
`K → W` by translation. The isomorphism sends `f` to `x ↦ f x⁻¹`, since `K` acts on the induced
representation by right translation. -/
private noncomputable def indBotIsoLocallyConstantRep {A : Type u} [Ring A] {K : Type v}
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] (W : Type (max v w))
    [AddCommGroup W] [Module A W] :
    (indFunctor.{u, v, w} A (⊥ : Subgroup K)).obj (of (Representation.trivial A _ W)) ≅
      of (locallyConstantRep A K K W) :=
  let σ : Representation A (⊥ : Subgroup K) W := Representation.trivial A _ W
  let t : (⊤ : Subgroup K) ≃ₜ K := Subgroup.topContinuousMulEquiv.toHomeomorph
  have : CompactSpace (⊤ : Subgroup K) := t.symm.compactSpace
  let e := (σ.smoothVectorsCoindEquivLocallyConstant (by simp)
    Subgroup.isComplement'_bot_top).trans
      (LocallyConstant.congrLeftₗ A (t.trans (Homeomorph.inv K)))
  have he (f : (σ.coind (⊥ : Subgroup K).subtype).smoothVectors.toSubmodule) (x : K) :
      e f x = f.val.val x⁻¹ := by
    simp [e, t]
  mkIso (V := (indFunctor.{u, v, w} A (⊥ : Subgroup K)).obj (of σ)) e fun g ↦
    LinearMap.ext fun f ↦ LocallyConstant.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he, locallyConstantRep_apply,
        smul_eq_mul, mul_inv_rev, inv_inv]
      exact indFunctor_obj_ρ_apply_val_val.{u, v, w} (of σ) g f x⁻¹

/-- **Locally constant functions on a compact group are injective.** The locally constant functions
on a compact group `K` with values in an injective `A`-module, with `K` acting by translation, are
an injective object among smooth representations: they are smoothly induced from the trivial
subgroup. -/
theorem injective_locallyConstantRep {K : Type v} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] (W : Type (max v w)) [AddCommGroup W] [Module A W]
    [Module.Injective A W] :
    Injective (of (locallyConstantRep A K K W) : SmoothRep.{max v w} A K) :=
  have : Injective (of (Representation.trivial A (⊥ : Subgroup K) W) :
      SmoothRep.{max v w} A (⊥ : Subgroup K)) :=
    injective_of_isUnit_natCard (by simp) _
  Injective.of_iso (indBotIsoLocallyConstantRep W) ((indFunctor A _).injective_obj _)

end InjectiveModule

end TauCeti.SmoothRep
