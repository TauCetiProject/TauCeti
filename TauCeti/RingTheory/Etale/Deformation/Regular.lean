/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Reduction
public import TauCeti.RingTheory.Etale.Deformation.Completion
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Quotient
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.AdicCompletion.Regular.Reduction

/-!
# Completed étale lifts along a regular principal ideal

Let `f` be an element of a commutative ring `B`, let `D` be an étale `B/f`-algebra, and let `Ê` be
the `(f)`-adic completion of an étale lift `E` of `D` (`TauCeti.EtaleDeformation.completion`), with
its marking `(B ⧸ (f)) ⊗[B] Ê ≃ D`.

If `f` is a nonzerodivisor then it acts injectively on the flat algebra `E`, hence on `Ê`. So `Ê` is
derived `(f)`-complete and its derived reduction `Ê ⊗^L_B B/f` is `D` in degree zero, through the
marking. These properties characterise `Ê`: a commutative `B`-algebra `C` which is derived
`(f)`-complete, on which `f` acts injectively, and which has a marking `(B ⧸ (f)) ⊗[B] C ≃ D`, is
isomorphic to `Ê` by a unique `B`-algebra isomorphism compatible with the markings.

Injectivity of `f` on `C` says that the derived reduction of `C`, and not only the ordinary one, is
`D`. It cannot be dropped: for `B = ℤ`, `f = 2` and `D = 𝔽₂` the completed lift is `ℤ₂`, while
`𝔽₂` is `2`-adically complete with the same ordinary reduction.

For an ordinarily `(f)`-adically complete target `C` on which `f` acts injectively, the unique
marked isomorphism exists even without regularity on `B`. Its underlying map is the lift of the
inverse marking under `TauCeti.EtaleDeformation.completionHomEquiv`. When `f` is regular on `B`,
`TauCeti.EtaleDeformation.existsUnique_completion_algEquiv_iff` shows that completeness and
injectivity on `C` are also necessary.

## Main definitions

* `TauCeti.EtaleDeformation.completionEquiv`: the isomorphism `Ê ≃ C` compatible with the markings.
* `TauCeti.EtaleDeformation.completionReduction`: the reduction map `Ê → D` as a `B`-linear map.
* `TauCeti.EtaleDeformation.derivedReductionCompletionIso`: the isomorphism `Ê ⊗^L_B B/f ≅ D`.

## Main results

* `TauCeti.EtaleDeformation.isSMulRegular_completion`: `f` acts injectively on `Ê`.
* `TauCeti.EtaleDeformation.reduceEquiv_completionEquiv` and
  `TauCeti.EtaleDeformation.completionEquiv_unique`: `completionEquiv` is the unique isomorphism
  compatible with the markings.
* `TauCeti.EtaleDeformation.unit_app_comp_derivedReductionCompletionIso`: the unit
  `Ê ⟶ Ê ⊗^L_B B/f` is the reduction map `Ê → D`.
* `TauCeti.EtaleDeformation.existsUnique_completion_algEquiv_of_derivedComplete`: the same
  statement with the hypotheses on `C` expressed in `D(B)`.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782, Theorem 2.9 and its
  proof.
-/

public section

noncomputable section

open CategoryTheory Limits DerivedCategory TauCeti.DerivedDeRham
open scoped TensorProduct nonZeroDivisors

universe w w' u

namespace TauCeti.EtaleDeformation

section Algebra

variable {B : Type*} [CommRing B] {f : B} {D : Type*} [CommRing D]
  [Algebra (B ⧸ Ideal.span {f}) D] (L : EtaleDeformation (Ideal.span {f}) D)

/-- A nonzerodivisor `f` of `B` acts injectively on the `(f)`-adic completion of an étale lift. -/
theorem isSMulRegular_completion (hf : f ∈ B⁰) : IsSMulRegular L.completion f := by
  have hE : IsSMulRegular L.carrier (algebraMap B L.carrier f) :=
    (isSMulRegular_algebraMap_iff L.carrier).2 (Module.Flat.isSMulRegular_of_nonZeroDivisors hf)
  have h := hE.adicCompletion
  rw [← Set.image_singleton, ← Ideal.map_span] at h
  exact (isSMulRegular_algebraMap_iff L.carrier).1 h

variable {C : Type*} [CommRing C] [Algebra B C]

/-- The completed étale lift is derived `(f)`-complete. -/
theorem isDerivedComplete_completion : IsDerivedComplete (Ideal.span {f}) L.completion :=
  have := L.isAdicComplete_completion (Submodule.fg_span_singleton f)
  isDerivedComplete_map_iff.1
    (IsDerivedComplete.of_isAdicComplete (I := (Ideal.span {f}).map (algebraMap B L.completion))
      (M := L.completion))

section Complete

variable [IsAdicComplete ((Ideal.span {f}).map (algebraMap B C)) C]

/-- A map of special fibres is bijective exactly when its lift is bijective, provided
`f` acts injectively on the complete target. -/
theorem bijective_completionHomEquiv_symm_iff (hC : IsSMulRegular C f)
    (φ : D →ₐ[B ⧸ Ideal.span {f}] (B ⧸ Ideal.span {f}) ⊗[B] C) :
    Function.Bijective ((L.completionHomEquiv (Submodule.fg_span_singleton f) C).symm φ) ↔
      Function.Bijective φ := by
  have hI : (Ideal.span {f}).FG := Submodule.fg_span_singleton f
  let g := (L.completionHomEquiv hI C).symm φ
  have hL := (IsAdicComplete.map_algebraMap_iff _ _).mp (L.isAdicComplete_completion hI)
  have hT := (IsAdicComplete.map_algebraMap_iff (S := C) (Ideal.span {f}) C).mp inferInstance
  rw [← AlgHom.coe_toLinearMap g, hC.bijective_iff_bijective_lTensor_quotient]
  have h : ⇑(g.toLinearMap.lTensor (B ⧸ Ideal.span {f})) =
      φ ∘ L.completionMarking hI := by
    rw [← LinearMap.baseChange_eq_lTensor,
      ← AlgHom.coe_tensorProduct_map_id (S := B ⧸ Ideal.span {f})]
    funext x
    simpa only [AlgEquiv.symm_apply_apply, Function.comp_apply] using
      L.lTensor_completionHomEquiv_symm_apply hI φ (L.completionMarking hI x)
  rw [h]
  exact (L.completionMarking hI).bijective.of_comp_iff φ

end Complete

variable (hC : IsDerivedComplete (Ideal.span {f}) C) (hfC : IsSMulRegular C f)
  (ε : (B ⧸ Ideal.span {f}) ⊗[B] C ≃ₐ[B ⧸ Ideal.span {f}] D)

include hC hfC in
private theorem isAdicComplete_map :
    IsAdicComplete ((Ideal.span {f}).map (algebraMap B C)) C :=
  (IsAdicComplete.map_algebraMap_iff _ _).2 (hC.isAdicComplete_span_singleton_of_isSMulRegular hfC)

/-- The map `Ê → C` lifting the comparison `D ≃ (B ⧸ (f)) ⊗[B] C` of the markings. -/
private def completionLift : L.completion →ₐ[B] C :=
  haveI := isAdicComplete_map hC hfC
  (L.completionHomEquiv (Submodule.fg_span_singleton f) C).symm ε.symm.toAlgHom

private theorem reduceMap_eq_id_iff (hI : (Ideal.span {f}).FG) {h : L.completion →ₐ[B] C} :
    (L.completionMarking hI).reduceMap ε h = AlgHom.id _ D ↔
      h = L.completionLift hC hfC ε := by
  have := isAdicComplete_map hC hfC
  have hε : AlgEquiv.refl.trans ε = ε := AlgEquiv.ext fun _ ↦ rfl
  rw [completionLift, Equiv.eq_symm_apply, L.completionHomEquiv_apply hI]
  nth_rw 1 [← hε]
  rw [AlgEquiv.reduceMap_trans_right]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← AlgHom.comp_id (AlgEquiv.toAlgHom ε.symm), ← h, ← AlgHom.comp_assoc,
      AlgEquiv.symm_comp, AlgHom.id_comp]
  · rw [h, AlgEquiv.comp_symm]

private theorem bijective_completionLift : Function.Bijective (L.completionLift hC hfC ε) := by
  have := isAdicComplete_map hC hfC
  rw [completionLift, L.bijective_completionHomEquiv_symm_iff hfC, AlgEquiv.coe_toAlgHom]
  exact ε.symm.bijective

/-- **Completed étale lifts are determined by their reduction.** Let `C` be a commutative
`B`-algebra which is derived `(f)`-complete and on which `f` acts injectively, with a marking
`ε : (B ⧸ (f)) ⊗[B] C ≃ D`. This is the isomorphism from the completed étale lift of `D` to `C`
compatible with the markings (`TauCeti.EtaleDeformation.reduceEquiv_completionEquiv`,
`TauCeti.EtaleDeformation.completionEquiv_unique`). -/
def completionEquiv : L.completion ≃ₐ[B] C :=
  AlgEquiv.ofBijective (L.completionLift hC hfC ε) (L.bijective_completionLift hC hfC ε)

/-- The reduction of `completionEquiv`, transported along the markings, is the identity of `D`. -/
@[simp]
theorem reduceEquiv_completionEquiv :
    (L.completionMarking (Submodule.fg_span_singleton f)).reduceEquiv ε
      (L.completionEquiv hC hfC ε) = AlgEquiv.refl := by
  refine AlgEquiv.ext fun x ↦ ?_
  rw [AlgEquiv.reduceEquiv_apply, ← AlgEquiv.reduceMap_apply]
  exact congr($((L.reduceMap_eq_id_iff hC hfC ε (Submodule.fg_span_singleton f)).2
    (AlgHom.ext fun _ ↦ rfl : (L.completionEquiv hC hfC ε : L.completion →ₐ[B] C) = _)) x)

/-- `completionEquiv` is compatible with the markings, on elements. -/
@[simp]
theorem marking_tmul_completionEquiv (b : B ⧸ Ideal.span {f}) (x : L.completion) :
    ε (b ⊗ₜ L.completionEquiv hC hfC ε x) =
      L.completionMarking (Submodule.fg_span_singleton f) (b ⊗ₜ x) := by
  have h := congr($(L.reduceEquiv_completionEquiv hC hfC ε)
    (L.completionMarking (Submodule.fg_span_singleton f) (b ⊗ₜ x)))
  rwa [AlgEquiv.reduceEquiv_apply, AlgEquiv.symm_apply_apply,
    Algebra.TensorProduct.map_tmul] at h

/-- A `B`-algebra map `Ê → C` compatible with the markings is `completionEquiv`. -/
theorem completionEquiv_unique (h : L.completion →ₐ[B] C)
    (hh : (L.completionMarking (Submodule.fg_span_singleton f)).reduceMap ε h = AlgHom.id _ D) :
    h = L.completionEquiv hC hfC ε :=
  ((L.reduceMap_eq_id_iff hC hfC ε (Submodule.fg_span_singleton f)).1 hh).trans
    (AlgHom.ext fun _ ↦ rfl)

include hC hfC in
/-- A derived `(f)`-complete algebra on which `f` acts injectively admits a unique isomorphism
from the completed étale lift respecting the markings. -/
theorem existsUnique_completion_algEquiv_of_isDerivedComplete :
    ∃! e : L.completion ≃ₐ[B] C,
      (L.completionMarking (Submodule.fg_span_singleton f)).reduceEquiv ε e = AlgEquiv.refl := by
  refine ⟨L.completionEquiv hC hfC ε, L.reduceEquiv_completionEquiv hC hfC ε, fun e he ↦ ?_⟩
  refine AlgEquiv.coe_toAlgHom_injective (L.completionEquiv_unique hC hfC ε e ?_)
  rw [← AlgEquiv.toAlgHom_reduceEquiv, he, AlgEquiv.refl_toAlgHom]

section Complete

variable [IsAdicComplete ((Ideal.span {f}).map (algebraMap B C)) C]

-- Keep both lift formulas as explicit rewrites so that simp can cancel the equivalence
-- with its inverse on elements and in compositions of algebra maps.
-- Give the finiteness proof type `Ideal.FG` so that `tmul_completionHomEquiv_symm_apply`
-- matches the lift under the simplifier's transparency settings.
/-- The underlying map of the comparison is the unique lift of the inverse marking. -/
theorem toAlgHom_completionEquiv (hC : IsSMulRegular C f)
    (ε : (B ⧸ Ideal.span {f}) ⊗[B] C ≃ₐ[B ⧸ Ideal.span {f}] D) :
    (L.completionEquiv ((isDerivedComplete_map_iff (S := C)).mp
      IsDerivedComplete.of_isAdicComplete) hC ε : L.completion →ₐ[B] C) =
      (L.completionHomEquiv (show (Ideal.span {f}).FG from
        Submodule.fg_span_singleton f) C).symm ε.symm.toAlgHom := by
  symm
  apply L.completionEquiv_unique
  ext d
  rw [AlgEquiv.reduceMap_apply, L.lTensor_completionHomEquiv_symm_apply
    (Submodule.fg_span_singleton f) ε.symm.toAlgHom, AlgEquiv.coe_toAlgHom,
    AlgEquiv.apply_symm_apply, AlgHom.id_apply]

/-- On elements the comparison acts by the lift of the inverse marking. -/
theorem completionEquiv_apply (hC : IsSMulRegular C f)
    (ε : (B ⧸ Ideal.span {f}) ⊗[B] C ≃ₐ[B ⧸ Ideal.span {f}] D) (x : L.completion) :
    L.completionEquiv ((isDerivedComplete_map_iff (S := C)).mp
      IsDerivedComplete.of_isAdicComplete) hC ε x =
      (L.completionHomEquiv (show (Ideal.span {f}).FG from
        Submodule.fg_span_singleton f) C).symm ε.symm.toAlgHom x :=
  DFunLike.congr_fun (L.toAlgHom_completionEquiv hC ε) x

/-- If `C` is `(f)`-adically complete and `f` acts injectively on `C`, then for every marking
`ε : (B ⧸ (f)) ⊗[B] C ≃ D` there is a unique `B`-algebra isomorphism from the completed étale
lift of `D` to `C` compatible with the markings. No regularity of `f` on `B` is needed. -/
theorem existsUnique_completion_algEquiv (hC : IsSMulRegular C f)
    (ε : (B ⧸ Ideal.span {f}) ⊗[B] C ≃ₐ[B ⧸ Ideal.span {f}] D) :
    ∃! e : L.completion ≃ₐ[B] C,
      (L.completionMarking (Submodule.fg_span_singleton f)).reduceEquiv ε e = AlgEquiv.refl :=
  L.existsUnique_completion_algEquiv_of_isDerivedComplete
    ((isDerivedComplete_map_iff (S := C)).mp IsDerivedComplete.of_isAdicComplete) hC ε

end Complete

/-- For a regular parameter on the base, a marked algebra is uniquely isomorphic to the
completed étale lift over its marking precisely when it is complete and the parameter
acts injectively. -/
theorem existsUnique_completion_algEquiv_iff (hf : f ∈ B⁰)
    (ε : (B ⧸ Ideal.span {f}) ⊗[B] C ≃ₐ[B ⧸ Ideal.span {f}] D) :
    (∃! e : L.completion ≃ₐ[B] C,
      (L.completionMarking (Submodule.fg_span_singleton f)).reduceEquiv ε e = AlgEquiv.refl) ↔
      IsAdicComplete ((Ideal.span {f}).map (algebraMap B C)) C ∧ IsSMulRegular C f := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hC⟩ ↦ L.existsUnique_completion_algEquiv hC ε⟩
  obtain ⟨e, -, -⟩ := h
  have hL := (IsAdicComplete.map_algebraMap_iff _ _).mp
    (L.isAdicComplete_completion (Submodule.fg_span_singleton f))
  exact ⟨(IsAdicComplete.map_algebraMap_iff _ _).mpr
    (IsAdicComplete.of_linearEquiv e.toLinearEquiv),
    (e.toLinearEquiv.isSMulRegular_congr f).mp (L.isSMulRegular_completion hf)⟩

end Algebra

/-! ### The derived reduction of the completed lift -/

section Derived

variable {B : Type u} [CommRing B] {f : B} {D : Type u} [CommRing D]
  [Algebra (B ⧸ Ideal.span {f}) D] (L : EtaleDeformation.{u, u, u} (Ideal.span {f}) D)

/-- The marking of the completed lift, as an isomorphism from its extension of scalars to `D`. -/
private def extendScalarsCompletionIso :
    (ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {f}))).obj
      (ModuleCat.of B L.completion) ≅ ModuleCat.of (B ⧸ Ideal.span {f}) D :=
  ModuleCat.extendScalarsAlgebraMapIso (S := B ⧸ Ideal.span {f}) (ModuleCat.of B L.completion) ≪≫
    (L.completionMarking (Submodule.fg_span_singleton f)).toLinearEquiv.toModuleIso

/-- The reduction map `Ê → D`, `x ↦ ε̂ (1 ⊗ x)`, for the marking `ε̂` of the completed lift `Ê`, as
a `B`-linear map. -/
def completionReduction : ModuleCat.of B L.completion ⟶
    (ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {f}))).obj
      (ModuleCat.of (B ⧸ Ideal.span {f}) D) :=
  (ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk (Ideal.span {f}))).unit.app _ ≫
    (ModuleCat.restrictScalars _).map L.extendScalarsCompletionIso.hom

/-- On elements, the reduction map `Ê → D` is `x ↦ ε̂ (1 ⊗ x)`. -/
@[simp]
theorem completionReduction_apply (x : L.completion) :
    L.completionReduction.hom x = L.completionMarking (Submodule.fg_span_singleton f) (1 ⊗ₜ x) := by
  refine (congrArg (L.extendScalarsCompletionIso.hom)
    (ModuleCat.extendRestrictScalarsAdj_unit_app_apply _ _ x)).trans ?_
  exact congrArg (L.completionMarking (Submodule.fg_span_singleton f))
    (ModuleCat.extendScalarsAlgebraMapIso_hom_tmul (S := B ⧸ Ideal.span {f})
      (ModuleCat.of B L.completion) 1 x)

variable [HasDerivedCategory.{w} (ModuleCat.{u} B)]

/-- The completed étale lift, placed in degree zero of `D(B)`, is derived `(f)`-complete. -/
theorem derivedComplete_completion :
    derivedComplete (Ideal.span {f}) ((singleFunctor _ 0).obj (ModuleCat.of B L.completion)) :=
  derivedComplete_singleFunctor_iff.2 L.isDerivedComplete_completion

variable [HasDerivedCategory.{w'} (ModuleCat.{u} (B ⧸ Ideal.span {f}))]

/-- **The derived reduction of the completed étale lift.** For a nonzerodivisor `f`, the derived
reduction `Ê ⊗^L_B B/f` of the completed étale lift of `D` is `D` in degree zero. The isomorphism is
given by the marking of `Ê`
(`TauCeti.EtaleDeformation.unit_app_comp_derivedReductionCompletionIso`). -/
def derivedReductionCompletionIso (hf : f ∈ B⁰) :
    (derivedReduction.{w, w'} (Ideal.span {f})).obj
      ((singleFunctor _ 0).obj (ModuleCat.of B L.completion)) ≅
        (singleFunctor _ 0).obj (ModuleCat.of (B ⧸ Ideal.span {f}) D) :=
  haveI := isIso_derivedExtendScalarsCounit_app_single.{w, w'} hf
    (N := ModuleCat.of B L.completion) (L.isSMulRegular_completion hf)
  RingHom.derivedExtendScalarsSingleIso.{u, w, w'} _ _ 0 ≪≫
    (singleFunctor _ 0).mapIso L.extendScalarsCompletionIso

/-- Under `derivedReductionCompletionIso`, the unit `Ê ⟶ Ê ⊗^L_B B/f` is the reduction map `Ê → D`,
`x ↦ ε̂ (1 ⊗ x)`, for the marking `ε̂` of `Ê`. -/
@[reassoc (attr := simp)]
theorem unit_app_comp_derivedReductionCompletionIso (hf : f ∈ B⁰) :
    (derivedExtendScalarsAdj.{u, w, w'} (Ideal.Quotient.mk (Ideal.span {f}))).unit.app
        ((singleFunctor _ 0).obj (ModuleCat.of B L.completion)) ≫
      (ModuleCat.restrictScalars.{u} (Ideal.Quotient.mk (Ideal.span {f}))).mapDerivedCategory.map
        (L.derivedReductionCompletionIso.{w, w'} hf).hom =
    (singleFunctor _ 0).map L.completionReduction ≫
      ((ModuleCat.restrictScalars.{u}
        (Ideal.Quotient.mk (Ideal.span {f}))).mapDerivedCategorySingleFunctor 0).inv.app _ := by
  have := isIso_derivedExtendScalarsCounit_app_single.{w, w'} hf
    (N := ModuleCat.of B L.completion) (L.isSMulRegular_completion hf)
  have hn := ((ModuleCat.restrictScalars.{u}
    (Ideal.Quotient.mk (Ideal.span {f}))).mapDerivedCategorySingleFunctor 0).inv.naturality
      L.extendScalarsCompletionIso.hom
  dsimp only [Functor.comp_map] at hn
  rw [derivedReductionCompletionIso, Iso.trans_hom, Functor.map_comp,
    RingHom.derivedExtendScalarsSingleIso_hom,
    RingHom.derivedExtendScalarsAdj_unit_app_comp_derivedExtendScalarsSingleHom_app_assoc,
    Functor.mapIso_hom, ← hn, ← Functor.map_comp_assoc, completionReduction]

/-- **Uniqueness of the completed étale lift, in terms of derived reductions.** Let `f` be a
nonzerodivisor of `B` and `C` a commutative `B`-algebra which, placed in degree zero of `D(B)`, is
derived `(f)`-complete and has a derived reduction without cohomology in degree `-1`. For every
marking `ε : (B ⧸ (f)) ⊗[B] C ≃ D` there is a unique `B`-algebra isomorphism from the completed
étale lift of `D` to `C` compatible with the markings. -/
theorem existsUnique_completion_algEquiv_of_derivedComplete (hf : f ∈ B⁰) {C : Type u} [CommRing C]
    [Algebra B C]
    (hC : derivedComplete (Ideal.span {f}) ((singleFunctor _ 0).obj (ModuleCat.of B C)))
    (h : IsZero ((homologyFunctor (ModuleCat.{u} (B ⧸ Ideal.span {f})) (-1)).obj
      ((derivedReduction.{w, w'} (Ideal.span {f})).obj
        ((singleFunctor _ 0).obj (ModuleCat.of B C)))))
    (ε : (B ⧸ Ideal.span {f}) ⊗[B] C ≃ₐ[B ⧸ Ideal.span {f}] D) :
    ∃! e : L.completion ≃ₐ[B] C,
      (L.completionMarking (Submodule.fg_span_singleton f)).reduceEquiv ε e = AlgEquiv.refl := by
  have hC' := derivedComplete_singleFunctor_iff.1 hC
  have hfC := (isZero_homology_neg_one_derivedReduction_single_iff.{w, w'} hf).1 h
  exact L.existsUnique_completion_algEquiv_of_isDerivedComplete hC' hfC ε

end Derived

end TauCeti.EtaleDeformation
