/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.DoubleAlong
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The transition between the two sheet trivializations on a doubled bundle

A trivialization of a complex core gives a trivialization on the first sheet of its double
and a conjugate trivialization on the second sheet. The two pullbacks to the seam are identified
by the equality of the seam inclusions into the double. In the original seam coordinates that
identification is the identity, so the first-to-second transition has matrix
`star(A) ∘ A⁻¹`, where `A` is the fibre map of the original trivialization and `star` denotes
coordinatewise complex conjugation. This transition is a continuous automorphism of the
trivial core over the seam.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix C.3, the doubled bundle.
-/

public noncomputable section

open Bundle CategoryTheory Set WithConv

namespace TauCeti.FiniteRankBundleCore

variable {X : Type*} [TopologicalSpace X] {A : Set X} {n : ℕ}
  {C : FiniteRankBundleCore ℂ X} (hC : C.IsRealAlong A) (e : C ≅ trivial ℂ X n)

/-- The actual first-sheet restriction of the doubled bundle, trivialized by the given
trivialization of the original core. -/
def doubleAlongInlTrivialIso :
    (C.doubleAlong hC).pullback (DoubleAlong.inl A) ≅ trivial ℂ X n :=
  C.doubleAlongInlIso hC ≪≫ e

/-- The actual second-sheet restriction of the doubled bundle, trivialized by conjugating the
given trivialization of the original core. -/
def doubleAlongInrTrivialIso :
    (C.doubleAlong hC).pullback (DoubleAlong.inr A) ≅ trivial ℂ X n :=
  (C.doubleAlongInrIso hC ≪≫ (conjugate X).mapIso e) ≪≫
    CoordinateFunctor.conjugate.mapCoreTrivialIso X n

@[simp]
theorem fiberMap_doubleAlongInlTrivialIso_hom (x : X) :
    (doubleAlongInlTrivialIso hC e).hom.fiberMap x = e.hom.fiberMap x := by
  rw [doubleAlongInlTrivialIso, Iso.trans_hom, fiberMap_comp, fiberMap_doubleAlongInlIso_hom]
  -- The first-sheet and pulled-back fibres both have coordinates `Fin C.rank → ℂ`.
  exact ContinuousLinearMap.comp_id _

@[simp]
theorem fiberMap_doubleAlongInlTrivialIso_inv (x : X) :
    (doubleAlongInlTrivialIso hC e).inv.fiberMap x = e.inv.fiberMap x := by
  rw [doubleAlongInlTrivialIso, Iso.trans_inv, fiberMap_comp, fiberMap_doubleAlongInlIso_inv]
  -- The inverse first-sheet comparison is the identity on the same fixed fibre.
  exact ContinuousLinearMap.id_comp _

@[simp]
theorem fiberMap_doubleAlongInrTrivialIso_hom (x : X) :
    (doubleAlongInrTrivialIso hC e).hom.fiberMap x =
      (star (toConv (e.hom.fiberMap x))).ofConv := by
  -- The conjugate, its trivial model, and the pulled-back double have the same
  -- coordinate ranks by `rank_conjugate_obj`, `rank_pullback`, and `rank_doubleAlong`.
  erw [doubleAlongInrTrivialIso, Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom,
    fiberMap_comp, fiberMap_comp]
  apply ContinuousLinearMap.ext
  intro u
  erw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    fiberMap_doubleAlongInrIso_hom, fiberMap_conjugate_map,
    CoordinateFunctor.fiberMap_mapCoreTrivialIso_hom]
  -- The two identity fibre maps now evaluate to their inputs.
  rfl

@[simp]
theorem fiberMap_doubleAlongInrTrivialIso_inv (x : X) :
    (doubleAlongInrTrivialIso hC e).inv.fiberMap x =
      (star (toConv (e.inv.fiberMap x))).ofConv := by
  -- The conjugate, its trivial model, and the pulled-back double have the same
  -- coordinate ranks by `rank_conjugate_obj`, `rank_pullback`, and `rank_doubleAlong`.
  erw [doubleAlongInrTrivialIso, Iso.trans_inv, Iso.trans_inv, Functor.mapIso_inv,
    fiberMap_comp, fiberMap_comp]
  apply ContinuousLinearMap.ext
  intro u
  erw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    fiberMap_doubleAlongInrIso_inv, fiberMap_conjugate_map,
    CoordinateFunctor.fiberMap_mapCoreTrivialIso_inv]
  -- The two identity fibre maps now evaluate to their inputs.
  rfl

private theorem doubleAlong_pullback_inl_seam_eq_inr :
    ((C.doubleAlong hC).pullback (DoubleAlong.inl A)).pullback (ContinuousMap.subtypeVal A) =
      ((C.doubleAlong hC).pullback (DoubleAlong.inr A)).pullback (ContinuousMap.subtypeVal A) := by
  rw [pullback_comp, pullback_comp]
  congr 1
  ext x
  exact (DoubleAlong.inl_eq_inr_iff A).2 ⟨rfl, x.property⟩

private theorem fiberMap_doubleAlong_seam_compare_apply (x : A) (u : Fin C.rank → ℂ) :
    (eqToHom (doubleAlong_pullback_inl_seam_eq_inr hC)).fiberMap x u = u := by
  funext i
  exact fiberMap_eqToHom_apply (doubleAlong_pullback_inl_seam_eq_inr hC) x u i

private theorem fiberMap_doubleAlong_seam_compare_inv_apply (x : A) (u : Fin C.rank → ℂ) :
    (eqToHom (doubleAlong_pullback_inl_seam_eq_inr hC).symm).fiberMap x u = u := by
  funext i
  exact fiberMap_eqToHom_apply (doubleAlong_pullback_inl_seam_eq_inr hC).symm x u i

/-- Transition from the first-sheet trivialization to the second-sheet trivialization on the
actual seam. The middle isomorphism compares pullbacks of the same doubled core by the equal
seam inclusions into the double. -/
def doubleAlongSeamTransition : trivial ℂ A n ≅ trivial ℂ A n :=
  ((pullbackFunctor (ContinuousMap.subtypeVal A)).mapIso (doubleAlongInlTrivialIso hC e)).symm ≪≫
    (eqToIso (doubleAlong_pullback_inl_seam_eq_inr hC) ≪≫
      (pullbackFunctor (ContinuousMap.subtypeVal A)).mapIso (doubleAlongInrTrivialIso hC e))

/-- The actual first-to-second seam transition sends `u` to the conjugate of the original
trivialization applied to `A⁻¹u`, where `A` is its fibre map at the seam point. -/
@[simp]
theorem fiberMap_doubleAlongSeamTransition_hom_apply (x : A) (u : Fin n → ℂ) :
    (doubleAlongSeamTransition hC e).hom.fiberMap x u =
      (star (toConv (e.hom.fiberMap x.val))).ofConv (e.inv.fiberMap x.val u) := by
  erw [doubleAlongSeamTransition, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Functor.mapIso_inv, eqToIso.hom, fiberMap_comp, fiberMap_comp,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    fiberMap_pullbackMap, fiberMap_pullbackMap, fiberMap_doubleAlong_seam_compare_apply,
    fiberMap_doubleAlongInlTrivialIso_inv, fiberMap_doubleAlongInrTrivialIso_hom]
  rfl -- The bundled seam inclusion `ContinuousMap.subtypeVal` is `Subtype.val`.

/-- The second-to-first seam transition uses the conjugate of the inverse trivialization
followed by the original trivialization. -/
@[simp]
theorem fiberMap_doubleAlongSeamTransition_inv_apply (x : A) (u : Fin n → ℂ) :
    (doubleAlongSeamTransition hC e).inv.fiberMap x u =
      e.hom.fiberMap x.val ((star (toConv (e.inv.fiberMap x.val))).ofConv u) := by
  erw [doubleAlongSeamTransition, Iso.trans_inv, Iso.trans_inv, Iso.symm_inv,
    Functor.mapIso_inv, Functor.mapIso_hom, eqToIso.inv, fiberMap_comp, fiberMap_comp,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    fiberMap_pullbackMap, fiberMap_pullbackMap, fiberMap_doubleAlong_seam_compare_inv_apply,
    fiberMap_doubleAlongInrTrivialIso_inv, fiberMap_doubleAlongInlTrivialIso_hom]
  rfl -- The bundled seam inclusion `ContinuousMap.subtypeVal` is `Subtype.val`.

/-- The fibre maps of the actual seam transition are continuous as complex linear operators
on the fixed trivial fibre. -/
theorem continuous_fiberMap_doubleAlongSeamTransition :
    Continuous (fun x : A ↦ (doubleAlongSeamTransition hC e).hom.fiberMap x) :=
  continuous_fiberMap_trivial_trivial (doubleAlongSeamTransition hC e).hom

/-- In particular, the complex determinant is continuous on the actual seam. -/
theorem continuous_det_doubleAlongSeamTransition :
    Continuous (fun x : A ↦ ((doubleAlongSeamTransition hC e).hom.fiberMap x).det) :=
  ContinuousLinearMap.continuous_det.comp (continuous_fiberMap_doubleAlongSeamTransition hC e)

/-- The seam determinant is nowhere zero because the actual transition is a bundle isomorphism. -/
theorem det_doubleAlongSeamTransition_ne_zero (x : A) :
    ((doubleAlongSeamTransition hC e).hom.fiberMap x).det ≠ 0 :=
  det_fiberMap_hom_ne_zero (doubleAlongSeamTransition hC e) x

end TauCeti.FiniteRankBundleCore
