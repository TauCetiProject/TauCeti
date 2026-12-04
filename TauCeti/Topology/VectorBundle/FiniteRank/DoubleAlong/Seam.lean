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
`star(T) ∘ T⁻¹`, where `T` is the fibre map of the original trivialization and `star` denotes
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
  C.doubleAlongInrIso hC ≪≫ (conjugate X).mapIso e ≪≫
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
  rw [doubleAlongInrTrivialIso, Iso.trans_hom, fiberMap_comp, fiberMap_doubleAlongInrIso_hom]
  -- `erw`: `CoordinateFunctor.conjugate.mapCoreTrivialIso X n` has target rank
  -- `CoordinateFunctor.conjugate.rank n`, which is `n` only up to unfolding (`rank_conjugate`).
  erw [Iso.trans_hom, fiberMap_comp, CoordinateFunctor.fiberMap_mapCoreTrivialIso_hom]
  rw [Functor.mapIso_hom, fiberMap_conjugate_map]
  -- The two identities act on the coordinates of the pulled-back double and of the conjugate,
  -- whose ranks are `C.rank` by `rfl` (`rank_pullback`, `rank_doubleAlong`,
  -- `rank_conjugate_obj`), so `id_comp` and `comp_id` are applied up to that unfolding.
  exact (ContinuousLinearMap.id_comp _).trans (ContinuousLinearMap.comp_id _)

@[simp]
theorem fiberMap_doubleAlongInrTrivialIso_inv (x : X) :
    (doubleAlongInrTrivialIso hC e).inv.fiberMap x =
      (star (toConv (e.inv.fiberMap x))).ofConv := by
  rw [doubleAlongInrTrivialIso, Iso.trans_inv, fiberMap_comp, fiberMap_doubleAlongInrIso_inv]
  -- `erw`: `CoordinateFunctor.conjugate.mapCoreTrivialIso X n` has target rank
  -- `CoordinateFunctor.conjugate.rank n`, which is `n` only up to unfolding (`rank_conjugate`).
  erw [Iso.trans_inv, fiberMap_comp, CoordinateFunctor.fiberMap_mapCoreTrivialIso_inv]
  rw [Functor.mapIso_inv, fiberMap_conjugate_map]
  -- As above, the identities are cancelled up to the `rfl` rank equalities.
  exact (ContinuousLinearMap.id_comp _).trans (ContinuousLinearMap.comp_id _)

/-- Transition from the first-sheet trivialization to the second-sheet trivialization on the
actual seam. The middle isomorphism compares pullbacks of the same doubled core by the equal
seam inclusions into the double (`pullback_inl_subtypeVal_eq_inr`). -/
def doubleAlongSeamTransition : trivial ℂ A n ≅ trivial ℂ A n :=
  (pullbackTrivialIso (ContinuousMap.subtypeVal A) n).symm ≪≫
    ((pullbackFunctor (ContinuousMap.subtypeVal A)).mapIso (doubleAlongInlTrivialIso hC e)).symm ≪≫
    eqToIso (pullback_inl_subtypeVal_eq_inr (C.doubleAlong hC)) ≪≫
    (pullbackFunctor (ContinuousMap.subtypeVal A)).mapIso (doubleAlongInrTrivialIso hC e) ≪≫
    pullbackTrivialIso (ContinuousMap.subtypeVal A) n

/-- The actual first-to-second seam transition is `star(T) ∘ T⁻¹`, where `T` is the fibre map of
the original trivialization at the seam point and `star` conjugates coordinatewise. -/
@[simp]
theorem fiberMap_doubleAlongSeamTransition_hom (x : A) :
    (doubleAlongSeamTransition hC e).hom.fiberMap x =
      (star (toConv (e.hom.fiberMap x.val))).ofConv ∘L e.inv.fiberMap x.val := by
  simp only [doubleAlongSeamTransition, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Functor.mapIso_inv, eqToIso.hom, fiberMap_comp, fiberMap_pullbackMap,
    fiberMap_pullbackTrivialIso_hom, fiberMap_pullbackTrivialIso_inv,
    fiberMap_eqToHom_pullback_inl_subtypeVal_eq_inr, fiberMap_doubleAlongInlTrivialIso_inv,
    fiberMap_doubleAlongInrTrivialIso_hom, ContinuousMap.subtypeVal_apply]
  -- The identities act on `Fin n → ℂ` and `Fin C.rank → ℂ`, while the neighbouring maps are
  -- typed by the ranks of the trivial and pulled-back cores, equal to these by `rfl`
  -- (`rank_trivial`, `rank_pullback`, `rank_doubleAlong`); `id_comp` and `comp_id` are
  -- therefore applied as terms, which unify up to that unfolding.
  exact (ContinuousLinearMap.comp_id _).trans <| congrArg (· ∘L _) <|
    (ContinuousLinearMap.comp_id _).trans (ContinuousLinearMap.id_comp _)

/-- The second-to-first seam transition is `T ∘ star(T⁻¹)`, with `T` the fibre map of the
original trivialization at the seam point. -/
@[simp]
theorem fiberMap_doubleAlongSeamTransition_inv (x : A) :
    (doubleAlongSeamTransition hC e).inv.fiberMap x =
      e.hom.fiberMap x.val ∘L (star (toConv (e.inv.fiberMap x.val))).ofConv := by
  simp only [doubleAlongSeamTransition, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_hom,
    Functor.mapIso_inv, eqToIso.inv, fiberMap_comp, fiberMap_pullbackMap,
    fiberMap_pullbackTrivialIso_hom, fiberMap_pullbackTrivialIso_inv,
    fiberMap_eqToHom_pullback_inl_subtypeVal_eq_inr_symm, fiberMap_doubleAlongInrTrivialIso_inv,
    fiberMap_doubleAlongInlTrivialIso_hom, ContinuousMap.subtypeVal_apply]
  -- As above, `id_comp` and `comp_id` are applied as terms across the `rfl` rank equalities.
  exact (ContinuousLinearMap.id_comp _).trans <| congrArg (_ ∘L ·) <|
    (ContinuousLinearMap.id_comp _).trans (ContinuousLinearMap.comp_id _)

/-- Pointwise form of `fiberMap_doubleAlongSeamTransition_hom`. -/
theorem fiberMap_doubleAlongSeamTransition_hom_apply (x : A) (u : Fin n → ℂ) :
    (doubleAlongSeamTransition hC e).hom.fiberMap x u =
      (star (toConv (e.hom.fiberMap x.val))).ofConv (e.inv.fiberMap x.val u) :=
  DFunLike.congr_fun (fiberMap_doubleAlongSeamTransition_hom hC e x) u

/-- Pointwise form of `fiberMap_doubleAlongSeamTransition_inv`. -/
theorem fiberMap_doubleAlongSeamTransition_inv_apply (x : A) (u : Fin n → ℂ) :
    (doubleAlongSeamTransition hC e).inv.fiberMap x u =
      e.hom.fiberMap x.val ((star (toConv (e.inv.fiberMap x.val))).ofConv u) :=
  DFunLike.congr_fun (fiberMap_doubleAlongSeamTransition_inv hC e x) u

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
  (doubleAlongSeamTransition hC e).det_fiberMap_hom_ne_zero x

end TauCeti.FiniteRankBundleCore
