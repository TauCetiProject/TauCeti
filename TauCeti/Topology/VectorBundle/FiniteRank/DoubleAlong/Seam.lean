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
  exact ContinuousLinearMap.comp_id _

@[simp]
theorem fiberMap_doubleAlongInlTrivialIso_inv (x : X) :
    (doubleAlongInlTrivialIso hC e).inv.fiberMap x = e.inv.fiberMap x := by
  rw [doubleAlongInlTrivialIso, Iso.trans_inv, fiberMap_comp, fiberMap_doubleAlongInlIso_inv]
  exact ContinuousLinearMap.id_comp _

@[simp]
theorem fiberMap_doubleAlongInrTrivialIso_hom (x : X) :
    (doubleAlongInrTrivialIso hC e).hom.fiberMap x =
      (star (toConv (e.hom.fiberMap x))).ofConv := by
  let f := (C.doubleAlongInrIso hC).hom
  let g := (conjugate X).map e.hom
  let h : (conjugate X).obj (trivial ℂ X n) ⟶ trivial ℂ X n :=
    (CoordinateFunctor.conjugate.mapCoreTrivialIso X n).hom
  have hh : h.fiberMap x = ContinuousLinearMap.id ℂ (Fin n → ℂ) :=
    CoordinateFunctor.fiberMap_mapCoreTrivialIso_hom (B := X) CoordinateFunctor.conjugate n x
  have hg : g.fiberMap x = (star (toConv (e.hom.fiberMap x))).ofConv :=
    fiberMap_conjugate_map e.hom x
  have hf : f.fiberMap x = ContinuousLinearMap.id ℂ (Fin C.rank → ℂ) :=
    fiberMap_doubleAlongInrIso_hom C hC x
  change ((f ≫ g) ≫ h).fiberMap x = _
  calc
    _ = (h.fiberMap x).comp ((g.fiberMap x).comp (f.fiberMap x)) :=
      (fiberMap_comp (f ≫ g) h x).trans (congrArg (h.fiberMap x).comp (fiberMap_comp f g x))
    _ = _ := by
      let f₀ : (Fin C.rank → ℂ) →L[ℂ] (Fin C.rank → ℂ) := f.fiberMap x
      let g₀ : (Fin C.rank → ℂ) →L[ℂ] (Fin n → ℂ) := g.fiberMap x
      let h₀ : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) := h.fiberMap x
      let g₁ : (Fin C.rank → ℂ) →L[ℂ] (Fin n → ℂ) :=
        (star (toConv (e.hom.fiberMap x))).ofConv
      have hf₀ : f₀ = ContinuousLinearMap.id ℂ (Fin C.rank → ℂ) := hf
      have hg₀ : g₀ = g₁ := hg
      have hh₀ : h₀ = ContinuousLinearMap.id ℂ (Fin n → ℂ) := hh
      change h₀.comp (g₀.comp f₀) = g₁
      rw [hf₀, hg₀, hh₀, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]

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

/-- Transition from the first-sheet trivialization to the second-sheet trivialization on the
actual seam. The middle isomorphism compares pullbacks of the same doubled core by the equal
seam inclusions into the double. -/
def doubleAlongSeamTransition : trivial ℂ A n ≅ trivial ℂ A n :=
  ((pullbackFunctor (ContinuousMap.subtypeVal A)).mapIso (doubleAlongInlTrivialIso hC e)).symm ≪≫
    (eqToIso (doubleAlong_pullback_inl_seam_eq_inr hC) ≪≫
      (pullbackFunctor (ContinuousMap.subtypeVal A)).mapIso (doubleAlongInrTrivialIso hC e))

/-- The actual first-to-second seam transition sends `u` to the conjugate of the original
trivialization applied to `A⁻¹u`, where `A` is its fibre map at the seam point. -/
theorem fiberMap_doubleAlongSeamTransition_hom_apply (x : A) (u : Fin n → ℂ) :
    (doubleAlongSeamTransition hC e).hom.fiberMap x u =
      (star (toConv (e.hom.fiberMap x.val))).ofConv (e.inv.fiberMap x.val u) := by
  let f := ((pullbackFunctor (ContinuousMap.subtypeVal A)).mapIso
    (doubleAlongInlTrivialIso hC e)).inv
  let g := eqToHom (doubleAlong_pullback_inl_seam_eq_inr hC)
  let h := ((pullbackFunctor (ContinuousMap.subtypeVal A)).mapIso
    (doubleAlongInrTrivialIso hC e)).hom
  have hf : f.fiberMap x = e.inv.fiberMap x.val :=
    (fiberMap_pullbackMap (doubleAlongInlTrivialIso hC e).inv _ x).trans
      (fiberMap_doubleAlongInlTrivialIso_inv hC e x.val)
  have hh : h.fiberMap x = (star (toConv (e.hom.fiberMap x.val))).ofConv :=
    (fiberMap_pullbackMap (doubleAlongInrTrivialIso hC e).hom _ x).trans
      (fiberMap_doubleAlongInrTrivialIso_hom hC e x.val)
  change (f ≫ (g ≫ h)).fiberMap x u = _
  calc
    _ = (g ≫ h).fiberMap x (f.fiberMap x u) :=
      DFunLike.congr_fun (fiberMap_comp f (g ≫ h) x) u
    _ = h.fiberMap x (g.fiberMap x (f.fiberMap x u)) :=
      DFunLike.congr_fun (fiberMap_comp g h x) (f.fiberMap x u)
    _ = _ := by
      rw [show g.fiberMap x (f.fiberMap x u) = f.fiberMap x u from
        fiberMap_doubleAlong_seam_compare_apply hC x (f.fiberMap x u)]
      rw [hf, hh]
      rfl

/-- The fibre maps of the actual seam transition are continuous as complex linear operators
on the fixed trivial fibre. -/
theorem continuous_fiberMap_doubleAlongSeamTransition :
    Continuous (fun x : A ↦ (doubleAlongSeamTransition hC e).hom.fiberMap x) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  let f := (doubleAlongSeamTransition hC e).hom
  have hc := VectorBundleCore.continuousOn_inChartCoordinates
    (Z := (trivial ℂ A n).core) (W := (trivial ℂ A n).core) (i := x) (j := x)
    f.continuous_fiberMap.continuousOn
  change ContinuousOn _ ((univ : Set A) ∩ univ) at hc
  rw [univ_inter] at hc
  refine (hc.congr fun y _ ↦ ?_).continuousAt Filter.univ_mem
  rw [inChartCoordinates_core, coordChange_trivial, coordChange_trivial]
  let t : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) := f.fiberMap y
  exact ((ContinuousLinearMap.id_comp _).trans (ContinuousLinearMap.comp_id t)).symm

/-- In particular, the complex determinant is continuous on the actual seam. -/
theorem continuous_det_doubleAlongSeamTransition :
    Continuous (fun x : A ↦ ((doubleAlongSeamTransition hC e).hom.fiberMap x).det) :=
  ContinuousLinearMap.continuous_det.comp (continuous_fiberMap_doubleAlongSeamTransition hC e)

/-- The seam determinant is nowhere zero because the actual transition is a bundle isomorphism. -/
theorem det_doubleAlongSeamTransition_ne_zero (x : A) :
    ((doubleAlongSeamTransition hC e).hom.fiberMap x).det ≠ 0 := by
  let f := (doubleAlongSeamTransition hC e).hom
  have hf := (isIso_iff_bijective f).1 inferInstance x
  exact fun h ↦ (LinearMap.det_eq_zero_iff_ker_ne_bot.1 h)
    (LinearMap.ker_eq_bot.2 hf.injective)

end TauCeti.FiniteRankBundleCore
