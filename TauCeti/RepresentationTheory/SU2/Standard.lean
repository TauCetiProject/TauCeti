/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.Restriction
public import TauCeti.RepresentationTheory.FDRep.Basic
public import TauCeti.RepresentationTheory.Induction.Conjugate
public import TauCeti.RepresentationTheory.SU2.Basic

/-!
# The standard two-dimensional representation of subgroups of `SU(2)`

Restricting `TauCeti.stdSLRep ℂ 2` along `H → SU(2) → SL₂(ℂ)` (`Matrix.specialUnitaryGroup.toSL`)
equips every subgroup `H : Subgroup SU2` with its faithful two-dimensional complex representation
`TauCeti.SU2.stdRep H` on `Fin 2 → ℂ` of determinant `1`, bundled in `FDRep ℂ H` as
`TauCeti.SU2.stdFDRep H`.

## Main definitions and results

* `TauCeti.SU2.stdRep` and `TauCeti.SU2.stdFDRep`: the tautological representation of
  `H : Subgroup SU2` on `Fin 2 → ℂ` and its `FDRep ℂ H` bundling, with faithfulness, determinant
  `1`, dimension `2`, and action evaluation `TauCeti.SU2.isoToLinearEquiv_stdFDRep_ρ_apply`.
* `TauCeti.SU2.stdFDRepConjIso`: isomorphism between the conjugation restriction of
  `stdFDRep K` and `stdFDRep H` when `K = H.map (MulAut.conj g : SU2 →* SU2)`, with vector
  evaluation lemmas `TauCeti.SU2.isoToLinearEquiv_stdFDRepConjIso_apply` and
  `TauCeti.SU2.isoToLinearEquiv_stdFDRepConjIso_symm_apply`.
-/

public section

open scoped Matrix

namespace TauCeti.SU2

private def ambientRep : Representation ℂ SU2 (Fin 2 → ℂ) :=
  (TauCeti.stdSLRep ℂ 2).comp Matrix.specialUnitaryGroup.toSL

private theorem ambientRep_apply_apply (g : SU2) (v : Fin 2 → ℂ) :
    ambientRep g v = (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v := by
  rw [ambientRep, MonoidHom.comp_apply, TauCeti.stdSLRep_apply_apply,
    Matrix.specialUnitaryGroup.coe_toSL]

/-- The tautological two-dimensional complex representation of `H : Subgroup SU2` on `Fin 2 → ℂ`. -/
def stdRep (H : Subgroup SU2) : Representation ℂ H (Fin 2 → ℂ) := ambientRep.comp H.subtype

private theorem stdRep_apply_eq (H : Subgroup SU2) (h : H) : stdRep H h = ambientRep h.val := (rfl)

/-- Every element of `H : Subgroup SU2` acts with determinant `1` under `TauCeti.SU2.stdRep H`. -/
@[simp]
theorem det_stdRep (H : Subgroup SU2) (h : H) : LinearMap.det (stdRep H h) = 1 := by
  rw [stdRep_apply_eq, ambientRep, MonoidHom.comp_apply, TauCeti.stdSLRep_apply,
    ← Matrix.toLin'_apply', LinearMap.det_toLin', (Matrix.specialUnitaryGroup.toSL h.val).property]

/-- The tautological two-dimensional complex representation of `H : Subgroup SU2` in `FDRep ℂ H`. -/
noncomputable def stdFDRep (H : Subgroup SU2) : FDRep ℂ H := FDRep.of (stdRep H)

/-- The bundled standard representation is `FDRep.of (stdRep H)`. -/
theorem stdFDRep_def (H : Subgroup SU2) : stdFDRep H = FDRep.of (stdRep H) := (rfl)

/-- The bundled standard representation `TauCeti.SU2.stdFDRep H` has dimension `2`. -/
@[simp]
theorem finrank_stdFDRep (H : Subgroup SU2) : Module.finrank ℂ (stdFDRep H) = 2 := by
  rw [stdFDRep_def, FDRep.finrank_of]; simp

/-- The action carried by `TauCeti.SU2.stdFDRep H` is faithful. -/
theorem ρ_stdFDRep_injective (H : Subgroup SU2) : Function.Injective (stdFDRep H).ρ := by
  rw [stdFDRep_def, FDRep.of_ρ']
  exact (TauCeti.stdSLRep_injective ℂ 2).comp
    (Matrix.specialUnitaryGroup.toSL_injective.comp H.subtype_injective)

/-- Every element of `H : Subgroup SU2` acts with determinant `1` on `TauCeti.SU2.stdFDRep H`. -/
@[simp]
theorem det_ρ_stdFDRep (H : Subgroup SU2) (h : H) : LinearMap.det ((stdFDRep H).ρ h) = 1 := by
  rw [stdFDRep_def, FDRep.of_ρ']; exact det_stdRep H h

section

open CategoryTheory

private theorem stdFDRep_def_intertwine (H : Subgroup SU2) (h : H) (x : stdFDRep H) :
    FDRep.isoToLinearEquiv (eqToIso (stdFDRep_def H)) ((stdFDRep H).ρ h x) =
      stdRep H h (FDRep.isoToLinearEquiv (eqToIso (stdFDRep_def H)) x) := by
  have hc := LinearMap.congr_fun (FDRep.Iso.conj_ρ (eqToIso (stdFDRep_def H)) h)
    (FDRep.isoToLinearEquiv (eqToIso (stdFDRep_def H)) x)
  simpa [FDRep.of_ρ', LinearEquiv.conj_apply] using hc.symm

/-- Evaluating `(stdFDRep H).ρ h` via the carrier transport from `stdFDRep_def H` gives
matrix-vector multiplication by `h.val`. -/
theorem isoToLinearEquiv_stdFDRep_ρ_apply (H : Subgroup SU2) (h : H) (x : stdFDRep H) :
    FDRep.isoToLinearEquiv (eqToIso (stdFDRep_def H)) ((stdFDRep H).ρ h x) =
      (h.val : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
        FDRep.isoToLinearEquiv (eqToIso (stdFDRep_def H)) x := by
  rw [stdFDRep_def_intertwine, stdRep_apply_eq, ambientRep_apply_apply]

private noncomputable def stdFDRepConjLinearEquiv (g : SU2) : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  LinearMap.GeneralLinearGroup.toLinearEquiv (_root_.Representation.asGroupHom ambientRep g⁻¹)

private theorem stdFDRepConjLinearEquiv_apply (g : SU2) (v : Fin 2 → ℂ) :
    stdFDRepConjLinearEquiv g v = ambientRep g⁻¹ v := by
  rw [stdFDRepConjLinearEquiv, LinearMap.GeneralLinearGroup.coe_toLinearEquiv,
    _root_.Representation.asGroupHom_apply]

private theorem stdFDRepConjLinearEquiv_symm_apply (g : SU2) (v : Fin 2 → ℂ) :
    (stdFDRepConjLinearEquiv g).symm v = ambientRep g v := by
  rw [stdFDRepConjLinearEquiv, ← LinearEquiv.coe_inv,
    ← LinearMap.GeneralLinearGroup.toLinearEquiv_inv,
    LinearMap.GeneralLinearGroup.coe_toLinearEquiv, ← map_inv,
    _root_.Representation.asGroupHom_apply, inv_inv]

private theorem stdFDRepConjLinearEquiv_equivariant {H K : Subgroup SU2} {g : SU2}
    (hK : K = H.map (MulAut.conj g : SU2 →* SU2)) (h : H) (v : Fin 2 → ℂ) :
    stdFDRepConjLinearEquiv g (stdRep K (((conjSubgroupEquiv g H).symm.trans
        (MulEquiv.subgroupCongr (hK.trans (map_conj_eq_conj_smul g H)).symm)) h) v) =
      stdRep H h (stdFDRepConjLinearEquiv g v) := by
  have hval : ((((conjSubgroupEquiv g H).symm.trans
      (MulEquiv.subgroupCongr (hK.trans (map_conj_eq_conj_smul g H)).symm) h : K) : SU2)) =
      g * h.val * g⁻¹ := by
    simp only [MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply, coe_conjSubgroupEquiv_symm_apply]
  have hconj : g⁻¹ * (g * h.val * g⁻¹) = h.val * g⁻¹ := by rw [← mul_assoc, inv_mul_cancel_left]
  rw [stdRep_apply_eq, stdRep_apply_eq, hval, stdFDRepConjLinearEquiv_apply,
    stdFDRepConjLinearEquiv_apply, ← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp,
    ← map_mul, hconj]

private noncomputable def stdFDRepConjEquiv {H K : Subgroup SU2} {g : SU2}
    (hK : K = H.map (MulAut.conj g : SU2 →* SU2)) :
    ((Action.res (FGModuleCat ℂ) ((((conjSubgroupEquiv g H).symm.trans
        (MulEquiv.subgroupCongr (hK.trans (map_conj_eq_conj_smul g H)).symm)) : H →* K))).obj
      (stdFDRep K)) ≃ₗ[ℂ] stdFDRep H :=
  (FGModuleCat.isoToLinearEquiv (eqToIso (Action.res_obj_V (FGModuleCat ℂ) _ (stdFDRep K)))).trans
    ((FDRep.isoToLinearEquiv (eqToIso (stdFDRep_def K))).trans
      ((stdFDRepConjLinearEquiv g).trans (FDRep.isoToLinearEquiv (eqToIso (stdFDRep_def H))).symm))

private theorem stdFDRepConjEquiv_apply {H K : Subgroup SU2} {g : SU2}
    (hK : K = H.map (MulAut.conj g : SU2 →* SU2)) (v : Fin 2 → ℂ) :
    FDRep.isoToLinearEquiv (eqToIso (stdFDRep_def H)) (stdFDRepConjEquiv hK
      ((FGModuleCat.isoToLinearEquiv (eqToIso (Action.res_obj_V (FGModuleCat ℂ) _
        (stdFDRep K)))).symm ((FDRep.isoToLinearEquiv (eqToIso (stdFDRep_def K))).symm v))) =
      stdFDRepConjLinearEquiv g v := by
  dsimp only [stdFDRepConjEquiv, LinearEquiv.trans_apply]
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

private theorem stdFDRepConjEquiv_symm_apply {H K : Subgroup SU2} {g : SU2}
    (hK : K = H.map (MulAut.conj g : SU2 →* SU2)) (v : Fin 2 → ℂ) :
    FDRep.isoToLinearEquiv (eqToIso (stdFDRep_def K)) (FGModuleCat.isoToLinearEquiv
      (eqToIso (Action.res_obj_V (FGModuleCat ℂ) _ (stdFDRep K))) ((stdFDRepConjEquiv hK).symm
        ((FDRep.isoToLinearEquiv (eqToIso (stdFDRep_def H))).symm v))) =
      (stdFDRepConjLinearEquiv g).symm v := by
  dsimp only [stdFDRepConjEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm]
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

private theorem res_ρ_eqToIso {G₁ G₂ : Type*} [Monoid G₁] [Monoid G₂] (φ : G₁ →* G₂)
    (V : FDRep ℂ G₂) (h : G₁) (v : (Action.res (FGModuleCat ℂ) φ).obj V) :
    FDRep.ρ ((Action.res (FGModuleCat ℂ) φ).obj V) h v =
      (FGModuleCat.isoToLinearEquiv (eqToIso (Action.res_obj_V (FGModuleCat ℂ) φ V))).symm
        (V.ρ (φ h)
          (FGModuleCat.isoToLinearEquiv (eqToIso (Action.res_obj_V (FGModuleCat ℂ) φ V)) v)) := by
  have hv : FGModuleCat.isoToLinearEquiv (eqToIso (Action.res_obj_V (FGModuleCat ℂ) φ V)) v = v :=
    FDRep.fgModuleCat_eqToIso_res_obj_V_apply φ V v
  rw [hv, FDRep.fgModuleCat_eqToIso_res_obj_V_symm_apply]
  exact LinearMap.congr_fun (FDRep.res_ρ φ V h) v

/-- Conjugation by `g : SU2` induces an isomorphism in `FDRep ℂ H` from the restriction of
`stdFDRep K` along conjugation `H ≃* K` (where `K = H.map (MulAut.conj g : SU2 →* SU2)`) to
`stdFDRep H`. -/
noncomputable def stdFDRepConjIso {H K : Subgroup SU2} {g : SU2}
    (hK : K = H.map (MulAut.conj g : SU2 →* SU2)) :
    (Action.res (FGModuleCat ℂ) ((((conjSubgroupEquiv g H).symm.trans
      (MulEquiv.subgroupCongr (hK.trans (map_conj_eq_conj_smul g H)).symm)) : H →* K))).obj
      (stdFDRep K) ≅ stdFDRep H :=
  LinearEquiv.toFDRepIso (stdFDRepConjEquiv hK) fun h v ↦ by
    apply (FDRep.isoToLinearEquiv (eqToIso (stdFDRep_def H))).injective
    let φ : H →* K := (conjSubgroupEquiv g H).symm.trans
      (MulEquiv.subgroupCongr (hK.trans (map_conj_eq_conj_smul g H)).symm)
    rw [stdFDRep_def_intertwine, res_ρ_eqToIso φ (stdFDRep K) h v]
    dsimp only [stdFDRepConjEquiv, LinearEquiv.trans_apply]
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      stdFDRep_def_intertwine]
    exact stdFDRepConjLinearEquiv_equivariant hK h _

/-- Evaluating `stdFDRepConjIso hK` on a vector multiplies on the left by `(g⁻¹ : Matrix ...)`. -/
theorem isoToLinearEquiv_stdFDRepConjIso_apply {H K : Subgroup SU2} {g : SU2}
    (hK : K = H.map (MulAut.conj g : SU2 →* SU2)) (v : Fin 2 → ℂ) :
    FDRep.isoToLinearEquiv (eqToIso (stdFDRep_def H)) (FDRep.isoToLinearEquiv (stdFDRepConjIso hK)
      ((FGModuleCat.isoToLinearEquiv (eqToIso (Action.res_obj_V (FGModuleCat ℂ) _
        (stdFDRep K)))).symm ((FDRep.isoToLinearEquiv (eqToIso (stdFDRep_def K))).symm v))) =
      ((g⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v := by
  rw [stdFDRepConjIso, FDRep.isoToLinearEquiv_toFDRepIso, stdFDRepConjEquiv_apply,
    stdFDRepConjLinearEquiv_apply, ambientRep_apply_apply]

/-- Evaluating the inverse of `stdFDRepConjIso hK` on a vector multiplies on the left by
`(g : Matrix ...)`. -/
theorem isoToLinearEquiv_stdFDRepConjIso_symm_apply {H K : Subgroup SU2} {g : SU2}
    (hK : K = H.map (MulAut.conj g : SU2 →* SU2)) (v : Fin 2 → ℂ) :
    FDRep.isoToLinearEquiv (eqToIso (stdFDRep_def K)) (FGModuleCat.isoToLinearEquiv
      (eqToIso (Action.res_obj_V (FGModuleCat ℂ) _ (stdFDRep K)))
      ((FDRep.isoToLinearEquiv (stdFDRepConjIso hK)).symm
        ((FDRep.isoToLinearEquiv (eqToIso (stdFDRep_def H))).symm v))) =
      (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v := by
  rw [stdFDRepConjIso, FDRep.isoToLinearEquiv_toFDRepIso, stdFDRepConjEquiv_symm_apply,
    stdFDRepConjLinearEquiv_symm_apply, ambientRep_apply_apply]

end

end TauCeti.SU2
