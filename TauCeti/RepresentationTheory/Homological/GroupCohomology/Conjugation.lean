/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Conjugation on group cohomology

`Subgroup.groupCohomologyConj` uses `Subgroup.equivSMul` and the ambient representation action
to define the conjugation map via `groupCohomology.map`. The laws
`Subgroup.groupCohomologyConj_one` and `Subgroup.groupCohomologyConj_mul` use the corresponding
equalities of conjugate subgroups to compare the maps.
-/

open CategoryTheory Rep
open scoped Pointwise

universe u

variable {k G : Type u} [CommRing k] [Group G]

namespace Subgroup

variable (H : Subgroup G) (A : Rep k G)

/-- Conjugation by `g` sends the cohomology of `H` to that of `gHg⁻¹` by pulling back along
inverse conjugation and acting by `A.ρ g` on coefficients. -/
public noncomputable def groupCohomologyConj (g : G) (n : ℕ) :
    groupCohomology (res H.subtype A) n ⟶ groupCohomology (res (MulAut.conj g • H).subtype A) n :=
  groupCohomology.map (Subgroup.equivSMul (MulAut.conj g) H).symm.toMonoidHom
    (Rep.ofHom ⟨A.ρ g, fun x ↦ by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype]
      rw [Subgroup.equivSMul_symm_apply_coe (MulAut.conj g) H x, MulAut.smul_def,
        MulAut.conj_inv_apply]
      rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul]
      congr 1
      group⟩) n

/-- Conjugation by `1` on group cohomology is the identity after identifying the target subgroup
with `H`. -/
@[reassoc (attr := simp)]
public theorem groupCohomologyConj_one (n : ℕ) :
    groupCohomologyConj H A 1 n ≫
      eqToHom (congrArg (fun U : Subgroup G ↦ groupCohomology (res U.subtype A) n)
        (by rw [map_one, one_smul])) = 𝟙 _ := by
  rw [← groupCohomology.map_id (B := res H.subtype A) n]
  refine TauCeti.groupCohomology.map_comp_eqToHom_subgroup (by rw [map_one, one_smul])
    ?_ A.ρ.map_one n
  intro s t hst
  apply Subtype.ext
  simp only [MulEquiv.coe_toMonoidHom, MonoidHom.id_apply]
  rw [Subgroup.equivSMul_symm_apply_coe (MulAut.conj (1 : G)) H s]
  simpa only [map_one, inv_one, one_smul] using hst

/-- Conjugating first by `h` and then by `g` agrees with conjugation by `g * h`, followed by
transport to the iterated conjugate subgroup. -/
@[reassoc]
public theorem groupCohomologyConj_mul (g h : G) (n : ℕ) :
    groupCohomologyConj H A h n ≫ groupCohomologyConj (MulAut.conj h • H) A g n =
      groupCohomologyConj H A (g * h) n ≫
        eqToHom (congrArg (fun U : Subgroup G ↦ groupCohomology (res U.subtype A) n)
          (by rw [map_mul, mul_smul])) := by
  refine (groupCohomology.map_comp _ _ _ _ n).symm.trans ?_
  symm
  refine TauCeti.groupCohomology.map_comp_eqToHom_subgroup (by rw [map_mul, mul_smul]) ?_ ?_ n
  · intro s t hst
    apply Subtype.ext
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [Subgroup.equivSMul_symm_apply_coe (MulAut.conj (g * h)) H s,
      Subgroup.equivSMul_symm_apply_coe (MulAut.conj h) H
        ((Subgroup.equivSMul (MulAut.conj g) (MulAut.conj h • H)).symm t),
      Subgroup.equivSMul_symm_apply_coe (MulAut.conj g) (MulAut.conj h • H) t, hst]
    simp only [MulAut.smul_def, MulAut.conj_inv_apply]
    group
  · exact A.ρ.map_mul g h

end Subgroup
