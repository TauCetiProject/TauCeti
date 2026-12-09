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

For a subgroup `H ≤ G` and a `G`-representation `A`, `Subgroup.groupCohomologyConj` is the
map `c_g : Hⁿ(H, A) → Hⁿ(gHg⁻¹, A)` induced by `x ↦ g⁻¹xg` on groups and by `A.ρ g` on
coefficients. In degree zero it sends an `H`-invariant vector to its translate by `g`.

The identity and composition laws `Subgroup.groupCohomologyConj_one` and
`Subgroup.groupCohomologyConj_mul` give `c_1 = id` and `c_g ∘ c_h = c_{gh}` after
identifying the target subgroups. These laws give the conjugation action on subgroup cohomology.

For a normal subgroup `N`, conjugation preserves `N`, so every `g ∈ G` acts on `Hⁿ(N, A)` itself:
`TauCeti.groupCohomology.conjNormalMap N A g n` is the map induced by `n ↦ g⁻¹ n g` on `N` and by
`A.ρ g` on coefficients (`TauCeti.groupCohomology.conjNormalCoeff`), and
`TauCeti.groupCohomology.conjNormalRepresentation N A n` makes `Hⁿ(N, A)` a representation of `G`.
On one-cocycles, `g` acts by `f ↦ (n ↦ g • f(g⁻¹ n g))`
(`TauCeti.groupCohomology.conjNormalMap_H1π_apply`).
-/

open CategoryTheory Rep
open scoped Pointwise

universe u

variable {k G : Type u} [CommRing k] [Group G]

namespace Subgroup

variable (H : Subgroup G) (A : Rep k G)

/-- The coefficient morphism for conjugation by `g` acts by `A.ρ g`, from the restriction to
`H` pulled back along inverse conjugation to the restriction to `gHg⁻¹`. -/
public def groupCohomologyConjCoeff (g : G) :
    res (equivSMul (MulAut.conj g) H).symm.toMonoidHom (res H.subtype A) ⟶
      res (MulAut.conj g • H).subtype A :=
  Rep.ofHom ⟨A.ρ g, fun x ↦ by
    have hx : ((equivSMul (MulAut.conj g) H).symm x : G) = (MulAut.conj g)⁻¹ • (x : G) :=
      equivSMul_symm_apply_coe _ _ _
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype,
      hx, MulAut.smul_def, MulAut.conj_inv_apply, ← Module.End.mul_eq_comp, ← map_mul]
    congr 1
    group⟩

/-- The underlying linear map of the conjugation coefficient morphism is the action of `g`. -/
@[simp]
public theorem groupCohomologyConjCoeff_hom_toLinearMap (g : G) :
    (groupCohomologyConjCoeff H A g).hom.toLinearMap = A.ρ g :=
  (rfl)

/-- Conjugation by `g` sends the cohomology of `H` to that of `gHg⁻¹` by pulling back along
inverse conjugation and acting by `A.ρ g` on coefficients. -/
public noncomputable def groupCohomologyConj (g : G) (n : ℕ) :
    groupCohomology (res H.subtype A) n ⟶ groupCohomology (res (MulAut.conj g • H).subtype A) n :=
  groupCohomology.map (equivSMul (MulAut.conj g) H).symm.toMonoidHom
    (groupCohomologyConjCoeff H A g) n

/-- On cohomology, conjugation is the map induced by inverse conjugation and the coefficient
morphism `groupCohomologyConjCoeff`. -/
public theorem groupCohomologyConj_eq_map (g : G) (n : ℕ) :
    groupCohomologyConj H A g n =
      groupCohomology.map (equivSMul (MulAut.conj g) H).symm.toMonoidHom
        (groupCohomologyConjCoeff H A g) n :=
  (rfl)

/-- Under `groupCohomology.H0Iso`, conjugation in degree zero sends a fixed vector to its
translate by `g` in the ambient representation. -/
@[simp]
public theorem groupCohomologyConj_H0Iso_hom_apply (g : G)
    (x : groupCohomology (res H.subtype A) 0) :
    ((groupCohomology.H0Iso (res (MulAut.conj g • H).subtype A)).hom
      (groupCohomologyConj H A g 0 x) : A) =
      A.ρ g ((groupCohomology.H0Iso (res H.subtype A)).hom x : A) := by
  rw [groupCohomologyConj_eq_map]
  have hx := groupCohomology.map_H0Iso_hom_f_apply
    (equivSMul (MulAut.conj g) H).symm.toMonoidHom (groupCohomologyConjCoeff H A g) x
  simpa only [groupCohomology.shortComplexH0_f, ModuleCat.hom_ofHom, Submodule.subtype_apply,
    ← Representation.IntertwiningMap.toLinearMap_apply,
    groupCohomologyConjCoeff_hom_toLinearMap] using hx

/-- Conjugation by `1` on group cohomology is the identity after identifying the target subgroup
with `H`. -/
@[reassoc]
public theorem groupCohomologyConj_one (n : ℕ) :
    groupCohomologyConj H A 1 n ≫
      eqToHom (congrArg (fun U : Subgroup G ↦ groupCohomology (res U.subtype A) n)
        (by rw [map_one, one_smul])) = 𝟙 _ := by
  rw [groupCohomologyConj_eq_map, ← groupCohomology.map_id (B := res H.subtype A) n]
  refine TauCeti.groupCohomology.map_comp_eqToHom_subgroup (by rw [map_one, one_smul]) ?_ ?_ n
  · intro s t hst
    apply Subtype.ext
    simp only [MulEquiv.coe_toMonoidHom, MonoidHom.id_apply]
    rw [equivSMul_symm_apply_coe (MulAut.conj (1 : G)) H s]
    simpa only [map_one, inv_one, one_smul] using hst
  · rw [groupCohomologyConjCoeff_hom_toLinearMap, A.ρ.map_one, Module.End.one_eq_id]
    exact (congrArg (fun f ↦ f.toLinearMap) (Rep.hom_id (res H.subtype A))).symm

/-- Conjugating first by `h` and then by `g` agrees with conjugation by `g * h`, followed by
transport to the iterated conjugate subgroup. -/
@[reassoc]
public theorem groupCohomologyConj_mul (g h : G) (n : ℕ) :
    groupCohomologyConj H A h n ≫ groupCohomologyConj (MulAut.conj h • H) A g n =
      groupCohomologyConj H A (g * h) n ≫
        eqToHom (congrArg (fun U : Subgroup G ↦ groupCohomology (res U.subtype A) n)
          (by rw [map_mul, mul_smul])) := by
  simp only [groupCohomologyConj_eq_map]
  refine (groupCohomology.map_comp _ _ _ _ n).symm.trans ?_
  symm
  refine TauCeti.groupCohomology.map_comp_eqToHom_subgroup (by rw [map_mul, mul_smul]) ?_ ?_ n
  · intro s t hst
    apply Subtype.ext
    have hcoe (a : MulAut G) (U : Subgroup G) (x : ↥(a • U : Subgroup G)) :
        ((equivSMul a U).symm x : G) = a⁻¹ • (x : G) :=
      equivSMul_symm_apply_coe a U x
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hcoe, MulAut.smul_def,
      MulAut.conj_inv_apply, hst]
    group
  · simp only [groupCohomologyConjCoeff_hom_toLinearMap, Rep.hom_comp_toLinearMap,
      Rep.resMap_hom_toLinearMap, map_mul, Module.End.mul_eq_comp]

end Subgroup

namespace TauCeti.groupCohomology

open _root_.groupCohomology

variable (N : Subgroup G) [N.Normal] (A : Rep k G)

/-- The coefficient morphism of conjugation by `g ∈ G` on the cohomology of the normal subgroup
`N`: the action of `g`, from the pullback of `A|_N` along `n ↦ g⁻¹ n g` to `A|_N`. -/
public def conjNormalCoeff (g : G) :
    res (MulAut.conjNormal g⁻¹).toMonoidHom (res N.subtype A) ⟶ res N.subtype A :=
  Rep.ofHom ⟨A.ρ g, fun n ↦ by
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype,
      MulAut.conjNormal_apply, inv_inv, ← Module.End.mul_eq_comp, ← map_mul]
    congr 1
    group⟩

/-- The coefficient morphism of conjugation by `g` acts by `A.ρ g`. -/
@[simp]
public theorem conjNormalCoeff_hom_apply (g : G) (a : A) :
    (conjNormalCoeff N A g).hom a = A.ρ g a :=
  (rfl)

/-- The action of `g ∈ G` on `Hⁿ(N, A)` for a normal subgroup `N`: the map induced by the
conjugation `n ↦ g⁻¹ n g` of `N` and the action of `g` on coefficients. -/
public noncomputable def conjNormalMap (g : G) (n : ℕ) :
    _root_.groupCohomology (res N.subtype A) n ⟶ _root_.groupCohomology (res N.subtype A) n :=
  map (MulAut.conjNormal g⁻¹).toMonoidHom (conjNormalCoeff N A g) n

/-- The action of `g` on `Hⁿ(N, A)` is the map induced by inverse conjugation and the coefficient
morphism `conjNormalCoeff`. -/
public theorem conjNormalMap_def (g : G) (n : ℕ) :
    conjNormalMap N A g n =
      map (MulAut.conjNormal g⁻¹).toMonoidHom (conjNormalCoeff N A g) n :=
  (rfl)

/-- The representation of `G` on `Hⁿ(N, A)` by conjugation, for a normal subgroup `N`. -/
public noncomputable def conjNormalRepresentation (n : ℕ) :
    Representation k G (_root_.groupCohomology (res N.subtype A) n) where
  toFun g := (conjNormalMap N A g n).hom
  map_one' := by
    rw [conjNormalMap_def, Module.End.one_eq_id, ← ModuleCat.hom_id, ← map_id]
    refine congrArg ModuleCat.Hom.hom (map_congr (MonoidHom.ext fun m ↦ ?_) ?_ n)
    · ext
      simp
    · ext a
      simp only [Representation.IntertwiningMap.coe_toLinearMap]
      refine (conjNormalCoeff_hom_apply N A 1 a).trans ?_
      rw [map_one, one_apply_eq_self]
      exact (Rep.id_apply (A := res N.subtype A) a).symm
  map_mul' g h := by
    rw [Module.End.mul_eq_comp, ← ModuleCat.hom_comp, conjNormalMap_def,
      conjNormalMap_def, conjNormalMap_def, ← map_comp]
    refine congrArg ModuleCat.Hom.hom (map_congr (MonoidHom.ext fun m ↦ ?_) ?_ n)
    · ext
      simp [mul_assoc]
    · ext a
      simp only [Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap, LinearMap.comp_apply,
        Representation.IntertwiningMap.coe_toLinearMap]
      rw [conjNormalCoeff_hom_apply, conjNormalCoeff_hom_apply, conjNormalCoeff_hom_apply,
        map_mul, mul_apply_eq_comp]

/-- The representation of `G` on `Hⁿ(N, A)` acts by `conjNormalMap`. -/
@[simp]
public theorem conjNormalRepresentation_apply (n : ℕ) (g : G) :
    conjNormalRepresentation N A n g = (conjNormalMap N A g n).hom :=
  (rfl)

variable {N A} in
/-- On the class of a one-cocycle `f`, `g ∈ G` acts by `n ↦ g • f(g⁻¹ n g)`. -/
@[simp]
public theorem conjNormalMap_H1π_apply (g : G) (f : cocycles₁ (res N.subtype A)) :
    conjNormalMap N A g 1 (H1π _ f) =
      H1π _ (mapCocycles₁ (MulAut.conjNormal g⁻¹).toMonoidHom (conjNormalCoeff N A g) f) := by
  rw [conjNormalMap_def]
  exact H1π_comp_map_apply _ _ f

end TauCeti.groupCohomology
