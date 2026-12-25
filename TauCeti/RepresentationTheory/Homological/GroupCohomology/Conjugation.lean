/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import TauCeti.Algebra.Group.Subgroup.Pointwise

/-!
# Conjugation on group cohomology

For a subgroup `H ≤ G` and a `G`-representation `A`, `Subgroup.groupCohomologyConj` is the
map `c_g : Hⁿ(H, A) → Hⁿ(gHg⁻¹, A)` induced by `x ↦ g⁻¹xg` on groups and by `A.ρ g` on
coefficients. In degree zero it sends an `H`-invariant vector to its translate by `g`.

The identity and composition laws `Subgroup.groupCohomologyConj_one` and
`Subgroup.groupCohomologyConj_mul` give `c_1 = id` and `c_g ∘ c_h = c_{gh}` after
identifying the target subgroups. These laws give the conjugation action on subgroup cohomology.
Conjugation is also the conjugation-and-restriction map `TauCeti.groupCohomology.conjRes` from `H`
to `gHg⁻¹` along the inclusion of `gHg⁻¹` (`Subgroup.groupCohomologyConj_eq_conjRes`).

For a normal subgroup `N`, conjugation preserves `N`, so every `g ∈ G` acts on `Hⁿ(N, A)` itself:
`TauCeti.groupCohomology.conjNormalMap N A g n` is the map induced by `n ↦ g⁻¹ n g` on `N` and by
`A.ρ g` on coefficients (`TauCeti.groupCohomology.conjNormalCoeff`), and
`TauCeti.groupCohomology.conjNormalRepresentation N A n` makes `Hⁿ(N, A)` a representation of `G`.
On one-cocycles, `g` acts by `f ↦ (n ↦ g • f(g⁻¹ n g))`
(`TauCeti.groupCohomology.conjNormalMap_H1π_apply`). This action is also `conjRes` from `N` to
itself along the inclusion of `N` (`TauCeti.groupCohomology.conjNormalMap_eq_conjRes`).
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
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype,
      equivSMul_conj_symm_apply_coe, ← Module.End.mul_eq_comp, ← map_mul]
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
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, equivSMul_conj_symm_apply_coe,
      hst]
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

namespace TauCeti.groupCohomology

open _root_.groupCohomology

variable {B : Type u} [Group B] (M : Rep k G) (A : Subgroup G)
  (β : B →* G) (g : G) (h : ∀ b, g⁻¹ * β b * g ∈ A)

/-- Inverse conjugation followed by the given homomorphism, with values in `A`.
The homomorphism `β` need not be injective. -/
public def conjResHom : B →* A :=
  (((MulAut.conj g).symm.toMonoidHom).comp β).codRestrict A h

/-- The ambient value of the homomorphism used for conjugation and restriction. -/
@[simp]
public theorem conjResHom_coe (b : B) :
    (conjResHom A β g h b : G) = g⁻¹ * β b * g := by rfl

/-- The coefficient morphism for conjugation and restriction acts by `g`.
Inverse conjugation in the group homomorphism makes this map equivariant. -/
public def conjResCoeff : res (conjResHom A β g h) (res A.subtype M) ⟶ res β M :=
  Rep.ofHom ⟨M.ρ g, fun b ↦ by
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, conjResHom_coe,
      ← Module.End.mul_eq_comp, ← map_mul]
    congr 1
    group⟩

/-- The conjugation and restriction coefficient map acts by `M.ρ g`. -/
@[simp]
public theorem conjResCoeff_hom_toLinearMap :
    (conjResCoeff M A β g h).hom.toLinearMap = M.ρ g := by rfl

/-- Conjugation and restriction along an arbitrary compatible group homomorphism.
The map sends the cohomology of `A` to that of `B`, pulling back along
`b ↦ g⁻¹ * β b * g` and acting by `g` on coefficients. -/
public noncomputable def conjRes (n : ℕ) :
    groupCohomology (res A.subtype M) n ⟶ groupCohomology (res β M) n :=
  map (conjResHom A β g h) (conjResCoeff M A β g h) n

/-- Conjugation and restriction is the cohomology map of its compatible pair. -/
public theorem conjRes_def (n : ℕ) :
    conjRes M A β g h n = map (conjResHom A β g h) (conjResCoeff M A β g h) n := by
  rfl

/-- In degree zero, conjugation and restriction sends a fixed vector to its translate by `g`.
This formula also applies when `β` has a nontrivial kernel. -/
@[simp]
public theorem _root_.groupCohomology.conjRes_H0Iso_hom_apply
    (x : groupCohomology (res A.subtype M) 0) :
    ((H0Iso (res β M)).hom (conjRes M A β g h 0 x) : M) =
      M.ρ g ((H0Iso (res A.subtype M)).hom x : M) := by
  have hx := map_H0Iso_hom_f_apply (conjResHom A β g h) (conjResCoeff M A β g h) x
  simpa only [conjRes, shortComplexH0_f, ModuleCat.hom_ofHom, Submodule.subtype_apply,
    ← Representation.IntertwiningMap.toLinearMap_apply, conjResCoeff_hom_toLinearMap] using hx

variable {B' : Type u} [Group B']

/-- Pulling back conjugation and restriction along a further homomorphism composes the
homomorphisms. Neither homomorphism is required to be injective. -/
@[reassoc]
public theorem conjRes_comp (β' : B' →* B) (n : ℕ) :
    conjRes M A β g h n ≫ map β' (𝟙 (res (β.comp β') M)) n =
      conjRes M A (β.comp β') g (fun b ↦ h (β' b)) n := by
  rw [conjRes, conjRes, ← map_comp]
  refine map_congr (MonoidHom.ext fun b ↦ rfl) ?_ n
  ext x
  simp only [Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap,
    conjResCoeff_hom_toLinearMap, LinearMap.comp_apply]
  rfl

/-- Conjugation and restriction with `g = 1` is the map along the homomorphism with values
in `A`, with the identity on coefficients. -/
public theorem conjRes_one (hβ : ∀ b, β b ∈ A) (n : ℕ) :
    conjRes M A β 1 (fun b ↦ by simpa using hβ b) n =
      map (β.codRestrict A hβ) (𝟙 (res β M)) n := by
  refine map_congr (MonoidHom.ext fun b ↦ Subtype.ext (by
    simp only [conjResHom_coe, MonoidHom.codRestrict_apply, inv_one, one_mul, mul_one])) ?_ n
  rw [conjResCoeff_hom_toLinearMap, M.ρ.map_one, Module.End.one_eq_id]
  exact (congrArg (fun f ↦ f.toLinearMap) (Rep.hom_id (res β M))).symm

variable {M} in
/-- Conjugation and restriction is natural in the coefficients: a morphism `φ : M ⟶ N` of
`G`-representations commutes with `conjRes`. -/
@[reassoc]
public theorem map_comp_conjRes {N : Rep k G} (φ : M ⟶ N) (n : ℕ) :
    map (MonoidHom.id A) ((resFunctor A.subtype).map φ) n ≫ conjRes N A β g h n =
      conjRes M A β g h n ≫ map (MonoidHom.id B) ((resFunctor β).map φ) n := by
  rw [conjRes_def, conjRes_def, ← map_comp, ← map_comp]
  refine map_congr rfl ?_ n
  ext a
  simp only [Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap, conjResCoeff_hom_toLinearMap,
    LinearMap.comp_apply]
  -- `φ` intertwines the actions of `g` on `M` and on `N`.
  exact (hom_comm_apply φ g a).symm

/-- Conjugation and restriction composes: for a homomorphism `γ : G' →* G`, conjugation and
restriction by `g` from `A` to a subgroup `L` of `G'`, followed by conjugation and restriction
by `k : G'` from `L` along `β' : B' →* G'`, is conjugation and restriction by `γ k * g` from `A`
along `γ.comp β'`. -/
@[reassoc]
public theorem conjRes_comp_conjRes {G' : Type u} [Group G'] (γ : G' →* G) (L : Subgroup G')
    (β' : B' →* G') (k : G') (hg : ∀ y : L, g⁻¹ * γ.comp L.subtype y * g ∈ A)
    (hk : ∀ b, k⁻¹ * β' b * k ∈ L) (n : ℕ) :
    conjRes M A (γ.comp L.subtype) g hg n ≫ conjRes (res γ M) L β' k hk n =
      conjRes M A (γ.comp β') (γ k * g)
        (fun b ↦ by simpa [mul_assoc] using hg ⟨_, hk b⟩) n := by
  rw [conjRes_def, conjRes_def, conjRes_def, ← map_comp]
  refine map_congr (MonoidHom.ext fun b ↦ Subtype.ext ?_) ?_ n
  · simp [mul_assoc]
  · ext x
    simp only [Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap,
      conjResCoeff_hom_toLinearMap, LinearMap.comp_apply, res_obj_ρ, MonoidHom.coe_comp,
      Function.comp_apply, map_mul, mul_apply_eq_comp]

/-- Conjugation by `g` on the cohomology of a normal subgroup `N` is conjugation and restriction
from `N` to itself along the inclusion of `N`. -/
public theorem conjNormalMap_eq_conjRes (N : Subgroup G) [N.Normal] (n : ℕ) :
    conjNormalMap N M g n =
      conjRes M N N.subtype g (fun y ↦ ‹N.Normal›.conj_mem' (N.subtype y) y.property g) n := by
  rw [conjNormalMap_def, conjRes_def]
  refine map_congr (MonoidHom.ext fun y ↦ Subtype.ext ?_) ?_ n
  · simp
  · ext a
    rw [conjResCoeff_hom_toLinearMap, Representation.IntertwiningMap.toLinearMap_apply,
      conjNormalCoeff_hom_apply]

end TauCeti.groupCohomology

namespace Subgroup

variable (H : Subgroup G) (A : Rep k G)

/-- Conjugation by `g` on cohomology is conjugation and restriction from `H` to `gHg⁻¹` along the
inclusion of `gHg⁻¹`. -/
public theorem groupCohomologyConj_eq_conjRes (g : G) (n : ℕ) :
    groupCohomologyConj H A g n =
      TauCeti.groupCohomology.conjRes A H (MulAut.conj g • H).subtype g
        (fun x ↦ by
          simpa only [coe_subtype, MulAut.smul_def, MulAut.conj_inv_apply] using
            mem_pointwise_smul_iff_inv_smul_mem.1 x.property) n := by
  rw [groupCohomologyConj_eq_map, TauCeti.groupCohomology.conjRes_def]
  refine groupCohomology.map_congr (MonoidHom.ext fun x ↦ Subtype.ext ?_) ?_ n
  · simp [equivSMul_conj_symm_apply_coe]
  · rw [groupCohomologyConjCoeff_hom_toLinearMap,
      TauCeti.groupCohomology.conjResCoeff_hom_toLinearMap]

end Subgroup
