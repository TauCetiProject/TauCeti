/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.RingTheory.Grassmannian.Map
public import TauCeti.RingTheory.Grassmannian.Comap

/-!
# Refining an interval of a flag over an affine base

Fix two nested quotient kernels `U ≤ V` of an ambient module. Over every coefficient algebra
`B`, rank-`r` quotients of `B ⊗ (V / U)` identify with intermediate kernels of the prescribed
corank. The identification commutes with arbitrary algebra maps. This uses the projective
quotients in the Grassmannian data and requires no flatness assumption on the algebra maps.

For a tower `R → A → B`, `flagIntervalMapEquiv` treats the case where the two kernels
are given in `A ⊗[R] M` and the intermediate step is sought in `B ⊗[R] M`.
-/

public section

universe u v w

open scoped TensorProduct

namespace Module.Grassmannian

section Interval

variable {A : Type u} {M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  {d e : ℕ} (U : G(e + d, M; A)) (V : G(d, M; A))
  (h : U.toSubmodule ≤ V.toSubmodule)

/-- The rank-`e` quotient of `V` with kernel `U`. -/
noncomputable def flagInterval : G(e, V.toSubmodule; A) :=
  U.comapOfInjective V.toSubmodule.subtype V.toSubmodule.subtype_injective V
    V.toSubmodule.range_subtype.symm h

/-- The kernel inside `V` is the inverse image of `U` under the inclusion. -/
@[simp]
theorem toSubmodule_flagInterval :
    (flagInterval U V h).toSubmodule = U.toSubmodule.comap V.toSubmodule.subtype := by
  rw [flagInterval, toSubmodule_comapOfInjective]

/-- The quotient module of two nested kernels. -/
noncomputable abbrev flagIntervalModule := V.toSubmodule ⧸ (flagInterval U V h).toSubmodule

/-- A kernel in `B ⊗[A] V` contains the kernel of the projection to `B ⊗[A] (V / U)`
exactly when its image in the ambient module contains the extension of `U`. -/
theorem ker_baseChange_mkQ_flagInterval_le_iff {B : Type*} [CommRing B] [Algebra A B]
    {r : ℕ} (W : G(r, B ⊗[A] V.toSubmodule; B)) :
    LinearMap.ker ((flagInterval U V h).toSubmodule.mkQ.baseChange B) ≤ W.toSubmodule ↔
      (U.baseChange B).toSubmodule ≤
        (mapEquivOfInjectiveBaseChange r V.toSubmodule.subtype V.toSubmodule.subtype_injective V
          V.toSubmodule.range_subtype.symm B W).val.toSubmodule := by
  have hU : ((flagInterval U V h).toSubmodule.baseChange B).map
      (V.toSubmodule.subtype.baseChange B) = (U.baseChange B).toSubmodule := by
    rw [← Submodule.baseChange_map]
    simp [Submodule.map_comap_subtype, inf_eq_right.mpr h]
  have hi : Function.Injective (V.toSubmodule.subtype.baseChange B) :=
    V.toSubmodule.subtype.baseChange_injective_of_toSubmodule_eq_range
      V.toSubmodule.subtype_injective V V.toSubmodule.range_subtype.symm
  rw [← hU]
  simp only [LinearMap.ker_baseChange_of_surjective B _
      (flagInterval U V h).toSubmodule.mkQ_surjective,
    Submodule.ker_mkQ, mapEquivOfInjectiveBaseChange_apply_val,
    toSubmodule_mapOfInjectiveBaseChange, Submodule.map_le_map_iff_of_injective hi]

/-- Rank-`r` quotients of `B ⊗[A] (V / U)` classify intermediate kernels of corank
`r + d` between the two base-changed steps. -/
noncomputable def flagIntervalEquiv (r : ℕ) (B : Type*) [CommRing B] [Algebra A B] :
    G(r, B ⊗[A] flagIntervalModule U V h; B) ≃
      {W : G(r + d, B ⊗[A] M; B) // W.toSubmodule ≤ (V.baseChange B).toSubmodule ∧
        (U.baseChange B).toSubmodule ≤ W.toSubmodule} :=
  (((flagInterval U V h).toSubmodule.mkQ.baseChange B).grassmannianComapEquiv
    ((flagInterval U V h).toSubmodule.mkQ.baseChange_surjective B
      (flagInterval U V h).toSubmodule.mkQ_surjective)).trans <|
    (Equiv.subtypeEquiv (mapEquivOfInjectiveBaseChange r V.toSubmodule.subtype
      V.toSubmodule.subtype_injective V V.toSubmodule.range_subtype.symm B)
      (ker_baseChange_mkQ_flagInterval_le_iff U V h)).trans <|
      Equiv.subtypeSubtypeEquivSubtypeInter
        (fun W : G(r + d, B ⊗[A] M; B) ↦ W.toSubmodule ≤ (V.baseChange B).toSubmodule)
        (fun W ↦ (U.baseChange B).toSubmodule ≤ W.toSubmodule)

/-- An intermediate kernel is obtained by inverse image along the projection onto
the interval, followed by image along the inclusion of the larger step. -/
theorem flagIntervalEquiv_apply_val {B : Type*} [CommRing B] [Algebra A B] {r : ℕ}
    (S : G(r, B ⊗[A] flagIntervalModule U V h; B)) :
    (flagIntervalEquiv U V h r B S).val =
      (S.comap ((flagInterval U V h).toSubmodule.mkQ.baseChange B)
        ((flagInterval U V h).toSubmodule.mkQ.baseChange_surjective B
          (flagInterval U V h).toSubmodule.mkQ_surjective)).mapOfInjectiveBaseChange
            V.toSubmodule.subtype V.toSubmodule.subtype_injective V
              V.toSubmodule.range_subtype.symm := by
  simp only [flagIntervalEquiv, Equiv.trans_apply, Equiv.subtypeEquiv_apply,
    Equiv.subtypeSubtypeEquivSubtypeInter_apply_coe, LinearMap.grassmannianComapEquiv_apply_val,
    mapEquivOfInjectiveBaseChange_apply_val]

/-- Pull the kernel of `S` back along the quotient projection to `B ⊗[A] V`,
then take its image under the inclusion into `B ⊗[A] M`. -/
@[simp]
theorem toSubmodule_flagIntervalEquiv_apply {B : Type*} [CommRing B] [Algebra A B] {r : ℕ}
    (S : G(r, B ⊗[A] flagIntervalModule U V h; B)) :
    (flagIntervalEquiv U V h r B S).val.toSubmodule =
      (S.toSubmodule.comap ((flagInterval U V h).toSubmodule.mkQ.baseChange B)).map
        (V.toSubmodule.subtype.baseChange B) := by
  rw [flagIntervalEquiv_apply_val, toSubmodule_mapOfInjectiveBaseChange, toSubmodule_comap]

/-- Recover the kernel in the interval by pulling back along the inclusion of `V`,
then taking the image along the quotient projection. -/
@[simp]
theorem toSubmodule_flagIntervalEquiv_symm_apply {B : Type*} [CommRing B] [Algebra A B]
    {r : ℕ} (W : {W : G(r + d, B ⊗[A] M; B) // W.toSubmodule ≤ (V.baseChange B).toSubmodule ∧
      (U.baseChange B).toSubmodule ≤ W.toSubmodule}) :
    ((flagIntervalEquiv U V h r B).symm W).toSubmodule =
      (W.val.toSubmodule.comap (V.toSubmodule.subtype.baseChange B)).map
        ((flagInterval U V h).toSubmodule.mkQ.baseChange B) := by
  simp only [flagIntervalEquiv, Equiv.symm_trans_apply, Equiv.subtypeEquiv_symm,
    Equiv.subtypeEquiv_apply, LinearMap.grassmannianComapEquiv_symm_apply, toSubmodule_descend,
    toSubmodule_mapEquivOfInjectiveBaseChange_symm_apply,
    Equiv.subtypeSubtypeEquivSubtypeInter_symm_apply_coe_coe]

/-- Refinement of an interval commutes with change of the coefficient algebra. -/
@[simp]
theorem map_flagIntervalEquiv {B C : Type w} [CommRing B] [Algebra A B] [CommRing C]
    [Algebra A C] {r : ℕ} (f : B →ₐ[A] C)
    (S : G(r, B ⊗[A] flagIntervalModule U V h; B)) :
    map f (flagIntervalEquiv U V h r B S).val =
      (flagIntervalEquiv U V h r C (map f S)).val := by
  simp only [flagIntervalEquiv_apply_val, map_mapOfInjectiveBaseChange,
    map_comap_baseChange S _ (flagInterval U V h).toSubmodule.mkQ_surjective f]

end Interval

section Tower

variable {R : Type u} {A : Type w} {M : Type v} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M]
  (B : Type w) [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

variable {d e : ℕ} (U : G(e + d, A ⊗[R] M; A)) (V : G(d, A ⊗[R] M; A))
  (h : U.toSubmodule ≤ V.toSubmodule)

private theorem flagInterval_baseChangeEquiv_iff {r : ℕ} (W : G(r + d, B ⊗[A] (A ⊗[R] M); B)) :
    (W.toSubmodule ≤ (V.baseChange B).toSubmodule ∧
      (U.baseChange B).toSubmodule ≤ W.toSubmodule) ↔
    ((baseChangeEquiv A W).toSubmodule ≤ (map (IsScalarTower.toAlgHom R A B) V).toSubmodule ∧
      (map (IsScalarTower.toAlgHom R A B) U).toSubmodule ≤ (baseChangeEquiv A W).toSubmodule) := by
  rw [← baseChangeEquiv_baseChange, ← baseChangeEquiv_baseChange]
  simp only [toSubmodule_baseChangeEquiv, Submodule.map_le_map_iff_of_injective
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B M).injective]

/-- For two steps in `A ⊗[R] M`, classify intermediate kernels in `B ⊗[R] M` between
their images under the Grassmannian functor. -/
noncomputable def flagIntervalMapEquiv (r : ℕ) :
    G(r, B ⊗[A] flagIntervalModule U V h; B) ≃
      {W : G(r + d, B ⊗[R] M; B) //
        W.toSubmodule ≤ (map (IsScalarTower.toAlgHom R A B) V).toSubmodule ∧
        (map (IsScalarTower.toAlgHom R A B) U).toSubmodule ≤ W.toSubmodule} :=
  (flagIntervalEquiv U V h r B).trans
    (Equiv.subtypeEquiv (baseChangeEquiv A) (flagInterval_baseChangeEquiv_iff B U V))

variable {B}

/-- Refining over the tower transports the intermediate kernel by tensor cancellation. -/
theorem flagIntervalMapEquiv_apply_val {r : ℕ}
    (S : G(r, B ⊗[A] flagIntervalModule U V h; B)) :
    (flagIntervalMapEquiv B U V h r S).val =
      baseChangeEquiv A (flagIntervalEquiv U V h r B S).val := by
  simp only [flagIntervalMapEquiv, Equiv.trans_apply, Equiv.subtypeEquiv_apply]

/-- In the tower, the image map for the inserted kernel is the inclusion of `V`
followed by tensor cancellation. -/
@[simp]
theorem toSubmodule_flagIntervalMapEquiv_apply {r : ℕ}
    (S : G(r, B ⊗[A] flagIntervalModule U V h; B)) :
    (flagIntervalMapEquiv B U V h r S).val.toSubmodule =
      (S.toSubmodule.comap
          (((flagInterval U V h).toSubmodule.mkQ (M := V.toSubmodule)).baseChange B)).map
        ((TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B M).toLinearMap ∘ₗ
          V.toSubmodule.subtype.baseChange B) := by
  simp only [flagIntervalMapEquiv_apply_val, toSubmodule_baseChangeEquiv,
    toSubmodule_flagIntervalEquiv_apply, Submodule.map_comp]

/-- Over a tower, pull the intermediate kernel back to `B ⊗[A] V` along the inclusion
followed by tensor cancellation, then project to `B ⊗[A] (V / U)`. -/
@[simp]
theorem toSubmodule_flagIntervalMapEquiv_symm_apply {r : ℕ}
    (W : {W : G(r + d, B ⊗[R] M; B) //
      W.toSubmodule ≤ (map (IsScalarTower.toAlgHom R A B) V).toSubmodule ∧
      (map (IsScalarTower.toAlgHom R A B) U).toSubmodule ≤ W.toSubmodule}) :
    ((flagIntervalMapEquiv B U V h r).symm W).toSubmodule =
      Submodule.map (((flagInterval U V h).toSubmodule.mkQ (M := V.toSubmodule)).baseChange B)
        (W.val.toSubmodule.comap
          ((TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B M).toLinearMap ∘ₗ
            V.toSubmodule.subtype.baseChange B)) := by
  have hW := toSubmodule_baseChangeEquiv A ((baseChangeEquiv A).symm W.val)
  rw [Equiv.apply_symm_apply] at hW
  simp only [flagIntervalMapEquiv, Equiv.symm_trans_apply, Equiv.subtypeEquiv_symm,
    Equiv.subtypeEquiv_apply, toSubmodule_flagIntervalEquiv_symm_apply, Submodule.comap_comp,
    hW, Submodule.comap_map_eq_of_injective
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B M).injective]

/-- Transport to the original ground ring preserves functoriality in the test algebra. -/
@[simp]
theorem map_flagIntervalMapEquiv {C : Type w} [CommRing C] [Algebra R C] [Algebra A C]
    [IsScalarTower R A C] {r : ℕ} (f : B →ₐ[A] C)
    (S : G(r, B ⊗[A] flagIntervalModule U V h; B)) :
    map (f.restrictScalars R) (flagIntervalMapEquiv B U V h r S).val =
      (flagIntervalMapEquiv C U V h r (map f S)).val := by
  simp only [flagIntervalMapEquiv_apply_val, ← baseChangeEquiv_map, map_flagIntervalEquiv]

end Tower

end Module.Grassmannian
