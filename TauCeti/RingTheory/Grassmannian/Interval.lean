/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.RingTheory.Grassmannian.Map
public import TauCeti.RingTheory.Grassmannian.Comap
import TauCeti.LinearAlgebra.TensorProduct.Tower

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
@[expose]
noncomputable def flagInterval : G(e, V.toSubmodule; A) :=
  U.comapOfInjective V.toSubmodule.subtype V.toSubmodule.subtype_injective V
    V.toSubmodule.range_subtype.symm h

/-- The quotient module of two nested kernels. -/
noncomputable abbrev flagIntervalModule := V.toSubmodule ⧸ (flagInterval U V h).toSubmodule

/-- Rank-`r` quotients of `B ⊗[A] (V / U)` classify intermediate kernels of corank
`r + d` between the two base-changed steps. -/
noncomputable def flagIntervalEquiv (r : ℕ) (B : Type*) [CommRing B] [Algebra A B] :
    G(r, B ⊗[A] flagIntervalModule U V h; B) ≃
      {W : G(r + d, B ⊗[A] M; B) // W.toSubmodule ≤ (V.baseChange B).toSubmodule ∧
        (U.baseChange B).toSubmodule ≤ W.toSubmodule} := by
  let K := (flagInterval U V h).toSubmodule
  let i := V.toSubmodule.subtype
  let E := mapEquivOfInjectiveBaseChange r i V.toSubmodule.subtype_injective V
    V.toSubmodule.range_subtype.symm B
  have hK : K.map i = U.toSubmodule := by
    simp only [K, i, flagInterval, toSubmodule_comapOfInjective]
    exact Submodule.map_comap_eq_self (h.trans V.toSubmodule.range_subtype.ge)
  refine ((K.mkQ.baseChange B).grassmannianComapEquiv
    (K.mkQ.baseChange_surjective B K.mkQ_surjective)).trans ?_
  refine (Equiv.subtypeEquiv E ?_).trans (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun W : G(r + d, B ⊗[A] M; B) ↦ W.toSubmodule ≤ (V.baseChange B).toSubmodule)
    (fun W ↦ (U.baseChange B).toSubmodule ≤ W.toSubmodule))
  intro W
  rw [LinearMap.ker_baseChange_of_surjective B _ K.mkQ_surjective, Submodule.ker_mkQ,
    toSubmodule_baseChange, ← hK, Submodule.baseChange_map]
  simp only [E, mapEquivOfInjectiveBaseChange_apply_val, toSubmodule_mapOfInjectiveBaseChange]
  exact (Submodule.map_le_map_iff_of_injective
    (i.baseChange_injective_of_toSubmodule_eq_range V.toSubmodule.subtype_injective
      V V.toSubmodule.range_subtype.symm) _ _).symm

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
    LinearMap.grassmannianComapEquiv_apply_val]
  exact mapEquivOfInjectiveBaseChange_apply_val _ _ _ _ _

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

/-- Extending a kernel in `A ⊗ M` along the tower `R → A → B` is the Grassmannian
functor applied to `A → B`, after the tensor associativity identification. -/
theorem baseChangeEquiv_baseChange {k : ℕ} (U : G(k, A ⊗[R] M; A)) :
    baseChangeEquiv A (U.baseChange B) = map (IsScalarTower.toAlgHom R A B) U := by
  ext : 1
  rw [toSubmodule_baseChangeEquiv, toSubmodule_baseChange, Submodule.baseChange_eq_span,
    Submodule.map_span, map_toSubmodule_eq_span, Submodule.map_coe, Set.image_image]
  refine congrArg (Submodule.span B) (Set.image_congr fun x _ ↦ ?_)
  simp [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor]

/-- Transport by `B ⊗[A] (A ⊗[R] M) ≃ B ⊗[R] M` preserves and reflects containment
of kernels. -/
theorem baseChangeEquiv_le_iff {k l : ℕ}
    (U : G(k, B ⊗[A] (A ⊗[R] M); B)) (V : G(l, B ⊗[A] (A ⊗[R] M); B)) :
    (baseChangeEquiv A U).toSubmodule ≤ (baseChangeEquiv A V).toSubmodule ↔
      U.toSubmodule ≤ V.toSubmodule := by
  rw [toSubmodule_baseChangeEquiv, toSubmodule_baseChangeEquiv]
  exact Submodule.map_le_map_iff_of_injective
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B M).injective _ _

variable {d e : ℕ} (U : G(e + d, A ⊗[R] M; A)) (V : G(d, A ⊗[R] M; A))
  (h : U.toSubmodule ≤ V.toSubmodule)

/-- For two steps in `A ⊗[R] M`, classify intermediate kernels in `B ⊗[R] M` between
their images under the Grassmannian functor. -/
@[expose]
noncomputable def flagIntervalMapEquiv (r : ℕ) :
    G(r, B ⊗[A] flagIntervalModule U V h; B) ≃
      {W : G(r + d, B ⊗[R] M; B) //
        W.toSubmodule ≤ (map (IsScalarTower.toAlgHom R A B) V).toSubmodule ∧
        (map (IsScalarTower.toAlgHom R A B) U).toSubmodule ≤ W.toSubmodule} := by
  refine (flagIntervalEquiv U V h r B).trans (Equiv.subtypeEquiv (baseChangeEquiv A) ?_)
  intro W
  rw [← baseChangeEquiv_baseChange, ← baseChangeEquiv_baseChange, baseChangeEquiv_le_iff,
    baseChangeEquiv_le_iff]

variable {B}

/-- Transport to the original ground ring preserves functoriality in the test algebra. -/
@[simp]
theorem map_flagIntervalMapEquiv {C : Type w} [CommRing C] [Algebra R C] [Algebra A C]
    [IsScalarTower R A C] {r : ℕ} (f : B →ₐ[A] C)
    (S : G(r, B ⊗[A] flagIntervalModule U V h; B)) :
    map (f.restrictScalars R) (flagIntervalMapEquiv B U V h r S).val =
      (flagIntervalMapEquiv C U V h r (map f S)).val := by
  simp only [flagIntervalMapEquiv, Equiv.trans_apply, Equiv.subtypeEquiv_apply,
    ← baseChangeEquiv_map, map_flagIntervalEquiv]

end Tower

end Module.Grassmannian
