/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Action
public import TauCeti.LinearAlgebra.FreeModule.RegularRightModule
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Projective
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.RightDual.Matrix
public import TauCeti.RingTheory.CyclicCohomology.PrecyclicBar.Morita

/-!
# Maps of mixed complexes induced by bimodules

Let `A` and `B` be algebras over a commutative ring `R`, and let `X` be an `R`-central
`(A, B)`-bimodule which is finitely generated and projective as a right `B`-module. Then `X` induces
a morphism `C(X)` from the mixed cone of `A` to that of `B` in the derived category of mixed
complexes, and hence maps on Hochschild, cyclic, negative cyclic and periodic cyclic homology. For a
finite dual basis `(vᵢ, fᵢ)` of `X` as a right module, it is represented by the homomorphism
`a ↦ (fᵢ(a vⱼ))ᵢⱼ` from `A` to matrices over `B`, followed by the generalized trace.

The morphism `C(X)` does not depend on the dual basis, and isomorphic bimodules give the same
morphism. The bimodule `B`, on which `A` acts through a homomorphism `φ : A → B`, gives the map
induced by `φ`, and a balanced tensor product of bimodules gives the composition. Consequently a
pair of mutually inverse bimodules gives mutually inverse isomorphisms: this is Morita invariance,
with the isomorphism described by the bimodule.

## Main definitions

* `TauCeti.bimoduleMixedConeMap`: the morphism `C(X)`.
* `TauCeti.bimoduleMixedConeIso`: the isomorphism given by a pair of inverse bimodules.

## Main results

* `TauCeti.bimoduleMixedConeMap_eq`: the description of `C(X)` in any finite dual basis.
* `TauCeti.bimoduleMixedConeMap_congr`: isomorphic bimodules induce the same morphism.
* `TauCeti.bimoduleMixedConeMap_of_algHom`, `TauCeti.bimoduleMixedConeMap_self`: the bimodule of a
  homomorphism of algebras, and the identity bimodule.
* `TauCeti.bimoduleMixedConeMap_pi`: the bimodule of column vectors gives the generalized trace.
* `TauCeti.bimoduleMixedConeMap_tensor`: `C(X ⊗_B Y)` is `C(X)` followed by `C(Y)`.

## References

* B. Keller, *Invariance and localization for cyclic homology of DG algebras*, J. Pure Appl.
  Algebra 123 (1998), §2.4. Keller treats differential graded bimodules, and constructs `C(X)`
  through the endomorphism algebra of `B ⊕ X`.
* R. McCarthy, *Morita equivalence and cyclic homology*, C. R. Acad. Sci. Paris Sér. I Math. 307
  (1988), 211–215.
-/

public section

open CategoryTheory MulOpposite

namespace TauCeti

open BimoduleRightDual

universe w v u

variable (R : Type u) [CommRing R] (A B D : Type v) [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [Ring D] [Algebra R D] [(MixedComplex.quasiIso (ModuleCat.{max u v} R)).HasLocalization.{w}]

section Basic

variable (X : Type*) [AddCommGroup X] [Module R X] [Module A X] [Module Bᵐᵒᵖ X]
  [SMulCommClass A Bᵐᵒᵖ X] [IsScalarTower R A X] [IsScalarTower R Bᵐᵒᵖ X]
  [Module.Finite Bᵐᵒᵖ X] [Module.Projective Bᵐᵒᵖ X]

/-- **The morphism of mixed cones induced by a bimodule.** Let `X` be an `R`-central
`(A, B)`-bimodule which is finitely generated and projective as a right `B`-module. This is the
morphism in the derived category of mixed complexes represented by the homomorphism
`a ↦ (fᵢ(a vⱼ))ᵢⱼ` to matrices over `B`, followed by the generalized trace, for any finite dual
basis `(vᵢ, fᵢ)` of `X`. See `TauCeti.bimoduleMixedConeMap_eq`. -/
noncomputable def bimoduleMixedConeMap :
    (MixedComplex.DerivedCategory.Q.{w} (ModuleCat.{max u v} R)).obj (precyclicBar R A).mixedCone ⟶
      (MixedComplex.DerivedCategory.Q.{w} (ModuleCat.{max u v} R)).obj
        (precyclicBar R B).mixedCone :=
  let h := exists_sum_op_dual_smul_eq (S := B) (V := X)
  (MixedComplex.DerivedCategory.Q.{w} _).map (PrecyclicObject.mixedConeMap
    (precyclicBarMap (matrixHom R A h.choose_spec.choose h.choose_spec.choose_spec.choose
      h.choose_spec.choose_spec.choose_spec) ≫ precyclicBarMatrixTrace R B _))

variable {R A B X} {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Module.Finite Bᵐᵒᵖ X] [Module.Projective Bᵐᵒᵖ X] in
/-- The homomorphisms to matrices given by isomorphic bimodules, in any dual bases, agree in the
derived category of mixed complexes after the generalized trace. -/
private lemma Q_map_matrixHom_eq {Y : Type*} [AddCommGroup Y] [Module R Y] [Module A Y]
    [Module Bᵐᵒᵖ Y] [SMulCommClass A Bᵐᵒᵖ Y] [IsScalarTower R A Y] [IsScalarTower R Bᵐᵒᵖ Y]
    (e : X ≃ₗ[Bᵐᵒᵖ] Y) (he : ∀ (a : A) x, e (a • x) = a • e x)
    (v : ι → X) (f : ι → BimoduleRightDual B X) (h : ∀ x, ∑ i, op (f i x) • v i = x)
    (w : κ → Y) (g : κ → BimoduleRightDual B Y) (h' : ∀ y, ∑ j, op (g j y) • w j = y) :
    (MixedComplex.DerivedCategory.Q.{w} (ModuleCat.{max u v} R)).map (PrecyclicObject.mixedConeMap
        (precyclicBarMap (matrixHom R A v f h) ≫ precyclicBarMatrixTrace R B ι)) =
      (MixedComplex.DerivedCategory.Q.{w} _).map (PrecyclicObject.mixedConeMap
        (precyclicBarMap (matrixHom R A w g h') ≫ precyclicBarMatrixTrace R B κ)) := by
  refine Q_map_mixedConeMap_precyclicBarMatrixTrace_eq _ _
    (coordMatrix w f e.symm.toLinearMap) (coordMatrix v g e.toLinearMap) (fun a ↦ ?_) fun a b ↦ ?_
  · rw [matrixHom_apply, matrixHom_apply, coordMatrix_mul_coordMatrix w w g h' f,
      coordMatrix_mul_coordMatrix v w g h' f]
    congr 1
    ext x
    simp [← he]
  · rw [map_mul, coordMatrix_mul_coordMatrix w v f h g, matrixHom_apply, matrixHom_apply,
      coordMatrix_mul_coordMatrix w w g h' g, LinearEquiv.comp_symm, LinearMap.comp_id]

/-- **The morphism induced by a bimodule in any finite dual basis.** -/
theorem bimoduleMixedConeMap_eq (v : ι → X) (f : ι → BimoduleRightDual B X)
    (h : ∀ x, ∑ i, op (f i x) • v i = x) :
    bimoduleMixedConeMap.{w} R A B X =
      (MixedComplex.DerivedCategory.Q.{w} _).map (PrecyclicObject.mixedConeMap
        (precyclicBarMap (matrixHom R A v f h) ≫ precyclicBarMatrixTrace R B ι)) := by
  rw [bimoduleMixedConeMap]
  exact Q_map_matrixHom_eq (.refl _ X) (fun _ _ ↦ by simp) _ _ _ v f h

/-- **Isomorphic bimodules induce the same morphism.** -/
theorem bimoduleMixedConeMap_congr {Y : Type*} [AddCommGroup Y] [Module R Y] [Module A Y]
    [Module Bᵐᵒᵖ Y] [SMulCommClass A Bᵐᵒᵖ Y] [IsScalarTower R A Y] [IsScalarTower R Bᵐᵒᵖ Y]
    [Module.Finite Bᵐᵒᵖ Y] [Module.Projective Bᵐᵒᵖ Y]
    (e : X ≃ₗ[Bᵐᵒᵖ] Y) (he : ∀ (a : A) x, e (a • x) = a • e x) :
    bimoduleMixedConeMap.{w} R A B X = bimoduleMixedConeMap.{w} R A B Y := by
  obtain ⟨m, v, f, h⟩ := exists_sum_op_dual_smul_eq (S := B) (V := X)
  obtain ⟨n, w, g, h'⟩ := exists_sum_op_dual_smul_eq (S := B) (V := Y)
  rw [bimoduleMixedConeMap_eq v f h, bimoduleMixedConeMap_eq w g h']
  exact Q_map_matrixHom_eq e he v f h w g h'

end Basic

section Regular

variable {R A B}

/-- **The bimodule of a homomorphism of algebras.** Let `A` act on `B` from the left through a
homomorphism `φ : A → B`. The morphism induced by the bimodule `B` is the one induced by `φ`. -/
theorem bimoduleMixedConeMap_of_algHom [Module A B] [SMulCommClass A Bᵐᵒᵖ B] [IsScalarTower R A B]
    (φ : A →ₐ[R] B) (hφ : ∀ a b, a • b = φ a * b) :
    bimoduleMixedConeMap.{w} R A B B = (MixedComplex.DerivedCategory.Q.{w} _).map
      (PrecyclicObject.mixedConeMap (precyclicBarMap (φ : A →ₙₐ[R] B))) := by
  have h : matrixHom R A (fun _ : Unit ↦ (1 : B)) (fun _ ↦ LinearMap.id) (fun x ↦ by simp) =
      (Matrix.singleNonUnitalAlgHom R ()).comp (φ : A →ₙₐ[R] B) := by
    ext a
    simp [hφ]
  rw [bimoduleMixedConeMap_eq (fun _ : Unit ↦ (1 : B)) (fun _ ↦ LinearMap.id) fun x ↦ by simp, h,
    precyclicBarMap_comp, Category.assoc, precyclicBarMap_single_comp_precyclicBarMatrixTrace,
    Category.comp_id]

variable (R A) in
/-- **The identity bimodule** `A` induces the identity. -/
@[simp]
theorem bimoduleMixedConeMap_self : bimoduleMixedConeMap.{w} R A A A = 𝟙 _ := by
  have h : ((AlgHom.id R A : A →ₐ[R] A) : A →ₙₐ[R] A) = NonUnitalAlgHom.id R A :=
    NonUnitalAlgHom.ext fun _ ↦ by simp
  rw [bimoduleMixedConeMap_of_algHom (.id R A) fun _ _ ↦ by simp, h, precyclicBarMap_id,
    PrecyclicObject.mixedConeMap_id, CategoryTheory.Functor.map_id]

variable (R B) in
/-- **The bimodule of column vectors** `B^ι`, on which matrices over `B` act from the left, induces
the isomorphism given by the generalized trace. -/
theorem bimoduleMixedConeMap_pi (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    bimoduleMixedConeMap.{w} R (Matrix ι ι B) B (ι → B) =
      (precyclicBarMatrixMixedConeIso.{w} R B ι).hom := by
  have hb (x : ι → B) : ∑ i, op (LinearMap.proj (R := Bᵐᵒᵖ) (φ := fun _ ↦ B) i x) •
      (Pi.single i 1 : ι → B) = x := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h : matrixHom R (Matrix ι ι B) (fun i ↦ (Pi.single i 1 : ι → B))
      (fun i ↦ LinearMap.proj i) hb = NonUnitalAlgHom.id R _ := by
    ext a i j
    simp
  rw [bimoduleMixedConeMap_eq _ _ hb, h, precyclicBarMap_id, Category.id_comp,
    precyclicBarMatrixMixedConeIso_hom]

end Regular

section Tensor

variable (X : Type*) [AddCommGroup X] [Module R X] [Module A X] [Module Bᵐᵒᵖ X]
  [SMulCommClass A Bᵐᵒᵖ X] [IsScalarTower R A X] [IsScalarTower R Bᵐᵒᵖ X]
  [Module.Finite Bᵐᵒᵖ X] [Module.Projective Bᵐᵒᵖ X]

attribute [local instance 100] BalancedTensorProduct.leftModule BalancedTensorProduct.rightModule
  BalancedTensorProduct.leftIsScalarTower BalancedTensorProduct.rightIsScalarTower
  BalancedTensorProduct.outerSMulCommClass

attribute [local instance] BalancedTensorProduct.finite_right BalancedTensorProduct.projective_right

/-- **Tensor products of bimodules induce compositions.** For an `(A, B)`-bimodule `X` and a
`(B, D)`-bimodule `Y`, finitely generated and projective as right modules, the morphism induced by
`X ⊗_B Y` is the one induced by `X` followed by the one induced by `Y`. -/
theorem bimoduleMixedConeMap_tensor (Y : Type*) [AddCommGroup Y] [Module R Y] [Module B Y]
    [Module Dᵐᵒᵖ Y] [SMulCommClass B Dᵐᵒᵖ Y] [IsScalarTower R B Y] [IsScalarTower R Dᵐᵒᵖ Y]
    [Module.Finite Dᵐᵒᵖ Y] [Module.Projective Dᵐᵒᵖ Y] :
    bimoduleMixedConeMap.{w} R A D (BalancedTensorProduct R B X Y) =
      bimoduleMixedConeMap.{w} R A B X ≫ bimoduleMixedConeMap.{w} R B D Y := by
  obtain ⟨m, v, f, h⟩ := exists_sum_op_dual_smul_eq (S := B) (V := X)
  obtain ⟨n, w, g, h'⟩ := exists_sum_op_dual_smul_eq (S := D) (V := Y)
  rw [bimoduleMixedConeMap_eq v f h, bimoduleMixedConeMap_eq w g h',
    bimoduleMixedConeMap_eq _ _ (sum_op_tensorFunctional_smul_tmul R v f h w g h'),
    matrixHom_tensor R v f h w g h', ← Functor.map_comp, ← PrecyclicObject.mixedConeMap_comp]
  congr 2
  rw [precyclicBarMap_comp, precyclicBarMap_comp, Category.assoc,
    precyclicBarMap_compAlgEquiv_comp_precyclicBarMatrixTrace, Category.assoc, Category.assoc,
    precyclicBarMap_mapMatrix_comp_precyclicBarMatrixTrace_assoc]

variable {R A B X} in
/-- **Inverse bimodules induce inverse isomorphisms.** Let `X` be an `(A, B)`-bimodule and `Y` a
`(B, A)`-bimodule, finitely generated and projective as right modules, with isomorphisms of
bimodules `X ⊗_B Y ≅ A` and `Y ⊗_A X ≅ B`. Then the morphisms induced by `X` and `Y` are inverse
isomorphisms between the mixed cones of `A` and `B` in the derived category of mixed complexes. -/
noncomputable def bimoduleMixedConeIso {Y : Type*} [AddCommGroup Y] [Module R Y] [Module B Y]
    [Module Aᵐᵒᵖ Y] [SMulCommClass B Aᵐᵒᵖ Y] [IsScalarTower R B Y] [IsScalarTower R Aᵐᵒᵖ Y]
    [Module.Finite Aᵐᵒᵖ Y] [Module.Projective Aᵐᵒᵖ Y]
    (e : BalancedTensorProduct R B X Y ≃ₗ[Aᵐᵒᵖ] A) (he : ∀ (a : A) z, e (a • z) = a • e z)
    (e' : BalancedTensorProduct R A Y X ≃ₗ[Bᵐᵒᵖ] B) (he' : ∀ (b : B) z, e' (b • z) = b • e' z) :
    (MixedComplex.DerivedCategory.Q.{w} (ModuleCat.{max u v} R)).obj (precyclicBar R A).mixedCone ≅
      (MixedComplex.DerivedCategory.Q.{w} (ModuleCat.{max u v} R)).obj
        (precyclicBar R B).mixedCone where
  hom := bimoduleMixedConeMap R A B X
  inv := bimoduleMixedConeMap R B A Y
  hom_inv_id := by
    rw [← bimoduleMixedConeMap_tensor, bimoduleMixedConeMap_congr e he, bimoduleMixedConeMap_self]
  inv_hom_id := by
    rw [← bimoduleMixedConeMap_tensor, bimoduleMixedConeMap_congr e' he', bimoduleMixedConeMap_self]

section

variable {R A B X} {Y : Type*} [AddCommGroup Y] [Module R Y] [Module B Y] [Module Aᵐᵒᵖ Y]
  [SMulCommClass B Aᵐᵒᵖ Y] [IsScalarTower R B Y] [IsScalarTower R Aᵐᵒᵖ Y] [Module.Finite Aᵐᵒᵖ Y]
  [Module.Projective Aᵐᵒᵖ Y] (e : BalancedTensorProduct R B X Y ≃ₗ[Aᵐᵒᵖ] A)
  (he : ∀ (a : A) z, e (a • z) = a • e z) (e' : BalancedTensorProduct R A Y X ≃ₗ[Bᵐᵒᵖ] B)
  (he' : ∀ (b : B) z, e' (b • z) = b • e' z)

/-- The isomorphism given by inverse bimodules `X` and `Y` is the morphism induced by `X`. -/
-- Not a `simp` lemma: `simp` could no longer cancel the isomorphism against its inverse.
theorem bimoduleMixedConeIso_hom :
    (bimoduleMixedConeIso.{w} e he e' he').hom = bimoduleMixedConeMap.{w} R A B X := (rfl)

/-- The inverse of the isomorphism given by inverse bimodules `X` and `Y` is the morphism induced by
`Y`. -/
theorem bimoduleMixedConeIso_inv :
    (bimoduleMixedConeIso.{w} e he e' he').inv = bimoduleMixedConeMap.{w} R B A Y := (rfl)

end

end Tensor

end TauCeti
