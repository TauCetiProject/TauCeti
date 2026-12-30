/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.HochschildHomology.Commutative
import TauCeti.Algebra.Homology.ModuleCat.BaseChange.Canonical

/-!
# The base change map for Hochschild homology

Let `A → B` be a homomorphism of commutative algebras over a commutative ring `k`. The rings `A`
and `B` act on the Hochschild homology `HHₙ(A/k) = HHₙ(A, A)` and `HHₙ(B/k) = HHₙ(B, B)` through the
coefficients, and there is a `B`-linear comparison map

`B ⊗[A] HHₙ(A/k) → HHₙ(B/k)`, `b ⊗ [c] ↦ b [φ(c)]`,

where `φ(c)` applies `A → B` to every factor of the cycle `c`. It comes from a map of complexes of
`B`-modules `B ⊗[A] C•(A, A) → C•(B, B)`. This file constructs both maps, computes them on chains
and on cycles, and proves transitivity in towers. For `A → B` weakly étale the comparison is
bijective: see `TauCeti.hochschildCommHomologyBaseChange_bijective`, in
`TauCeti.RingTheory.HochschildHomology.Etale.BaseChange`.

The ground ring `k` is fixed throughout. Connes' operator `B` is not `A`-linear, and nothing is
claimed here about cyclic homology.

## Main definitions

* `TauCeti.hochschildCommChainComplexBaseChange`: the map of complexes
  `B ⊗[A] C•(A, A) ⟶ C•(B, B)`.
* `TauCeti.hochschildCommChainComplexExtendScalarsIso`: over `k`, the complex `B ⊗[A] C•(A, A)` is
  the Hochschild complex `C•(A, B)` of `A` with coefficients in `B`.
* `TauCeti.hochschildCommHomologyBaseChange`: the comparison `B ⊗[A] HHₙ(A/k) → HHₙ(B/k)`, for every
  homomorphism `A → B`.

## Main results

* `TauCeti.map_hochschildCommChainComplexBaseChange_comp_restrictScalarsIso_hom`: under this
  identification the comparison of complexes is the map `C•(A, B) ⟶ C•(B, B)` induced by `A → B`.
* `TauCeti.hochschildCommHomologyBaseChange_tmul_homologyπ`,
  `TauCeti.hochschildCommHomologyRestrictScalarsIso_hom_hochschildCommHomologyBaseChange_one_tmul`:
  the comparison in terms of cycles, and in terms of the map induced by `A → B` on Hochschild
  homology over `k`.
* `TauCeti.hochschildCommHomologyBaseChange_bijective_iff`: for `B` flat over `A`, the comparison is
  bijective in degree `n` exactly when the map of complexes is a quasi-isomorphism there.
* `TauCeti.hochschildCommHomologyBaseChange_tmul_hochschildCommHomologyBaseChange_one_tmul`: the
  comparisons are transitive in towers `A → B → C`.

## References

* C. A. Weibel and S. C. Geller, *Étale descent for Hochschild and cyclic homology*, §2.
-/

public section

open CategoryTheory MulOpposite PiTensorProduct
open scoped TensorProduct

namespace TauCeti

universe u

variable (k A B : Type u) [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B]

/-! ### The comparison of chain complexes -/

section Chains

/-- The map `Cₙ(A, A) → Cₙ(B, B)` induced by `A → B`, as an `A`-linear map. -/
private noncomputable def commChainsMap (n : ℕ) :
    hochschildChains k A A n →ₗ[A] hochschildChains k B B n where
  toFun := hochschildChainsMap (IsScalarTower.toAlgHom k A B)
    (IsScalarTower.toAlgHom k A B).toLinearMap n
  map_add' := map_add _
  map_smul' a x := LinearMap.congr_fun
    (f := hochschildChainsMap (IsScalarTower.toAlgHom k A B)
      (IsScalarTower.toAlgHom k A B).toLinearMap n ∘ₗ DistribSMul.toLinearMap k _ a)
    (g := DistribSMul.toLinearMap k _ a ∘ₗ hochschildChainsMap (IsScalarTower.toAlgHom k A B)
      (IsScalarTower.toAlgHom k A B).toLinearMap n)
    (hochschildChains_hom_ext fun m v ↦ by simp [TensorProduct.smul_tmul', Algebra.smul_def]) x

private theorem commChainsMap_apply (n : ℕ) (x : hochschildChains k A A n) :
    commChainsMap k A B n x = hochschildChainsMap (IsScalarTower.toAlgHom k A B)
      (IsScalarTower.toAlgHom k A B).toLinearMap n x :=
  rfl

private theorem hochschildBoundary_commChainsMap (n : ℕ) (x : hochschildChains k A A (n + 1)) :
    hochschildBoundary k B B n (commChainsMap k A B (n + 1) x) =
      commChainsMap k A B n (hochschildBoundary k A A n x) := by
  rw [commChainsMap_apply, commChainsMap_apply]
  exact LinearMap.congr_fun (hochschildBoundary_comp_hochschildChainsMap
    (IsScalarTower.toAlgHom k A B)
    (IsScalarTower.toAlgHom k A B).toLinearMap (map_mul (IsScalarTower.toAlgHom k A B))
    (fun a m ↦ map_mul (IsScalarTower.toAlgHom k A B) m a) n) x

/-- The component `B ⊗[A] Cₙ(A, A) → Cₙ(B, B)`, `b ⊗ c ↦ b φ(c)`, of the comparison of
complexes. -/
private noncomputable def baseChangeX (n : ℕ) :
    (ModuleCat.extendScalars (algebraMap A B)).obj (.of A (hochschildChains k A A n)) ⟶
      .of B (hochschildChains k B B n) :=
  (ModuleCat.extendScalarsAlgebraMapIso _).hom ≫
    ModuleCat.ofHom ((commChainsMap k A B n).liftBaseChange B)

private theorem baseChangeX_comm (n : ℕ) :
    baseChangeX k A B (n + 1) ≫ ModuleCat.ofHom (hochschildCommBoundary k B B n) =
      (ModuleCat.extendScalars (algebraMap A B)).map
        (ModuleCat.ofHom (hochschildCommBoundary k A A n)) ≫ baseChangeX k A B n := by
  rw [baseChangeX, baseChangeX, ModuleCat.extendScalarsAlgebraMapIso_hom_naturality_assoc,
    Category.assoc]
  refine congrArg (_ ≫ ·) (ModuleCat.hom_ext (TensorProduct.AlgebraTensorModule.ext fun b x ↦ ?_))
  simp [hochschildBoundary_commChainsMap]

/-- The comparison `B ⊗[A] C•(A, A) ⟶ C•(B, B)`, `b ⊗ c ↦ b φ(c)`, of complexes of `B`-modules,
where `φ` applies `A → B` to every factor of a chain. -/
noncomputable def hochschildCommChainComplexBaseChange :
    ((ModuleCat.extendScalars (algebraMap A B)).mapHomologicalComplex _).obj
        (hochschildCommChainComplex k A A) ⟶ hochschildCommChainComplex k B B where
  f n := baseChangeX k A B n
  comm' := by
    rintro _ n rfl
    rw [Functor.mapHomologicalComplex_obj_d, hochschildCommChainComplex_d,
      hochschildCommChainComplex_d]
    exact baseChangeX_comm k A B n

private theorem baseChangeX_inv_tmul (n : ℕ) (b : B) (x : hochschildChains k A A n) :
    baseChangeX k A B n
        ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (.of A (hochschildChains k A A n))).inv
          (b ⊗ₜ x)) = b • commChainsMap k A B n x := by
  rw [← ModuleCat.comp_apply, baseChangeX, Iso.inv_hom_id_assoc, ModuleCat.ofHom_apply]
  simp

variable {k A B} in
-- `simp` rewrites the source of the component with `Functor.mapHomologicalComplex_obj_X`, also in
-- implicit type arguments, so the left-hand side is stated in that form through `dsimp% only`, here
-- and in the two lemmas about `hochschildCommChainComplexExtendScalarsIso` below.
/-- The comparison `B ⊗[A] Cₙ(A, A) → Cₙ(B, B)` sends `b ⊗ x` to `b φ(x)`. -/
@[simp]
theorem hochschildCommChainComplexBaseChange_f_inv_tmul (n : ℕ) (b : B)
    (x : (hochschildCommChainComplex k A A).X n) :
    (dsimp% only [Functor.mapHomologicalComplex_obj_X]
      ((hochschildCommChainComplexBaseChange k A B).f n
        ((ModuleCat.extendScalarsAlgebraMapIso (S := B)
          ((hochschildCommChainComplex k A A).X n)).inv (b ⊗ₜ x)))) =
      b • hochschildChainsMap (IsScalarTower.toAlgHom k A B)
        (IsScalarTower.toAlgHom k A B).toLinearMap n x :=
  -- The component of the comparison in degree `n` is `baseChangeX`, and the terms of the complexes
  -- are the modules of chains (`hochschildCommChainComplex_X`), both by definition.
  (baseChangeX_inv_tmul k A B n b x).trans (congrArg (b • ·) (commChainsMap_apply k A B n x))

end Chains

/-! ### The complex with extended scalars as a complex with coefficients -/

section Coefficients

/-- The identification `B ⊗[A] Cₙ(A, A) ≃ Cₙ(A, B)`,
`b ⊗ (a ⊗ a₁ ⊗ ⋯ ⊗ aₙ) ↦ b a ⊗ a₁ ⊗ ⋯ ⊗ aₙ`. -/
private noncomputable def chainsBaseChangeEquiv (n : ℕ) :
    B ⊗[A] hochschildChains k A A n ≃ₗ[k] hochschildChains k A B n :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange k A B B (⨂[k]^n A)).restrictScalars k

private theorem chainsBaseChangeEquiv_tmul (n : ℕ) (b : B) (x : hochschildChains k A A n) :
    chainsBaseChangeEquiv k A B n (b ⊗ₜ x) = hochschildChainsMap (AlgHom.id k A)
      (LinearMap.mulLeft k b ∘ₗ (IsScalarTower.toAlgHom k A B).toLinearMap) n x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
  | tmul a x =>
    rw [hochschildChainsMap_id_eq_rTensor, LinearMap.rTensor_tmul]
    simp [chainsBaseChangeEquiv, Algebra.smul_def, mul_comm]

private theorem hochschildChainsMap_chainsBaseChangeEquiv (n : ℕ)
    (x : B ⊗[A] hochschildChains k A A n) :
    hochschildChainsMap (IsScalarTower.toAlgHom k A B) (LinearMap.id : B →ₗ[k] B) n
        (chainsBaseChangeEquiv k A B n x) =
      (hochschildCommChainComplexBaseChange k A B).f n ((ModuleCat.extendScalarsAlgebraMapIso
        (S := B) ((hochschildCommChainComplex k A A).X n)).inv x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy]
    -- The terms of the complexes are the modules of chains by definition
    -- (`hochschildCommChainComplex_X`), so additivity is applied as a term.
    exact ((congrArg _ (map_add _ x y)).trans (map_add _ _ _)).symm
  | tmul b x =>
    rw [chainsBaseChangeEquiv_tmul]
    refine Eq.trans ?_ (hochschildCommChainComplexBaseChange_f_inv_tmul n b x).symm
    exact LinearMap.congr_fun (f := hochschildChainsMap _ _ n ∘ₗ hochschildChainsMap _ _ n)
      (g := DistribSMul.toLinearMap k _ b ∘ₗ hochschildChainsMap _ _ n)
      (hochschildChains_hom_ext fun m v ↦ by simp [TensorProduct.smul_tmul', Function.comp_def]) x

/-- The components of `hochschildCommChainComplexExtendScalarsIso`. -/
private noncomputable def restrictExtendIsoX (n : ℕ) :
    (ModuleCat.restrictScalars (algebraMap k B)).obj
        ((ModuleCat.extendScalars (algebraMap A B)).obj (.of A (hochschildChains k A A n))) ≅
      .of k (hochschildChains k A B n) :=
  (ModuleCat.restrictScalars (algebraMap k B)).mapIso
      (ModuleCat.extendScalarsAlgebraMapIso (.of A (hochschildChains k A A n))) ≪≫
    ModuleCat.restrictScalarsAlgebraMapIso (R := k) (S := B) (B ⊗[A] hochschildChains k A A n) ≪≫
      (chainsBaseChangeEquiv k A B n).toModuleIso

private theorem restrictExtendIsoX_hom_apply (n : ℕ)
    (x : (ModuleCat.extendScalars (algebraMap A B)).obj (.of A (hochschildChains k A A n))) :
    (restrictExtendIsoX k A B n).hom x = chainsBaseChangeEquiv k A B n
      ((ModuleCat.extendScalarsAlgebraMapIso (.of A (hochschildChains k A A n))).hom x) :=
  -- Composites and `restrictScalars` of morphisms are by definition those of the underlying maps.
  congrArg (chainsBaseChangeEquiv k A B n)
    (ModuleCat.restrictScalarsAlgebraMapIso_hom_apply (R := k) (S := B) _ _)

private theorem hochschildChainsMap_restrictExtendIsoX (n : ℕ)
    (x : (ModuleCat.extendScalars (algebraMap A B)).obj (.of A (hochschildChains k A A n))) :
    hochschildChainsMap (IsScalarTower.toAlgHom k A B) (LinearMap.id : B →ₗ[k] B) n
        ((restrictExtendIsoX k A B n).hom x) =
      (hochschildCommChainComplexBaseChange k A B).f n x := by
  rw [restrictExtendIsoX_hom_apply]
  -- The terms of the complexes are the modules of chains by definition (`hochschildChainComplex_X`,
  -- `hochschildCommChainComplex_X`), so the steps are composed as terms.
  exact (hochschildChainsMap_chainsBaseChangeEquiv k A B n _).trans (congrArg _
    ((ModuleCat.extendScalarsAlgebraMapIso (S := B)
      (.of A (hochschildChains k A A n))).hom_inv_id_apply x))

variable [Module Aᵐᵒᵖ B] [IsCentralScalar A B]

private theorem hochschildBoundary_chainsBaseChangeEquiv (n : ℕ)
    (x : B ⊗[A] hochschildChains k A A (n + 1)) :
    hochschildBoundary k A B n (chainsBaseChangeEquiv k A B (n + 1) x) =
      chainsBaseChangeEquiv k A B n ((hochschildCommBoundary k A A n).baseChange B x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b x =>
    rw [LinearMap.baseChange_tmul, chainsBaseChangeEquiv_tmul, chainsBaseChangeEquiv_tmul,
      hochschildCommBoundary_apply]
    exact LinearMap.congr_fun (hochschildBoundary_comp_hochschildChainsMap (AlgHom.id k A)
      (LinearMap.mulLeft k b ∘ₗ (IsScalarTower.toAlgHom k A B).toLinearMap)
      (fun a m ↦ by simp [Algebra.smul_def, mul_left_comm])
      (fun a m ↦ by simp [Algebra.smul_def, mul_left_comm, mul_comm]) n) x

/-- Over `k`, the complex `B ⊗[A] C•(A, A)` is the Hochschild chain complex of `A` with coefficients
in the symmetric bimodule `B`, by `b ⊗ (a ⊗ x) ↦ b a ⊗ x`. -/
noncomputable def hochschildCommChainComplexExtendScalarsIso :
    ((ModuleCat.restrictScalars (algebraMap k B)).mapHomologicalComplex _).obj
      (((ModuleCat.extendScalars (algebraMap A B)).mapHomologicalComplex _).obj
        (hochschildCommChainComplex k A A)) ≅ hochschildChainComplex k A B :=
  HomologicalComplex.Hom.isoOfComponents (restrictExtendIsoX k A B) <| by
    rintro _ n rfl
    rw [hochschildChainComplex_d, Functor.mapHomologicalComplex_obj_d,
      Functor.mapHomologicalComplex_obj_d, hochschildCommChainComplex_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    -- Composites in `ModuleCat` are by definition composites of the underlying maps, so the steps
    -- are composed as terms.
    refine (congrArg (hochschildBoundary k A B n)
      (restrictExtendIsoX_hom_apply k A B (n + 1) x)).trans <|
        (hochschildBoundary_chainsBaseChangeEquiv k A B n _).trans <|
        .trans (congrArg (chainsBaseChangeEquiv k A B n) ?_)
          (restrictExtendIsoX_hom_apply k A B n _).symm
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality (S := B)
        (ModuleCat.ofHom (hochschildCommBoundary k A A n)))) x).symm

variable {k A B} in
/-- The identification `B ⊗[A] Cₙ(A, A) ≅ Cₙ(A, B)` sends `b ⊗ x` to the image of `x` under
`a ↦ b a` on the coefficients. -/
@[simp]
theorem hochschildCommChainComplexExtendScalarsIso_hom_f_inv_tmul (n : ℕ) (b : B)
    (x : (hochschildCommChainComplex k A A).X n) :
    (dsimp% only [Functor.mapHomologicalComplex_obj_X]
      ((hochschildCommChainComplexExtendScalarsIso k A B).hom.f n
        ((ModuleCat.extendScalarsAlgebraMapIso (S := B)
          ((hochschildCommChainComplex k A A).X n)).inv (b ⊗ₜ x)))) =
      hochschildChainsMap (AlgHom.id k A)
        (LinearMap.mulLeft k b ∘ₗ (IsScalarTower.toAlgHom k A B).toLinearMap) n x := by
  -- The component of `isoOfComponents` in degree `n` is by definition the given isomorphism, and
  -- the terms of the complexes are the modules of chains (`hochschildCommChainComplex_X`).
  exact (restrictExtendIsoX_hom_apply k A B n _).trans <|
    (congrArg (chainsBaseChangeEquiv k A B n) ((ModuleCat.extendScalarsAlgebraMapIso (S := B)
      (.of A (hochschildChains k A A n))).inv_hom_id_apply (b ⊗ₜ x))).trans
        (chainsBaseChangeEquiv_tmul k A B n b x)

variable {k A B} in
/-- The inverse identification `Cₙ(A, B) ≅ B ⊗[A] Cₙ(A, A)` sends `b ⊗ x` to `b ⊗ (1 ⊗ x)`. -/
@[simp]
theorem hochschildCommChainComplexExtendScalarsIso_inv_f_tmul (n : ℕ) (b : B) (x : ⨂[k]^n A) :
    (dsimp% only [Functor.mapHomologicalComplex_obj_X]
      ((hochschildCommChainComplexExtendScalarsIso k A B).inv.f n (b ⊗ₜ[k] x))) =
      (ModuleCat.extendScalarsAlgebraMapIso (S := B) (.of A (hochschildChains k A A n))).inv
        (b ⊗ₜ ((1 : A) ⊗ₜ[k] x)) := by
  have h := hochschildCommChainComplexExtendScalarsIso_hom_f_inv_tmul n b ((1 : A) ⊗ₜ[k] x)
  rw [hochschildChainsMap_id_eq_rTensor, LinearMap.rTensor_tmul, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, map_one, LinearMap.mulLeft_apply, mul_one] at h
  -- By definition, `HomologicalComplex.eval` sends a morphism to its component in degree `n`, and
  -- the terms of the complexes are the modules of chains (`hochschildCommChainComplex_X`,
  -- `hochschildChainComplex_X`).
  exact (congrArg ((hochschildCommChainComplexExtendScalarsIso k A B).inv.f n) h).symm.trans
    (((HomologicalComplex.eval _ _ n).mapIso
      (hochschildCommChainComplexExtendScalarsIso k A B)).hom_inv_id_apply _)

variable {k A B} in
/-- Under the identification of `B ⊗[A] C•(A, A)` with `C•(A, B)`, the comparison is the map
`C•(A, B) ⟶ C•(B, B)` induced by `A → B` and the identity of the coefficients. -/
theorem map_hochschildCommChainComplexBaseChange_comp_restrictScalarsIso_hom :
    ((ModuleCat.restrictScalars (algebraMap k B)).mapHomologicalComplex _).map
        (hochschildCommChainComplexBaseChange k A B) ≫
      (hochschildCommChainComplexRestrictScalarsIso k B B).hom =
    (hochschildCommChainComplexExtendScalarsIso k A B).hom ≫
      hochschildChainComplexMap (IsScalarTower.toAlgHom k A B) LinearMap.id
        (by simp [Algebra.smul_def]) (by simp [Algebra.smul_def, mul_comm]) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  -- Both sides send `x`, regarded as an element of `B ⊗[A] Cₙ(A, A)`, to its image in `Cₙ(B, B)`.
  -- The component of `isoOfComponents` in degree `n` is by definition the given isomorphism.
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  exact (hochschildCommChainComplexRestrictScalarsIso_hom_f_apply n _).trans
    ((hochschildChainsMap_restrictExtendIsoX k A B n x).symm.trans
      (LinearMap.congr_fun (hochschildChainComplexMap_f_hom _ _ _ _ n) _).symm)

end Coefficients

/-! ### The comparison on homology -/

section Homology

/-- The `B`-linear comparison `B ⊗[A] HHₙ(A/k) → HHₙ(B/k)`, `b ⊗ [c] ↦ b [φ(c)]`, attached to a
homomorphism `A → B` of commutative `k`-algebras, where `φ` applies `A → B` to every factor of the
cycle `c`. -/
noncomputable def hochschildCommHomologyBaseChange (n : ℕ) :
    B ⊗[A] hochschildCommHomology k A A n →ₗ[B] hochschildCommHomology k B B n :=
  (HomologicalComplex.homologyMap (hochschildCommChainComplexBaseChange k A B) n).hom ∘ₗ
    (hochschildCommChainComplex k A A).homologyBaseChange rfl rfl B

variable {k A B} in
/-- The comparison sends `b ⊗ [z]` to `b [w]`, for a cycle `z` over `A` and any cycle `w` over `B`
whose underlying chain is the image of that of `z`. -/
theorem hochschildCommHomologyBaseChange_tmul_homologyπ {n : ℕ} (b : B)
    (z : (hochschildCommChainComplex k A A).cycles n)
    (w : (hochschildCommChainComplex k B B).cycles n)
    (h : (hochschildCommChainComplex k B B).iCycles n w =
      hochschildChainsMap (IsScalarTower.toAlgHom k A B)
        (IsScalarTower.toAlgHom k A B).toLinearMap n
          ((hochschildCommChainComplex k A A).iCycles n z)) :
    hochschildCommHomologyBaseChange k A B n
        (b ⊗ₜ (hochschildCommChainComplex k A A).homologyπ n z) =
      b • (hochschildCommChainComplex k B B).homologyπ n w := by
  rw [← HomologicalComplex.moduleCatKerHomologyClass_moduleCatCyclesToKer _ rfl,
    ← HomologicalComplex.moduleCatKerHomologyClass_moduleCatCyclesToKer _ rfl, ← map_smul,
    hochschildCommHomologyBaseChange, LinearMap.comp_apply,
    HomologicalComplex.homologyBaseChange_tmul_moduleCatKerHomologyClass]
  refine (HomologicalComplex.homologyMap_moduleCatKerHomologyClass ..).trans
    (congrArg _ (Subtype.ext ?_))
  refine (congrArg _ (HomologicalComplex.extendScalarsTmulCycle_val _ B b _)).trans
    ((hochschildCommChainComplexBaseChange_f_inv_tmul n b _).trans ?_)
  rw [Submodule.coe_smul, HomologicalComplex.coe_moduleCatCyclesToKer,
    HomologicalComplex.coe_moduleCatCyclesToKer, h]
  -- The two sides agree, as `(hochschildCommChainComplex k B B).X n` is by definition the module
  -- `hochschildChains k B B n`.
  rfl

variable {k A B} in
/-- On `1 ⊗ x` the comparison is the map induced by `A → B` on Hochschild homology. That map is
defined on Hochschild homology over `k`, where both sides are read through
`TauCeti.hochschildCommHomologyRestrictScalarsIso`. -/
@[simp]
theorem hochschildCommHomologyRestrictScalarsIso_hom_hochschildCommHomologyBaseChange_one_tmul
    {n : ℕ} (x : hochschildCommHomology k A A n) :
    (hochschildCommHomologyRestrictScalarsIso k B B n).hom
        (hochschildCommHomologyBaseChange k A B n (1 ⊗ₜ x)) =
      hochschildHomologyMap (IsScalarTower.toAlgHom k A B)
        (IsScalarTower.toAlgHom k A B).toLinearMap (map_mul (IsScalarTower.toAlgHom k A B))
        (fun a m ↦ map_mul (IsScalarTower.toAlgHom k A B) m a) n
          ((hochschildCommHomologyRestrictScalarsIso k A A n).hom x) := by
  obtain ⟨z, rfl⟩ := (hochschildCommChainComplex k A A).moduleCat_homologyπ_surjective n x
  obtain ⟨w, hw⟩ := exists_iCycles_eq_hochschildChainsMap (IsScalarTower.toAlgHom k A B)
    (IsScalarTower.toAlgHom k A B).toLinearMap (map_mul (IsScalarTower.toAlgHom k A B))
    (fun a m ↦ map_mul (IsScalarTower.toAlgHom k A B) m a) z
  rw [hochschildCommHomologyBaseChange_tmul_homologyπ 1 z w hw, one_smul]
  exact (hochschildHomologyMap_hochschildCommHomologyRestrictScalarsIso_homologyπ _ _ _ _ z w
    hw).symm

/-- If `B` is flat over `A`, the comparison `B ⊗[A] HHₙ(A/k) → HHₙ(B/k)` is bijective exactly when
the comparison of complexes is a quasi-isomorphism in degree `n`. -/
theorem hochschildCommHomologyBaseChange_bijective_iff [Module.Flat A B] (n : ℕ) :
    Function.Bijective (hochschildCommHomologyBaseChange k A B n) ↔
      QuasiIsoAt (hochschildCommChainComplexBaseChange k A B) n := by
  rw [hochschildCommHomologyBaseChange, LinearMap.coe_comp, Function.Bijective.of_comp_iff _
    ((hochschildCommChainComplex k A A).homologyBaseChange_bijective_of_flat rfl rfl B),
    quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]

variable {k A B} in
/-- The comparisons are transitive: for `A → B → C`, comparing from `A` to `B` and then from `B` to
`C` is comparing from `A` to `C`. -/
@[simp]
theorem hochschildCommHomologyBaseChange_tmul_hochschildCommHomologyBaseChange_one_tmul
    {C : Type u} [CommRing C] [Algebra k C] [Algebra A C] [Algebra B C] [IsScalarTower k A C]
    [IsScalarTower k B C] [IsScalarTower A B C] {n : ℕ} (c : C)
    (x : hochschildCommHomology k A A n) :
    hochschildCommHomologyBaseChange k B C n
        (c ⊗ₜ hochschildCommHomologyBaseChange k A B n (1 ⊗ₜ x)) =
      hochschildCommHomologyBaseChange k A C n (c ⊗ₜ x) := by
  obtain ⟨z, rfl⟩ := (hochschildCommChainComplex k A A).moduleCat_homologyπ_surjective n x
  obtain ⟨w, hw⟩ := exists_iCycles_eq_hochschildChainsMap (IsScalarTower.toAlgHom k A B)
    (IsScalarTower.toAlgHom k A B).toLinearMap (map_mul (IsScalarTower.toAlgHom k A B))
    (fun a m ↦ map_mul (IsScalarTower.toAlgHom k A B) m a) z
  obtain ⟨v, hv⟩ := exists_iCycles_eq_hochschildChainsMap (IsScalarTower.toAlgHom k B C)
    (IsScalarTower.toAlgHom k B C).toLinearMap (map_mul (IsScalarTower.toAlgHom k B C))
    (fun a m ↦ map_mul (IsScalarTower.toAlgHom k B C) m a) w
  have h : (IsScalarTower.toAlgHom k B C).comp (IsScalarTower.toAlgHom k A B) =
      IsScalarTower.toAlgHom k A C :=
    AlgHom.ext fun a ↦ (IsScalarTower.algebraMap_apply A B C a).symm
  rw [hochschildCommHomologyBaseChange_tmul_homologyπ 1 z w hw, one_smul,
    hochschildCommHomologyBaseChange_tmul_homologyπ c w v hv,
    hochschildCommHomologyBaseChange_tmul_homologyπ c z v]
  rw [hv, hw, ← h, AlgHom.comp_toLinearMap, hochschildChainsMap_comp]
  -- The terms of the complexes are the modules of chains by definition
  -- (`hochschildCommChainComplex_X`), so the last step is given as a term.
  exact (LinearMap.comp_apply _ _ _).symm

end Homology

end TauCeti
