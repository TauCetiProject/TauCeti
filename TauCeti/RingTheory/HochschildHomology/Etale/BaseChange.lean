/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Weakly
public import TauCeti.RingTheory.HochschildHomology.Commutative
import TauCeti.Algebra.Homology.ModuleCat.BaseChange.Canonical
import TauCeti.RingTheory.Etale.Weakly.Basic
import TauCeti.RingTheory.HochschildHomology.Etale.Coefficients

/-!
# Étale base change for Hochschild homology

Let `A → B` be a homomorphism of commutative algebras over a commutative ring `k`. The rings `A`
and `B` act on the Hochschild homology `HHₙ(A/k) = HHₙ(A, A)` and `HHₙ(B/k) = HHₙ(B, B)` through the
coefficients, and there is a `B`-linear comparison map

`B ⊗[A] HHₙ(A/k) → HHₙ(B/k)`, `b ⊗ [c] ↦ b [φ(c)]`,

where `φ(c)` applies `A → B` to every factor of the cycle `c`. If `A → B` is étale and `A` is flat
over `k`, this map is an isomorphism (Weibel–Geller). For instance
`HHₙ(A[1/f]/k) = HHₙ(A/k)[1/f]`. The same holds for weakly étale `A → B`, that is, `A → B` and
`B ⊗[A] B → B` flat, and this is the generality of the results below; étale algebras, ind-étale
algebras and localizations are weakly étale.

The comparison comes from a map of complexes of `B`-modules `B ⊗[A] C•(A, A) → C•(B, B)`, which is a
quasi-isomorphism; as `B` is flat over `A`, the homology of its source is `B ⊗[A] HHₙ(A/k)`. To see
that it is a quasi-isomorphism, identify `B ⊗[A] C•(A, A)` with the Hochschild complex `C•(A, B)` of
`A` with coefficients in `B`. The comparison becomes the map `C•(A, B) → C•(B, B)` that applies
`A → B` to the entries and fixes the coefficients, a quasi-isomorphism by
`TauCeti.hochschildHomologyMap_bijective_of_weaklyEtale`.

Étaleness cannot be weakened to flatness: for `k → k[x]`, `HH₁(k/k) = 0` while `HH₁(k[x]/k)` is the
module of Kähler differentials of `k[x]`, which is not zero.

The ground ring `k` is fixed throughout. Connes' operator `B` is not `A`-linear, and nothing is
claimed here about cyclic homology.

## Main definitions

* `TauCeti.hochschildCommChainComplexBaseChange`: the map of complexes
  `B ⊗[A] C•(A, A) ⟶ C•(B, B)`.
* `TauCeti.hochschildCommHomologyBaseChange`: the comparison `B ⊗[A] HHₙ(A/k) → HHₙ(B/k)`, for every
  homomorphism `A → B`.
* `TauCeti.hochschildCommHomologyBaseChangeEquiv`: the comparison as an equivalence, for `A → B`
  weakly étale and `A` flat over `k`.

## Main results

* `TauCeti.hochschildCommHomologyBaseChange_tmul_homologyπ`,
  `TauCeti.hochschildCommHomologyRestrictScalarsIso_hom_hochschildCommHomologyBaseChange_one_tmul`:
  the comparison in terms of cycles, and in terms of the map induced by `A → B` on Hochschild
  homology over `k`.
* `TauCeti.hochschildCommHomologyBaseChange_tmul_hochschildCommHomologyBaseChange_one_tmul`: the
  comparisons are transitive in towers `A → B → C`.
* `TauCeti.hochschildCommHomologyBaseChange_bijective`: **étale base change**.
* `TauCeti.hochschildCommHomologyBaseChange_bijective_of_isLocalization`: the case of localizations.
* `TauCeti.isZero_hochschildCommHomology_succ_of_flat_lmul'`: `HHₙ₊₁(B/A)` vanishes if
  `B ⊗[A] B → B` is flat, in particular for `A → B` weakly étale.

## References

* C. A. Weibel and S. C. Geller, *Étale descent for Hochschild and cyclic homology*, Theorem 0.1 and
  §2.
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
      commChainsMap k A B n (hochschildBoundary k A A n x) :=
  LinearMap.congr_fun (hochschildBoundary_comp_hochschildChainsMap (IsScalarTower.toAlgHom k A B)
    (IsScalarTower.toAlgHom k A B).toLinearMap (map_mul (IsScalarTower.toAlgHom k A B))
    (fun a m ↦ map_mul (IsScalarTower.toAlgHom k A B) m a) n) x

/-- The component `B ⊗[A] Cₙ(A, A) → Cₙ(B, B)`, `b ⊗ c ↦ b φ(c)`, of the comparison of
complexes. -/
private noncomputable def baseChangeX (n : ℕ) :
    (ModuleCat.extendScalars (algebraMap A B)).obj (.of A (hochschildChains k A A n)) ⟶
      .of B (hochschildChains k B B n) :=
  (ModuleCat.extendScalarsAlgebraMapIso _).hom ≫
    ModuleCat.ofHom ((commChainsMap k A B n).liftBaseChange B)

private theorem baseChangeX_apply (n : ℕ)
    (x : (ModuleCat.extendScalars (algebraMap A B)).obj (.of A (hochschildChains k A A n))) :
    baseChangeX k A B n x = (commChainsMap k A B n).liftBaseChange B
      ((ModuleCat.extendScalarsAlgebraMapIso (.of A (hochschildChains k A A n))).hom x) :=
  rfl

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
/-- The comparison `B ⊗[A] Cₙ(A, A) → Cₙ(B, B)` sends `b ⊗ x` to `b φ(x)`. -/
theorem hochschildCommChainComplexBaseChange_f_inv_tmul (n : ℕ) (b : B)
    (x : hochschildChains k A A n) :
    (hochschildCommChainComplexBaseChange k A B).f n
        ((ModuleCat.extendScalarsAlgebraMapIso (S := B)
          ((hochschildCommChainComplex k A A).X n)).inv (b ⊗ₜ x)) =
      b • hochschildChainsMap (IsScalarTower.toAlgHom k A B)
        (IsScalarTower.toAlgHom k A B).toLinearMap n x :=
  baseChangeX_inv_tmul k A B n b x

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

/-- The action of `Aᵐᵒᵖ` on `B` through `A → B`, which makes `B` a symmetric `A`-bimodule. -/
private abbrev rightModule : Module Aᵐᵒᵖ B :=
  Module.compHom B ((algebraMap A B).comp (RingEquiv.toOpposite A).symm.toRingHom)

-- Low priority: for `B = A` the regular action of `Aᵐᵒᵖ` on `A` is preferred.
attribute [local instance 10] rightModule

omit [Algebra k A] [Algebra k B] [IsScalarTower k A B] in
variable {A B} in
private theorem op_smul_def (a : A) (b : B) : op a • b = algebraMap A B a * b := rfl

private instance : IsScalarTower k Aᵐᵒᵖ B := .of_algebraMap_smul fun r b ↦ by
  rw [MulOpposite.algebraMap_apply, op_smul_def, ← IsScalarTower.algebraMap_apply, Algebra.smul_def]

omit [Algebra k A] [Algebra k B] [IsScalarTower k A B] in
private instance : SMulCommClass A Aᵐᵒᵖ B := ⟨fun a a' b ↦ by
  induction a' using MulOpposite.rec' with | h a'
  rw [op_smul_def, op_smul_def, mul_smul_comm]⟩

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
      (fun a m ↦ by simp [op_smul_def, mul_comm (algebraMap A B a), mul_assoc]) n) x

private theorem hochschildChainsMap_chainsBaseChangeEquiv (n : ℕ)
    (x : B ⊗[A] hochschildChains k A A n) :
    hochschildChainsMap (IsScalarTower.toAlgHom k A B) (LinearMap.id : B →ₗ[k] B) n
        (chainsBaseChangeEquiv k A B n x) =
      (commChainsMap k A B n).liftBaseChange B x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b x =>
    rw [chainsBaseChangeEquiv_tmul, LinearMap.liftBaseChange_tmul, commChainsMap_apply]
    exact LinearMap.congr_fun (f := hochschildChainsMap _ _ n ∘ₗ hochschildChainsMap _ _ n)
      (g := DistribSMul.toLinearMap k _ b ∘ₗ hochschildChainsMap _ _ n)
      (hochschildChains_hom_ext fun m v ↦ by simp [TensorProduct.smul_tmul', Function.comp_def]) x

/-- The components of `restrictExtendIso`. -/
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
  congrArg (chainsBaseChangeEquiv k A B n)
    (ModuleCat.restrictScalarsAlgebraMapIso_hom_apply (R := k) (S := B) _ _)

/-- Over `k`, the complex `B ⊗[A] C•(A, A)` is the Hochschild chain complex of `A` with coefficients
in `B`. -/
private noncomputable def restrictExtendIso :
    ((ModuleCat.restrictScalars (algebraMap k B)).mapHomologicalComplex _).obj
      (((ModuleCat.extendScalars (algebraMap A B)).mapHomologicalComplex _).obj
        (hochschildCommChainComplex k A A)) ≅ hochschildChainComplex k A B :=
  HomologicalComplex.Hom.isoOfComponents (restrictExtendIsoX k A B) <| by
    rintro _ n rfl
    rw [hochschildChainComplex_d, Functor.mapHomologicalComplex_obj_d,
      Functor.mapHomologicalComplex_obj_d, hochschildCommChainComplex_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    refine (congrArg (hochschildBoundary k A B n)
      (restrictExtendIsoX_hom_apply k A B (n + 1) x)).trans <|
        (hochschildBoundary_chainsBaseChangeEquiv k A B n _).trans <|
        .trans (congrArg (chainsBaseChangeEquiv k A B n) ?_)
          (restrictExtendIsoX_hom_apply k A B n _).symm
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality (S := B)
        (ModuleCat.ofHom (hochschildCommBoundary k A A n)))) x).symm

private theorem id_smul (a : A) (b : B) : (LinearMap.id : B →ₗ[k] B) (a • b) =
    IsScalarTower.toAlgHom k A B a • (LinearMap.id : B →ₗ[k] B) b :=
  Algebra.smul_def a b

private theorem id_op_smul (a : A) (b : B) : (LinearMap.id : B →ₗ[k] B) (op a • b) =
    op (IsScalarTower.toAlgHom k A B a) • (LinearMap.id : B →ₗ[k] B) b :=
  mul_comm _ b

private theorem restrictExtendIso_hom_f (n : ℕ) :
    (restrictExtendIso k A B).hom.f n = (restrictExtendIsoX k A B n).hom :=
  rfl

/-- The map `C•(A, B) ⟶ C•(B, B)` induced by `A → B` and the identity of the coefficients. -/
private noncomputable def algebraChainMap :
    hochschildChainComplex k A B ⟶ hochschildChainComplex k B B :=
  hochschildChainComplexMap (IsScalarTower.toAlgHom k A B) LinearMap.id (id_smul k A B)
    (id_op_smul k A B)

private theorem algebraChainMap_f_apply (n : ℕ) (x : hochschildChains k A B n) :
    (algebraChainMap k A B).f n x =
      hochschildChainsMap (IsScalarTower.toAlgHom k A B) (LinearMap.id : B →ₗ[k] B) n x :=
  LinearMap.congr_fun (hochschildChainComplexMap_f_hom _ _ _ _ n) x

private theorem algebraChainMap_f_restrictExtendIsoX (n : ℕ)
    (x : (ModuleCat.extendScalars (algebraMap A B)).obj (.of A (hochschildChains k A A n))) :
    (algebraChainMap k A B).f n ((restrictExtendIsoX k A B n).hom x) = baseChangeX k A B n x := by
  rw [restrictExtendIsoX_hom_apply, baseChangeX_apply]
  exact (algebraChainMap_f_apply k A B n _).trans
    (hochschildChainsMap_chainsBaseChangeEquiv k A B n _)

private theorem quasiIso_algebraChainMap [Algebra.WeaklyEtale A B] [Module.Flat k A] :
    QuasiIso (algebraChainMap k A B) := by
  rw [algebraChainMap, quasiIso_hochschildChainComplexMap_iff]
  exact hochschildHomologyMap_bijective_of_weaklyEtale _ Function.bijective_id _ _

/-- Under the identification of `B ⊗[A] C•(A, A)` with `C•(A, B)`, the comparison is the map
`C•(A, B) ⟶ C•(B, B)` induced by `A → B`. -/
private theorem map_hochschildCommChainComplexBaseChange :
    ((ModuleCat.restrictScalars (algebraMap k B)).mapHomologicalComplex _).map
        (hochschildCommChainComplexBaseChange k A B) ≫
      (hochschildCommChainComplexRestrictScalarsIso k B B).hom =
    (restrictExtendIso k A B).hom ≫ algebraChainMap k A B := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  -- Both sides send `x`, regarded as an element of `B ⊗[A] Cₙ(A, A)`, to its image in `Cₙ(B, B)`.
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, restrictExtendIso_hom_f]
  exact (hochschildCommChainComplexRestrictScalarsIso_hom_f_apply n (baseChangeX k A B n x)).trans
    (algebraChainMap_f_restrictExtendIsoX k A B n x).symm

/-- If `A → B` is weakly étale and `A` is flat over `k`, the comparison `B ⊗[A] C•(A, A) ⟶ C•(B, B)`
is a quasi-isomorphism. -/
instance quasiIso_hochschildCommChainComplexBaseChange [Algebra.WeaklyEtale A B] [Module.Flat k A] :
    QuasiIso (hochschildCommChainComplexBaseChange k A B) := by
  let F := ModuleCat.restrictScalars (algebraMap k B)
  let c := hochschildCommChainComplexRestrictScalarsIso k B B
  have := quasiIso_algebraChainMap k A B
  have : QuasiIso ((F.mapHomologicalComplex _).map
      (hochschildCommChainComplexBaseChange k A B) ≫ c.hom) := by
    rw [map_hochschildCommChainComplexBaseChange]
    infer_instance
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ F).1
    (quasiIso_of_comp_right _ c.hom)

end Chains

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
  rfl

variable {k A B} in
/-- On `1 ⊗ x` the comparison is the map induced by `A → B` on Hochschild homology. That map is
defined on Hochschild homology over `k`, where both sides are read through
`TauCeti.hochschildCommHomologyRestrictScalarsIso`. -/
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

variable {k A B} in
/-- The comparisons are transitive: for `A → B → C`, comparing from `A` to `B` and then from `B` to
`C` is comparing from `A` to `C`. -/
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
  exact (LinearMap.comp_apply _ _ _).symm

end Homology

/-! ### Étale base change -/

section Etale

/-- **Étale base change for Hochschild homology** (Weibel–Geller): if `A → B` is weakly étale, for
instance étale, and `A` is flat over `k`, the comparison `B ⊗[A] HHₙ(A/k) → HHₙ(B/k)` is
bijective. -/
theorem hochschildCommHomologyBaseChange_bijective [Algebra.WeaklyEtale A B] [Module.Flat k A]
    (n : ℕ) : Function.Bijective (hochschildCommHomologyBaseChange k A B n) := by
  rw [hochschildCommHomologyBaseChange, LinearMap.coe_comp]
  exact Function.Bijective.comp (ConcreteCategory.bijective_of_isIso
    (HomologicalComplex.homologyMap (hochschildCommChainComplexBaseChange k A B) n))
    ((hochschildCommChainComplex k A A).homologyBaseChange_bijective_of_flat rfl rfl B)

/-- **Étale base change for Hochschild homology**, as an equivalence
`B ⊗[A] HHₙ(A/k) ≃ HHₙ(B/k)`. -/
noncomputable def hochschildCommHomologyBaseChangeEquiv [Algebra.WeaklyEtale A B] [Module.Flat k A]
    (n : ℕ) : B ⊗[A] hochschildCommHomology k A A n ≃ₗ[B] hochschildCommHomology k B B n :=
  .ofBijective _ (hochschildCommHomologyBaseChange_bijective k A B n)

variable {k A B} in
/-- The equivalence of étale base change is the comparison map. -/
@[simp]
theorem hochschildCommHomologyBaseChangeEquiv_apply [Algebra.WeaklyEtale A B] [Module.Flat k A]
    {n : ℕ} (x : B ⊗[A] hochschildCommHomology k A A n) :
    hochschildCommHomologyBaseChangeEquiv k A B n x = hochschildCommHomologyBaseChange k A B n x :=
  (rfl)

/-- **Hochschild homology commutes with localization**: if `B` is the localization `S⁻¹A` and `A` is
flat over `k`, the comparison `S⁻¹A ⊗[A] HHₙ(A/k) → HHₙ(S⁻¹A/k)` is bijective. -/
theorem hochschildCommHomologyBaseChange_bijective_of_isLocalization (S : Submonoid A)
    [IsLocalization S B] [Module.Flat k A] (n : ℕ) :
    Function.Bijective (hochschildCommHomologyBaseChange k A B n) :=
  have := IsLocalization.flat B S
  have := IsLocalization.isEpi S B
  have := Algebra.WeaklyEtale.of_isEpi A B
  hochschildCommHomologyBaseChange_bijective k A B n

omit [Algebra k A] [Algebra k B] [IsScalarTower k A B] in
/-- The Hochschild homology `HHₙ₊₁(B/A)` vanishes for every `n` if the multiplication
`B ⊗[A] B → B` is flat. This holds for `B` weakly étale, for instance étale, over `A`
(`Algebra.WeaklyEtale.flat_lmul'`). -/
theorem isZero_hochschildCommHomology_succ_of_flat_lmul'
    (h : (Algebra.TensorProduct.lmul' A (S := B)).Flat) (n : ℕ) :
    Limits.IsZero (hochschildCommHomology A B B (n + 1)) :=
  have := ModuleCat.subsingleton_of_isZero (isZero_hochschildHomology_succ_of_flat_lmul' h n)
  have : Subsingleton (hochschildCommHomology A B B (n + 1)) :=
    (ConcreteCategory.bijective_of_isIso
      (hochschildCommHomologyRestrictScalarsIso A B B (n + 1)).hom).injective.subsingleton
  ModuleCat.isZero_of_subsingleton _

end Etale

end TauCeti
