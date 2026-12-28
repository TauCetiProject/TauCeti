/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Weakly
public import TauCeti.RingTheory.HochschildHomology.BaseChange
import TauCeti.Algebra.TrivSqZeroExt.SymmetricBimodule
import TauCeti.RingTheory.Etale.Weakly.Basic
import TauCeti.RingTheory.HochschildHomology.Etale.Coefficients

/-!
# Étale base change for Hochschild homology

Let `A → B` be a homomorphism of commutative algebras over a commutative ring `k`. If `A → B` is
étale, the comparison map

`B ⊗[A] HHₙ(A/k) → HHₙ(B/k)`, `b ⊗ [c] ↦ b [φ(c)]`

of `TauCeti.hochschildCommHomologyBaseChange` is an isomorphism (Weibel–Geller). For instance
`HHₙ(A[1/f]/k) = HHₙ(A/k)[1/f]`. The same holds for weakly étale `A → B`, that is, `A → B` and
`B ⊗[A] B → B` flat, and this is the generality of the results below; étale algebras, ind-étale
algebras and localizations are weakly étale.

Hochschild homology is the homology of the Hochschild chain complex, formed with tensor products
over `k` that are not derived. With this definition `A` need not be flat over `k`.

The comparison comes from the map of complexes of `B`-modules `B ⊗[A] C•(A, A) → C•(B, B)`, which
is a quasi-isomorphism; as `B` is flat over `A`, the homology of its source is `B ⊗[A] HHₙ(A/k)`. To
see that it is a quasi-isomorphism, identify `B ⊗[A] C•(A, A)` with the Hochschild complex
`C•(A, B)` of `A` with coefficients in `B`. The comparison becomes the map `C•(A, B) → C•(B, B)`
that applies `A → B` to the entries and fixes the coefficients, a quasi-isomorphism by
`TauCeti.hochschildHomologyMap_bijective_of_weaklyEtale`.

Étaleness cannot be weakened to flatness: for `k → k[x]`, `HH₁(k/k) = 0` while `HH₁(k[x]/k)` is the
module of Kähler differentials of `k[x]`, which is not zero.

## Main definitions

* `TauCeti.hochschildCommHomologyBaseChangeEquiv`: the comparison as an equivalence, for `A → B`
  weakly étale.

## Main results

* `TauCeti.hochschildCommHomologyBaseChange_bijective`: **étale base change**.
* `TauCeti.hochschildCommHomologyBaseChange_bijective_of_isLocalization`: the case of localizations.
* `TauCeti.isZero_hochschildCommHomology_succ_of_flat_lmul'`: `HHₙ₊₁(B/A, N)` vanishes
  for every bimodule `N` if `B ⊗[A] B → B` is flat, in particular for `A → B` weakly étale.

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

-- The right action of `A` on `B` that agrees with the left one. Low priority: for `B = A` the
-- regular action of `Aᵐᵒᵖ` on `A` is preferred.
attribute [local instance 10] TrivSqZeroExt.moduleMulOpposite

omit [Algebra k A] [Algebra k B] [IsScalarTower k A B] in
private instance : IsCentralScalar A B := TrivSqZeroExt.isCentralScalar_moduleMulOpposite A B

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

private theorem id_smul (a : A) (b : B) : (LinearMap.id : B →ₗ[k] B) (a • b) =
    IsScalarTower.toAlgHom k A B a • (LinearMap.id : B →ₗ[k] B) b :=
  Algebra.smul_def a b

private theorem id_op_smul (a : A) (b : B) : (LinearMap.id : B →ₗ[k] B) (op a • b) =
    op (IsScalarTower.toAlgHom k A B a) • (LinearMap.id : B →ₗ[k] B) b := by
  rw [op_smul_eq_smul, op_smul_eq_smul, id_smul]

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
    (algebraChainMap k A B).f n ((restrictExtendIsoX k A B n).hom x) =
      (hochschildCommChainComplexBaseChange k A B).f n x := by
  rw [restrictExtendIsoX_hom_apply]
  -- The terms of the complexes are the modules of chains by definition (`hochschildChainComplex_X`,
  -- `hochschildCommChainComplex_X`), so the steps are composed as terms.
  exact (algebraChainMap_f_apply k A B n _).trans
    ((hochschildChainsMap_chainsBaseChangeEquiv k A B n _).trans (congrArg _
      ((ModuleCat.extendScalarsAlgebraMapIso (S := B)
        (.of A (hochschildChains k A A n))).hom_inv_id_apply x)))

private theorem quasiIso_algebraChainMap [Algebra.WeaklyEtale A B] :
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
  exact (hochschildCommChainComplexRestrictScalarsIso_hom_f_apply n _).trans
    (algebraChainMap_f_restrictExtendIsoX k A B n x).symm

/-- If `A → B` is weakly étale, the comparison `B ⊗[A] C•(A, A) ⟶ C•(B, B)` is a
quasi-isomorphism. -/
instance quasiIso_hochschildCommChainComplexBaseChange [Algebra.WeaklyEtale A B] :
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

/-! ### Étale base change -/

section Etale

/-- **Étale base change for Hochschild homology** (Weibel–Geller): if `A → B` is weakly étale, for
instance étale, the comparison `B ⊗[A] HHₙ(A/k) → HHₙ(B/k)` is bijective. -/
theorem hochschildCommHomologyBaseChange_bijective [Algebra.WeaklyEtale A B] (n : ℕ) :
    Function.Bijective (hochschildCommHomologyBaseChange k A B n) :=
  (hochschildCommHomologyBaseChange_bijective_iff k A B n).2 inferInstance

/-- **Étale base change for Hochschild homology**, as an equivalence
`B ⊗[A] HHₙ(A/k) ≃ HHₙ(B/k)`. -/
noncomputable def hochschildCommHomologyBaseChangeEquiv [Algebra.WeaklyEtale A B] (n : ℕ) :
    B ⊗[A] hochschildCommHomology k A A n ≃ₗ[B] hochschildCommHomology k B B n :=
  .ofBijective _ (hochschildCommHomologyBaseChange_bijective k A B n)

variable {k A B} in
/-- The equivalence of étale base change is the comparison map. -/
@[simp]
theorem hochschildCommHomologyBaseChangeEquiv_apply [Algebra.WeaklyEtale A B] {n : ℕ}
    (x : B ⊗[A] hochschildCommHomology k A A n) :
    hochschildCommHomologyBaseChangeEquiv k A B n x = hochschildCommHomologyBaseChange k A B n x :=
  (rfl)

/-- **Hochschild homology commutes with localization**: if `B` is the localization `S⁻¹A`, the
comparison `S⁻¹A ⊗[A] HHₙ(A/k) → HHₙ(S⁻¹A/k)` is bijective. -/
theorem hochschildCommHomologyBaseChange_bijective_of_isLocalization (S : Submonoid A)
    [IsLocalization S B] (n : ℕ) :
    Function.Bijective (hochschildCommHomologyBaseChange k A B n) :=
  have := IsLocalization.flat B S
  have := IsLocalization.isEpi S B
  have := Algebra.WeaklyEtale.of_isEpi A B
  hochschildCommHomologyBaseChange_bijective k A B n

omit [Algebra k A] [Algebra k B] [IsScalarTower k A B] in
/-- The Hochschild homology `HHₙ₊₁(B/A, N)` vanishes for every `n` and every `B`-bimodule `N` over
`A` if the multiplication `B ⊗[A] B → B` is flat. This holds for `B` weakly étale, for instance
étale, over `A` (`Algebra.WeaklyEtale.flat_lmul'`). For `N = B` it says that `HHₙ₊₁(B/A) = 0`. -/
theorem isZero_hochschildCommHomology_succ_of_flat_lmul' (N : Type u) [AddCommGroup N] [Module A N]
    [Module B N] [Module Bᵐᵒᵖ N] [IsScalarTower A B N] [IsScalarTower A Bᵐᵒᵖ N]
    [SMulCommClass B Bᵐᵒᵖ N] (h : (Algebra.TensorProduct.lmul' A (S := B)).Flat) (n : ℕ) :
    Limits.IsZero (hochschildCommHomology A B N (n + 1)) :=
  have := ModuleCat.subsingleton_of_isZero (isZero_hochschildHomology_succ_of_flat_lmul' N h n)
  have : Subsingleton (hochschildCommHomology A B N (n + 1)) :=
    (ConcreteCategory.bijective_of_isIso
      (hochschildCommHomologyRestrictScalarsIso A B N (n + 1)).hom).injective.subsingleton
  ModuleCat.isZero_of_subsingleton _

end Etale

end TauCeti
