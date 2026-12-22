/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CyclicCohomology.Normalized.Chains
public import TauCeti.RingTheory.HochschildHomology.Normalized
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.RingTheory.CyclicCohomology.Normalized.TensorCoordinates

/-!
# The two normalized Hochschild complexes of an algebra

Let `A` be an algebra over a commutative ring `k`. For coefficients in a bimodule `M`, the
normalized Hochschild chains `TauCeti.normalizedBimoduleHochschildChains` divide `M ⊗[k] A^{⊗n}` by
the tensors with an entry `1` in `A^{⊗n}`. The chains `TauCeti.normalizedHochschildChains`, on which
Connes' operator acts, divide `A^{⊗(n+1)}` by the tensors with an entry `1` in a noninitial slot.
For `M = A`, moving the coefficient to the zeroth slot identifies the two, compatibly with the
boundaries. By the normalization theorem, the second complex also computes the Hochschild homology
of `A`.

## Main definitions

* `TauCeti.normalizedBimoduleHochschildChainsSelfEquiv`: the comparison of the chains.
* `TauCeti.normalizedBimoduleHochschildChainComplexSelfIso`: the comparison of the complexes.
* `TauCeti.hochschildHomologySelfIso`: Hochschild homology of `A` is the homology of
  `TauCeti.normalizedHochschildChains.chainComplex`.

## Main results

* `TauCeti.normalizedBimoduleHochschildChainsSelfEquiv_normalizedBimoduleHochschildBoundary`: the
  comparison of the chains intertwines the boundaries.
* `TauCeti.hochschildHomologySelfIso_hom`: the comparison of homology is induced by the quotient
  map followed by the comparison of the complexes.

## References

* J.-L. Loday, *Cyclic Homology*, §1.1 and §2.1.
-/

public section

noncomputable section

open CategoryTheory PiTensorProduct
open scoped TensorProduct

namespace TauCeti

universe u

variable (k A : Type u) [CommRing k] [Ring A] [Algebra k A]

/-- For coefficients in `A` itself, moving the coefficient to the zeroth slot identifies the
normalized chains with `TauCeti.normalizedHochschildChains`. -/
def normalizedBimoduleHochschildChainsSelfEquiv (n : ℕ) :
    normalizedBimoduleHochschildChains k A A n ≃ₗ[k] normalizedHochschildChains k A n :=
  normalizedBimoduleHochschildChainsEquiv k A A n ≪≫ₗ
    (normalizedHochschildChains.tensorEquiv k A n).symm

variable {k A}

/-- The identification of the normalized chains sends the class of `x ⊗ a₁ ⊗ ⋯ ⊗ aₙ` to the class
of the tensor with entries `x, a₁, …, aₙ`. -/
@[simp]
theorem normalizedBimoduleHochschildChainsSelfEquiv_mk_tmul_tprod {n : ℕ} (x : A) (a : Fin n → A) :
    normalizedBimoduleHochschildChainsSelfEquiv k A n (Submodule.Quotient.mk (x ⊗ₜ tprod k a)) =
      normalizedHochschildChains.tensor k A n (Fin.cons x a) := by
  rw [normalizedBimoduleHochschildChainsSelfEquiv, LinearEquiv.trans_apply,
    normalizedBimoduleHochschildChainsEquiv_mk, hochschildChainsToNormalizedTensor_tmul_tprod,
    normalizedHochschildChains.tensorEquiv_symm_tmul]

/-- Moving the coefficient to the zeroth slot turns the faces of the Hochschild chains into the
faces `TauCeti.hochschildFace`. -/
theorem normalizedBimoduleHochschildChainsSelfEquiv_mk_hochschildChainFace {n : ℕ} (i : Fin (n + 2))
    (x : A) (a : Fin (n + 1) → A) :
    normalizedBimoduleHochschildChainsSelfEquiv k A n
        (Submodule.Quotient.mk (hochschildChainFace k A A n i (x ⊗ₜ tprod k a))) =
      normalizedHochschildChains.tensor k A n (hochschildFace i (Fin.cons x a)) := by
  induction i using Fin.cases with
  | zero =>
    have h := hochschildFace_castSucc (0 : Fin (n + 1)) (Fin.cons x a : Fin (n + 2) → A)
    rw [Fin.castSucc_zero, Fin.contractNth_zero_cons] at h
    rw [hochschildChainFace_zero_tmul_tprod,
      normalizedBimoduleHochschildChainsSelfEquiv_mk_tmul_tprod, h, op_smul_eq_mul]
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      have h : (Fin.cons x a : Fin (n + 2) → A) (Fin.last (n + 1)) = a (Fin.last n) := by
        rw [← Fin.succ_last, Fin.cons_succ]
      rw [Fin.succ_last, hochschildChainFace_last_tmul_tprod,
        normalizedBimoduleHochschildChainsSelfEquiv_mk_tmul_tprod, hochschildFace_last, h]
      simp only [Fin.init_def, Fin.cons_succ, Fin.cons_zero, smul_eq_mul]
    | cast j =>
      have h := hochschildFace_castSucc j.succ (Fin.cons x a : Fin (n + 2) → A)
      rw [← Fin.succ_castSucc, Fin.contractNth_succ_cons] at h
      rw [hochschildChainFace_castSucc_succ_tmul_tprod,
        normalizedBimoduleHochschildChainsSelfEquiv_mk_tmul_tprod, h]

/-- Moving the coefficient to the zeroth slot turns the normalized Hochschild boundary into
`TauCeti.normalizedHochschildChains.b`. -/
theorem normalizedBimoduleHochschildChainsSelfEquiv_normalizedBimoduleHochschildBoundary {n : ℕ}
    (x : normalizedBimoduleHochschildChains k A A (n + 1)) :
    normalizedBimoduleHochschildChainsSelfEquiv k A n
        (normalizedBimoduleHochschildBoundary k A A n x) =
      normalizedHochschildChains.b k A n
        (normalizedBimoduleHochschildChainsSelfEquiv k A (n + 1) x) := by
  have h : (normalizedBimoduleHochschildChainsSelfEquiv k A n).toLinearMap ∘ₗ
        normalizedBimoduleHochschildBoundary k A A n =
      normalizedHochschildChains.b k A n ∘ₗ
        (normalizedBimoduleHochschildChainsSelfEquiv k A (n + 1)).toLinearMap := by
    refine normalizedBimoduleHochschildChains_hom_ext fun y a ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      normalizedBimoduleHochschildBoundary_mk,
      normalizedBimoduleHochschildChainsSelfEquiv_mk_tmul_tprod,
      normalizedHochschildChains.b_tensor, hochschildBoundary_apply]
    rw [← Submodule.mkQ_apply, map_sum, map_sum]
    simp only [map_zsmul, Submodule.mkQ_apply,
      normalizedBimoduleHochschildChainsSelfEquiv_mk_hochschildChainFace]
  exact LinearMap.congr_fun h x

variable (k A) in
/-- **For coefficients in `A` itself, the normalized Hochschild chain complex is
`TauCeti.normalizedHochschildChains.chainComplex`.** -/
def normalizedBimoduleHochschildChainComplexSelfIso :
    normalizedBimoduleHochschildChainComplex k A A ≅ normalizedHochschildChains.chainComplex k A :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ normalizedBimoduleHochschildChainComplexXIso k A A n ≪≫
      (normalizedBimoduleHochschildChainsSelfEquiv k A n).toModuleIso ≪≫
        (normalizedHochschildChains.chainComplexXIso k A n).symm)
    fun i j hij ↦ by
      obtain rfl : j + 1 = i := hij
      rw [← cancel_mono (normalizedHochschildChains.chainComplexXIso k A j).hom]
      simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        normalizedHochschildChains.chainComplex_d, Iso.inv_hom_id_assoc,
        normalizedBimoduleHochschildChainComplex_d_assoc]
      refine whisker_eq _ ?_
      rw [LinearEquiv.toModuleIso_hom, LinearEquiv.toModuleIso_hom, ← ModuleCat.ofHom_comp,
        ← ModuleCat.ofHom_comp]
      refine congrArg ModuleCat.ofHom <| LinearMap.ext fun x ↦ ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.coe_toLinearMap,
        normalizedBimoduleHochschildChainsSelfEquiv_normalizedBimoduleHochschildBoundary]

/-- In each degree the comparison of complexes moves the coefficient to the zeroth slot. -/
@[simp]
theorem normalizedBimoduleHochschildChainComplexSelfIso_hom_f_apply {n : ℕ}
    (x : (normalizedBimoduleHochschildChainComplex k A A).X n) :
    (normalizedHochschildChains.chainComplexXIso k A n).hom
        ((normalizedBimoduleHochschildChainComplexSelfIso k A).hom.f n x) =
      normalizedBimoduleHochschildChainsSelfEquiv k A n
        ((normalizedBimoduleHochschildChainComplexXIso k A A n).hom x) := by
  simp [normalizedBimoduleHochschildChainComplexSelfIso]

variable (k A) in
/-- **Hochschild homology of `A` is the homology of
`TauCeti.normalizedHochschildChains.chainComplex`**, on which Connes' operator acts. -/
def hochschildHomologySelfIso (n : ℕ) :
    hochschildHomology k A A n ≅ (normalizedHochschildChains.chainComplex k A).homology n :=
  hochschildHomologyNormalizedIso k A A n ≪≫
    HomologicalComplex.homologyMapIso (normalizedBimoduleHochschildChainComplexSelfIso k A) n

/-- The identification of Hochschild homology with the homology of
`TauCeti.normalizedHochschildChains.chainComplex` is induced by the quotient map onto the normalized
complex followed by the comparison of the two normalized complexes. -/
@[simp]
theorem hochschildHomologySelfIso_hom (n : ℕ) :
    (hochschildHomologySelfIso k A n).hom =
      HomologicalComplex.homologyMap (normalizedBimoduleHochschildChainComplexπ k A A ≫
        (normalizedBimoduleHochschildChainComplexSelfIso k A).hom) n := by
  rw [hochschildHomologySelfIso, Iso.trans_hom, hochschildHomologyNormalizedIso_hom,
    HomologicalComplex.homologyMapIso_hom, HomologicalComplex.homologyMap_comp]

end TauCeti
