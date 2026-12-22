/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.ClebschGordan.Intertwining
public import TauCeti.RepresentationTheory.Continuous.Unitary.HilbertSum
public import TauCeti.RepresentationTheory.Continuous.Transport

/-!
# The unitary Clebsch–Gordan decomposition of SU(2)

The tensor product of the unitary models of doubled spins `d₁`, `d₂` is unitarily equivalent to
the Hilbert direct sum of the models with doubled spins `d₁ + d₂ - 2k`,
`0 ≤ k ≤ min d₁ d₂`. Each summand occurs once.

`TauCeti.SU2.coupledEquiv` sends the standard basis of the Hilbert sum to the coupled basis of
the tensor product, with the Condon–Shortley phase convention. Its equivariance follows from
the transformation law of the coupled vectors.

## References

* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §8.1.1 and §8.1.2, p. 500.
* A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press, 1957,
  (3.5.1)–(3.5.4), pp. 37–38.
-/

public section

noncomputable section

open scoped TensorProduct ENNReal

namespace TauCeti.SU2

/-- The orthonormal basis of the Hilbert sum obtained from the standard bases of the spin spaces. -/
private def spinSumBasis (d₁ d₂ : ℕ) : OrthonormalBasis (CoupledIndex d₁ d₂) ℂ
    (lp (fun k : Fin (min d₁ d₂ + 1) ↦
      EuclideanSpace ℂ (Fin (d₁ + d₂ - 2 * (k : ℕ) + 1))) 2) :=
  (Pi.orthonormalBasis (fun k : Fin (min d₁ d₂ + 1) ↦
    EuclideanSpace.basisFun (Fin (d₁ + d₂ - 2 * (k : ℕ) + 1)) ℂ)).map
      (lpPiLpₗᵢ _ ℂ).symm

private theorem spinSumBasis_apply (d₁ d₂ : ℕ) (p : CoupledIndex d₁ d₂) :
    spinSumBasis d₁ d₂ p = lp.single 2 p.1 (EuclideanSpace.single p.2 1) := by
  simp [spinSumBasis, EuclideanSpace.basisFun_apply, lpPiLpₗᵢ_symm_single]

/-- The unitary Clebsch–Gordan change of basis from the Hilbert direct sum of the admissible
spin spaces to the tensor product of the two spin spaces. -/
def coupledEquiv (d₁ d₂ : ℕ) :
    lp (fun k : Fin (min d₁ d₂ + 1) ↦
      EuclideanSpace ℂ (Fin (d₁ + d₂ - 2 * (k : ℕ) + 1))) 2 ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ (Fin (d₁ + 1)) ⊗[ℂ] EuclideanSpace ℂ (Fin (d₂ + 1))) :=
  (spinSumBasis d₁ d₂).equiv (coupledBasis d₁ d₂) (Equiv.refl _)

/-- The Clebsch–Gordan change of basis maps the standard vector in each spin summand to the
corresponding coupled vector. -/
@[simp] theorem coupledEquiv_single (d₁ d₂ : ℕ) (k : Fin (min d₁ d₂ + 1))
    (i : Fin (d₁ + d₂ - 2 * (k : ℕ) + 1)) :
    coupledEquiv d₁ d₂ (lp.single 2 k (EuclideanSpace.single i 1)) =
      coupledVector d₁ d₂ (d₁ + d₂ - 2 * (k : ℕ)) i := by
  rw [← spinSumBasis_apply d₁ d₂ ⟨k, i⟩, coupledEquiv, OrthonormalBasis.equiv_apply_basis]
  simp

/-- The inverse change of basis sends a coupled vector to the standard vector in its summand. -/
@[simp] theorem coupledEquiv_symm_coupledVector (d₁ d₂ : ℕ) (k : Fin (min d₁ d₂ + 1))
    (i : Fin (d₁ + d₂ - 2 * (k : ℕ) + 1)) :
    (coupledEquiv d₁ d₂).symm (coupledVector d₁ d₂ (d₁ + d₂ - 2 * (k : ℕ)) i) =
      lp.single 2 k (EuclideanSpace.single i 1) := by
  rw [← coupledEquiv_single d₁ d₂ k i, LinearIsometryEquiv.symm_apply_apply]

/-- The inverse change of basis gives the coupled coordinates in each spin summand. -/
@[simp] theorem coupledEquiv_symm_apply_apply (d₁ d₂ : ℕ)
    (v : EuclideanSpace ℂ (Fin (d₁ + 1)) ⊗[ℂ] EuclideanSpace ℂ (Fin (d₂ + 1)))
    (k : Fin (min d₁ d₂ + 1)) (i : Fin (d₁ + d₂ - 2 * (k : ℕ) + 1)) :
    (coupledEquiv d₁ d₂).symm v k i = (coupledBasis d₁ d₂).repr v ⟨k, i⟩ := by
  rw [OrthonormalBasis.repr_apply_apply, coupledBasis_apply, ← coupledEquiv_single d₁ d₂ k i,
    LinearIsometryEquiv.inner_map_eq_flip, lp.inner_single_left, EuclideanSpace.inner_single_left]
  simp

/-- The change of basis expands an arbitrary vector of the Hilbert sum in coupled vectors. -/
theorem coupledEquiv_apply (d₁ d₂ : ℕ)
    (x : lp (fun k : Fin (min d₁ d₂ + 1) ↦
      EuclideanSpace ℂ (Fin (d₁ + d₂ - 2 * (k : ℕ) + 1))) 2) :
    coupledEquiv d₁ d₂ x = ∑ p : CoupledIndex d₁ d₂,
      x p.1 p.2 • coupledVector d₁ d₂ (d₁ + d₂ - 2 * (p.1 : ℕ)) p.2 := by
  calc
    coupledEquiv d₁ d₂ x = ∑ p : CoupledIndex d₁ d₂,
        (coupledBasis d₁ d₂).repr (coupledEquiv d₁ d₂ x) p • coupledBasis d₁ d₂ p :=
      ((coupledBasis d₁ d₂).sum_repr (coupledEquiv d₁ d₂ x)).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun ⟨k, i⟩ _ ↦ ?_
      rw [← coupledEquiv_symm_apply_apply, LinearIsometryEquiv.symm_apply_apply, coupledBasis_apply]

/-- The Clebsch–Gordan change of basis intertwines the Hilbert sum of the unitary models and the
tensor product action. -/
theorem coupledEquiv_intertwines (d₁ d₂ : ℕ) (g : SU2)
    (x : lp (fun k : Fin (min d₁ d₂ + 1) ↦
      EuclideanSpace ℂ (Fin (d₁ + d₂ - 2 * (k : ℕ) + 1))) 2) :
    coupledEquiv d₁ d₂ (ContRepresentation.hilbertSum
      (fun k : Fin (min d₁ d₂ + 1) ↦ unitaryModel (d₁ + d₂ - 2 * (k : ℕ)))
      (fun _ ↦ isUnitary_unitaryModel _) g x) =
      ContRepresentation.tprod (unitaryModel d₁) (unitaryModel d₂) g (coupledEquiv d₁ d₂ x) := by
  let E := (coupledEquiv d₁ d₂).toLinearEquiv.toLinearMap
  let S := (ContRepresentation.hilbertSum
    (fun k : Fin (min d₁ d₂ + 1) ↦ unitaryModel (d₁ + d₂ - 2 * (k : ℕ)))
    (fun _ ↦ isUnitary_unitaryModel _) g).toLinearMap
  let T := (ContRepresentation.tprod (unitaryModel d₁) (unitaryModel d₂) g).toLinearMap
  have h : E.comp S = T.comp E := by
    apply (spinSumBasis d₁ d₂).toBasis.ext
    intro p
    simp only [OrthonormalBasis.coe_toBasis, spinSumBasis_apply, LinearMap.comp_apply, E, S, T,
      LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv,
      ContinuousLinearMap.coe_coe, ContRepresentation.hilbertSum_apply_single, coupledEquiv_single,
      tprod_coupledVector, unitaryModel_single]
    rw [← lp.lsingle_apply (𝕜 := ℂ), map_sum]
    simp only [map_sum, map_smul, lp.lsingle_apply, coupledEquiv_single]
  exact DFunLike.congr_fun h x

/-- The unitary Clebsch–Gordan decomposition as an equality of representations after transport
by the change of basis. -/
theorem congr_coupledEquiv_hilbertSum (d₁ d₂ : ℕ) :
    ContinuousLinearEquiv.congr (coupledEquiv d₁ d₂).toContinuousLinearEquiv
      (ContRepresentation.hilbertSum
        (fun k : Fin (min d₁ d₂ + 1) ↦ unitaryModel (d₁ + d₂ - 2 * (k : ℕ)))
        (fun _ ↦ isUnitary_unitaryModel _)) =
      ContRepresentation.tprod (unitaryModel d₁) (unitaryModel d₂) := by
  refine DFunLike.ext _ _ fun g ↦ ContinuousLinearMap.ext fun x ↦ ?_
  simp [coupledEquiv_intertwines]

end TauCeti.SU2
