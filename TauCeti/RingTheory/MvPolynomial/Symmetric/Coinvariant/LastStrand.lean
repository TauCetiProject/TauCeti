/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Coinvariant.Basic

/-!
# A tensor product model for the last strand

The coinvariant algebra on `n + 1` variables is the base change of the polynomial algebra on
the first `n` variables along the map from symmetric polynomials to `R[t]/(t^(n+1))` sending
the elementary symmetric polynomial `e_r` to `(-t)^r`. The tensor product model retains the
action on the first variables and multiplication by the last variable, as needed for
restricting nilHecke coinvariant modules.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2 (background on the coinvariant representation) and Proposition 3.11 (background on
  restriction). The explicit tensor realization is constructed here from the symmetric recurrence.
-/

public section

noncomputable section

namespace TauCeti.PolynomialCoinvariant

open MvPolynomial
open scoped TensorProduct

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The coefficient algebra `R[t]/(t^(n+1))` for restriction to the last strand. -/
abbrev LastStrandCoefficients := AdjoinRoot (Polynomial.X ^ (n + 1) : Polynomial R)

/-- Symmetric polynomials on the first `n` variables act on the truncated last-variable
algebra by `e_r ↦ (-t)^r`. The inverse of Mathlib's `MvPolynomial.esymmAlgEquiv`
supplies the elementary symmetric coordinates used for evaluation. -/
def lastStrandScalarHom : symmetricSubalgebra (Fin n) R →ₐ[R] LastStrandCoefficients R n :=
  (aeval fun i : Fin n ↦ (-AdjoinRoot.root (Polynomial.X ^ (n + 1) : Polynomial R)) ^
    ((i : ℕ) + 1)).comp (esymmAlgEquiv (Fin n) R (Fintype.card_fin n)).symm.toAlgHom

/-- Every elementary symmetric polynomial has its expected value in the truncated
coefficient ring, including indices beyond the number of first variables. -/
@[simp]
theorem lastStrandScalarHom_esymm (r : ℕ) :
    lastStrandScalarHom R n ⟨esymm (Fin n) R r, esymm_isSymmetric _ _ _⟩ =
      (-AdjoinRoot.root (Polynomial.X ^ (n + 1) : Polynomial R)) ^ r := by
  rcases r with _ | r
  · have h : (⟨esymm (Fin n) R 0, esymm_isSymmetric _ _ _⟩ :
        symmetricSubalgebra (Fin n) R) = 1 := Subtype.ext (by simp)
    rw [h, map_one, pow_zero]
  by_cases hr : r < n
  · have hi := esymmAlgEquiv_symm_apply (σ := Fin n) R (Fintype.card_fin n) ⟨r, hr⟩
    simp [lastStrandScalarHom, hi]
  · have he : esymm (Fin n) R (r + 1) = 0 := esymm_eq_zero_of_card_lt (by simp; omega)
    have ht : AdjoinRoot.root (Polynomial.X ^ (n + 1) : Polynomial R) ^ (n + 1) = 0 := by
      simpa using AdjoinRoot.eval₂_root (Polynomial.X ^ (n + 1) : Polynomial R)
    have hz := pow_eq_zero_of_le (by omega : n + 1 ≤ r + 1) ht
    have he' : (⟨esymm (Fin n) R (r + 1), esymm_isSymmetric _ _ _⟩ :
        symmetricSubalgebra (Fin n) R) = 0 := Subtype.ext he
    rw [he', map_zero, neg_pow, hz, mul_zero]

/-- The symmetric-polynomial algebra structure used in the last-strand tensor product. -/
scoped instance : Algebra (symmetricSubalgebra (Fin n) R) (LastStrandCoefficients R n) :=
  (lastStrandScalarHom R n).toRingHom.toAlgebra

/-- The symmetric-polynomial action extends the ordinary `R`-action on the truncated
factor, making the balanced tensor product an `R`-algebra. -/
scoped instance : IsScalarTower R (symmetricSubalgebra (Fin n) R) (LastStrandCoefficients R n) :=
  IsScalarTower.of_algHom (lastStrandScalarHom R n)

/-- The chosen symmetric-polynomial algebra map is `lastStrandScalarHom`. -/
@[simp]
theorem algebraMap_lastStrandCoefficients_apply (p : symmetricSubalgebra (Fin n) R) :
    algebraMap (symmetricSubalgebra (Fin n) R) (LastStrandCoefficients R n) p =
      lastStrandScalarHom R n p := rfl

/-- Evaluate the truncated variable at the last variable of the coinvariant algebra. -/
def lastStrandCoefficientMap : LastStrandCoefficients R n →ₐ[R]
    PolynomialCoinvariant R (Fin (n + 1)) :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) (mk R _ (X (Fin.last n)))
    (by simpa using mk_X_last_pow_eq_zero (R := R) (n := n))

/-- The truncated generator is sent to the last variable. -/
@[simp]
theorem lastStrandCoefficientMap_root :
    lastStrandCoefficientMap R n (AdjoinRoot.root (Polynomial.X ^ (n + 1) : Polynomial R)) =
      mk R _ (X (Fin.last n)) := by
  simp [lastStrandCoefficientMap]

/-- A polynomial residue evaluates at the last coinvariant variable. -/
@[simp]
theorem lastStrandCoefficientMap_mk (p : Polynomial R) :
    lastStrandCoefficientMap R n (AdjoinRoot.mk _ p) =
      Polynomial.aeval (mk R _ (X (Fin.last n))) p := by
  exact AdjoinRoot.liftAlgHom_mk _ _ _ _ _

/-- Evaluation on the first variables agrees with the last-strand scalar map on symmetric
polynomials. This is the balancing identity for the tensor product. -/
@[simp]
theorem lastStrandCoefficientMap_lastStrandScalarHom (p : symmetricSubalgebra (Fin n) R) :
    lastStrandCoefficientMap R n (lastStrandScalarHom R n p) =
      mk R _ (rename Fin.castSucc (p : MvPolynomial (Fin n) R)) := by
  let f := (lastStrandCoefficientMap R n).comp (lastStrandScalarHom R n)
  let g := ((mk R (Fin (n + 1))).comp (rename Fin.castSucc)).comp
    (symmetricSubalgebra (Fin n) R).val
  have h : f.comp (esymmAlgEquiv (Fin n) R (Fintype.card_fin n)).toAlgHom =
      g.comp (esymmAlgEquiv (Fin n) R (Fintype.card_fin n)).toAlgHom := by
    ext i
    have he : esymmAlgHom (Fin n) R n (X i) =
        ⟨esymm (Fin n) R (i + 1), esymm_isSymmetric _ _ _⟩ := by
      apply Subtype.ext
      simp [esymmAlgHom_apply]
    simp [f, g, esymmAlgEquiv_apply, he, mk_rename_castSucc_esymm]
  obtain ⟨q, rfl⟩ := (esymmAlgEquiv (Fin n) R (Fintype.card_fin n)).surjective p
  exact DFunLike.congr_fun h q

/-- The tensor product of the first-variable polynomial algebra with the truncated last
variable, balanced over the symmetric polynomials. -/
abbrev LastStrandModel := MvPolynomial (Fin n) R ⊗[symmetricSubalgebra (Fin n) R]
  LastStrandCoefficients R n

/-- Multiply the first-variable and last-variable evaluations in the coinvariant algebra. -/
private def lastStrandTensorMap :
    LastStrandModel R n →ₐ[R] PolynomialCoinvariant R (Fin (n + 1)) := by
  let f := (mk R (Fin (n + 1))).comp (rename Fin.castSucc)
  letI := (f.comp (symmetricSubalgebra (Fin n) R).val).toRingHom.toAlgebra
  letI : IsScalarTower R (symmetricSubalgebra (Fin n) R)
      (PolynomialCoinvariant R (Fin (n + 1))) :=
    IsScalarTower.of_algHom (f.comp (symmetricSubalgebra (Fin n) R).val)
  let f' : MvPolynomial (Fin n) R →ₐ[symmetricSubalgebra (Fin n) R]
      PolynomialCoinvariant R (Fin (n + 1)) :=
    { __ := f.toRingHom
      commutes' := fun _ ↦ rfl }
  let g' : LastStrandCoefficients R n →ₐ[symmetricSubalgebra (Fin n) R]
      PolynomialCoinvariant R (Fin (n + 1)) :=
    { __ := (lastStrandCoefficientMap R n).toRingHom
      commutes' := lastStrandCoefficientMap_lastStrandScalarHom R n }
  exact (Algebra.TensorProduct.productMap f' g').restrictScalars R

private theorem lastStrandTensorMap_tmul (p : MvPolynomial (Fin n) R)
    (q : LastStrandCoefficients R n) :
    lastStrandTensorMap R n (p ⊗ₜ q) =
      mk R _ (rename Fin.castSucc p) * lastStrandCoefficientMap R n q := by
  dsimp only [lastStrandTensorMap]
  simp only [AlgHom.restrictScalars_apply, Algebra.TensorProduct.productMap_apply_tmul]
  rfl

private def lastStrandVariables : Fin (n + 1) → LastStrandModel R n :=
  Fin.lastCases (1 ⊗ₜ AdjoinRoot.root (Polynomial.X ^ (n + 1) : Polynomial R))
    (fun i ↦ X i ⊗ₜ 1)

private theorem aeval_lastStrandVariables_rename_castSucc (p : MvPolynomial (Fin n) R) :
    aeval (lastStrandVariables R n) (rename Fin.castSucc p) = p ⊗ₜ 1 := by
  have h : lastStrandVariables R n ∘ Fin.castSucc =
      (Algebra.TensorProduct.includeLeft : MvPolynomial (Fin n) R →ₐ[R] LastStrandModel R n) ∘
        X := by
    funext i
    simp [lastStrandVariables]
  rw [← AlgHom.comp_apply, aeval_comp_rename, h, ← aeval_unique]
  exact Algebra.TensorProduct.includeLeft_apply p

private theorem aeval_lastStrandVariables_rename_castSucc_esymm (r : ℕ) :
    aeval (lastStrandVariables R n) (rename Fin.castSucc (esymm (Fin n) R r)) =
      1 ⊗ₜ ((-AdjoinRoot.root (Polynomial.X ^ (n + 1) : Polynomial R)) ^ r) := by
  rw [aeval_lastStrandVariables_rename_castSucc]
  rw [← lastStrandScalarHom_esymm R n r]
  simpa [algebraMap_lastStrandCoefficients_apply] using
    Algebra.TensorProduct.tmul_one_eq_one_tmul
    (A := MvPolynomial (Fin n) R) (B := LastStrandCoefficients R n)
    (⟨esymm (Fin n) R r, esymm_isSymmetric _ _ _⟩ : symmetricSubalgebra (Fin n) R)

private theorem aeval_lastStrandVariables_esymm_succ_eq_zero (r : ℕ) :
    aeval (lastStrandVariables R n) (esymm (Fin (n + 1)) R (r + 1)) = 0 := by
  rw [esymm_fin_castSucc, map_add, map_mul, aeval_X,
    aeval_lastStrandVariables_rename_castSucc_esymm,
    aeval_lastStrandVariables_rename_castSucc_esymm]
  simp only [lastStrandVariables, Fin.lastCases_last,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← TensorProduct.tmul_add]
  simp [pow_succ, mul_comm]

private theorem symmetricAugmentationIdeal_le_ker_aeval_lastStrandVariables :
    symmetricAugmentationIdeal R (Fin (n + 1)) ≤
      (aeval (lastStrandVariables R n)).ker := by
  refine symmetricAugmentationIdeal_le_iff.mpr fun p hp hc ↦ ?_
  obtain ⟨q, hq⟩ := esymmAlgHom_surjective R (Fintype.card_fin (n + 1)).le ⟨p, hp⟩
  have hq' : aeval (fun i : Fin (n + 1) ↦ esymm (Fin (n + 1)) R (i + 1)) q = p := by
    simpa only [esymmAlgHom_apply] using congrArg Subtype.val hq
  have hconst : constantCoeff q = 0 := by
    have h := congrArg (aeval (0 : Fin (n + 1) → R)) hq'
    rw [← AlgHom.comp_apply, comp_aeval] at h
    simpa [constantCoeff_esymm, hc] using h
  simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rw [← hq', ← AlgHom.comp_apply, comp_aeval]
  simp [aeval_lastStrandVariables_esymm_succ_eq_zero, hconst]

/-- The inverse evaluation map, sending the first variables to the first tensor factor and
the last variable to the truncated generator in the second factor. -/
private def lastStrandTensorInverse : PolynomialCoinvariant R (Fin (n + 1)) →ₐ[R]
    LastStrandModel R n :=
  Ideal.Quotient.liftₐ _ (aeval (lastStrandVariables R n))
    (fun _ hp ↦ symmetricAugmentationIdeal_le_ker_aeval_lastStrandVariables R n hp)

/-- The inverse evaluation on a polynomial representative. -/
private theorem lastStrandTensorInverse_mk (p : MvPolynomial (Fin (n + 1)) R) :
    lastStrandTensorInverse R n (mk R _ p) = aeval (lastStrandVariables R n) p := by
  rw [lastStrandTensorInverse, mk_def]
  exact DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp (symmetricAugmentationIdeal R _)
    (aeval (lastStrandVariables R n)) fun _ hp ↦
      symmetricAugmentationIdeal_le_ker_aeval_lastStrandVariables R n hp) p

private theorem lastStrandTensorInverse_coefficient (q : LastStrandCoefficients R n) :
    lastStrandTensorInverse R n (lastStrandCoefficientMap R n q) = 1 ⊗ₜ q := by
  have h : (lastStrandTensorInverse R n).comp (lastStrandCoefficientMap R n) =
      (Algebra.TensorProduct.includeRight.restrictScalars R :
        LastStrandCoefficients R n →ₐ[R] LastStrandModel R n) := by
    apply AdjoinRoot.algHom_ext
    simp [lastStrandTensorInverse_mk, lastStrandVariables]
  exact DFunLike.congr_fun h q

private theorem lastStrandTensorInverse_comp_map :
    (lastStrandTensorInverse R n).comp (lastStrandTensorMap R n) =
      AlgHom.id R (LastStrandModel R n) := by
  apply AlgHom.toRingHom_injective
  refine Algebra.TensorProduct.ringHom_ext (RingHom.ext fun p ↦ ?_) (RingHom.ext fun q ↦ ?_)
  · simp only [RingHom.comp_apply, AlgHom.coe_toRingHom,
      Algebra.TensorProduct.includeLeftRingHom_apply, AlgHom.comp_apply, AlgHom.id_apply]
    rw [lastStrandTensorMap_tmul]
    simp [lastStrandTensorInverse_mk, aeval_lastStrandVariables_rename_castSucc]
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      Algebra.TensorProduct.includeRight_apply, AlgHom.comp_apply, AlgHom.id_apply]
    rw [lastStrandTensorMap_tmul]
    simp [lastStrandTensorInverse_coefficient]

private theorem lastStrandTensorMap_comp_inverse :
    (lastStrandTensorMap R n).comp (lastStrandTensorInverse R n) =
      AlgHom.id R (PolynomialCoinvariant R (Fin (n + 1))) := by
  apply AlgHom.ext
  intro q
  obtain ⟨p, rfl⟩ := mk_rename_castSucc_surjective (R := R) (n := n) q
  rw [AlgHom.comp_apply, lastStrandTensorInverse_mk,
    aeval_lastStrandVariables_rename_castSucc, AlgHom.id_apply]
  rw [lastStrandTensorMap_tmul, map_one, mul_one]

/-- **Last-strand tensor product model.** The coinvariants on `n + 1` variables are
`Polₙ ⊗[Λₙ] R[t]/(t^(n+1))`, with `e_r` acting on the truncated factor as `(-t)^r`. -/
def lastStrandTensorEquiv : LastStrandModel R n ≃ₐ[R]
    PolynomialCoinvariant R (Fin (n + 1)) :=
  AlgEquiv.ofAlgHom (lastStrandTensorMap R n) (lastStrandTensorInverse R n)
    (lastStrandTensorMap_comp_inverse R n) (lastStrandTensorInverse_comp_map R n)

/-- The tensor product model sends a pure tensor to the product of its evaluations. -/
@[simp]
theorem lastStrandTensorEquiv_tmul (p : MvPolynomial (Fin n) R)
    (q : LastStrandCoefficients R n) :
    lastStrandTensorEquiv R n (p ⊗ₜ q) =
      mk R _ (rename Fin.castSucc p) * lastStrandCoefficientMap R n q := by
  exact (AlgEquiv.ofAlgHom_apply _ _ _ _ _).trans (lastStrandTensorMap_tmul R n p q)

/-- The inverse tensor product model on polynomials in the first variables. -/
@[simp]
theorem lastStrandTensorEquiv_symm_mk_rename (p : MvPolynomial (Fin n) R) :
    (lastStrandTensorEquiv R n).symm (mk R _ (rename Fin.castSucc p)) = p ⊗ₜ 1 := by
  rw [AlgEquiv.symm_apply_eq]
  simp

/-- The inverse tensor product model on an arbitrary truncated coefficient. -/
@[simp]
theorem lastStrandTensorEquiv_symm_lastStrandCoefficientMap (q : LastStrandCoefficients R n) :
    (lastStrandTensorEquiv R n).symm (lastStrandCoefficientMap R n q) = 1 ⊗ₜ q := by
  rw [AlgEquiv.symm_apply_eq]
  simp

/-- The inverse tensor product model on the last variable. -/
@[simp]
theorem lastStrandTensorEquiv_symm_mk_X_last :
    (lastStrandTensorEquiv R n).symm (mk R _ (X (Fin.last n))) =
      1 ⊗ₜ AdjoinRoot.root (Polynomial.X ^ (n + 1) : Polynomial R) := by
  simpa only [lastStrandCoefficientMap_root] using
    lastStrandTensorEquiv_symm_lastStrandCoefficientMap R n
      (AdjoinRoot.root (Polynomial.X ^ (n + 1) : Polynomial R))

end TauCeti.PolynomialCoinvariant
