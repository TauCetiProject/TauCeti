/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Coinvariant.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# A tensor product model for the last strand

The coinvariant algebra on `n + 1` variables is the base change of the polynomial algebra on
the first `n` variables along the map from symmetric polynomials to `R[t]/(t^(n+1))` sending
the elementary symmetric polynomial `e_r` to `(-t)^r`. The tensor product model retains the
action on the first variables and multiplication by the last variable, as needed for
restricting nilHecke coinvariant modules.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2 and Proposition 3.11.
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
algebra by `e_r ↦ (-t)^r`. -/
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
instance : Algebra (symmetricSubalgebra (Fin n) R) (LastStrandCoefficients R n) :=
  (lastStrandScalarHom R n).toRingHom.toAlgebra

/-- The scalar map for the last-strand coefficients. -/
@[simp]
theorem algebraMap_lastStrandCoefficients (p : symmetricSubalgebra (Fin n) R) :
    algebraMap (symmetricSubalgebra (Fin n) R) (LastStrandCoefficients R n) p =
      lastStrandScalarHom R n p := (rfl)

instance : IsScalarTower R (symmetricSubalgebra (Fin n) R) (LastStrandCoefficients R n) :=
  IsScalarTower.of_algebraMap_eq fun r ↦ ((lastStrandScalarHom R n).commutes r).symm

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

/-- Evaluation on the first variables agrees with the last-strand scalar map on symmetric
polynomials. This is the balancing identity for the tensor product. -/
theorem lastStrandCoefficientMap_scalar (p : symmetricSubalgebra (Fin n) R) :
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
    IsScalarTower.of_algebraMap_eq fun r ↦
      ((f.comp (symmetricSubalgebra (Fin n) R).val).commutes r).symm
  let f' : MvPolynomial (Fin n) R →ₐ[symmetricSubalgebra (Fin n) R]
      PolynomialCoinvariant R (Fin (n + 1)) :=
    { __ := f.toRingHom
      commutes' := fun _ ↦ rfl }
  let g' : LastStrandCoefficients R n →ₐ[symmetricSubalgebra (Fin n) R]
      PolynomialCoinvariant R (Fin (n + 1)) :=
    { __ := (lastStrandCoefficientMap R n).toRingHom
      commutes' := lastStrandCoefficientMap_scalar R n }
  exact (Algebra.TensorProduct.productMap f' g').restrictScalars R

/-- Evaluation of a pure tensor. -/
@[simp]
private theorem lastStrandTensorMap_tmul (p : MvPolynomial (Fin n) R)
    (q : LastStrandCoefficients R n) :
    lastStrandTensorMap R n (p ⊗ₜ q) =
      mk R _ (rename Fin.castSucc p) * lastStrandCoefficientMap R n q := (rfl)

private def lastStrandVariables : Fin (n + 1) → LastStrandModel R n :=
  Fin.lastCases (1 ⊗ₜ AdjoinRoot.root (Polynomial.X ^ (n + 1) : Polynomial R))
    (fun i ↦ X i ⊗ₜ 1)

private theorem lastStrandVariables_rename (p : MvPolynomial (Fin n) R) :
    aeval (lastStrandVariables R n) (rename Fin.castSucc p) = p ⊗ₜ 1 := by
  have h : (aeval (lastStrandVariables R n)).comp (rename Fin.castSucc) =
      (Algebra.TensorProduct.includeLeft : MvPolynomial (Fin n) R →ₐ[R] LastStrandModel R n) := by
    ext i
    simp [lastStrandVariables]
  exact DFunLike.congr_fun h p

private theorem lastStrandVariables_esymm_first (r : ℕ) :
    aeval (lastStrandVariables R n) (rename Fin.castSucc (esymm (Fin n) R r)) =
      1 ⊗ₜ ((-AdjoinRoot.root (Polynomial.X ^ (n + 1) : Polynomial R)) ^ r) := by
  rw [lastStrandVariables_rename]
  rw [← lastStrandScalarHom_esymm R n r]
  exact Algebra.TensorProduct.tmul_one_eq_one_tmul
    (A := MvPolynomial (Fin n) R) (B := LastStrandCoefficients R n)
    (⟨esymm (Fin n) R r, esymm_isSymmetric _ _ _⟩ : symmetricSubalgebra (Fin n) R)

private theorem lastStrandVariables_esymm (r : ℕ) :
    aeval (lastStrandVariables R n) (esymm (Fin (n + 1)) R (r + 1)) = 0 := by
  have h := congrArg (fun p ↦ aeval (lastStrandVariables R n)
      (rename finSuccEquivLast.symm p)) (esymm_option_succ R (Fin n) r)
  simp only [rename_esymm, map_add, map_mul, rename_rename, rename_X,
    Function.comp_def, finSuccEquivLast_symm_some, finSuccEquivLast_symm_none,
    aeval_X, lastStrandVariables, Fin.lastCases_last, lastStrandVariables_esymm_first] at h
  rw [h, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← TensorProduct.tmul_add]
  simp [pow_succ, mul_comm]

private theorem lastStrandVariables_annihilates :
    symmetricAugmentationIdeal R (Fin (n + 1)) ≤
      (aeval (lastStrandVariables R n)).ker := by
  refine symmetricAugmentationIdeal_le_iff.mpr fun p hp hc ↦ ?_
  obtain ⟨q, hq⟩ := esymmAlgHom_surjective R (Fintype.card_fin (n + 1)).le ⟨p, hp⟩
  have hq' : aeval (fun i : Fin (n + 1) ↦ esymm (Fin (n + 1)) R (i + 1)) q = p := by
    simpa only [esymmAlgHom_apply] using congrArg Subtype.val hq
  have he : (aeval (lastStrandVariables R n)).comp
      (aeval fun i : Fin (n + 1) ↦ esymm (Fin (n + 1)) R (i + 1)) =
      (aeval (0 : Fin (n + 1) → LastStrandModel R n)) := by
    ext i
    simp [lastStrandVariables_esymm]
  have hconst : constantCoeff q = 0 := by
    have he' : (aeval (0 : Fin (n + 1) → R)).comp
        (aeval fun i : Fin (n + 1) ↦ esymm (Fin (n + 1)) R (i + 1)) =
        aeval (0 : Fin (n + 1) → R) := by
      ext i
      simp [constantCoeff_esymm]
    have := DFunLike.congr_fun he' q
    simpa only [AlgHom.comp_apply, hq', aeval_zero, Algebra.algebraMap_self,
      RingHom.id_apply, hc] using this.symm
  -- Kernel membership uses the underlying ring homomorphism; expose its evaluation.
  change aeval (lastStrandVariables R n) p = 0
  have hh := DFunLike.congr_fun he q
  simpa only [AlgHom.comp_apply, hq', aeval_zero, hconst, map_zero] using hh

/-- The inverse evaluation map, sending the first variables to the first tensor factor and
the last variable to the truncated generator in the second factor. -/
private def lastStrandTensorInverse : PolynomialCoinvariant R (Fin (n + 1)) →ₐ[R]
    LastStrandModel R n :=
  Ideal.Quotient.liftₐ _ (aeval (lastStrandVariables R n))
    (fun _ hp ↦ lastStrandVariables_annihilates R n hp)

/-- The inverse evaluation on a polynomial representative. -/
private theorem lastStrandTensorInverse_mk (p : MvPolynomial (Fin (n + 1)) R) :
    lastStrandTensorInverse R n (mk R _ p) = aeval (lastStrandVariables R n) p := by
  rw [lastStrandTensorInverse, mk_eq_quotient_mk]
  exact Ideal.Quotient.liftₐ_apply _ _ _ _

/-- Inverse evaluation on a polynomial in the first variables. -/
@[simp]
private theorem lastStrandTensorInverse_mk_rename (p : MvPolynomial (Fin n) R) :
    lastStrandTensorInverse R n (mk R _ (rename Fin.castSucc p)) = p ⊗ₜ 1 := by
  rw [lastStrandTensorInverse_mk, lastStrandVariables_rename]

/-- Inverse evaluation on the last variable. -/
@[simp]
private theorem lastStrandTensorInverse_mk_X_last :
    lastStrandTensorInverse R n (mk R _ (X (Fin.last n))) =
      1 ⊗ₜ AdjoinRoot.root (Polynomial.X ^ (n + 1) : Polynomial R) := by
  rw [lastStrandTensorInverse_mk]
  simp [lastStrandVariables]

private theorem lastStrandTensorInverse_coefficient (q : LastStrandCoefficients R n) :
    lastStrandTensorInverse R n (lastStrandCoefficientMap R n q) = 1 ⊗ₜ q := by
  have h : (lastStrandTensorInverse R n).comp (lastStrandCoefficientMap R n) =
      (Algebra.TensorProduct.includeRight.restrictScalars R :
        LastStrandCoefficients R n →ₐ[R] LastStrandModel R n) := by
    apply AdjoinRoot.algHom_ext
    simp
  exact DFunLike.congr_fun h q

private theorem lastStrandTensorInverse_comp_map :
    (lastStrandTensorInverse R n).comp (lastStrandTensorMap R n) =
      AlgHom.id R (LastStrandModel R n) := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul p q => simp [lastStrandTensorInverse_coefficient, Algebra.TensorProduct.tmul_mul_tmul]
  | add z w hz hw => simpa only [map_add] using congrArg₂ (· + ·) hz hw

private theorem lastStrandTensorMap_comp_inverse :
    (lastStrandTensorMap R n).comp (lastStrandTensorInverse R n) =
      AlgHom.id R (PolynomialCoinvariant R (Fin (n + 1))) := by
  apply AlgHom.ext
  intro q
  obtain ⟨p, rfl⟩ := mk_surjective q
  have h : (lastStrandTensorMap R n).comp (aeval (lastStrandVariables R n)) =
      mk R (Fin (n + 1)) := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [lastStrandVariables]
    · simp [lastStrandVariables]
  simpa only [AlgHom.comp_apply, AlgHom.id_apply, lastStrandTensorInverse_mk] using
    DFunLike.congr_fun h p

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
      mk R _ (rename Fin.castSucc p) * lastStrandCoefficientMap R n q :=
  lastStrandTensorMap_tmul R n p q

/-- The inverse tensor product model on polynomials in the first variables. -/
@[simp]
theorem lastStrandTensorEquiv_symm_mk_rename (p : MvPolynomial (Fin n) R) :
    (lastStrandTensorEquiv R n).symm (mk R _ (rename Fin.castSucc p)) = p ⊗ₜ 1 :=
  lastStrandTensorInverse_mk_rename R n p

/-- The inverse tensor product model on the last variable. -/
@[simp]
theorem lastStrandTensorEquiv_symm_mk_X_last :
    (lastStrandTensorEquiv R n).symm (mk R _ (X (Fin.last n))) =
      1 ⊗ₜ AdjoinRoot.root (Polynomial.X ^ (n + 1) : Polynomial R) :=
  lastStrandTensorInverse_mk_X_last R n

end TauCeti.PolynomialCoinvariant
