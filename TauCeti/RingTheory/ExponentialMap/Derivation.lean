/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.ExponentialMap.Degree
public import TauCeti.RingTheory.Derivation.Basic
public import TauCeti.RingTheory.Derivation.TaylorExp
import TauCeti.Data.Nat.Choose.Cast

/-!
# Exponential maps and locally nilpotent derivations

On a rational algebra the first component determines the entire exponential map.
`TauCeti.ExponentialMap.equivLocallyNilpotentDerivation` identifies these maps with
locally nilpotent derivations via `Derivation.taylorExpPolynomial`. The invariant subalgebra
is the kernel of the derivation, and the degree filtration is given by the kernels of its
successive iterates. In particular, elements of degree one can be detected by just two
applications of the derivation.

## References

* G. Freudenburg, *Algebraic Theory of Locally Nilpotent Derivations*, Chapter 1.
-/

public section

namespace TauCeti.ExponentialMap

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A] [Algebra ℚ A]
  (D : Derivation R A A) (hD : ∀ a, ∃ n, D^[n] a = 0) (φ : ExponentialMap R A)

/-- The exponential map `exp(tD)` of a locally nilpotent derivation. -/
noncomputable def ofDerivation : ExponentialMap R A where
  toAlgHom := D.taylorExpPolynomial hD
  coeff_toAlgHom_zero' a := by simp [Derivation.coeff_taylorExpPolynomial]
  map_toAlgHom' a := map_eq_aeval_iff.mpr fun i j ↦ by
    simp only [Derivation.coeff_taylorExpPolynomial]
    have h := map_rat_smul (D.toLinearMap ^ i) (j.factorial : ℚ)⁻¹ (D^[j] a)
    simp only [pow_apply_eq_iterate, Derivation.coeFn_coe] at h
    rw [h, ← Function.iterate_add_apply, smul_smul, Nat.inv_factorial_mul_inv_factorial,
      mul_smul, Nat.cast_smul_eq_nsmul]

@[simp]
theorem ofDerivation_apply (a : A) :
    ofDerivation D hD a = D.taylorExpPolynomial hD a := (rfl)

@[simp]
theorem coeff_ofDerivation (n : ℕ) (a : A) :
    (ofDerivation D hD).coeff n a = (n.factorial : ℚ)⁻¹ • D^[n] a := by
  rw [coeff_apply, ofDerivation_apply, Derivation.coeff_taylorExpPolynomial]

@[simp]
theorem derivation_ofDerivation : (ofDerivation D hD).derivation = D :=
  Derivation.ext fun a ↦ by simp

/-- Each component is the corresponding divided iterate of the first component. -/
theorem coeff_eq_inv_factorial_smul_iterate (n : ℕ) (a : A) :
    φ.coeff n a = (n.factorial : ℚ)⁻¹ • φ.derivation^[n] a := by
  rw [iterate_derivation_apply, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (by positivity)]

@[simp]
theorem ofDerivation_derivation :
    ofDerivation φ.derivation φ.exists_iterate_derivation_eq_zero = φ := by
  refine ext_coeff fun n ↦ LinearMap.ext fun a ↦ ?_
  rw [coeff_ofDerivation, ← coeff_eq_inv_factorial_smul_iterate]

variable (R A) in
/-- Exponential maps on a rational algebra correspond to locally nilpotent derivations. -/
noncomputable def equivLocallyNilpotentDerivation :
    ExponentialMap R A ≃ {D : Derivation R A A // ∀ a, ∃ n, D^[n] a = 0} where
  toFun φ := ⟨φ.derivation, φ.exists_iterate_derivation_eq_zero⟩
  invFun D := ofDerivation D.val D.property
  left_inv φ := φ.ofDerivation_derivation
  right_inv D := Subtype.ext (derivation_ofDerivation D.val D.property)

@[simp]
theorem coe_equivLocallyNilpotentDerivation_apply :
    (equivLocallyNilpotentDerivation R A φ : Derivation R A A) = φ.derivation := (rfl)

@[simp]
theorem equivLocallyNilpotentDerivation_symm_apply
    (d : {D : Derivation R A A // ∀ a, ∃ n, D^[n] a = 0}) :
    (equivLocallyNilpotentDerivation R A).symm d = ofDerivation d.val d.property := (rfl)

/-- The degree of an element is the least `n` for which its derivative of order `n + 1` vanishes. -/
theorem natDegree_le_iff_iterate_derivation_eq_zero (a : A) (n : ℕ) :
    φ.natDegree a ≤ n ↔ φ.derivation^[n + 1] a = 0 := by
  rw [natDegree_def, ← Derivation.natDegree_taylorExpPolynomial_le_iff φ.derivation
    φ.exists_iterate_derivation_eq_zero, ← ofDerivation_apply, ofDerivation_derivation]

/-- Invariants are precisely the elements killed by the derivation. -/
theorem invariants_eq_kerSubalgebra : φ.invariants = φ.derivation.kerSubalgebra := by
  ext a
  rw [Derivation.mem_kerSubalgebra, ← natDegree_eq_zero_iff, ← Nat.le_zero,
    natDegree_le_iff_iterate_derivation_eq_zero, Function.iterate_one]

@[simp]
theorem invariants_ofDerivation : (ofDerivation D hD).invariants = D.kerSubalgebra := by
  rw [invariants_eq_kerSubalgebra, derivation_ofDerivation]

/-- Elements of degree one have nonzero invariant first derivative. -/
theorem natDegree_eq_one_iff (a : A) :
    φ.natDegree a = 1 ↔ φ.derivation a ≠ 0 ∧ φ.derivation (φ.derivation a) = 0 := by
  rw [natDegree_def, ← Derivation.natDegree_taylorExpPolynomial_eq_one_iff φ.derivation
    φ.exists_iterate_derivation_eq_zero, ← ofDerivation_apply, ofDerivation_derivation]

/-- A nontrivial exponential map on a rational algebra attains degree one. -/
theorem exists_natDegree_eq_one (h : φ.invariants ≠ ⊤) : ∃ a, φ.natDegree a = 1 := by
  have hne : φ.derivation ≠ 0 := by
    intro hz
    apply h
    rw [invariants_eq_kerSubalgebra, hz]
    ext
    simp
  obtain ⟨a, ha⟩ := φ.derivation.exists_natDegree_taylorExpPolynomial_eq_one
    φ.exists_iterate_derivation_eq_zero hne
  rw [← ofDerivation_apply, ofDerivation_derivation] at ha
  exact ⟨a, by rwa [natDegree_def]⟩

end TauCeti.ExponentialMap
