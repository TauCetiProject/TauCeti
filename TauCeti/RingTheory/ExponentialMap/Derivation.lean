/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.ExponentialMap.Degree
public import TauCeti.RingTheory.Derivation.Basic
public import TauCeti.RingTheory.Derivation.TaylorExp
import TauCeti.Algebra.Module.LinearMap.Iterate
import TauCeti.Data.Nat.Choose.Cast

/-!
# Exponential maps and locally nilpotent derivations

On a rational algebra the first component determines the entire exponential map.
`TauCeti.ExponentialMap.equivLocallyNilpotentDerivation` identifies these maps with
locally nilpotent derivations via `Derivation.toExponentialMap`. Already for additively
torsion-free rings, the invariant subalgebra is the kernel of the derivation, and the degree
filtration is given by the kernels of its successive iterates. In particular, elements of degree
one can be detected by just two applications of the derivation.

## References

* G. Freudenburg, *Algebraic Theory of Locally Nilpotent Derivations*, Chapter 1.
-/

public section

open TauCeti

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]

namespace Derivation

open TauCeti.ExponentialMap

variable [Algebra ℚ A] (D : Derivation R A A) (hD : ∀ a, ∃ n, D^[n] a = 0)

/-- The exponential map `exp(tD)` of a locally nilpotent derivation. -/
noncomputable def toExponentialMap : ExponentialMap R A where
  toAlgHom := D.taylorExpPolynomial hD
  coeff_toAlgHom_zero' a := by simp [Derivation.coeff_taylorExpPolynomial]
  map_toAlgHom' a := map_eq_aeval_iff.mpr fun i j ↦ by
    simp only [Derivation.coeff_taylorExpPolynomial]
    rw [iterate_map_rat_smul, ← Function.iterate_add_apply, smul_smul,
      Nat.inv_factorial_mul_inv_factorial, mul_smul, Nat.cast_smul_eq_nsmul]

@[simp]
theorem toExponentialMap_apply (a : A) :
    D.toExponentialMap hD a = D.taylorExpPolynomial hD a := (rfl)

@[simp]
theorem coeff_toExponentialMap (n : ℕ) (a : A) :
    (D.toExponentialMap hD).coeff n a = (n.factorial : ℚ)⁻¹ • D^[n] a := by
  rw [coeff_apply, toExponentialMap_apply, Derivation.coeff_taylorExpPolynomial]

@[simp]
theorem derivation_toExponentialMap : (D.toExponentialMap hD).derivation = D :=
  Derivation.ext fun a ↦ by simp

end Derivation

namespace TauCeti.ExponentialMap

variable (φ : ExponentialMap R A)

section Rational

variable [Algebra ℚ A]

/-- Each component is the corresponding divided iterate of the first component. -/
theorem coeff_eq_inv_factorial_smul_iterate (n : ℕ) (a : A) :
    φ.coeff n a = (n.factorial : ℚ)⁻¹ • φ.derivation^[n] a := by
  rw [iterate_derivation_apply, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (by positivity)]

@[simp]
theorem toExponentialMap_derivation :
    φ.derivation.toExponentialMap φ.exists_iterate_derivation_eq_zero = φ := by
  refine ext_coeff fun n ↦ LinearMap.ext fun a ↦ ?_
  rw [Derivation.coeff_toExponentialMap, ← coeff_eq_inv_factorial_smul_iterate]

variable (R A) in
/-- Exponential maps on a rational algebra correspond to locally nilpotent derivations. -/
noncomputable def equivLocallyNilpotentDerivation :
    ExponentialMap R A ≃ {D : Derivation R A A // ∀ a, ∃ n, D^[n] a = 0} where
  toFun φ := ⟨φ.derivation, φ.exists_iterate_derivation_eq_zero⟩
  invFun D := D.val.toExponentialMap D.property
  left_inv φ := φ.toExponentialMap_derivation
  right_inv D := Subtype.ext (D.val.derivation_toExponentialMap D.property)

@[simp]
theorem coe_equivLocallyNilpotentDerivation_apply :
    (equivLocallyNilpotentDerivation R A φ : Derivation R A A) = φ.derivation := (rfl)

@[simp]
theorem equivLocallyNilpotentDerivation_symm_apply
    (d : {D : Derivation R A A // ∀ a, ∃ n, D^[n] a = 0}) :
    (equivLocallyNilpotentDerivation R A).symm d = d.val.toExponentialMap d.property := (rfl)

end Rational

section TorsionFree

variable [HasUniqueDiv A]

/- Statement reference for Taylor degree: the order of an orbit in OpenAI's openai/math,
commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/Algebra/AffineCancellation/Order.lean, lines 18–44. -/

/-- The degree of an element is the least `n` for which its derivative of order `n + 1` vanishes. -/
theorem natDegree_le_iff_iterate_derivation_eq_zero (a : A) (n : ℕ) :
    φ.natDegree a ≤ n ↔ φ.derivation^[n + 1] a = 0 := by
  rw [natDegree_def]
  refine ⟨fun h ↦ φ.iterate_derivation_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le h), ?_⟩
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro h i hi
  have hz := iterate_map_eq_zero_of_le φ.derivation h (Nat.succ_le_of_lt hi)
  rw [iterate_derivation_apply, coeff_apply,
    nsmul_eq_zero_iff_right (Nat.factorial_ne_zero i)] at hz
  exact hz

/-- Invariants are precisely the elements killed by the derivation. -/
theorem invariants_eq_kerSubalgebra : φ.invariants = φ.derivation.kerSubalgebra := by
  ext a
  rw [Derivation.mem_kerSubalgebra, ← natDegree_eq_zero_iff, ← Nat.le_zero,
    natDegree_le_iff_iterate_derivation_eq_zero, Function.iterate_one]

/-- The first component vanishes exactly for the trivial exponential map. -/
theorem derivation_eq_zero_iff : φ.derivation = 0 ↔ φ = trivial R A := by
  refine ⟨fun h ↦ φ.invariants_eq_top_iff.mp ?_, fun h ↦ by rw [h, derivation_trivial]⟩
  rw [invariants_eq_kerSubalgebra, h]
  ext
  simp

/-- Elements of degree one have nonzero invariant first derivative. -/
theorem natDegree_eq_one_iff (a : A) :
    φ.natDegree a = 1 ↔ φ.derivation a ≠ 0 ∧ φ.derivation (φ.derivation a) = 0 := by
  rw [show φ.natDegree a = 1 ↔ ¬φ.natDegree a ≤ 0 ∧ φ.natDegree a ≤ 1 by omega,
    natDegree_le_iff_iterate_derivation_eq_zero, natDegree_le_iff_iterate_derivation_eq_zero]
  simp [Function.iterate_succ_apply]

/- Adapted from the last-nonzero-iterate argument of OpenAI's `last_nonzero` and
`exists_slice` (openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/Algebra/AffineCancellation/RationalSlice.lean, lines 17–45).
Here the degree determines the last nonzero iterate. -/

/-- A nontrivial exponential map on an additively torsion-free ring attains degree one. -/
theorem exists_natDegree_eq_one (h : φ.invariants ≠ ⊤) : ∃ a, φ.natDegree a = 1 := by
  have hne : φ.derivation ≠ 0 := by
    rwa [Ne, derivation_eq_zero_iff, ← invariants_eq_top_iff]
  obtain ⟨a, ha⟩ : ∃ a, φ.derivation a ≠ 0 := DFunLike.ne_iff.mp hne
  have hd := φ.natDegree_le_iff_iterate_derivation_eq_zero a
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show φ.natDegree a ≠ 0 from
    fun e ↦ ha ((hd 0).mp e.le))
  refine ⟨φ.derivation^[n] a, (φ.natDegree_eq_one_iff _).mpr ?_⟩
  rw [← Function.iterate_succ_apply' φ.derivation n, ← Function.iterate_succ_apply' φ.derivation,
    Ne, ← hd, ← hd, hn]
  omega

end TorsionFree

end TauCeti.ExponentialMap

namespace Derivation

open TauCeti.ExponentialMap

variable [Algebra ℚ A]

@[simp]
theorem toExponentialMap_zero (hD : ∀ a, ∃ n, (0 : Derivation R A A)^[n] a = 0) :
    toExponentialMap (0 : Derivation R A A) hD = trivial R A := by
  have : HasUniqueDiv A := .of_module_rat A
  rw [← derivation_eq_zero_iff, derivation_toExponentialMap]

@[simp]
theorem invariants_toExponentialMap (D : Derivation R A A) (hD : ∀ a, ∃ n, D^[n] a = 0) :
    (D.toExponentialMap hD).invariants = D.kerSubalgebra := by
  have : HasUniqueDiv A := .of_module_rat A
  rw [invariants_eq_kerSubalgebra, derivation_toExponentialMap]

end Derivation
