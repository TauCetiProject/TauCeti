/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.ExponentialMap.Invariants
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.LinearAlgebra.PolynomialFamily
import TauCeti.Algebra.Polynomial.Bivariate.Basic

/-!
# Automorphisms from an exponential map

Evaluating the parameter at an invariant gives an automorphism of the algebra.
These automorphisms fix every invariant and commute with one another.
Addition of parameters corresponds to composition, so scalar evaluation gives an
action of the additive monoid of the base ring. Over a domain an infinite image of
the scalars suffices to recover the invariant ring from its fixed points.
Over an infinite field, `forall_evalAt_mem_iff_coeff_mem` detects stability
of subspaces by interpolation.

The same addition law gives the polynomial automorphism fixing the parameter
and acting on constants by the exponential map, as in A. J. Crachiola and
L. G. Makar-Limanov, *On the rigidity of small domains* (2005), §2.
-/

public section

open Polynomial

namespace TauCeti.ExponentialMap

noncomputable section

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A] (φ : ExponentialMap R A)

/-- The addition law after specialization of both parameters in a commutative `A`-algebra. -/
theorem eval₂_aeval_apply {B : Type*} [CommSemiring B] [Algebra A B] (x y : B) (a : A) :
    (φ a).eval₂ ((aeval x).toRingHom.comp (φ : A →+* A[X])) y =
      aeval (x + y) (φ a) := by
  have h := congrArg (aevalAeval x y) (φ.map_apply_eq_aeval a)
  rw [aevalAeval_eq_eval₂, eval₂_map, ← aeval_algHom_apply] at h
  simpa only [map_add, aevalAeval_X, aevalAeval_Y] using h

/-- Translating the parameter by an invariant specializes the addition law in the algebra. -/
theorem eval_eval_apply (x : A) {y : A} (hy : y ∈ φ.invariants) (a : A) :
    (φ ((φ a).eval y)).eval x = (φ a).eval (x + y) := by
  let f := (aeval (R := A) x).toRingHom.comp (φ : A →+* A[X])
  have hf (b : A) : f b = (φ b).eval x := by simp [f]
  have hfy : f y = y := by rw [hf, mem_invariants_iff.mp hy, eval_C]
  rw [← hf, ← eval₂_at_apply, hfy, φ.eval₂_aeval_apply]
  simp

private def specialization (c : A) : A →ₐ[R] A :=
  ((aeval (R := A) c).restrictScalars R).comp φ.toAlgHom

private theorem specialization_apply (c a : A) :
    φ.specialization c a = (φ a).eval c := by
  simp [specialization]

private theorem specialization_comp_neg {c : A} (hc : c ∈ φ.invariants) :
    (φ.specialization (-c)).comp (φ.specialization c) = AlgHom.id R A := by
  ext a
  simp only [AlgHom.comp_apply, specialization_apply, AlgHom.id_apply]
  rw [φ.eval_eval_apply _ hc, neg_add_cancel, eval_zero_apply]

/-- Evaluation at an invariant, with inverse given by evaluation at its negative. -/
def evalAtInvariant (c : φ.invariants) : A ≃ₐ[R] A :=
  AlgEquiv.ofAlgHom _ _ (by
    have h : -c.val ∈ φ.invariants := mem_invariants_iff.mpr (by
      rw [map_neg, mem_invariants_iff.mp c.property, map_neg])
    simpa using φ.specialization_comp_neg h) (φ.specialization_comp_neg c.property)

-- Keep the evaluation formulas explicit so that simp can cancel inverse applications
-- before reducing either automorphism to polynomial evaluation.
theorem evalAtInvariant_apply (c : φ.invariants) (a : A) :
    φ.evalAtInvariant c a = (φ a).eval c.val := φ.specialization_apply c a

theorem evalAtInvariant_symm_apply (c : φ.invariants) (a : A) :
    (φ.evalAtInvariant c).symm a = (φ a).eval (-c.val) :=
  φ.specialization_apply (-c.val) a

@[simp]
theorem evalAtInvariant_zero : φ.evalAtInvariant 0 = 1 := by
  ext a
  simp [evalAtInvariant_apply]

theorem evalAtInvariant_add (c d : φ.invariants) :
    φ.evalAtInvariant (c + d) = φ.evalAtInvariant c * φ.evalAtInvariant d := by
  ext a
  simp only [AlgEquiv.mul_apply, evalAtInvariant_apply, Subalgebra.coe_add,
    φ.eval_eval_apply _ d.property]

theorem commute_evalAtInvariant (c d : φ.invariants) :
    Commute (φ.evalAtInvariant c) (φ.evalAtInvariant d) := by
  unfold Commute SemiconjBy
  rw [← evalAtInvariant_add, add_comm, evalAtInvariant_add]

variable {φ} in
theorem evalAtInvariant_of_mem_invariants {a : A} (ha : a ∈ φ.invariants) (c : φ.invariants) :
    φ.evalAtInvariant c a = a := by
  rw [evalAtInvariant_apply, mem_invariants_iff.mp ha, eval_C]

/-- Evaluation of an exponential map at a scalar. -/
def evalAt (r : R) : A ≃ₐ[R] A :=
  φ.evalAtInvariant (algebraMap R φ.invariants r)

@[simp]
theorem evalAtInvariant_algebraMap (r : R) :
    φ.evalAtInvariant (algebraMap R φ.invariants r) = φ.evalAt r := (rfl)

theorem evalAt_apply (r : R) (a : A) :
    φ.evalAt r a = (φ a).eval (algebraMap R A r) := by
  simpa only [evalAt, Subalgebra.coe_algebraMap] using
    φ.evalAtInvariant_apply (algebraMap R φ.invariants r) a

theorem evalAt_symm_apply (r : R) (a : A) :
    (φ.evalAt r).symm a = (φ a).eval (-algebraMap R A r) := by
  simpa only [evalAt, Subalgebra.coe_algebraMap] using
    φ.evalAtInvariant_symm_apply (algebraMap R φ.invariants r) a

@[simp]
theorem evalAt_zero : φ.evalAt 0 = 1 := by simp [evalAt]

theorem evalAt_add (r s : R) : φ.evalAt (r + s) = φ.evalAt r * φ.evalAt s := by
  simp only [evalAt, map_add, evalAtInvariant_add]

/-- The action of the additive monoid of scalars by algebra automorphisms. -/
def evalAtHom : Multiplicative R →* (A ≃ₐ[R] A) where
  toFun r := φ.evalAt r.toAdd
  map_one' := φ.evalAt_zero
  map_mul' _ _ := φ.evalAt_add _ _

@[simp]
theorem evalAtHom_apply (r : Multiplicative R) :
    φ.evalAtHom r = φ.evalAt r.toAdd := (rfl)

theorem commute_evalAt (r s : R) : Commute (φ.evalAt r) (φ.evalAt s) := by
  simpa only [evalAtInvariant_algebraMap] using
    φ.commute_evalAtInvariant (algebraMap R φ.invariants r) (algebraMap R φ.invariants s)

variable {φ} in
theorem evalAt_of_mem_invariants {a : A} (ha : a ∈ φ.invariants) (r : R) :
    φ.evalAt r a = a := by
  simpa only [evalAtInvariant_algebraMap] using
    evalAtInvariant_of_mem_invariants ha (algebraMap R φ.invariants r)

section
variable {S : Type*} [CommRing S] [Algebra S A] (ψ : ExponentialMap S A)

@[simp]
theorem evalAtInvariant_neg (c : ψ.invariants) :
    ψ.evalAtInvariant (-c) = (ψ.evalAtInvariant c)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← evalAtInvariant_add, neg_add_cancel, evalAtInvariant_zero]

@[simp]
theorem evalAt_neg (r : S) : ψ.evalAt (-r) = (ψ.evalAt r)⁻¹ := by
  rw [← evalAtInvariant_algebraMap, map_neg, evalAtInvariant_neg, evalAtInvariant_algebraMap]

end

variable {φ} in
/-- Over a domain with infinitely many scalar values, the common fixed points of
the scalar evaluations are exactly the invariants. -/
theorem mem_invariants_iff_evalAt [IsDomain A] (h : (Set.range (algebraMap R A)).Infinite)
    {a : A} : a ∈ φ.invariants ↔ ∀ r : R, φ.evalAt r a = a := by
  refine ⟨evalAt_of_mem_invariants, fun ha ↦ mem_invariants_iff.mpr ?_⟩
  apply eq_of_infinite_eval_eq
  refine h.mono ?_
  rintro _ ⟨r, rfl⟩
  simpa only [Set.mem_ofPred_eq, eval_C, evalAt_apply] using ha r

/-- Over an infinite field, a subspace contains every scalar specialization of
an element exactly when it contains every component. Apply this to
`B.toSubmodule` for a subalgebra or `I.restrictScalars K` for an ideal. -/
theorem forall_evalAt_mem_iff_coeff_mem {K : Type*} [Field K] [Infinite K] [Algebra K A]
    (ψ : ExponentialMap K A) (W : Submodule K A) (a : A) :
    (∀ r : K, ψ.evalAt r a ∈ W) ↔ ∀ n : ℕ, ψ.coeff n a ∈ W := by
  have he (r : K) (d : ℕ) (hd : (ψ a).natDegree < d) :
      ψ.evalAt r a = ∑ n ∈ Finset.range d, r ^ n • ψ.coeff n a := by
    simp only [evalAt_apply, eval_eq_sum_range' hd, Algebra.smul_def, map_pow,
      coeff_apply, mul_comm ((algebraMap K A) r ^ _)]
  constructor
  · intro h n
    let d := max (ψ a).natDegree n + 1
    let x := Infinite.natEmbedding K
    refine mem_of_forall_sum_range_pow_smul_mem W
      (x := fun i : Fin d ↦ x i) (x.injective.comp Fin.val_injective)
      (u := fun k ↦ ψ.coeff k a) (fun i ↦ ?_) (Nat.lt_succ_of_le (le_max_right _ _))
    rw [← he _ d (Nat.lt_succ_of_le (le_max_left _ _))]
    exact h _
  · intro h r
    rw [he r _ (Nat.lt_succ_self _)]
    exact W.sum_mem fun n _ ↦ W.smul_mem _ (h n)

private def parameterHom (z : A[X]) : A[X] →ₐ[R] A[X] :=
  aevalTower (((aeval (R := A) z).restrictScalars R).comp φ.toAlgHom) X

private theorem parameterHom_comp_neg (z : A[X]) (hz : φ.parameterHom (-z) z = z) :
    (φ.parameterHom (-z)).comp (φ.parameterHom z) = AlgHom.id R A[X] := by
  apply Polynomial.algHom_ext'
  · ext a : 1
    simp only [AlgHom.comp_apply, CAlgHom_apply, AlgHom.id_apply]
    rw [parameterHom.eq_def φ z]
    simp only [aevalTower_C, AlgHom.comp_apply, AlgHom.restrictScalars_apply, coe_toAlgHom]
    rw [aeval_def, ← AlgHom.coe_toRingHom, hom_eval₂]
    simp only [AlgHom.coe_toRingHom, hz]
    -- Restricting scalars preserves the underlying ring homomorphism.
    have hcomp : ((φ.parameterHom (-z)) : A[X] →+* A[X]).comp (algebraMap A A[X]) =
        (aeval (-z)).toRingHom.comp (φ : A →+* A[X]) := by
      rw [parameterHom, aevalTower_comp_algebraMap, AlgHom.comp_toRingHom]
      rfl
    rw [hcomp, φ.eval₂_aeval_apply, neg_add_cancel]
    simp [← coeff_zero_eq_aeval_zero']
  · simp [parameterHom]

/-- The extension fixing the polynomial variable. Its inverse specializes
the exponential map at `-X` on constants. -/
def polynomialEquiv : A[X] ≃ₐ[R] A[X] :=
  AlgEquiv.ofAlgHom _ _ (by simpa using φ.parameterHom_comp_neg (-X) (by simp [parameterHom]))
    (φ.parameterHom_comp_neg X (by simp [parameterHom]))

@[simp]
theorem polynomialEquiv_C (a : A) : φ.polynomialEquiv (C a) = φ a := by
  simp [polynomialEquiv, parameterHom]

@[simp]
theorem polynomialEquiv_symm_C (a : A) :
    φ.polynomialEquiv.symm (C a) = aeval (-X : A[X]) (φ a) := by
  simp [polynomialEquiv, parameterHom]

@[simp]
theorem polynomialEquiv_symm_apply (a : A) : φ.polynomialEquiv.symm (φ a) = C a := by
  simpa only [polynomialEquiv_C] using φ.polynomialEquiv.symm_apply_apply (C a)

@[simp]
theorem polynomialEquiv_aeval_neg_X (a : A) :
    φ.polynomialEquiv (aeval (-X : A[X]) (φ a)) = C a := by
  simpa only [polynomialEquiv_symm_C] using φ.polynomialEquiv.apply_symm_apply (C a)

@[simp]
theorem polynomialEquiv_X : φ.polynomialEquiv X = X := by
  simp [polynomialEquiv, parameterHom]

@[simp]
theorem polynomialEquiv_symm_X : φ.polynomialEquiv.symm X = X := by
  simp [polynomialEquiv, parameterHom]

end

end TauCeti.ExponentialMap
