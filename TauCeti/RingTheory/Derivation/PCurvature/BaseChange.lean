/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.BaseChange
public import TauCeti.RingTheory.Derivation.PCurvature.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import TauCeti.RingTheory.Kaehler.Basic

/-!
# Base change of `p`-curvature

Let `A → B` be a homomorphism of commutative algebras over a commutative square `R → S`,
`c : ModuleConnection d M` a connection on an `A`-module `M`, and `c.baseChange d' φ hφ` its
pullback to `B ⊗[A] M`.

When contractions `ψ_B : Ω' →ₗ[B] B` and `ψ_A : Ω →ₗ[A] A` satisfy
`ψ_B (φ (1 ⊗ₜ ω)) = algebraMap A B (ψ_A ω)`, contraction of the base-changed connection on `1 ⊗ₜ m`
equals `1 ⊗ₜ c.contract ψ_A m`. Specializing to Kähler differentials and compatible derivations
`D_B : Derivation S B B`, `D_A : Derivation R A A`
(`D_B (algebraMap A B a) = algebraMap A B (D_A a)`), the `p`-curvature commutes with base change:

`(c.baseChange _ _ _).pCurvature p D_B = (c.pCurvature p D_A).baseChange B`

([Kat70, §5], [Kat72, (3.0.1)–(3.0.3)]).

## Main results

* `TauCeti.ModuleConnection.contract_baseChange_one_tmul`: contraction of a base-changed connection
  on `1 ⊗ₜ m`.
* `TauCeti.ModuleConnection.evalDerivation_baseChange_one_tmul`: covariant derivative of a
  base-changed Kähler connection on `1 ⊗ₜ m` along compatible derivations.
* `TauCeti.ModuleConnection.pCurvature_baseChange_tmul`:
  `pCurvature` of a base-changed connection on `b ⊗ₜ m`.
* `TauCeti.ModuleConnection.pCurvature_baseChange`:
  `(c.baseChange _ _ _).pCurvature p D_B = (c.pCurvature p D_A).baseChange B`.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Publ. Math. IHÉS **39** (1970),
  §5.
* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), (3.0.1)–(3.0.3).
-/

public section

open TensorProduct
open scoped KaehlerDifferential

namespace TauCeti.ModuleConnection

section ContractBaseChange

variable {R A S B Ω Ω' M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [CommSemiring S] [CommSemiring B] [Algebra S B] [Algebra A B] [SMulCommClass A S B]
  [AddCommMonoid Ω] [Module A Ω] [Module R Ω] [AddCommMonoid Ω'] [Module B Ω'] [Module S Ω']
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]

/-- Contraction of a base-changed connection on `1 ⊗ₜ m` along compatible linear forms `ψ_A` and
`ψ_B` equals `1 ⊗ₜ c.contract ψ_A m`. -/
theorem contract_baseChange_one_tmul
    {d : Derivation R A Ω} (c : ModuleConnection d M)
    (d' : Derivation S B Ω') (φ : B ⊗[A] Ω →ₗ[B] Ω')
    (hφ : ∀ a, φ ((1 : B) ⊗ₜ[A] d a) = d' (algebraMap A B a))
    (ψ_A : Ω →ₗ[A] A) (ψ_B : Ω' →ₗ[B] B)
    (hψ : ∀ ω : Ω, ψ_B (φ ((1 : B) ⊗ₜ[A] ω)) = algebraMap A B (ψ_A ω)) (m : M) :
    (c.baseChange d' φ hφ).contract ψ_B ((1 : B) ⊗ₜ[A] m) =
      (1 : B) ⊗ₜ[A] c.contract ψ_A m := by
  rw [contract_apply, contract_apply, baseChange_tmul, Derivation.map_one_eq_zero, tmul_zero,
    add_zero]
  suffices ∀ u : M ⊗[A] Ω,
      LinearMap.tensorComponent ψ_B
        (φ.lTensor (B ⊗[A] M) (AlgebraTensorModule.distribBaseChange A B M Ω ((1 : B) ⊗ₜ[A] u))) =
        (1 : B) ⊗ₜ[A] LinearMap.tensorComponent ψ_A u from this (c m)
  intro u
  induction u using TensorProduct.inductionOn with
  | tmul m' ω =>
    simp [hψ ω, Algebra.smul_def, smul_tmul', tmul_smul]
  | add u₁ u₂ ih₁ ih₂ =>
    simp [tmul_add, map_add, ih₁, ih₂]

end ContractBaseChange

section PCurvatureBaseChange

variable {R A S B M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [CommRing S] [CommRing B] [Algebra S B] [Algebra R S] [Algebra R B] [Algebra A B]
  [IsScalarTower R S B] [IsScalarTower R A B] [SMulCommClass A S B]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]

/-- Covariant derivative of a base-changed Kähler connection on `1 ⊗ₜ m` along compatible
derivations `D_A` and `D_B`. -/
theorem evalDerivation_baseChange_one_tmul (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (D_A : Derivation R A A) (D_B : Derivation S B B)
    (hD : ∀ a : A, D_B (algebraMap A B a) = algebraMap A B (D_A a)) (m : M) :
    (c.baseChange (KaehlerDifferential.D S B)
      ((KaehlerDifferential.map R S A B).liftBaseChange B)
      (fun a ↦ by simp)).evalDerivation D_B ((1 : B) ⊗ₜ[A] m) =
      (1 : B) ⊗ₜ[A] c.evalDerivation D_A m := by
  rw [evalDerivation_eq_contract, evalDerivation_eq_contract]
  refine contract_baseChange_one_tmul (S := S) c _ _ _ D_A.liftKaehlerDifferential
    D_B.liftKaehlerDifferential (fun ω ↦ ?_) m
  simp only [LinearMap.liftBaseChange_tmul, one_smul]
  induction ω using KaehlerDifferential.inductionOn with
  | D a => simp [hD a]
  | smul a ω ih => simp [Algebra.smul_def, ih]
  | add ω₁ ω₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

/-- On a pure tensor `b ⊗ₜ m`, the `p`-curvature of a base-changed connection along compatible
derivations equals `b ⊗ₜ c.pCurvature p D_A m`. -/
theorem pCurvature_baseChange_tmul (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (p : ℕ) [ExpChar A p] [ExpChar B p] (D_A : Derivation R A A) (D_B : Derivation S B B)
    (hD : ∀ a : A, D_B (algebraMap A B a) = algebraMap A B (D_A a)) (b : B) (m : M) :
    (c.baseChange (KaehlerDifferential.D S B)
      ((KaehlerDifferential.map R S A B).liftBaseChange B)
      (fun a ↦ by simp)).pCurvature p D_B (b ⊗ₜ[A] m) =
      b ⊗ₜ[A] c.pCurvature p D_A m := by
  have h1 : (c.baseChange (KaehlerDifferential.D S B)
      ((KaehlerDifferential.map R S A B).liftBaseChange B)
      (fun a ↦ by simp)).pCurvature p D_B ((1 : B) ⊗ₜ[A] m) =
      (1 : B) ⊗ₜ[A] c.pCurvature p D_A m := by
    have hpow : ∀ k : ℕ,
        (((c.baseChange (KaehlerDifferential.D S B)
          ((KaehlerDifferential.map R S A B).liftBaseChange B)
          (fun a ↦ by simp)).evalDerivation D_B) ^ k) ((1 : B) ⊗ₜ[A] m) =
          (1 : B) ⊗ₜ[A] ((c.evalDerivation D_A ^ k) m) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ih,
          evalDerivation_baseChange_one_tmul c D_A D_B hD]
    have hDp : ∀ a : A, D_B.pPow p (algebraMap A B a) = algebraMap A B (D_A.pPow p a) := by
      intro a
      rw [Derivation.pPow_apply, Derivation.pPow_apply]
      induction p with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hD]
    rw [pCurvature_apply, pCurvature_apply, hpow p,
      evalDerivation_baseChange_one_tmul c (D_A.pPow p) (D_B.pPow p) hDp m, tmul_sub]
  rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, h1, smul_tmul', smul_eq_mul, mul_one]

/-- Base change commutes with `p`-curvature along compatible derivations:
`(c.baseChange _ _ _).pCurvature p D_B = (c.pCurvature p D_A).baseChange B`. -/
theorem pCurvature_baseChange (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (p : ℕ) [ExpChar A p] [ExpChar B p] (D_A : Derivation R A A) (D_B : Derivation S B B)
    (hD : ∀ a : A, D_B (algebraMap A B a) = algebraMap A B (D_A a)) :
    (c.baseChange (KaehlerDifferential.D S B)
      ((KaehlerDifferential.map R S A B).liftBaseChange B)
      (fun a ↦ by simp)).pCurvature p D_B =
      (c.pCurvature p D_A).baseChange B := by
  ext m
  simpa using pCurvature_baseChange_tmul c p D_A D_B hD 1 m

end PCurvatureBaseChange

end TauCeti.ModuleConnection
