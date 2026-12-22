/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.AdjointAction.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import TauCeti.RingTheory.Connection.BaseChange
public import TauCeti.RingTheory.Connection.Contraction
public import Mathlib.RingTheory.Kaehler.Basic
import TauCeti.RingTheory.Kaehler.Basic

/-!
# Evaluation of connections on derivations

Contracting the one-forms of a Kähler-valued connection against a derivation gives the
covariant derivative on the module. `TauCeti.ModuleConnection.evalDerivation` is linear in
the derivation over the algebra and linear in the section over the base. Its Leibniz rule
identifies the correction term for multiplying a section by a scalar.
`evalDerivation_lie_smul_one` and `ad_evalDerivation_pow_apply_smul_one` express
this rule and its iterates as commutators with scalar multiplication. Under base change along
compatible derivations, evaluation on `1 ⊗ m` equals `1 ⊗ c.evalDerivation D_A m`
(`evalDerivation_baseChange_one_tmul`).

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, (1.0.4) and (1.1.0).
  <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
-/

public section

namespace TauCeti.ModuleConnection

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]

/-- The covariant derivative along an `R`-derivation of `A`, linear over `A` in the derivation. -/
noncomputable def evalDerivation (c : ModuleConnection (KaehlerDifferential.D R A) M) :
    Derivation R A A →ₗ[A] Module.End R M :=
  c.contract ∘ₗ (KaehlerDifferential.linearMapEquivDerivation R A).symm.toLinearMap

/-- Evaluation is contraction against the lift of the derivation to Kähler differentials. -/
theorem evalDerivation_eq_contract (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (D : Derivation R A A) : c.evalDerivation D = c.contract D.liftKaehlerDifferential := by
  simp only [evalDerivation, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    KaehlerDifferential.linearMapEquivDerivation_symm_apply]

/-- Evaluating a connection contracts its one-form factor with the lift of the derivation. -/
theorem evalDerivation_apply (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (D : Derivation R A A) (m : M) :
    c.evalDerivation D m = TensorProduct.rid A M (D.liftKaehlerDifferential.lTensor M (c m)) := by
  rw [evalDerivation_eq_contract, contract_apply, LinearMap.tensorComponent_def,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]

/-- The covariant derivative differentiates both the scalar and the section in a scalar product. -/
@[simp]
theorem evalDerivation_leibniz (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (D : Derivation R A A) (a : A) (m : M) :
    c.evalDerivation D (a • m) = a • c.evalDerivation D m + D a • m := by
  simp [evalDerivation_eq_contract, Derivation.liftKaehlerDifferential_comp_D]

section Commutator

variable {M' : Type*} [AddCommGroup M'] [Module A M'] [Module R M']
  [IsScalarTower R A M']

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Commuting the covariant derivative along `D` with multiplication by `a` gives
multiplication by `D a`. -/
theorem evalDerivation_lie_smul_one (c : ModuleConnection (KaehlerDifferential.D R A) M')
    (D : Derivation R A A) (a : A) :
    ⁅c.evalDerivation D, a • (1 : Module.End R M')⁆ = D a • (1 : Module.End R M') := by
  ext x
  simp only [Ring.lie_def, mul_apply_eq_comp, LinearMap.sub_apply,
    LinearMap.smul_apply, one_apply_eq_self, c.evalDerivation_leibniz,
    add_sub_cancel_left]

/-- Iterating the commutator with the covariant derivative along `D` differentiates
the scalar multiplication endomorphism by the corresponding iterate of `D`. -/
theorem ad_evalDerivation_pow_apply_smul_one
    (c : ModuleConnection (KaehlerDifferential.D R A) M')
    (D : Derivation R A A) (a : A) (n : ℕ) :
    (LieAlgebra.ad R _ (c.evalDerivation D) ^ n) (a • (1 : Module.End R M')) =
      ((D.toLinearMap ^ n) a) • (1 : Module.End R M') := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ', mul_apply_eq_comp, ih, LieAlgebra.ad_apply,
      c.evalDerivation_lie_smul_one, Derivation.coeFn_coe]

end Commutator

/-- Every covariant derivative vanishes on a section whose connection is zero. -/
theorem evalDerivation_apply_eq_zero_of_apply_eq_zero
    (c : ModuleConnection (KaehlerDifferential.D R A) M) (D : Derivation R A A)
    {m : M} (hm : c m = 0) : c.evalDerivation D m = 0 := by
  rw [evalDerivation_eq_contract]
  exact c.contract_apply_eq_zero_of_apply_eq_zero _ hm

/-- On the scalar module with its canonical connection, evaluation recovers the derivation. -/
@[simp]
theorem evalDerivation_moduleConnection (D : Derivation R A A) :
    (KaehlerDifferential.D R A).moduleConnection.evalDerivation D = D.toLinearMap := by
  rw [evalDerivation_eq_contract, contract_moduleConnection,
    Derivation.liftKaehlerDifferential_comp]

variable [AddCommMonoid N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- A horizontal linear map intertwines the covariant derivatives along each derivation. -/
theorem IsHorizontal.evalDerivation
    {c : ModuleConnection (KaehlerDifferential.D R A) M}
    {c' : ModuleConnection (KaehlerDifferential.D R A) N} {f : M →ₗ[A] N}
    (hf : c.IsHorizontal c' f) (D : Derivation R A A) (m : M) :
    c'.evalDerivation D (f m) = f (c.evalDerivation D m) := by
  rw [evalDerivation_eq_contract, evalDerivation_eq_contract]
  exact hf.contract _ m

section BaseChange

open TensorProduct

/-- Covariant derivative of a base-changed Kähler connection on `1 ⊗ₜ m` along compatible
derivations `D_A` and `D_B`. -/
theorem evalDerivation_baseChange_one_tmul {S B : Type*} [CommRing S] [CommRing B]
    [Algebra S B] [Algebra R S] [Algebra R B] [Algebra A B]
    [IsScalarTower R S B] [IsScalarTower R A B]
    (c : ModuleConnection (KaehlerDifferential.D R A) M)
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

end BaseChange

end TauCeti.ModuleConnection
