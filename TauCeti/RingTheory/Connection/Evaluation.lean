/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.BaseChange.Basic
public import TauCeti.RingTheory.Connection.Contraction
public import Mathlib.RingTheory.Kaehler.Basic
import TauCeti.RingTheory.Kaehler.Basic

/-!
# Evaluation of connections on derivations

Contracting the one-forms of a Kähler-valued connection against a derivation gives the
covariant derivative on the module. `TauCeti.ModuleConnection.evalDerivation` is linear in
the derivation over the algebra and linear in the section over the base. Its Leibniz rule
identifies the correction term for multiplying a section by a scalar. Under base change along
compatible derivations, evaluation on `b ⊗ m` equals `b ⊗ c.evalDerivation D_A m + D_B b ⊗ m`
(`evalDerivation_baseChange_tmul`, specializing to `evalDerivation_baseChange_one_tmul` at `b = 1`).

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, (1.0.4) and (1.1.0).
  <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
-/

public section

open scoped TensorProduct KaehlerDifferential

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

/-- Twisting a Kähler-valued connection by `θ` shifts its covariant derivative along `D` by the
contraction of `θ` with `D`. -/
@[simp]
theorem evalDerivation_addLinearMap (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (θ : M →ₗ[A] M ⊗[A] Ω[A⁄R]) (D : Derivation R A A) :
    (c.addLinearMap θ).evalDerivation D = c.evalDerivation D +
      (LinearMap.tensorComponent D.liftKaehlerDifferential ∘ₗ θ).restrictScalars R := by
  rw [evalDerivation_eq_contract, contract_addLinearMap, evalDerivation_eq_contract]

/-- The covariant derivative of `(KaehlerDifferential.D R A).rankOneConnection ω` along a derivation
`D` is `D + mulLeft (ω D)`. -/
@[simp]
theorem evalDerivation_rankOneConnection (ω : Ω[A⁄R]) (D : Derivation R A A) :
    ((KaehlerDifferential.D R A).rankOneConnection ω).evalDerivation D =
      D.toLinearMap + LinearMap.mulLeft R (D.liftKaehlerDifferential ω) := by
  rw [evalDerivation_eq_contract, contract_rankOneConnection,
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

/-- A horizontal linear map intertwines iterated covariant derivatives `(∇_D)^k`. -/
theorem IsHorizontal.evalDerivation_pow
    {c : ModuleConnection (KaehlerDifferential.D R A) M}
    {c' : ModuleConnection (KaehlerDifferential.D R A) N} {f : M →ₗ[A] N}
    (hf : c.IsHorizontal c' f) (D : Derivation R A A) (k : ℕ) (m : M) :
    (c'.evalDerivation D ^ k) (f m) = f ((c.evalDerivation D ^ k) m) := by
  rw [evalDerivation_eq_contract, evalDerivation_eq_contract]
  exact hf.contract_pow D.liftKaehlerDifferential k m

section BaseChange

open TensorProduct

/-- For compatible derivations `D_A` and `D_B`, the linear form of `D_B` pulls back to that of `D_A`
along the map `1 ⊗ ω ↦ ω` of Kähler differentials. -/
private theorem liftKaehlerDifferential_liftBaseChange_one_tmul {S B : Type*} [CommRing S]
    [CommRing B] [Algebra S B] [Algebra R S] [Algebra R B] [Algebra A B]
    [IsScalarTower R S B] [IsScalarTower R A B]
    (D_A : Derivation R A A) (D_B : Derivation S B B)
    (hD : ∀ a : A, D_B (algebraMap A B a) = algebraMap A B (D_A a)) (ω : Ω[A⁄R]) :
    D_B.liftKaehlerDifferential
        ((KaehlerDifferential.map R S A B).liftBaseChange B ((1 : B) ⊗ₜ[A] ω)) =
      algebraMap A B (D_A.liftKaehlerDifferential ω) := by
  simp only [LinearMap.liftBaseChange_tmul, one_smul]
  induction ω using KaehlerDifferential.inductionOn with
  | D a => simp [hD a]
  | smul a ω ih => simp [Algebra.smul_def, ih]
  | add ω₁ ω₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

/-- Iterated covariant derivatives of a base-changed Kähler connection on `1 ⊗ₜ m` along compatible
derivations `D_A` and `D_B`: `(∇_{D_B})^k (1 ⊗ m) = 1 ⊗ (∇_{D_A})^k m`. -/
theorem evalDerivation_pow_baseChange_one_tmul {S B : Type*} [CommRing S] [CommRing B]
    [Algebra S B] [Algebra R S] [Algebra R B] [Algebra A B]
    [IsScalarTower R S B] [IsScalarTower R A B]
    (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (D_A : Derivation R A A) (D_B : Derivation S B B)
    (hD : ∀ a : A, D_B (algebraMap A B a) = algebraMap A B (D_A a)) (k : ℕ) (m : M) :
    ((c.baseChange (KaehlerDifferential.D S B)
      ((KaehlerDifferential.map R S A B).liftBaseChange B)
      (fun a ↦ by simp)).evalDerivation D_B ^ k) ((1 : B) ⊗ₜ[A] m) =
      (1 : B) ⊗ₜ[A] (c.evalDerivation D_A ^ k) m := by
  rw [evalDerivation_eq_contract, evalDerivation_eq_contract]
  simpa only [TensorProduct.mkSemilinear_apply] using
    (isSemilinearHorizontal_mkSemilinear c (KaehlerDifferential.D S B)
      ((KaehlerDifferential.map R S A B).liftBaseChange B) (fun a ↦ by simp)).contract_pow
        (fun ω ↦ by
          simpa only [LinearMap.comp_apply, TensorProduct.mkSemilinear_apply] using
            liftKaehlerDifferential_liftBaseChange_one_tmul D_A D_B hD ω) k m

/-- Covariant derivative of a base-changed Kähler connection on a pure tensor `b ⊗ₜ m` along
compatible derivations `D_A` and `D_B`:
`∇_{D_B}(b ⊗ m) = b ⊗ ∇_{D_A} m + D_B b ⊗ m`. -/
theorem evalDerivation_baseChange_tmul {S B : Type*} [CommRing S] [CommRing B]
    [Algebra S B] [Algebra R S] [Algebra R B] [Algebra A B]
    [IsScalarTower R S B] [IsScalarTower R A B]
    (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (D_A : Derivation R A A) (D_B : Derivation S B B)
    (hD : ∀ a : A, D_B (algebraMap A B a) = algebraMap A B (D_A a)) (b : B) (m : M) :
    (c.baseChange (KaehlerDifferential.D S B)
      ((KaehlerDifferential.map R S A B).liftBaseChange B)
      (fun a ↦ by simp)).evalDerivation D_B (b ⊗ₜ[A] m) =
      b ⊗ₜ[A] c.evalDerivation D_A m + D_B b ⊗ₜ[A] m := by
  rw [evalDerivation_eq_contract, evalDerivation_eq_contract,
    ← Derivation.liftKaehlerDifferential_comp_D D_B b]
  exact contract_baseChange_tmul (S := S) c _ _ _ D_A.liftKaehlerDifferential
    D_B.liftKaehlerDifferential
    (liftKaehlerDifferential_liftBaseChange_one_tmul D_A D_B hD) b m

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
  simpa using evalDerivation_baseChange_tmul c D_A D_B hD 1 m

end BaseChange

end TauCeti.ModuleConnection
