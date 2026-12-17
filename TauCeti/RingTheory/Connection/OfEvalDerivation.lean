/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Contraction
public import TauCeti.RingTheory.Connection.Evaluation

/-!
# Recovering a Kähler-valued connection from evaluation on derivations

When an `A`-module `Ω` is finite and projective, `M ⊗[A] Ω` is canonically isomorphic over `A` to
`Module.Dual A Ω →ₗ[A] M` for any `A`-module `M` (with no finiteness or projectivity assumption on
`M`): a pure tensor `m ⊗ₜ ω` evaluates at `φ : Module.Dual A Ω` to `φ ω • m`
(`TauCeti.tensorEquivDualHom`).

Specializing to `Ω = Ω[A⁄R]` and transporting along `KaehlerDifferential.linearMapEquivDerivation`
identifies `M ⊗[A] Ω[A⁄R]` with `Derivation R A A →ₗ[A] M`
(`TauCeti.ModuleConnection.tensorKaehlerEquivDerivationHom`), where `m ⊗ₜ d a` evaluates at `D`
to `D a • m`. Consequently, any `A`-linear family of directional operators
`∇ : Derivation R A A →ₗ[A] Module.End R M` obeying the Leibniz rule
`∇ D (a • m) = a • ∇ D m + D a • m` packages uniquely as a Kähler-valued connection
`TauCeti.ModuleConnection.ofEvalDerivation ∇ hleib` whose `evalDerivation` is `∇`.

## Main definitions

* `TauCeti.tensorEquivDualHom`: `M ⊗[A] Ω ≃ₗ[A] (Module.Dual A Ω →ₗ[A] M)` for finite projective
  `Ω` and arbitrary `M`.
* `TauCeti.ModuleConnection.tensorKaehlerEquivDerivationHom`:
  `M ⊗[A] Ω[A⁄R] ≃ₗ[A] (Derivation R A A →ₗ[A] M)` when `Ω[A⁄R]` is finite projective.
* `TauCeti.ModuleConnection.ofEvalDerivation`: constructs a `ModuleConnection` from an `A`-linear
  family `Derivation R A A →ₗ[A] Module.End R M` satisfying the connection Leibniz rule.

## Main results

* `TauCeti.tensorEquivDualHom_tmul`: `tensorEquivDualHom A Ω M (m ⊗ₜ ω) φ = φ ω • m`.
* `TauCeti.ModuleConnection.tensorKaehlerEquivDerivationHom_tmul_D`:
  `tensorKaehlerEquivDerivationHom R A M (m ⊗ₜ D R A a) D = D a • m`.
* `TauCeti.ModuleConnection.evalDerivation_ofEvalDerivation`:
  `(ofEvalDerivation ∇ hleib).evalDerivation = ∇`.
* `TauCeti.ModuleConnection.ofEvalDerivation_evalDerivation`:
  `ofEvalDerivation c.evalDerivation c.evalDerivation_leibniz = c`.
-/

public section

open scoped TensorProduct KaehlerDifferential

namespace TauCeti

/-- For a finite projective `A`-module `Ω` and any `A`-module `M`, `M ⊗[A] Ω` is canonically
isomorphic to `Module.Dual A Ω →ₗ[A] M`, sending `m ⊗ₜ ω` to `φ ↦ φ ω • m`. -/
noncomputable def tensorEquivDualHom (A Ω M : Type*) [CommRing A] [AddCommGroup Ω] [Module A Ω]
    [Module.Finite A Ω] [Module.Projective A Ω] [AddCommGroup M] [Module A M] :
    M ⊗[A] Ω ≃ₗ[A] (Module.Dual A Ω →ₗ[A] M) :=
  (TensorProduct.comm A M Ω).trans <|
    ((Module.evalEquiv A Ω).rTensor M).trans <|
      dualTensorHomEquiv A (Module.Dual A Ω) M

/-- On a pure tensor `m ⊗ₜ ω`, `tensorEquivDualHom` evaluates at `φ` to `φ ω • m`. -/
@[simp]
theorem tensorEquivDualHom_tmul (A Ω M : Type*) [CommRing A] [AddCommGroup Ω] [Module A Ω]
    [Module.Finite A Ω] [Module.Projective A Ω] [AddCommGroup M] [Module A M]
    (m : M) (ω : Ω) (φ : Module.Dual A Ω) :
    tensorEquivDualHom A Ω M (m ⊗ₜ[A] ω) φ = φ ω • m := by
  simp [tensorEquivDualHom]

/-- `tensorEquivDualHom` agrees with contracting the second factor via `TensorProduct.rid`. -/
theorem tensorEquivDualHom_apply (A Ω M : Type*) [CommRing A] [AddCommGroup Ω] [Module A Ω]
    [Module.Finite A Ω] [Module.Projective A Ω] [AddCommGroup M] [Module A M]
    (t : M ⊗[A] Ω) (φ : Module.Dual A Ω) :
    tensorEquivDualHom A Ω M t φ = TensorProduct.rid A M (φ.lTensor M t) := by
  induction t using TensorProduct.inductionOn with
  | tmul m ω => simp
  | add x y ihx ihy => simp [ihx, ihy]

namespace ModuleConnection

variable (R A M : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M]

/-- When `Ω[A⁄R]` is finite and projective over `A`, `M ⊗[A] Ω[A⁄R]` is canonically isomorphic to
`Derivation R A A →ₗ[A] M`, sending `m ⊗ₜ d a` to `D ↦ D a • m`. -/
noncomputable def tensorKaehlerEquivDerivationHom
    [Module.Finite A Ω[A⁄R]] [Module.Projective A Ω[A⁄R]] :
    M ⊗[A] Ω[A⁄R] ≃ₗ[A] (Derivation R A A →ₗ[A] M) :=
  (tensorEquivDualHom A Ω[A⁄R] M).trans
    (LinearEquiv.arrowCongr (KaehlerDifferential.linearMapEquivDerivation R A)
      (LinearEquiv.refl A M))

variable {R A M}

/-- On a pure tensor `m ⊗ₜ ω`, `tensorKaehlerEquivDerivationHom` evaluates at `D` to
`D.liftKaehlerDifferential ω • m`. -/
@[simp]
theorem tensorKaehlerEquivDerivationHom_tmul
    [Module.Finite A Ω[A⁄R]] [Module.Projective A Ω[A⁄R]]
    (m : M) (ω : Ω[A⁄R]) (D : Derivation R A A) :
    tensorKaehlerEquivDerivationHom R A M (m ⊗ₜ[A] ω) D = D.liftKaehlerDifferential ω • m := by
  simp [tensorKaehlerEquivDerivationHom]

/-- On a pure tensor `m ⊗ₜ d a`, `tensorKaehlerEquivDerivationHom` evaluates at `D` to
`D a • m`. -/
theorem tensorKaehlerEquivDerivationHom_tmul_D
    [Module.Finite A Ω[A⁄R]] [Module.Projective A Ω[A⁄R]]
    (m : M) (a : A) (D : Derivation R A A) :
    tensorKaehlerEquivDerivationHom R A M (m ⊗ₜ[A] KaehlerDifferential.D R A a) D = D a • m := by
  simp

/-- `tensorKaehlerEquivDerivationHom` agrees with contracting the Kähler factor via
`TensorProduct.rid`. -/
theorem tensorKaehlerEquivDerivationHom_apply
    [Module.Finite A Ω[A⁄R]] [Module.Projective A Ω[A⁄R]]
    (t : M ⊗[A] Ω[A⁄R]) (D : Derivation R A A) :
    tensorKaehlerEquivDerivationHom R A M t D =
      TensorProduct.rid A M (D.liftKaehlerDifferential.lTensor M t) := by
  simpa [tensorKaehlerEquivDerivationHom] using
    tensorEquivDualHom_apply A Ω[A⁄R] M t D.liftKaehlerDifferential

section OfEvalDerivation

variable [Module R M] [IsScalarTower R A M]

/-- Recover a Kähler-valued connection on `M` from an `A`-linear family of directional operators
`cov : Derivation R A A →ₗ[A] Module.End R M` obeying the connection Leibniz rule, assuming
`Ω[A⁄R]` is finite and projective over `A`. -/
noncomputable def ofEvalDerivation
    [Module.Finite A Ω[A⁄R]] [Module.Projective A Ω[A⁄R]]
    (cov : Derivation R A A →ₗ[A] Module.End R M)
    (hleib : ∀ (D : Derivation R A A) (a : A) (m : M), cov D (a • m) = a • cov D m + D a • m) :
    ModuleConnection (KaehlerDifferential.D R A) M where
  toAddMonoidHom :=
    { toFun := fun m ↦ (tensorKaehlerEquivDerivationHom R A M).symm
        { toFun := fun D ↦ cov D m
          map_add' := fun D₁ D₂ ↦ by simp
          map_smul' := fun a D ↦ by simp }
      map_zero' := by
        apply (tensorKaehlerEquivDerivationHom R A M).injective
        ext D
        simp
      map_add' := fun m₁ m₂ ↦ by
        apply (tensorKaehlerEquivDerivationHom R A M).injective
        ext D
        simp }
  leibniz' := fun a m ↦ by
    apply (tensorKaehlerEquivDerivationHom R A M).injective
    ext D
    simp [hleib]

/-- Evaluating `ofEvalDerivation cov hleib` on a derivation `D` recovers `cov D`. -/
@[simp]
theorem evalDerivation_ofEvalDerivation
    [Module.Finite A Ω[A⁄R]] [Module.Projective A Ω[A⁄R]]
    (cov : Derivation R A A →ₗ[A] Module.End R M)
    (hleib : ∀ (D : Derivation R A A) (a : A) (m : M), cov D (a • m) = a • cov D m + D a • m) :
    (ofEvalDerivation cov hleib).evalDerivation = cov := by
  ext D m
  rw [evalDerivation_apply, ← tensorKaehlerEquivDerivationHom_apply]
  simp [ofEvalDerivation]

/-- Recovering a connection from its own `evalDerivation` yields the original connection. -/
@[simp]
theorem ofEvalDerivation_evalDerivation
    [Module.Finite A Ω[A⁄R]] [Module.Projective A Ω[A⁄R]]
    (c : ModuleConnection (KaehlerDifferential.D R A) M) :
    ofEvalDerivation c.evalDerivation c.evalDerivation_leibniz = c := by
  ext m
  apply (tensorKaehlerEquivDerivationHom R A M).injective
  ext D
  rw [tensorKaehlerEquivDerivationHom_apply (c m) D, ← c.evalDerivation_apply]
  simp [ofEvalDerivation]

end OfEvalDerivation

end ModuleConnection

end TauCeti
