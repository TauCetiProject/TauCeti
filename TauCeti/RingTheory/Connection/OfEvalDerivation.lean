/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Evaluation
public import TauCeti.RingTheory.Kaehler.TensorDerivationEquiv

/-!
# Recovering a Kähler-valued connection from evaluation on derivations

When `Ω[A⁄R]` is finite and projective over `A`,
`TauCeti.KaehlerDifferential.tensorKaehlerEquivDerivationHom` identifies `M ⊗[A] Ω[A⁄R]`
with `Derivation R A A →ₗ[A] M`, matching `c m` with `D ↦ c.evalDerivation D m`
(`tensorKaehlerEquivDerivationHom_apply_connection`).

Consequently, any `A`-linear family of directional operators
`cov : Derivation R A A →ₗ[A] Module.End R M` obeying the Leibniz rule
`cov D (a • m) = a • cov D m + D a • m` packages uniquely as a Kähler-valued connection
`TauCeti.ModuleConnection.ofEvalDerivation cov hleib` whose `evalDerivation` is `cov`.

## Main definitions

* `TauCeti.ModuleConnection.ofEvalDerivation`: constructs a `ModuleConnection` from an `A`-linear
  family `Derivation R A A →ₗ[A] Module.End R M` satisfying the connection Leibniz rule.

## Main results

* `TauCeti.ModuleConnection.tensorKaehlerEquivDerivationHom_apply_connection`:
  `tensorKaehlerEquivDerivationHom R A M (c m) D = c.evalDerivation D m`.
* `TauCeti.ModuleConnection.tensorComponent_ofEvalDerivation`:
  `LinearMap.tensorComponent D.liftKaehlerDifferential (ofEvalDerivation cov hleib m) = cov D m`.
* `TauCeti.ModuleConnection.evalDerivation_ofEvalDerivation`:
  `(ofEvalDerivation cov hleib).evalDerivation = cov`.
* `TauCeti.ModuleConnection.ofEvalDerivation_evalDerivation`:
  `ofEvalDerivation c.evalDerivation c.evalDerivation_leibniz = c`.
-/

public section

open scoped TensorProduct KaehlerDifferential
open TauCeti.KaehlerDifferential

namespace TauCeti.ModuleConnection

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]

/-- Under `tensorKaehlerEquivDerivationHom`, applying a Kähler-valued connection `c` to `m`
corresponds to evaluating `c.evalDerivation` at `m`. -/
theorem tensorKaehlerEquivDerivationHom_apply_connection
    [Module.Finite A Ω[A⁄R]] [Module.Projective A Ω[A⁄R]]
    (c : ModuleConnection (KaehlerDifferential.D R A) M) (m : M) (D : Derivation R A A) :
    tensorKaehlerEquivDerivationHom R A M (c m) D = c.evalDerivation D m := by
  rw [tensorKaehlerEquivDerivationHom_apply, ← contract_apply, ← evalDerivation_eq_contract]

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

/-- Characteristic value of `ofEvalDerivation cov hleib`: contracting its value at `m` against
`D.liftKaehlerDifferential` yields `cov D m`. -/
@[simp]
theorem tensorComponent_ofEvalDerivation
    [Module.Finite A Ω[A⁄R]] [Module.Projective A Ω[A⁄R]]
    (cov : Derivation R A A →ₗ[A] Module.End R M)
    (hleib : ∀ (D : Derivation R A A) (a : A) (m : M), cov D (a • m) = a • cov D m + D a • m)
    (m : M) (D : Derivation R A A) :
    LinearMap.tensorComponent D.liftKaehlerDifferential (ofEvalDerivation cov hleib m) =
      cov D m := by
  rw [← tensorKaehlerEquivDerivationHom_apply]
  simp [ofEvalDerivation]

/-- Evaluating `ofEvalDerivation cov hleib` on a derivation `D` recovers `cov D`. -/
@[simp]
theorem evalDerivation_ofEvalDerivation
    [Module.Finite A Ω[A⁄R]] [Module.Projective A Ω[A⁄R]]
    (cov : Derivation R A A →ₗ[A] Module.End R M)
    (hleib : ∀ (D : Derivation R A A) (a : A) (m : M), cov D (a • m) = a • cov D m + D a • m) :
    (ofEvalDerivation cov hleib).evalDerivation = cov := by
  ext D m
  rw [evalDerivation_eq_contract, contract_apply, tensorComponent_ofEvalDerivation]

/-- Recovering a connection from its own `evalDerivation` yields the original connection. -/
@[simp]
theorem ofEvalDerivation_evalDerivation
    [Module.Finite A Ω[A⁄R]] [Module.Projective A Ω[A⁄R]]
    (c : ModuleConnection (KaehlerDifferential.D R A) M) :
    ofEvalDerivation c.evalDerivation c.evalDerivation_leibniz = c := by
  ext m
  apply (tensorKaehlerEquivDerivationHom R A M).injective
  ext D
  rw [tensorKaehlerEquivDerivationHom_apply, tensorComponent_ofEvalDerivation,
    tensorKaehlerEquivDerivationHom_apply_connection]

end TauCeti.ModuleConnection
