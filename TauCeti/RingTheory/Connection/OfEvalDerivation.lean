/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Evaluation

/-!
# Recovering a Kähler-valued connection from evaluation on derivations

When `Ω[A⁄R]` is finite and projective over `A`, transporting `LinearMap.tensorComponentEquiv`
along `KaehlerDifferential.linearMapEquivDerivation` identifies `M ⊗[A] Ω[A⁄R]` with
`Derivation R A A →ₗ[A] M` (`TauCeti.ModuleConnection.tensorKaehlerEquivDerivationHom`), where
`m ⊗ₜ d a` evaluates at `D` to `D a • m`.

Consequently, any `A`-linear family of directional operators
`cov : Derivation R A A →ₗ[A] Module.End R M` obeying the Leibniz rule
`cov D (a • m) = a • cov D m + D a • m` packages uniquely as a Kähler-valued connection
`TauCeti.ModuleConnection.ofEvalDerivation cov hleib` whose `evalDerivation` is `cov`.

## Main definitions

* `TauCeti.ModuleConnection.tensorKaehlerEquivDerivationHom`:
  `M ⊗[A] Ω[A⁄R] ≃ₗ[A] (Derivation R A A →ₗ[A] M)` when `Ω[A⁄R]` is finite projective.
* `TauCeti.ModuleConnection.ofEvalDerivation`: constructs a `ModuleConnection` from an `A`-linear
  family `Derivation R A A →ₗ[A] Module.End R M` satisfying the connection Leibniz rule.

## Main results

* `TauCeti.ModuleConnection.tensorKaehlerEquivDerivationHom_apply`:
  agrees with `LinearMap.tensorComponent D.liftKaehlerDifferential`.
* `TauCeti.ModuleConnection.tensorKaehlerEquivDerivationHom_tmul`:
  `tensorKaehlerEquivDerivationHom R A M (m ⊗ₜ ω) D = D.liftKaehlerDifferential ω • m`.
* `TauCeti.ModuleConnection.tensorKaehlerEquivDerivationHom_tmul_D`:
  `tensorKaehlerEquivDerivationHom R A M (m ⊗ₜ D R A a) D = D a • m`.
* `TauCeti.ModuleConnection.evalDerivation_ofEvalDerivation`:
  `(ofEvalDerivation cov hleib).evalDerivation = cov`.
* `TauCeti.ModuleConnection.ofEvalDerivation_evalDerivation`:
  `ofEvalDerivation c.evalDerivation c.evalDerivation_leibniz = c`.
-/

public section

open scoped TensorProduct KaehlerDifferential

namespace TauCeti.ModuleConnection

variable (R A M : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M]

/-- When `Ω[A⁄R]` is finite and projective over `A`, `M ⊗[A] Ω[A⁄R]` is canonically isomorphic to
`Derivation R A A →ₗ[A] M`, sending `t` to `D ↦ tensorComponent D.liftKaehlerDifferential t`. -/
noncomputable def tensorKaehlerEquivDerivationHom
    [Module.Finite A Ω[A⁄R]] [Module.Projective A Ω[A⁄R]] :
    M ⊗[A] Ω[A⁄R] ≃ₗ[A] (Derivation R A A →ₗ[A] M) :=
  (LinearMap.tensorComponentEquiv (R := A) (M := M) (N := Ω[A⁄R])).trans
    (LinearEquiv.arrowCongr (KaehlerDifferential.linearMapEquivDerivation R A)
      (LinearEquiv.refl A M))

variable {R A M}

/-- `tensorKaehlerEquivDerivationHom` agrees with `LinearMap.tensorComponent` against
`D.liftKaehlerDifferential`. -/
@[simp]
theorem tensorKaehlerEquivDerivationHom_apply
    [Module.Finite A Ω[A⁄R]] [Module.Projective A Ω[A⁄R]]
    (t : M ⊗[A] Ω[A⁄R]) (D : Derivation R A A) :
    tensorKaehlerEquivDerivationHom R A M t D =
      LinearMap.tensorComponent D.liftKaehlerDifferential t := by
  simp [tensorKaehlerEquivDerivationHom]

/-- On a pure tensor `m ⊗ₜ ω`, `tensorKaehlerEquivDerivationHom` evaluates at `D` to
`D.liftKaehlerDifferential ω • m`. -/
theorem tensorKaehlerEquivDerivationHom_tmul
    [Module.Finite A Ω[A⁄R]] [Module.Projective A Ω[A⁄R]]
    (m : M) (ω : Ω[A⁄R]) (D : Derivation R A A) :
    tensorKaehlerEquivDerivationHom R A M (m ⊗ₜ[A] ω) D = D.liftKaehlerDifferential ω • m := by
  simp

/-- On a pure tensor `m ⊗ₜ d a`, `tensorKaehlerEquivDerivationHom` evaluates at `D` to
`D a • m`. -/
theorem tensorKaehlerEquivDerivationHom_tmul_D
    [Module.Finite A Ω[A⁄R]] [Module.Projective A Ω[A⁄R]]
    (m : M) (a : A) (D : Derivation R A A) :
    tensorKaehlerEquivDerivationHom R A M (m ⊗ₜ[A] KaehlerDifferential.D R A a) D = D a • m := by
  simp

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
  rw [evalDerivation_eq_contract, contract_apply, ← tensorKaehlerEquivDerivationHom_apply]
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
  rw [tensorKaehlerEquivDerivationHom_apply (c m) D, ← contract_apply, ← evalDerivation_eq_contract]
  simp [ofEvalDerivation]

end OfEvalDerivation

end TauCeti.ModuleConnection
