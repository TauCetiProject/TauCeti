/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Identifying `M ⊗[A] Ω[A⁄R]` with `Derivation R A A →ₗ[A] M`

When `Ω[A⁄R]` is finite and projective over `A`, transporting `LinearMap.tensorComponentEquiv`
along `KaehlerDifferential.linearMapEquivDerivation` identifies `M ⊗[A] Ω[A⁄R]` with
`Derivation R A A →ₗ[A] M` (`TauCeti.KaehlerDifferential.tensorKaehlerEquivDerivationHom`), where
`m ⊗ₜ d a` evaluates at `D` to `D a • m`.

## Main definitions

* `TauCeti.KaehlerDifferential.tensorKaehlerEquivDerivationHom`:
  `M ⊗[A] Ω[A⁄R] ≃ₗ[A] (Derivation R A A →ₗ[A] M)` when `Ω[A⁄R]` is finite projective.

## Main results

* `TauCeti.KaehlerDifferential.tensorKaehlerEquivDerivationHom_apply`:
  agrees with `LinearMap.tensorComponent D.liftKaehlerDifferential`.
-/

public section

open scoped TensorProduct KaehlerDifferential

namespace TauCeti.KaehlerDifferential

variable (R A M : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [AddCommMonoid M] [Module A M]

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
    tensorKaehlerEquivDerivationHom R A M (m ⊗ₜ[A] ω) D =
      D.liftKaehlerDifferential ω • m := by
  rw [tensorKaehlerEquivDerivationHom_apply, LinearMap.tensorComponent_tmul]

/-- On `m ⊗ₜ d a`, `tensorKaehlerEquivDerivationHom` evaluates at `D` to `D a • m`. -/
theorem tensorKaehlerEquivDerivationHom_tmul_D
    [Module.Finite A Ω[A⁄R]] [Module.Projective A Ω[A⁄R]]
    (m : M) (a : A) (D : Derivation R A A) :
    tensorKaehlerEquivDerivationHom R A M (m ⊗ₜ[A] KaehlerDifferential.D R A a) D =
      D a • m := by
  rw [tensorKaehlerEquivDerivationHom_tmul, Derivation.liftKaehlerDifferential_comp_D]

/-- Characterization of the inverse of `tensorKaehlerEquivDerivationHom`. -/
theorem eq_tensorKaehlerEquivDerivationHom_symm_iff
    [Module.Finite A Ω[A⁄R]] [Module.Projective A Ω[A⁄R]]
    (t : M ⊗[A] Ω[A⁄R]) (f : Derivation R A A →ₗ[A] M) :
    t = (tensorKaehlerEquivDerivationHom R A M).symm f ↔
      ∀ D : Derivation R A A, LinearMap.tensorComponent D.liftKaehlerDifferential t = f D := by
  rw [LinearEquiv.eq_symm_apply, LinearMap.ext_iff]
  simp only [tensorKaehlerEquivDerivationHom_apply]

end TauCeti.KaehlerDifferential
