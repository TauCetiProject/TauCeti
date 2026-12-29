/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.LinearAlgebra.Quotient.Lift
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

For a surjective family of lifts, `LinearMap.existsUnique_connection_iff_ker_le`
descends the operators to a connection exactly when vertical lifts act by zero.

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
* `TauCeti.ModuleConnection.eq_iff_evalDerivation`,
  `TauCeti.ModuleConnection.eq_ofEvalDerivation_iff`: uniqueness via `evalDerivation`.
* `TauCeti.ModuleConnection.isHorizontal_iff_evalDerivation`,
  `TauCeti.ModuleConnection.isHorizontal_ofEvalDerivation_iff`: horizontality via `evalDerivation`.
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
    ((tensorKaehlerEquivDerivationHom R A M).symm.toLinearMap ∘ₗ
      cov.lcomp A M).toAddMonoidHom.comp (LinearMap.applyₗ' A)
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

/-- Directional operators given on lifts of base derivations descend to a unique connection
exactly when vertical lifts act trivially. This permits testing independence of the lifts
on cohomology before constructing the connection. -/
theorem _root_.LinearMap.existsUnique_connection_iff_ker_le
    [Module.Finite A Ω[A⁄R]] [Module.Projective A Ω[A⁄R]]
    {L : Type*} [AddCommMonoid L] [Module A L]
    (π : L →ₗ[A] Derivation R A A) (hs : Function.Surjective π)
    (ρ : L →ₗ[A] Module.End R M)
    (hleib : ∀ P a m, ρ P (a • m) = a • ρ P m + π P a • m) :
    (∃! c : ModuleConnection (KaehlerDifferential.D R A) M,
      c.evalDerivation.comp π = ρ) ↔ LinearMap.ker π ≤ LinearMap.ker ρ := by
  constructor
  · rintro ⟨c, rfl, -⟩
    exact LinearMap.ker_le_ker_comp π c.evalDerivation
  · intro h
    let _ : AddCommGroup L := Module.addCommMonoidToAddCommGroup A
    let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup A
    obtain ⟨cov, hcov, hu⟩ := (LinearMap.existsUnique_comp_eq_iff_ker_le ρ π hs).2 h
    have hl : ∀ (D : Derivation R A A) (a : A) (m : M),
        cov D (a • m) = a • cov D m + D a • m := by
      intro D a m
      obtain ⟨P, rfl⟩ := hs D
      have he : cov (π P) = ρ P := LinearMap.congr_fun hcov P
      rw [he, hleib]
    refine ⟨ofEvalDerivation cov hl, ?_, ?_⟩
    · simpa only [evalDerivation_ofEvalDerivation] using hcov
    · intro c hc
      have eq := hu c.evalDerivation hc
      subst cov
      exact (ofEvalDerivation_evalDerivation c).symm

/-- When `Ω[A⁄R]` is finite and projective over `A`, two connections on `M` are equal iff their
`evalDerivation` maps coincide. -/
theorem eq_iff_evalDerivation [Module.Finite A Ω[A⁄R]] [Module.Projective A Ω[A⁄R]]
    (c₁ c₂ : ModuleConnection (KaehlerDifferential.D R A) M) :
    c₁ = c₂ ↔ c₁.evalDerivation = c₂.evalDerivation := by
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ ?_⟩
  rw [← ofEvalDerivation_evalDerivation c₁, ← ofEvalDerivation_evalDerivation c₂]
  simp only [h]

/-- Uniqueness of `ofEvalDerivation`: a connection equals `ofEvalDerivation cov hleib` iff its
`evalDerivation` equals `cov`. -/
theorem eq_ofEvalDerivation_iff [Module.Finite A Ω[A⁄R]] [Module.Projective A Ω[A⁄R]]
    (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (cov : Derivation R A A →ₗ[A] Module.End R M)
    (hleib : ∀ (D : Derivation R A A) (a : A) (m : M), cov D (a • m) = a • cov D m + D a • m) :
    c = ofEvalDerivation cov hleib ↔ c.evalDerivation = cov := by
  rw [eq_iff_evalDerivation, evalDerivation_ofEvalDerivation]

/-- When `Ω[A⁄R]` is finite and projective over `A`, a linear map `f : M →ₗ[A] N` is horizontal
between Kähler-valued connections iff it commutes with `evalDerivation D` for every `D`. -/
theorem isHorizontal_iff_evalDerivation [Module.Finite A Ω[A⁄R]] [Module.Projective A Ω[A⁄R]]
    {N : Type*} [AddCommMonoid N] [Module A N] [Module R N] [IsScalarTower R A N]
    (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (c' : ModuleConnection (KaehlerDifferential.D R A) N) (f : M →ₗ[A] N) :
    c.IsHorizontal c' f ↔ ∀ (D : Derivation R A A) (m : M),
      c'.evalDerivation D (f m) = f (c.evalDerivation D m) := by
  refine ⟨fun hf D m ↦ hf.evalDerivation D m, fun h ↦ (isHorizontal_iff ..).mpr fun m ↦ ?_⟩
  apply (tensorKaehlerEquivDerivationHom R A N).injective
  ext D
  rw [tensorKaehlerEquivDerivationHom_apply_connection, tensorKaehlerEquivDerivationHom_apply,
    LinearMap.rTensor, LinearMap.tensorComponent_map, LinearMap.comp_id, ← contract_apply,
    ← evalDerivation_eq_contract]
  exact h D m

/-- A linear map `f : M →ₗ[A] N` is horizontal from `ofEvalDerivation cov₁` to
`ofEvalDerivation cov₂` iff it intertwines `cov₁ D` and `cov₂ D` for every `D`. -/
theorem isHorizontal_ofEvalDerivation_iff [Module.Finite A Ω[A⁄R]] [Module.Projective A Ω[A⁄R]]
    {N : Type*} [AddCommMonoid N] [Module A N] [Module R N] [IsScalarTower R A N]
    (cov₁ : Derivation R A A →ₗ[A] Module.End R M)
    (hleib₁ : ∀ (D : Derivation R A A) (a : A) (m : M), cov₁ D (a • m) = a • cov₁ D m + D a • m)
    (cov₂ : Derivation R A A →ₗ[A] Module.End R N)
    (hleib₂ : ∀ (D : Derivation R A A) (a : A) (n : N), cov₂ D (a • n) = a • cov₂ D n + D a • n)
    (f : M →ₗ[A] N) :
    (ofEvalDerivation cov₁ hleib₁).IsHorizontal (ofEvalDerivation cov₂ hleib₂) f ↔
      ∀ (D : Derivation R A A) (m : M), cov₂ D (f m) = f (cov₁ D m) := by
  simp only [isHorizontal_iff_evalDerivation, evalDerivation_ofEvalDerivation]

end TauCeti.ModuleConnection
