/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.RepresentationTheory.Invariants

/-!
# The norm of a finite group into the invariants

Mathlib's `Representation.norm` is the endomorphism `x ↦ ∑ g, ρ g x` of a representation of a
finite group. Its values are invariant (`Representation.self_norm_apply`), so it factors through
the invariants `ρ.invariants`; this file names that factorization. The norm is also unchanged by
precomposition with the action (`Representation.norm_comp_self`), so it factors through the
coinvariants as well, giving the norm map `V_G → V^G` from the coinvariants to the invariants
whose kernel and cokernel are the Tate cohomology groups in degrees `-1` and `0`.

## Main definitions

* `Representation.normInvariants`: the norm `V →ₗ[k] ρ.invariants`.
* `Representation.normCoinvariants`: the norm `ρ.Coinvariants →ₗ[k] ρ.invariants`.

## Main results

* `Representation.coe_normInvariants_apply`: the norm into the invariants followed by the
  inclusion is `Representation.norm`.
* `Representation.normCoinvariants_mk`, `Representation.normCoinvariants_comp_mk`: the norm out of
  the coinvariants is induced by `Representation.normInvariants`.
* `Representation.Coinvariants.mk_norm_apply`: the class of `N x` in the coinvariants is `|G|`
  times the class of `x`.
* `Representation.Coinvariants.ker_le_ker_norm`: the norm vanishes on the coinvariant kernel.
-/

public section

namespace Representation

variable {k G V : Type*} [CommRing k] [Group G] [Fintype G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

/-- The norm `x ↦ ∑ g, ρ g x` of a representation of a finite group, as a linear map into the
invariants. -/
noncomputable def normInvariants : V →ₗ[k] ρ.invariants :=
  ρ.norm.codRestrict _ fun x ↦ (mem_invariants _ _).mpr fun g ↦ self_norm_apply ρ g x

@[simp]
theorem coe_normInvariants_apply (x : V) : (ρ.normInvariants x : V) = ρ.norm x := (rfl)

/-- The norm `x ↦ ∑ g, ρ g x` of a representation of a finite group, as a linear map from the
coinvariants to the invariants. -/
noncomputable def normCoinvariants : ρ.Coinvariants →ₗ[k] ρ.invariants :=
  Coinvariants.lift ρ ρ.normInvariants fun g ↦ LinearMap.ext fun x ↦
    Subtype.ext (norm_self_apply ρ g x)

@[simp]
theorem normCoinvariants_mk (x : V) :
    ρ.normCoinvariants (Coinvariants.mk ρ x) = ρ.normInvariants x := (rfl)

@[simp]
theorem normCoinvariants_comp_mk :
    ρ.normCoinvariants ∘ₗ Coinvariants.mk ρ = ρ.normInvariants := (rfl)

/-- The class of the norm of `x` in the coinvariants is `|G|` times the class of `x`. -/
@[simp]
theorem Coinvariants.mk_norm_apply (x : V) :
    Coinvariants.mk ρ (ρ.norm x) = Nat.card G • Coinvariants.mk ρ x := by
  simp [norm, Nat.card_eq_fintype_card]

/-- The norm vanishes on the coinvariant kernel. -/
theorem Coinvariants.ker_le_ker_norm : Coinvariants.ker ρ ≤ LinearMap.ker ρ.norm := fun x hx ↦ by
  rw [LinearMap.mem_ker, ← Coinvariants.lift_mk ρ ρ.norm ρ.norm_comp_self,
    (Coinvariants.mk_eq_zero ρ).2 hx, map_zero]

end Representation
