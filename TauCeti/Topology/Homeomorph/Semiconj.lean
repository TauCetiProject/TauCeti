/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.PowIterate
public import Mathlib.Topology.Homeomorph.Defs
import TauCeti.GroupTheory.Perm.Basic

/-!
# Semiconjugacy of homeomorphisms

This file records that the group operations on `X ≃ₜ X` act on points as the identity and
composition (the `IsOneApplyEqSelf` and `IsMulApplyEqComp` instances), so that natural powers of
homeomorphisms are iterates, and relates integer powers of homeomorphisms to integer powers of
their underlying permutations. In particular, a map
intertwining two homeomorphisms also intertwines all of their integer powers.

## Main declarations

* The `IsOneApplyEqSelf` and `IsMulApplyEqComp` instances for `X ≃ₜ X`: the unit acts as the
  identity and the product as composition.
* `Homeomorph.coe_pow`: the underlying function of a natural power of a homeomorphism is the
  corresponding iterate.
* `Homeomorph.coe_pow_symm`: the underlying function of the inverse of a natural power of a
  homeomorphism is the corresponding iterate of its inverse.
* `Homeomorph.coe_zpow_neg_natCast`: the underlying function of a negative power of a homeomorphism
  is the corresponding iterate of its inverse.
* `Homeomorph.coe_zpow`: the underlying function of a power of a homeomorphism is the underlying
  function of the corresponding power of its underlying equivalence.
* `Homeomorph.zpow_add_apply`: applying `f ^ (m + n)` is applying `f ^ n` and then `f ^ m`.
* `Homeomorph.iterate_zpow_apply`, `Homeomorph.zpow_iterate_apply`: an iterate composed with an
  integer power of a homeomorphism is the power with the summed exponent.
* `Function.Semiconj.homeomorph_zpow_right`: semiconjugacy of homeomorphisms is preserved by
  integer powers.
-/

public section

namespace Homeomorph

variable {X : Type*} [TopologicalSpace X]

instance : IsOneApplyEqSelf (X ≃ₜ X) where

instance : IsMulApplyEqComp (X ≃ₜ X) where

/-- The underlying function of the `n`-th power of a homeomorphism is its `n`-th iterate. -/
@[simp]
theorem coe_pow (f : X ≃ₜ X) (n : ℕ) : ⇑(f ^ n) = f^[n] :=
  FunLike.coe_pow_eq_iterate f n

/-- The underlying function of the inverse of the `n`-th power of a homeomorphism is the `n`-th
iterate of its inverse. -/
@[simp]
theorem coe_pow_symm (f : X ≃ₜ X) (n : ℕ) : ⇑(f ^ n).symm = f.symm^[n] := by
  rw [← inv_def, ← inv_pow, inv_def, coe_pow]

/-- The underlying function of the `(-n)`-th power of a homeomorphism, for `n : ℕ`, is the `n`-th
iterate of its inverse. -/
theorem coe_zpow_neg_natCast (f : X ≃ₜ X) (n : ℕ) : ⇑(f ^ (-(n : ℤ))) = f.symm^[n] := by
  rw [zpow_neg, zpow_natCast, inv_def, coe_pow_symm]

/-- The underlying function of an integer power of a homeomorphism is the underlying function of
the corresponding power of its underlying equivalence. -/
theorem coe_zpow (f : X ≃ₜ X) (n : ℤ) : ⇑(f ^ n) = ⇑(f.toEquiv ^ n) :=
  congrArg DFunLike.coe
    (map_zpow (MonoidHom.mk' (Homeomorph.toEquiv (X := X) (Y := X)) fun _ _ ↦ rfl) f n)

/-- Applying the `(m + n)`-th power of a homeomorphism is applying its `n`-th power and then its
`m`-th power. -/
theorem zpow_add_apply (f : X ≃ₜ X) (m n : ℤ) (x : X) :
    (f ^ (m + n)) x = (f ^ m) ((f ^ n) x) := by
  rw [zpow_add, mul_apply]

/-- Applying the `n`-th iterate of a homeomorphism after its `m`-th power is applying its
`(n + m)`-th power. -/
theorem iterate_zpow_apply (f : X ≃ₜ X) (n : ℕ) (m : ℤ) (x : X) :
    f^[n] ((f ^ m) x) = (f ^ ((n : ℤ) + m)) x := by
  rw [zpow_add_apply, zpow_natCast, coe_pow]

/-- Applying the `m`-th power of a homeomorphism after its `n`-th iterate is applying its
`(m + n)`-th power. -/
theorem zpow_iterate_apply (f : X ≃ₜ X) (m : ℤ) (n : ℕ) (x : X) :
    (f ^ m) (f^[n] x) = (f ^ (m + n)) x := by
  rw [zpow_add_apply, zpow_natCast, coe_pow]

end Homeomorph

namespace Function.Semiconj

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map intertwining two homeomorphisms also intertwines all of their integer powers. -/
theorem homeomorph_zpow_right {f : X ≃ₜ X} {g : Y ≃ₜ Y} {u : X → Y}
    (h : Function.Semiconj u f g) (n : ℤ) :
    Function.Semiconj u ⇑(f ^ n) ⇑(g ^ n) := by
  rw [Homeomorph.coe_zpow, Homeomorph.coe_zpow]
  exact h.perm_zpow_right n

end Function.Semiconj
