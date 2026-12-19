/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Isocrystal

/-!
# Isomorphisms of isocrystals

Mathlib defines an isomorphism `V ≃ᶠⁱ[p, k] V₂` of isocrystals as a linear equivalence that commutes
with the Frobenius maps. This file adds the identity, the inverse and the composite, so that
isomorphism of isocrystals is an equivalence relation.

## Main definitions

* `WittVector.IsocrystalEquiv.refl`, `WittVector.IsocrystalEquiv.symm`,
  `WittVector.IsocrystalEquiv.trans`: the identity, the inverse and the composite.
-/

public section

open scoped Isocrystal

namespace WittVector.IsocrystalEquiv

variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]
variable {V V₂ V₃ : Type*} [AddCommGroup V] [Isocrystal p k V] [AddCommGroup V₂]
  [Isocrystal p k V₂] [AddCommGroup V₃] [Isocrystal p k V₃]

variable (p k V) in
/-- The identity isomorphism of an isocrystal. -/
noncomputable def refl : V ≃ᶠⁱ[p, k] V where
  toLinearEquiv := LinearEquiv.refl K(p, k) V
  frob_equivariant _ := rfl

/-- The linear equivalence underlying the identity isomorphism. -/
@[simp]
theorem toLinearEquiv_refl : (refl p k V).toLinearEquiv = LinearEquiv.refl K(p, k) V :=
  (rfl)

/-- The inverse of an isomorphism of isocrystals. -/
noncomputable def symm (e : V ≃ᶠⁱ[p, k] V₂) : V₂ ≃ᶠⁱ[p, k] V where
  toLinearEquiv := e.toLinearEquiv.symm
  frob_equivariant x := by
    rw [LinearEquiv.eq_symm_apply, ← e.frob_equivariant, LinearEquiv.apply_symm_apply]

/-- The linear equivalence underlying the inverse isomorphism. -/
@[simp]
theorem toLinearEquiv_symm (e : V ≃ᶠⁱ[p, k] V₂) : e.symm.toLinearEquiv = e.toLinearEquiv.symm :=
  (rfl)

/-- The composite of two isomorphisms of isocrystals. -/
noncomputable def trans (e : V ≃ᶠⁱ[p, k] V₂) (e' : V₂ ≃ᶠⁱ[p, k] V₃) : V ≃ᶠⁱ[p, k] V₃ where
  toLinearEquiv := e.toLinearEquiv.trans e'.toLinearEquiv
  frob_equivariant x := by
    simp only [LinearEquiv.trans_apply, e'.frob_equivariant, e.frob_equivariant]

/-- The linear equivalence underlying a composite isomorphism. -/
@[simp]
theorem toLinearEquiv_trans (e : V ≃ᶠⁱ[p, k] V₂) (e' : V₂ ≃ᶠⁱ[p, k] V₃) :
    (e.trans e').toLinearEquiv = e.toLinearEquiv.trans e'.toLinearEquiv :=
  (rfl)

end WittVector.IsocrystalEquiv
