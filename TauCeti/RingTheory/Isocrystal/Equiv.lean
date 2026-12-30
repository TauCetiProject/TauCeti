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

## Main results

* `WittVector.IsocrystalEquiv.ext`: isomorphisms that agree at every element are equal.
* `WittVector.IsocrystalEquiv.trans_assoc`, `WittVector.IsocrystalEquiv.self_trans_symm` and the
  lemmas next to them: the laws of a groupoid.
* `WittVector.IsocrystalEquiv.nonempty_iff_exists_linearEquiv`: isocrystals are isomorphic exactly
  when some linear equivalence between them commutes with the Frobenius maps.

Mathlib evaluates an isomorphism through `toLinearEquiv`. So the simp lemmas on `toLinearEquiv` give
the values of the identity, the inverse and the composite.
-/

public section

open scoped Isocrystal

namespace WittVector.IsocrystalEquiv

variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]
variable {V V₂ V₃ : Type*} [AddCommGroup V] [Isocrystal p k V] [AddCommGroup V₂]
  [Isocrystal p k V₂] [AddCommGroup V₃] [Isocrystal p k V₃]

/-- Two isomorphisms of isocrystals are equal if they agree at every element. -/
@[ext]
theorem ext {e e' : V ≃ᶠⁱ[p, k] V₂} (h : ∀ x, e.toLinearEquiv x = e'.toLinearEquiv x) : e = e' := by
  cases e
  cases e'
  simp only [mk.injEq]
  exact LinearEquiv.ext h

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

/-- The inverse of the inverse is the isomorphism itself. -/
@[simp]
theorem symm_symm (e : V ≃ᶠⁱ[p, k] V₂) : e.symm.symm = e :=
  ext fun _ ↦ by simp

/-- The identity isomorphism is its own inverse. -/
@[simp]
theorem refl_symm : (refl p k V).symm = refl p k V :=
  ext fun _ ↦ by simp

/-- The identity isomorphism is neutral on the left. -/
@[simp]
theorem refl_trans (e : V ≃ᶠⁱ[p, k] V₂) : (refl p k V).trans e = e :=
  ext fun _ ↦ by simp

/-- The identity isomorphism is neutral on the right. -/
@[simp]
theorem trans_refl (e : V ≃ᶠⁱ[p, k] V₂) : e.trans (refl p k V₂) = e :=
  ext fun _ ↦ by simp

/-- An isomorphism followed by its inverse is the identity. -/
@[simp]
theorem self_trans_symm (e : V ≃ᶠⁱ[p, k] V₂) : e.trans e.symm = refl p k V :=
  ext fun _ ↦ by simp

/-- The inverse of an isomorphism followed by the isomorphism is the identity. -/
@[simp]
theorem symm_trans_self (e : V ≃ᶠⁱ[p, k] V₂) : e.symm.trans e = refl p k V₂ :=
  ext fun _ ↦ by simp

/-- Composition of isomorphisms is associative. -/
theorem trans_assoc {V₄ : Type*} [AddCommGroup V₄] [Isocrystal p k V₄] (e : V ≃ᶠⁱ[p, k] V₂)
    (e' : V₂ ≃ᶠⁱ[p, k] V₃) (e'' : V₃ ≃ᶠⁱ[p, k] V₄) :
    (e.trans e').trans e'' = e.trans (e'.trans e'') :=
  ext fun _ ↦ by simp

/-- Two isocrystals are isomorphic exactly when some linear equivalence between them commutes with
the Frobenius maps. -/
theorem nonempty_iff_exists_linearEquiv :
    Nonempty (V ≃ᶠⁱ[p, k] V₂) ↔ ∃ g : V ≃ₗ[K(p, k)] V₂, ∀ x, g (Φ(p, k) x) = Φ(p, k) (g x) :=
  ⟨fun ⟨e⟩ ↦ ⟨e.toLinearEquiv, fun x ↦ (e.frob_equivariant x).symm⟩,
    fun ⟨g, hg⟩ ↦ ⟨{ toLinearEquiv := g, frob_equivariant := fun x ↦ (hg x).symm }⟩⟩

end WittVector.IsocrystalEquiv
