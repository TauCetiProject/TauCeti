/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FinitePresentation

/-!
# Retracts of ring homomorphisms of finite presentation

A retract of a finitely presented algebra is finitely presented. This is stated for ring
homomorphisms: if `r : B →+* A` has a section `i : A →+* B` and `i ∘ f : R →+* B` is of finite
presentation, then so is `f : R →+* A`.
-/

public section

/-- If `f : R →+* A` is a retract of a ring homomorphism `R →+* B` of finite presentation, then
`f` is of finite presentation. -/
theorem RingHom.FinitePresentation.of_retract {R A B : Type*} [CommRing R] [CommRing A]
    [CommRing B] {f : R →+* A} {p : R →+* B} (hp : p.FinitePresentation) (i : A →+* B)
    (r : B →+* A) (hi : i.comp f = p) (h : r.comp i = RingHom.id A) : f.FinitePresentation := by
  have hf : r.comp p = f := by rw [← hi, ← RingHom.comp_assoc, h, RingHom.id_comp]
  have hr : r.FiniteType := .of_surjective r fun a ↦ ⟨i a, RingHom.congr_fun h a⟩
  have hfin : f.FiniteType := hf ▸ hr.comp (.of_finitePresentation hp)
  have hi' : i.FinitePresentation := .of_comp_finiteType f (hi ▸ hp) hfin
  have hr' : r.FinitePresentation :=
    .of_comp_finiteType i (h ▸ .id A) (.of_finitePresentation hi')
  exact hf ▸ hr'.comp hp
