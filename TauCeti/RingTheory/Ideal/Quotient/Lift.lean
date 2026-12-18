/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Maps

/-!
# Unique extensions through a quotient by a principal ideal

Let `π : A → B` be a surjective ring homomorphism killing `a`, and let `φ : A → D` be a ring
homomorphism to a commutative ring. A ring homomorphism `i : B → D ⧸ (φ a)` compatible with `π`
and `φ` transports unique extensions: if a ring homomorphism `b : B → T` has a unique extension
along `φ`, it has a unique extension along `i`
(`Ideal.Quotient.existsUnique_comp_span_singleton`).

This is how a universal property of `D` passes to the quotient `D ⧸ (φ a)`, for instance for the
quotient of the Witt vectors of a perfect ring by a distinguished element.
-/

public section

namespace Ideal.Quotient

/-- Let `π : A → B` be surjective with `π a = 0`, and let `i : B → D ⧸ (φ a)` satisfy
`i ∘ π = mk ∘ φ`. If `b ∘ π` extends uniquely along `φ : A → D`, then `b : B → T` extends
uniquely along `i`. -/
theorem existsUnique_comp_span_singleton {A B D T : Type*}
    [Semiring A] [Semiring B] [CommRing D] [Semiring T] (π : A →+* B)
    (hπ : Function.Surjective π) {a : A} (ha : π a = 0) (φ : A →+* D)
    (i : B →+* D ⧸ span {φ a}) (hi : i.comp π = (Ideal.Quotient.mk _).comp φ)
    (b : B →+* T) (hu : ∃! g : D →+* T, g.comp φ = b.comp π) :
    ∃! g : D ⧸ span {φ a} →+* T, g.comp i = b := by
  obtain ⟨g, hg, hgu⟩ := hu
  have hker : span {φ a} ≤ RingHom.ker g := by
    rw [span_singleton_le_iff_mem, RingHom.mem_ker, ← RingHom.comp_apply, hg, RingHom.comp_apply,
      ha, map_zero]
  let γ := Ideal.Quotient.lift (span {φ a}) g fun _ hx ↦ RingHom.mem_ker.mp (hker hx)
  have hγ : γ.comp (Ideal.Quotient.mk _) = g := Ideal.Quotient.lift_comp_mk _ _ _
  refine ⟨γ, (RingHom.cancel_right hπ).mp ?_, fun δ hδ ↦ Ideal.Quotient.ringHom_ext ?_⟩
  · rw [RingHom.comp_assoc, hi, ← RingHom.comp_assoc, hγ, hg]
  · rw [hγ]
    apply hgu
    rw [RingHom.comp_assoc, ← hi, ← RingHom.comp_assoc, hδ]

end Ideal.Quotient
