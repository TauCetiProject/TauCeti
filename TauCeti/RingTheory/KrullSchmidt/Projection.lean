/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Isomorphisms
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable

/-!
# Projections preserving the kernel of a surjection

If a projection preserves the kernel of a surjection, the summand modulo the projected
kernel splits off the codomain. A nonzero such quotient recovers the entire codomain
when the latter is indecomposable.
-/

public section

namespace TauCeti

/-- If the idempotent `s ∘ₗ p` preserves the kernel of a surjection onto an indecomposable
module `M` and the projected kernel is proper, then `M` is isomorphic to the quotient of
the summand `P` by the projected kernel. -/
theorem IsIndecomposableModule.nonempty_linearEquiv_quotient_of_section
    {R : Type*} [Ring R] {F M P : Type*} [AddCommGroup F] [Module R F]
    [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    (hM : IsIndecomposableModule R M) {f : F →ₗ[R] M} (hf : Function.Surjective f)
    (p : F →ₗ[R] P) (s : P →ₗ[R] F) (hs : p ∘ₗ s = LinearMap.id)
    (hk : ((LinearMap.ker f).map p).map s ≤ LinearMap.ker f) (hne : (LinearMap.ker f).map p ≠ ⊤) :
    Nonempty (M ≃ₗ[R] (P ⧸ (LinearMap.ker f).map p)) := by
  let K := (LinearMap.ker f).map p
  have : Nontrivial (P ⧸ K) := Submodule.Quotient.nontrivial_iff.mpr hne
  -- Descend the projection and its section to the quotients.
  let r : M →ₗ[R] P ⧸ K := f.liftOfSurjective hf ⟨K.mkQ ∘ₗ p, by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    exact Submodule.map_le_iff_le_comap.mp le_rfl⟩
  let i := K.liftQ (f ∘ₗ s) (by
    rw [LinearMap.ker_comp]
    exact Submodule.map_le_iff_le_comap.mp hk)
  have hr (x : F) : r (f x) = K.mkQ (p x) := by
    simp [r]
  have hri : r ∘ₗ i = LinearMap.id := by
    refine K.quot_hom_ext _ _ fun x ↦ ?_
    have hps : p (s x) = x := by
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using LinearMap.congr_fun hs x
    simp [i, hr, hps]
  have hi := hM.bijective_of_bijective_comp (f := i) (g := r) (by
    rw [hri]
    exact Function.bijective_id)
  exact ⟨(LinearEquiv.ofBijective i hi).symm⟩

end TauCeti
