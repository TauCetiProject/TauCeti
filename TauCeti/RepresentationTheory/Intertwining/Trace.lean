/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.Irreducible
public import Mathlib.LinearAlgebra.Trace

/-!
# Uniqueness of intertwiners with prescribed nonzero trace

For a finite-dimensional irreducible representation over an algebraically closed field,
invertible intertwiners to the same representation differ by a scalar. If their traces agree
and are nonzero, that scalar is one. In particular, conjugating an implementing operator by
another implementing operator leaves it unchanged whenever covariance and trace are preserved.
This is useful for the parity operator in the finite Weil representation.
-/

public section

namespace Representation

variable {K G E : Type*} [Field K] [IsAlgClosed K] [Monoid G]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- Invertible intertwiners out of an irreducible representation with the same nonzero trace
are equal. -/
theorem eq_of_intertwines_of_trace_eq (ρ : Representation K G E) [ρ.IsIrreducible]
    {σ : Representation K G E} (a b : E ≃ₗ[K] E)
    (ha : ∀ g x, a (ρ g x) = σ g (a x))
    (hb : ∀ g x, b (ρ g x) = σ g (b x))
    (htrace : LinearMap.trace K E (a : Module.End K E) =
      LinearMap.trace K E (b : Module.End K E))
    (hzero : LinearMap.trace K E (b : Module.End K E) ≠ 0) : a = b := by
  obtain ⟨c, hc⟩ := IsIrreducible.exists_unit_smul_of_intertwines (ρ := ρ) a b ha hb
  have hab : (a : Module.End K E) = (c : K) • (b : Module.End K E) :=
    LinearMap.ext hc
  have hc1 : (c : K) = 1 := by
    rw [hab, map_smul, smul_eq_mul] at htrace
    exact mul_right_cancel₀ hzero (htrace.trans (one_mul _).symm)
  exact LinearEquiv.ext fun x ↦ by simp [hc, hc1]

end Representation
