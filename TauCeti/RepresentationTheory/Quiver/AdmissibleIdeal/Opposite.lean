/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Basic
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Opposite.Ideal

/-!
# Opposite admissible ideals

Path reversal preserves path length. It therefore carries the powers of the arrow ideal of `Q`
to those of `Qᵒᵖ`, and the opposite `I.oppositeIdeal` of an admissible ideal is admissible.
-/

public section

namespace TauCeti.PathAlgebra

open _root_.Quiver MulOpposite TauCeti.Quiver

universe u v w

variable {k : Type w} [CommSemiring k] {Q : Type u} [Quiver.{v} Q] [Finite Q]

/-- Path reversal carries the powers of the arrow ideal to those of the opposite quiver. -/
theorem oppositeIdeal_arrowIdeal_pow (n : ℕ) :
    (arrowIdeal k Q ^ n).oppositeIdeal = arrowIdeal k Qᵒᵖ ^ n := by
  ext x
  rw [Ideal.mem_oppositeIdeal_iff, mem_arrowIdeal_pow, mem_arrowIdeal_pow,
    mem_pathSpan_iff, mem_pathSpan_iff]
  constructor
  · intro h p hp
    rw [← repr_unop_oppositeQuiverAlgEquiv] at hp
    simpa only [oppositePaths_length] using h (oppositePaths p) hp
  · intro h p hp
    have h1 := h (oppositePaths.symm p)
    rw [← repr_unop_oppositeQuiverAlgEquiv, Equiv.apply_symm_apply] at h1
    simpa only [oppositePaths_symm_length] using h1 hp

/-- Passing to the opposite quiver preserves admissibility of a two-sided ideal. -/
theorem _root_.TauCeti.IsAdmissibleIdeal.opposite {I : Ideal (pathAlgebra k Q)}
    [I.IsTwoSided] (h : IsAdmissibleIdeal I) : IsAdmissibleIdeal I.oppositeIdeal := by
  rw [isAdmissibleIdeal_iff]
  obtain ⟨N, hN⟩ := h.exists_ofPath_mem
  refine ⟨⟨N, fun x hx ↦ ?_⟩, ?_⟩
  · rw [Ideal.ofPath_mem_oppositeIdeal_iff]
    exact hN (oppositePaths x) (by simpa only [oppositePaths_length] using hx)
  · rw [← oppositeIdeal_arrowIdeal_pow]
    intro x hx
    rw [Ideal.mem_oppositeIdeal_iff] at hx ⊢
    exact h.le_arrowIdeal_sq hx

end TauCeti.PathAlgebra
