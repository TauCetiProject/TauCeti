/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.OneLoop.Basic
public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Basic

/-!
# String and gentle presentations on the one-loop quiver

The relation killing the path of length `n ≥ 2` gives a string presentation of the
truncated polynomial algebra. For `n = 2` this presentation is gentle. Over a nonzero
ring, for `n ≥ 3` it has a nonzero relation ideal containing no path of length two,
so it cannot be gentle.
-/

public section

namespace TauCeti.PathAlgebra

open TauCeti.Quiver (OneLoop)

-- Both the incoming and the outgoing arrows form a singleton, so any subset of either
-- arrow family automatically satisfies a uniqueness condition.
private instance (f : OneLoop → Type*) [∀ i, Subsingleton (f i)] :
    Subsingleton (Σ i : OneLoop, f i) :=
  Sigma.fst_injective.subsingleton

/-- Truncating the one-loop quiver at any length at least two gives a string presentation. -/
theorem isStringPresentation_oneLoop_arrowIdeal_pow (k : Type*) [CommSemiring k]
    {n : ℕ} (hn : 2 ≤ n) : IsStringPresentation (arrowIdeal k OneLoop ^ n) where
  isSpecialBiserialPresentation := {
    isAdmissibleIdeal := isAdmissibleIdeal_arrowIdeal_pow k OneLoop hn
    hasTwoBranches :=
      ⟨fun _ => ENat.card_le_one.trans one_le_two, fun _ => ENat.card_le_one.trans one_le_two⟩
    hasUniqueContinuation := ⟨fun _ => inferInstance, fun _ => inferInstance⟩ }
  isMonomialIdeal := isMonomialIdeal_arrowIdeal_pow k OneLoop n

/-- The square-zero loop gives a gentle presentation of the dual numbers. -/
theorem isGentlePresentation_oneLoop_arrowIdeal_sq (k : Type*) [CommRing k] :
    IsGentlePresentation (arrowIdeal k OneLoop ^ 2) where
  isSpecialBiserialPresentation :=
    (isStringPresentation_oneLoop_arrowIdeal_pow k le_rfl).isSpecialBiserialPresentation
  isQuadraticMonomial := isQuadraticMonomial_arrowIdeal_sq k OneLoop
  forbiddenSuccessor := fun _ => inferInstance
  forbiddenPredecessor := fun _ => inferInstance

/-- With truncation length at least three the one-loop presentation is not gentle. -/
theorem not_isGentlePresentation_oneLoop_arrowIdeal_pow (k : Type*) [CommRing k]
    [Nontrivial k] {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsGentlePresentation (arrowIdeal k OneLoop ^ n) := by
  intro h
  have hne : arrowIdeal k OneLoop ^ n ≠ ⊥ := by
    let p := Quiver.OneLoop.totalPathEquivNat.symm n
    have hp : (ofPath p : pathAlgebra k OneLoop) ∈ arrowIdeal k OneLoop ^ n :=
      ofPath_mem_arrowIdeal_pow_iff.mpr (by simp [p])
    intro heq
    rw [heq, Submodule.mem_bot] at hp
    exact (linearIndependent_ofPath k OneLoop).ne_zero p hp
  obtain ⟨p, hp, hm⟩ := h.isQuadraticMonomial.exists_ofPath_mem hne
  have := ofPath_mem_arrowIdeal_pow_iff.mp hm
  omega

end TauCeti.PathAlgebra
