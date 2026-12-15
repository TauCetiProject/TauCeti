/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import TauCeti.RepresentationTheory.PeriodRing.Regular
import TauCeti.Data.Matrix.Transition

/-!
# Transition matrices over regular period rings

Over a regular period ring `B` for `G` with invariant field `E`, we specialize the general
transition-matrix lifting theorem `Matrix.exists_transition_matrix_of_mul_map_eq` to show that
`M⁻¹ * N` lifts to an invertible matrix over `E`.

## Main results

* `TauCeti.IsRegularPeriodRing.exists_transition_matrix`: the transition matrix between two
  solutions of `R g * g(M) = M` lifts to an invertible matrix over `E`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean` (`exists_transition_matrix`).
-/

public section

namespace TauCeti.IsRegularPeriodRing

/-- Over a regular period ring `B` for `G` with invariant field `E`, the transition matrix
`M⁻¹ * N` between two solutions of `R g * g(M) = M` lifts to an invertible matrix over `E`. -/
theorem exists_transition_matrix {κ F E G B : Type*} [Fintype κ] [DecidableEq κ]
    [Field F] [Field E] [CommRing B] [Algebra F B] [Algebra E B]
    [Monoid G] [MulSemiringAction G B] (h : IsRegularPeriodRing F E G B)
    {R : G → Matrix κ κ B} {M N : (Matrix κ κ B)ˣ}
    (hM : ∀ g, R g * M.val.map (MulSemiringAction.toRingHom G B g) = M.val)
    (hN : ∀ g, R g * N.val.map (MulSemiringAction.toRingHom G B g) = N.val) :
    ∃ X X' : Matrix κ κ E, X.map (algebraMap E B) = M⁻¹.val * N.val ∧
      X'.map (algebraMap E B) = N⁻¹.val * M.val ∧ X' * X = 1 ∧ X * X' = 1 := by
  have := h.isDomain
  obtain ⟨X, X', -, -, hX, hX', h1, h2⟩ :=
    Matrix.exists_transition_matrix_of_mul_map_eq
      (S := ⊤) (algebraMap E B).injective hM hN fun b hb ↦ by
        obtain ⟨e, he⟩ := h.exists_algebraMap_mul_eq one_ne_zero fun g ↦ by simpa using hb g
        exact ⟨e, trivial, by simpa using he⟩
  exact ⟨X, X', hX, hX', h1, h2⟩

end TauCeti.IsRegularPeriodRing
