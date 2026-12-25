/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Differentials spanning the fibre of the module of differentials at a point

For an `R`-algebra `B` and a `B`-algebra `k`, the differentials `1 ⊗ D b` of elements of `B` span
the fibre `k ⊗[B] Ω[B⁄R]` (`KaehlerDifferential.span_range_tmul_D`). When `k` is a field, `B` is
essentially of finite type over `R` and the fibre has dimension at most `d`, the differentials of
`d` elements of `B` already span it
(`KaehlerDifferential.exists_span_range_tmul_D_eq_top_of_finrank_le`).

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/General/Geometry/SmoothnessCriterion.lean` (`New.Variety.span_tmul_differential`,
`New.Variety.exists_span_differentials`).
-/

public section

open TensorProduct

namespace KaehlerDifferential

/-- The differentials of elements of `B` span the fibre `k ⊗[B] Ω[B⁄R]` of the differentials over
a `B`-algebra `k`. -/
theorem span_range_tmul_D (R : Type*) {B : Type*} (k : Type*) [CommRing R] [CommRing B]
    [CommRing k] [Algebra R B] [Algebra B k] :
    Submodule.span k (Set.range fun b : B ↦ (1 : k) ⊗ₜ[B] D R B b) = ⊤ := by
  have : (Set.range fun b : B ↦ (1 : k) ⊗ₜ[B] D R B b) =
      TensorProduct.mk B k Ω[B⁄R] 1 '' Set.range (D R B) := by
    ext; simp
  rw [this, ← Submodule.baseChange_span, span_range_derivation, Submodule.baseChange_top]

/-- If the fibre `k ⊗[B] Ω[B⁄R]` of the differentials at a point of `B` with values in a field `k`
has dimension at most `d`, for `B` essentially of finite type over `R`, then the differentials of
`d` elements of `B` span it. -/
theorem exists_span_range_tmul_D_eq_top_of_finrank_le {R k B : Type*} [CommRing R] [CommRing B]
    [Field k] [Algebra R B] [Algebra B k] [Algebra.EssFiniteType R B] {d : ℕ}
    (h_le : Module.finrank k (k ⊗[B] Ω[B⁄R]) ≤ d) :
    ∃ z : Fin d → B,
      Submodule.span k (Set.range fun i ↦ (1 : k) ⊗ₜ[B] D R B (z i)) = ⊤ := by
  -- Choose a basis among the differentials; it has at most `d` elements, so pad it to `Fin d`.
  let diff : B → k ⊗[B] Ω[B⁄R] := fun y ↦ 1 ⊗ₜ[B] D R B y
  obtain ⟨ι, x, -, span_x, indep⟩ := exists_linearIndependent' k diff
  have : Finite ι := indep.finite
  let := Fintype.ofFinite ι
  obtain ⟨e⟩ : Nonempty (ι ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by simpa using indep.fintype_card_le_finrank.trans h_le)
  obtain ⟨z, rfl⟩ : ∃ z : Fin d → B, z ∘ e = x := e.injective.surjective_comp_right x
  refine ⟨z, top_unique ((span_x.trans (span_range_tmul_D R k)).ge.trans ?_)⟩
  exact Submodule.span_mono (Set.range_subset_iff.mpr fun i ↦ ⟨e i, rfl⟩)

end KaehlerDifferential
