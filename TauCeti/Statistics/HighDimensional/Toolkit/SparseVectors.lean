/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.Hamming

/-!
# Sparse Euclidean vectors

`TauCeti.sparseVectors ι s` is the set of Euclidean vectors with at most `s` nonzero coordinates.
The membership lemma `TauCeti.mem_sparseVectors` expresses this condition using `hammingNorm`.
-/

public section

namespace TauCeti

variable {ι : Type*} [Fintype ι]

variable (ι) in
/-- The **`s`-sparse vectors** `Θ_s`: the vectors with at most `s` nonzero coordinates. -/
def sparseVectors (s : ℕ) : Set (EuclideanSpace ℝ ι) :=
  {θ | hammingNorm (WithLp.ofLp θ) ≤ s}

@[simp]
theorem mem_sparseVectors {s : ℕ} {θ : EuclideanSpace ℝ ι} :
    θ ∈ sparseVectors ι s ↔ hammingNorm (WithLp.ofLp θ) ≤ s :=
  Iff.rfl

/-- The zero vector is sparse at every sparsity level. -/
theorem zero_mem_sparseVectors (s : ℕ) : (0 : EuclideanSpace ℝ ι) ∈ sparseVectors ι s := by
  simp

/-- Increasing the sparsity level enlarges the set of sparse vectors. -/
theorem sparseVectors_mono {s t : ℕ} (h : s ≤ t) : sparseVectors ι s ⊆ sparseVectors ι t := by
  intro θ hθ
  exact mem_sparseVectors.mpr ((mem_sparseVectors.mp hθ).trans h)

/-- Every vector is sparse when the sparsity level is at least the dimension. -/
theorem sparseVectors_eq_univ {s : ℕ} (h : Fintype.card ι ≤ s) :
    sparseVectors ι s = Set.univ := by
  apply Set.eq_univ_of_forall
  intro θ
  exact mem_sparseVectors.mpr (hammingNorm_le_card_fintype.trans h)

end TauCeti
