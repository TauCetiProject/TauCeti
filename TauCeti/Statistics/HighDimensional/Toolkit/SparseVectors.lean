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

end TauCeti
