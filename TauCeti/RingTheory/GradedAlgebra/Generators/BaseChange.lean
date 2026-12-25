/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.RingTheory.GradedAlgebra.Generators

/-!
# Scalar extension of word spans

The scalar extension of a word span is the word span on the extended generators, with
the same degrees. This generalizes the word-span comparison for Serre presentations in
`TauCeti.QuantumGroups.HalfAlgebra.Serre.BaseChange`.
-/

public section

open scoped TensorProduct

namespace TauCeti.GradedAlgebra

/-- Extending scalars on a word span extends each generator and preserves its degree. -/
theorem baseChange_wordSpan {R S A ι Γ : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [Semiring A] [Algebra R A] [AddMonoid Γ]
    (e : ι → A) (deg : ι → Γ) (n : Γ) :
    (wordSpan R e deg n).baseChange S =
      wordSpan S (fun i => (1 : S) ⊗ₜ[R] e i) deg n := by
  let f : A →ₐ[R] S ⊗[R] A := Algebra.TensorProduct.includeRight
  calc
    _ = Submodule.span S ((wordSpan R e deg n).map f.toLinearMap : Set (S ⊗[R] A)) :=
      Submodule.baseChange_eq_span S _
    _ = _ := by
      rw [f.map_wordSpan, wordSpan_def, Submodule.span_span_of_tower, wordSpan_def]
      rfl

end TauCeti.GradedAlgebra
