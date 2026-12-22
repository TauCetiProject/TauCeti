/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.RingTheory.GradedAlgebra.Generators

/-!
# Word spans and extension of scalars

Let `A` be an `R`-algebra with a family of elements `e`, each with a degree, and let `S` be an
`R`-algebra. An `S`-algebra map `f : S ⊗[R] A → B` carries the scalar extension of the span of the
words of degree `n` in `e` onto the `S`-span of the words of degree `n` in the elements
`f (1 ⊗ e i)`.

## Main results

* `TauCeti.GradedAlgebra.map_baseChange_wordSpan`: the statement above.
-/

public section

open scoped TensorProduct

namespace TauCeti.GradedAlgebra

variable {R S A B I Γ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] [Semiring A]
  [Algebra R A] [Semiring B] [Algebra S B] [AddMonoid Γ]

/-- An `S`-algebra map out of `S ⊗[R] A` carries the scalar extension of a word span onto the word
span of the images of the generators, with the same degrees. -/
theorem map_baseChange_wordSpan (f : S ⊗[R] A →ₐ[S] B) (e : I → A) (deg : I → Γ) (n : Γ) :
    ((wordSpan R e deg n).baseChange S).map f.toLinearMap =
      wordSpan S (fun i => f (1 ⊗ₜ e i)) deg n := by
  have hword (l : List I) : f (1 ⊗ₜ (l.map e).prod) = (l.map fun i => f (1 ⊗ₜ e i)).prod := by
    induction l with
    | nil => simp [← Algebra.TensorProduct.one_def]
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← ih, ← map_mul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  simp only [wordSpan_def, Submodule.baseChange_span, Submodule.map_span, Set.image_image]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    exact ⟨l, hl, (hword l).symm⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨_, ⟨l, hl, rfl⟩, hword l⟩

end TauCeti.GradedAlgebra
