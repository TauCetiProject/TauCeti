/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.RingTheory.GradedAlgebra.Generators

import Mathlib.LinearAlgebra.TensorProduct.Decomposition

/-!
# Word spans and extension of scalars

Let `A` be an `R`-algebra with a family of elements `e`, each with a degree, and let `S` be an
`R`-algebra. An `S`-algebra map `f : S ⊗[R] A → B` carries the scalar extension of the span of the
words of degree `n` in `e` onto the `S`-span of the words of degree `n` in the elements
`f (1 ⊗ e i)`. If `f` is an isomorphism and `A` is the direct sum of its word spans, then `f`
restricts to an isomorphism in each degree.

## Main definitions

* `AlgEquiv.wordSpanBaseChangeEquiv`: the isomorphism in each degree.

## Main results

* `AlgHom.map_baseChange_wordSpan`: the image of the scalar extension of a word span.
-/

public section

open scoped TensorProduct

namespace TauCeti.GradedAlgebra

variable {R S A B I Γ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] [Semiring A]
  [Algebra R A] [Semiring B] [Algebra S B] [AddMonoid Γ]

/-- An `S`-algebra map out of `S ⊗[R] A` carries the scalar extension of a word span onto the word
span of the images of the generators, with the same degrees. -/
theorem _root_.AlgHom.map_baseChange_wordSpan (f : S ⊗[R] A →ₐ[S] B) (e : I → A)
    (deg : I → Γ) (n : Γ) :
    ((wordSpan R e deg n).baseChange S).map f.toLinearMap =
      wordSpan S (fun i => f (1 ⊗ₜ e i)) deg n := by
  have hword (l : List I) : f (1 ⊗ₜ (l.map e).prod) = (l.map fun i => f (1 ⊗ₜ e i)).prod := by
    rw [← Algebra.TensorProduct.includeRight_apply, map_list_prod, map_list_prod]
    simp [Function.comp_def]
  simp only [wordSpan_def, Submodule.baseChange_span, Submodule.map_span, Set.image_image]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    exact ⟨l, hl, (hword l).symm⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨_, ⟨l, hl, rfl⟩, hword l⟩

section Equiv

variable [DecidableEq Γ] (f : S ⊗[R] A ≃ₐ[S] B) (e : I → A) (e' : I → B)
  (he : ∀ i, f (1 ⊗ₜ e i) = e' i) (deg : I → Γ) (h : DirectSum.IsInternal (wordSpan R e deg))

/-- An isomorphism `S ⊗[R] A ≃ B` carrying the elements `1 ⊗ e i` to `e' i` restricts to an
isomorphism of the scalar extension of each word span in `e` with the word span in `e'` of the same
degree, if `A` is the direct sum of the word spans in `e`. -/
noncomputable def _root_.AlgEquiv.wordSpanBaseChangeEquiv (n : Γ) :
    S ⊗[R] wordSpan R e deg n ≃ₗ[S] wordSpan S e' deg n :=
  (LinearEquiv.ofBijective ((wordSpan R e deg n).toBaseChange S)
    (DirectSum.IsInternal.toBaseChange_bijective (wordSpan R e deg) h n)).trans
    (f.toLinearEquiv.ofSubmodules _ _ <| by
      rw [← AlgEquiv.toAlgHom_toLinearMap, AlgHom.map_baseChange_wordSpan]
      simp only [AlgEquiv.toAlgHom_apply, he])

/-- The isomorphism of word spans is the restriction of the isomorphism of algebras. -/
@[simp]
theorem _root_.AlgEquiv.coe_wordSpanBaseChangeEquiv_tmul {n : Γ} (a : S) (x : wordSpan R e deg n) :
    (f.wordSpanBaseChangeEquiv e e' he deg h n (a ⊗ₜ[R] x) : B) = f (a ⊗ₜ[R] (x : A)) := by
  simp only [AlgEquiv.wordSpanBaseChangeEquiv, LinearEquiv.trans_apply,
    LinearEquiv.ofBijective_apply, LinearEquiv.ofSubmodules_apply,
    Submodule.coe_toBaseChange_tmul, AlgEquiv.toLinearEquiv_apply]

end Equiv

end TauCeti.GradedAlgebra
