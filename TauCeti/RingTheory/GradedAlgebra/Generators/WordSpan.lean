/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Finset.OrderedProd
public import TauCeti.RingTheory.GradedAlgebra.Generators

/-!
# Products in word spans

An ordered product of generators belongs to the word span of their total degree. A commutation
relation with a fixed scalar on pairs of words of specified degrees extends to their word spans.
-/

public section

open Finset

namespace TauCeti.GradedAlgebra

variable {R A S : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- If the words of degree `m` in `e` commute with those of degree `n` in `e'` up to the action of
the same scalar `c`, then so do all elements of the two word spans. -/
theorem mul_eq_smul_mul_of_mem_wordSpan {M S' Γ Γ' : Type*} [AddMonoid Γ] [AddMonoid Γ']
    [DistribSMul M A] [SMulCommClass R M A] {c : M} {e : S → A} {e' : S' → A}
    {deg : S → Γ} {deg' : S' → Γ'} {m : Γ} {n : Γ'}
    (h : ∀ (l : List S) (l' : List S'), (l.map deg).sum = m → (l'.map deg').sum = n →
      (l.map e).prod * (l'.map e').prod = c • ((l'.map e').prod * (l.map e).prod))
    {x y : A} (hx : x ∈ wordSpan R e deg m) (hy : y ∈ wordSpan R e' deg' n) :
    x * y = c • (y * x) := by
  rw [wordSpan_def] at hx hy
  -- Both sides are linear in each variable, so it suffices to compare pairs of generator words.
  refine LinearMap.eqOn_span (f := LinearMap.mulRight R y)
    (g := c • LinearMap.mulLeft R y) ?_ hx
  rintro _ ⟨l, hl, rfl⟩
  simp only [LinearMap.mulRight_apply, LinearMap.smul_apply, LinearMap.mulLeft_apply]
  refine LinearMap.eqOn_span (f := LinearMap.mulLeft R (l.map e).prod)
    (g := c • LinearMap.mulRight R (l.map e).prod) ?_ hy
  rintro _ ⟨l', hl', rfl⟩
  simpa only [LinearMap.mulLeft_apply, LinearMap.smul_apply, LinearMap.mulRight_apply] using
    h l l' hl hl'

/-- For degrees in a commutative monoid, the ordered product of the generators in a finite set `T`
lies in the word span of the sum of their degrees. -/
theorem orderedProd_mem_wordSpan {Γ : Type*} [AddCommMonoid Γ] [LinearOrder S] (e : S → A)
    (deg : S → Γ) (T : Finset S) : orderedProd e T ∈ wordSpan R e deg (∑ i ∈ T, deg i) := by
  rw [orderedProd_def]
  exact prod_mem_wordSpan_of_eq (by rw [← orderedSum_def, orderedSum_eq_sum])

end TauCeti.GradedAlgebra
