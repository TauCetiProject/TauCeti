/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Regular.SMul
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.Ideal.Quotient.Colon

/-!
# Dimension counts modulo a regular element

Let `A` be an algebra over a field `K`, `I` an ideal of `A` and `P ∈ A` a nonzerodivisor modulo
`I`. For subspaces `F, F'` of `A` with `P F' ⊆ F`, the quotient map `A ⧸ I → A ⧸ (I + (P))` maps
the image `U` of `F` in `A ⧸ I` onto the image of `F` in `A ⧸ (I + (P))`, and the kernel of this
restriction contains `P` times the image `V` of `F'`, a copy of `V` since multiplication by `P` is
injective on `A ⧸ I`. Rank–nullity then gives Philippon's exact-sequence bound

`dim (F + I + (P)) / (I + (P)) + dim (F' + I) / I ≤ dim (F + I) / I`.

This is the case `(I : P) = I` of the dimension count
`TauCeti.ColonQuotient.finrank_map_sup_span_singleton_add_finrank_map_colon_le`, which holds for
every `P`.

Applied to the polynomials of bounded multidegree, this is the inequality between Hilbert
functions of W00, Lemma 5.4 and Lemma 8.5.

## Main results

* `IsSMulRegular.colon_singleton_eq`: `(I : P) = I` for a nonzerodivisor `P` modulo `I`.
* `IsSMulRegular.finrank_map_sup_span_singleton_add_finrank_map_le`: the exact-sequence bound for
  arbitrary subspaces `F, F'` of a `K`-algebra with `P F' ⊆ F`.
* `IsSMulRegular.finrank_map_sup_span_singleton_add_finrank_map`: equality in the bound, when
  every element of `F` in `I + (P)` is congruent modulo `I` to `P` times an element of `F'`.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Springer (2000),
  Lemma 5.4 and Lemma 8.5 (both chapters by D. Roy).
* P. Philippon, *Lemmes de zéros dans les groupes algébriques commutatifs*, Bull. Soc. Math.
  France 114 (1986), 355–383, Lemma 3.1.
-/

public section

open Module

namespace IsSMulRegular

open Ideal

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- If `P` is a nonzerodivisor modulo `I`, then `(I : P) = I`. -/
theorem colon_singleton_eq {I : Ideal A} {P : A} (hP : IsSMulRegular (A ⧸ I) P) :
    I.colon {P} = I := by
  refine le_antisymm (fun x hx ↦ ?_) le_colon
  rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at hx
  rw [← Quotient.eq_zero_iff_mem] at hx ⊢
  refine hP ?_
  simpa [Algebra.smul_def] using hx

/-- **Philippon's exact-sequence bound.** Let `P` be a nonzerodivisor modulo an ideal `I` of a
`K`-algebra `A`, and let `F, F'` be subspaces of `A` with `P F' ⊆ F`. Then the dimension of the
image of `F` modulo `I + (P)` plus that of the image of `F'` modulo `I` is at most the dimension of
the image of `F` modulo `I`. -/
theorem finrank_map_sup_span_singleton_add_finrank_map_le {I : Ideal A} {P : A}
    (hP : IsSMulRegular (A ⧸ I) P) {F F' : Submodule K A} (hPF : ∀ x ∈ F', P * x ∈ F)
    [FiniteDimensional K (F.map (Quotient.mkₐ K I).toLinearMap)] :
    finrank K (F.map (Quotient.mkₐ K (I ⊔ span {P})).toLinearMap) +
        finrank K (F'.map (Quotient.mkₐ K I).toLinearMap) ≤
      finrank K (F.map (Quotient.mkₐ K I).toLinearMap) := by
  have h := TauCeti.ColonQuotient.finrank_map_sup_span_singleton_add_finrank_map_colon_le
    (I := I) hPF
  rwa [hP.colon_singleton_eq] at h

/-- **Equality in Philippon's exact-sequence bound.** Let `P` be a nonzerodivisor modulo an ideal
`I` of a `K`-algebra `A`, and let `F, F'` be subspaces of `A` with `P F' ⊆ F`, such that every
element of `F` lying in `I + (P)` is congruent modulo `I` to `P y` for some `y ∈ F'`. Then the
dimension of the image of `F` modulo `I + (P)` plus that of the image of `F'` modulo `I` is the
dimension of the image of `F` modulo `I`. This applies to graded algebras, with `I` a homogeneous
ideal, `P` homogeneous of degree `d`, `F` the elements of degree at most `t` and `F'` those of
degree at most `t - d`. -/
theorem finrank_map_sup_span_singleton_add_finrank_map {I : Ideal A} {P : A}
    (hP : IsSMulRegular (A ⧸ I) P) {F F' : Submodule K A} (hPF : ∀ x ∈ F', P * x ∈ F)
    (hF : ∀ x ∈ F, x ∈ I ⊔ span {P} → ∃ y ∈ F', x - P * y ∈ I)
    [FiniteDimensional K (F.map (Quotient.mkₐ K I).toLinearMap)] :
    finrank K (F.map (Quotient.mkₐ K (I ⊔ span {P})).toLinearMap) +
        finrank K (F'.map (Quotient.mkₐ K I).toLinearMap) =
      finrank K (F.map (Quotient.mkₐ K I).toLinearMap) := by
  have h := TauCeti.ColonQuotient.finrank_map_sup_span_singleton_add_finrank_map_colon
    (I := I) hPF hF
  rwa [hP.colon_singleton_eq] at h

end IsSMulRegular
