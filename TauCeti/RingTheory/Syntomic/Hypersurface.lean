/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.RingTheory.Syntomic.StandardSyntomic
import TauCeti.Algebra.MvPolynomial.Equiv
import TauCeti.RingTheory.Syntomic.Fiber.Dimension

/-!
# Fibrewise nonzero hypersurfaces are syntomic

Let `R` be a commutative ring and `g ∈ R[x₀, …, xₙ]`. If the image of `g` in `κ(p)[x₀, …, xₙ]` is
nonzero for every prime `p` of `R`, then the hypersurface `R[x₀, …, xₙ] ⧸ (g)` is standard syntomic
of relative dimension `n` over `R`; in particular it is flat and finitely presented. No hypothesis
on `R` is needed: flatness is a conclusion, not an assumption. Over a field the hypothesis says
`g ≠ 0`, and the statement is
`TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.quotient_span_singleton`.

The hypothesis cannot be dropped: `pX` over `ℤ` vanishes in the fibre over `(p)`, and
`ℤ[X] ⧸ (pX)` is not flat over `ℤ`, since the class of `X` is `p`-torsion.

The main example is `R[T, X] ⧸ (ϖX - q)` for `ϖ ∈ R` and `q ∈ R[T]` whose image in `κ(p)[T]` is
nonzero at every prime `p` containing `ϖ`, for instance a monic `q`: where `ϖ` does not vanish the
equation is linear in `X` with a unit coefficient, and where it does it is `-q ≠ 0`. Algebras of
this shape are the building blocks of the ind-syntomic extensions in Česnavičius–Scholze's form of
André's lemma, which adjoin roots of monic polynomials to an integral perfectoid ring.

## Main results

* `TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.quotient_span_singleton_of_map_ne_zero`:
  a hypersurface that is nonzero in every fibre is standard syntomic of relative dimension `n`.
* `TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.of_subsingleton`: the zero algebra is
  standard syntomic of every relative dimension.
* `TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.quotient_span_C_mul_X_sub_toMvPolynomial`:
  `R[T, X] ⧸ (ϖX - q)` is standard syntomic of relative dimension one when `q` is nonzero in
  every fibre over a prime containing `ϖ`; `quotient_span_C_mul_X_sub_toMvPolynomial_of_monic`
  is the case of a monic `q`.
* `TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.adjoinRoot_of_monic`: adjoining a root of
  a monic polynomial is standard syntomic of relative dimension zero.

## References

* The Stacks Project, Commutative Algebra, Lemma 10.136.13 (tag 00SV), the case of one equation.
* K. Česnavičius, P. Scholze, *Purity for flat cohomology*, §2.3.6, last paragraph.
-/

public section

namespace TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension

open MvPolynomial

variable {n : ℕ} {R : Type*} [CommRing R]

/-- **A fibrewise nonzero hypersurface is syntomic.** If `g ∈ R[x₀, …, xₙ]` has nonzero image in
`κ(p)[x₀, …, xₙ]` for every prime `p` of `R`, then `R[x₀, …, xₙ] ⧸ (g)` is standard syntomic of
relative dimension `n` over `R`. In particular it is flat over `R`. -/
theorem quotient_span_singleton_of_map_ne_zero {g : MvPolynomial (Fin (n + 1)) R}
    (hg : ∀ (p : Ideal R) [p.IsPrime], map (algebraMap R p.ResidueField) g ≠ 0) :
    IsStandardSyntomicOfRelativeDimension n R (MvPolynomial (Fin (n + 1)) R ⧸ Ideal.span {g}) := by
  let P := (_root_.Algebra.Presentation.naive (v := ![g])).ofAlgEquiv
    (Ideal.quotientEquivAlgOfEq R (I := Ideal.span (Set.range ![g])) (J := Ideal.span {g})
      (by simp))
  refine P.isStandardSyntomicOfRelativeDimension_of_ringKrullDim_fiber_le (by simp)
    fun p _ _ ↦ ?_
  -- The fibre over `p` is the hypersurface over `κ(p)` cut out by the nonzero image of `g`.
  let Q := P.baseChange p.ResidueField
  have hQ : Q.ker = Ideal.span {map (algebraMap R p.ResidueField) g} := by
    rw [← Q.span_range_relation_eq_ker]
    congr 1
    ext x
    simp [Q, P, eq_comm]
  let e : (MvPolynomial (Fin (n + 1)) p.ResidueField ⧸
      Ideal.span {map (algebraMap R p.ResidueField) g}) ≃ₐ[p.ResidueField] p.Fiber _ :=
    (Ideal.quotientEquivAlgOfEq p.ResidueField hQ.symm).trans
      (Q.quotientEquiv.restrictScalars p.ResidueField)
  have := quotient_span_singleton (hg p)
  rw [← ringKrullDim_eq_of_ringEquiv e.toRingEquiv]
  exact ringKrullDim_le_of_field n p.ResidueField _

variable (n R) in
/-- The zero algebra is standard syntomic of every relative dimension `n`. -/
theorem of_subsingleton (S : Type*) [CommRing S] [Algebra R S] [Subsingleton S] :
    IsStandardSyntomicOfRelativeDimension n R S := by
  -- It is the quotient of `R[x₀, …, xₙ]` by the equation `1 = 0`.
  have := quotient_span_singleton_of_map_ne_zero (n := n) (R := R) (g := 1) (by simp)
  have : Subsingleton (MvPolynomial (Fin (n + 1)) R ⧸ Ideal.span {(1 : MvPolynomial _ R)}) :=
    Ideal.Quotient.subsingleton_iff.2 Ideal.span_singleton_one
  exact .of_algEquiv
    (default : (MvPolynomial (Fin (n + 1)) R ⧸ Ideal.span {(1 : MvPolynomial _ R)}) ≃ₐ[R] S)

/-- **The equation `ϖX - q` is syntomic.** Let `ϖ ∈ R` and `q ∈ R[T]` have nonzero image in
`κ(p)[T]` for every prime `p` containing `ϖ`. Then `R[T, X] ⧸ (ϖX - q)` is standard syntomic of
relative dimension one over `R`; here `T` and `X` are the variables `0` and `1` of `R[X₀, X₁]`. -/
theorem quotient_span_C_mul_X_sub_toMvPolynomial {ϖ : R} {q : Polynomial R}
    (hq : ∀ (p : Ideal R) [p.IsPrime], ϖ ∈ p → q.map (algebraMap R p.ResidueField) ≠ 0) :
    IsStandardSyntomicOfRelativeDimension 1 R
      (MvPolynomial (Fin 2) R ⧸ Ideal.span {C ϖ * X 1 - q.toMvPolynomial 0}) := by
  refine quotient_span_singleton_of_map_ne_zero fun p _ hg ↦ ?_
  -- Evaluate at `(T, 0)` and at `(T, 1)` in `κ(p)[T]`: the images of `q` and `ϖ`
  -- in `κ(p)` give `-q = 0` and `ϖ - q = 0`.
  have key (c : p.ResidueField) : Polynomial.C c * Polynomial.C (algebraMap R _ ϖ) =
      q.map (algebraMap R p.ResidueField) := by
    simpa [aeval_map_algebraMap, aeval_toMvPolynomial, sub_eq_zero, mul_comm,
      ← Polynomial.aeval_map_algebraMap p.ResidueField] using
      congrArg (aeval ![Polynomial.X, Polynomial.C c]) hg
  have hq0 : q.map (algebraMap R p.ResidueField) = 0 := by simpa using (key 0).symm
  exact hq p (by simpa [hq0, ← RingHom.mem_ker] using key 1) hq0

/-- `R[T, X] ⧸ (ϖX - q)` is standard syntomic of relative dimension one over `R` for every
`ϖ ∈ R` and every monic `q ∈ R[T]`; here `T` and `X` are the variables `0` and `1` of
`R[X₀, X₁]`. -/
theorem quotient_span_C_mul_X_sub_toMvPolynomial_of_monic {ϖ : R} {q : Polynomial R}
    (hq : q.Monic) :
    IsStandardSyntomicOfRelativeDimension 1 R
      (MvPolynomial (Fin 2) R ⧸ Ideal.span {C ϖ * X 1 - q.toMvPolynomial 0}) :=
  quotient_span_C_mul_X_sub_toMvPolynomial fun _ _ _ ↦ (hq.map _).ne_zero

/-- Adjoining a root of a monic polynomial is standard syntomic of relative dimension zero. -/
theorem adjoinRoot_of_monic {q : Polynomial R} (hq : q.Monic) :
    IsStandardSyntomicOfRelativeDimension 0 R (AdjoinRoot q) := by
  have := quotient_span_singleton_of_map_ne_zero (n := 0) (g := q.toMvPolynomial 0)
    fun p _ h ↦ (hq.map (algebraMap R p.ResidueField)).ne_zero <| by
      simpa [aeval_map_algebraMap, aeval_toMvPolynomial,
        ← Polynomial.aeval_map_algebraMap p.ResidueField] using
        congrArg (aeval fun _ ↦ (Polynomial.X : Polynomial p.ResidueField)) h
  have hq' : uniqueAlgEquiv R (Fin 1) (q.toMvPolynomial 0) = q := by
    simp [← Polynomial.algebraMap_eq, ← aeval_def, aeval_toMvPolynomial]
  exact hq' ▸ .of_algEquiv (quotientSpanAlgEquivAdjoinRoot (q.toMvPolynomial (0 : Fin 1)))

end TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension
