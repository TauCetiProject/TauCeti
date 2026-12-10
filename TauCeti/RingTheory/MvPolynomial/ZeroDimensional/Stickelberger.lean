/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.RingTheory.Trace.Defs
public import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.Multiplicity
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import TauCeti.RingTheory.Artinian.Charpoly

/-!
# Stickelberger's formula

Let `K` be an algebraically closed field and `I` an ideal of `MvPolynomial σ K` whose quotient
`A = MvPolynomial σ K ⧸ I` is finite-dimensional over `K`. For a polynomial `f`, multiplication by
the class of `f` is a `K`-linear endomorphism `m_f` of `A`. *Stickelberger's formula* computes its
characteristic polynomial from the points of `I`:

  `charpoly m_f = ∏ (X - f(a)) ^ μ(a)`,

the product over the points `a ∈ zeroLocus K I`, with `μ(a) = MvPolynomial.pointMultiplicity I a`
the multiplicity of `a`. Mathlib's `LinearMap.charpoly` is the monic `det (X - m_f)`; Cox writes
`det (m_f - X)`, which differs from it by the sign `(-1) ^ dim A`. Reading off the next
coefficient gives the trace formula `trace m_f = ∑ μ(a) • f(a)`.

The ring `A` is Artinian, and each of its prime ideals `P` is the maximal ideal of a point `a`
(`Ideal.exists_mem_zeroLocus_comap_eq_vanishingIdeal`), so `f` is congruent to `f(a)` modulo `P`
(`MvPolynomial.mk_sub_algebraMap_eval_mem`). The characteristic polynomial of `m_f` is then
`∏ P, (X - f(a)) ^ dim A_P` and its trace `∑ P, dim A_P • f(a)`, with `A_P` the localization
of `A` at `P` (`IsArtinianRing.charpoly_lmul_eq_prod_of_sub_mem`,
`IsArtinianRing.trace_eq_sum_of_sub_mem`), and
`dim A_P = μ(a)` (`MvPolynomial.pointMultiplicity_eq_finrank_localization`). The primes of `A`
correspond bijectively to the points of `I`
(`MvPolynomial.bijOn_zeroLocus_of_comap_eq_vanishingIdeal`).

## Main results

* `MvPolynomial.charpoly_lmul_eq_finprod`: Stickelberger's formula.
* `MvPolynomial.trace_mk_eq_finsum`: the trace of the class of `f` is `∑ μ(a) • f(a)` over the
  points `a` of `I`.

## References

* D. A. Cox, *Stickelberger and the Eigenvalue Theorem*, arXiv:2007.12573, Theorem 1.2 and
  formula (1.2), p. 1, and the trace formula (1.3), p. 2.
* B. Sturmfels, *Solving Systems of Polynomial Equations*, CBMS Regional Conference Series in
  Mathematics 97, AMS, 2002, Proposition 2.5 (the local ring at a point).
-/

public section

namespace MvPolynomial

variable {σ K : Type*} [Field K]

/-- **Stickelberger's formula.** Over an algebraically closed field `K`, when
`MvPolynomial σ K ⧸ I` is finite-dimensional, the characteristic polynomial of multiplication by
the class of `f` is the product of `(X - f(a)) ^ μ(a)` over the points `a` of `I`, where `μ(a)` is
the multiplicity `MvPolynomial.pointMultiplicity I a`. -/
theorem charpoly_lmul_eq_finprod [IsAlgClosed K] (I : Ideal (MvPolynomial σ K))
    [Module.Finite K (MvPolynomial σ K ⧸ I)] (f : MvPolynomial σ K) :
    (Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).charpoly =
      ∏ᶠ a ∈ zeroLocus K I,
        (Polynomial.X - Polynomial.C (eval a f)) ^ pointMultiplicity I a := by
  have : IsArtinianRing (MvPolynomial σ K ⧸ I) := IsArtinianRing.of_finite K _
  have : Fintype (PrimeSpectrum (MvPolynomial σ K ⧸ I)) := Fintype.ofFinite _
  choose a _ ha using fun P : PrimeSpectrum (MvPolynomial σ K ⧸ I) ↦
    Ideal.exists_mem_zeroLocus_comap_eq_vanishingIdeal P.asIdeal
  rw [IsArtinianRing.charpoly_lmul_eq_prod_of_sub_mem _ _
    fun P ↦ mk_sub_algebraMap_eval_mem (ha P) f, ← finprod_eq_prod_of_fintype, ← finprod_mem_univ]
  exact finprod_mem_eq_of_bijOn a (bijOn_zeroLocus_of_comap_eq_vanishingIdeal ha)
    fun P _ ↦ by rw [pointMultiplicity_eq_finrank_localization P.asIdeal (ha P)]

/-- **Stickelberger's trace formula.** Over an algebraically closed field `K`, when
`MvPolynomial σ K ⧸ I` is finite-dimensional, the trace of the class of `f` is the sum of
`μ(a) • f(a)` over the points `a` of `I`, where `μ(a)` is the multiplicity
`MvPolynomial.pointMultiplicity I a`. -/
theorem trace_mk_eq_finsum [IsAlgClosed K] (I : Ideal (MvPolynomial σ K))
    [Module.Finite K (MvPolynomial σ K ⧸ I)] (f : MvPolynomial σ K) :
    Algebra.trace K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f) =
      ∑ᶠ a ∈ zeroLocus K I, pointMultiplicity I a • eval a f := by
  have : IsArtinianRing (MvPolynomial σ K ⧸ I) := IsArtinianRing.of_finite K _
  have : Fintype (PrimeSpectrum (MvPolynomial σ K ⧸ I)) := Fintype.ofFinite _
  choose a _ ha using fun P : PrimeSpectrum (MvPolynomial σ K ⧸ I) ↦
    Ideal.exists_mem_zeroLocus_comap_eq_vanishingIdeal P.asIdeal
  rw [IsArtinianRing.trace_eq_sum_of_sub_mem _ _ fun P ↦ mk_sub_algebraMap_eval_mem (ha P) f,
    ← finsum_eq_sum_of_fintype, ← finsum_mem_univ]
  exact finsum_mem_eq_of_bijOn a (bijOn_zeroLocus_of_comap_eq_vanishingIdeal ha)
    fun P _ ↦ by rw [pointMultiplicity_eq_finrank_localization P.asIdeal (ha P)]

end MvPolynomial
