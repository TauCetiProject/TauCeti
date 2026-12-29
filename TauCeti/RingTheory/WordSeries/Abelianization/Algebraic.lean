/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WordSeries.Abelianization.Basic
public import TauCeti.RingTheory.WordSeries.Algebraic
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.MvPowerSeries.Inverse
import TauCeti.RingTheory.Algebraic.Jacobian

/-!
# The abelianization of an algebraic series

Letting the letters commute turns an algebraic series in noncommuting letters into an algebraic
power series: over an integral domain `R`, the abelianization of an algebraic word series is
algebraic over the ring of polynomials in the letters
(`TauCeti.WordSeries.IsAlgebraicSeries.isAlgebraic_abelianize`). The alphabet may be infinite. By
Mathlib's `isAlgebraic_algebraMap_iff` and `IsFractionRing.isAlgebraic_iff` one may equivalently say
that the image of the abelianization in the field of fractions of the power series is algebraic over
the field of rational functions in the letters.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999,
  Theorem 6.6.10.
* A. Salomaa, M. Soittola, *Automata-Theoretic Aspects of Formal Power Series*, Springer, 1978,
  Chapter IV.
* The proof is adapted from `abelianize_substNC`, `constantCoeff_det_jacobian_eq_one` and
  `isAlgebraic_abelianize` in `EnumerativeCombinatorics/NoncommutativeSeries/Jacobian.lean` of the
  Axiom formalization of Stanley's book, https://github.com/AxiomMath/EnumerativeCombinatorics,
  commit 21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, by Colin Defant (Apache-2.0).
-/

public section

noncomputable section

namespace TauCeti.WordSeries

open MvPolynomial (aeval pderiv)

variable {ι κ R : Type*}

section CommSemiring

variable [CommSemiring R]

/-- A noncommutative polynomial in the letters `xᵢ = Sum.inl i` and the unknowns `zⱼ = Sum.inr j`,
read as a commutative polynomial in the unknowns whose coefficients are polynomials in the
letters. -/
private def toCommPolynomial : FreeAlgebra R (ι ⊕ κ) →ₐ[R] MvPolynomial κ (MvPolynomial ι R) :=
  FreeAlgebra.lift R (Sum.elim (fun i => .C (.X i)) .X)

/-- Substituting series for the unknowns commutes with abelianization. -/
private theorem aeval_toCommPolynomial (r : κ → WordSeries ι R) (q : FreeAlgebra R (ι ⊕ κ)) :
    aeval (fun k => abelianize (r k)) (toCommPolynomial q) = abelianize (substSystem r q) := by
  have h : ((aeval (R := MvPolynomial ι R) fun k => abelianize (r k)).restrictScalars R).comp
      toCommPolynomial = abelianize.comp (substSystem r) := by
    ext1
    funext a
    cases a <;> simp [toCommPolynomial, MvPowerSeries.algebraMap_apply']
  exact DFunLike.congr_fun h q

/-- At series without constant terms, the constant term of the partial derivative in `zⱼ` is the
coefficient of `zⱼ`. -/
private theorem constantCoeff_aeval_pderiv_toCommPolynomial {r : κ → WordSeries ι R}
    (hr : ∀ k, constantCoeff (r k) = 0) (j : κ) (q : FreeAlgebra R (ι ⊕ κ)) :
    MvPowerSeries.constantCoeff
        (aeval (fun k => abelianize (r k)) (pderiv j (toCommPolynomial q))) =
      (affinePart q).snd j := by
  classical
  have hfst (a : FreeAlgebra R (ι ⊕ κ)) : MvPowerSeries.constantCoeff
      (aeval (fun k => abelianize (r k)) (toCommPolynomial a)) = (affinePart a).fst := by
    rw [aeval_toCommPolynomial, constantCoeff_abelianize, constantCoeff_substSystem hr,
      fst_affinePart]
  -- The components of `affinePart` are not rewritten to coordinates in the word basis, since the
  -- induction uses that `affinePart` is an algebra homomorphism.
  induction q using FreeAlgebra.induction with
  | grade0 c =>
    simp [-snd_affinePart_apply, MvPolynomial.algebraMap_apply, TrivSqZeroExt.algebraMap_eq_inl]
  | grade1 a =>
    rcases a with i | k
    · simp [-snd_affinePart_apply, toCommPolynomial]
    · rcases eq_or_ne k j with rfl | hk
      · simp [-snd_affinePart_apply, toCommPolynomial]
      · simp [-snd_affinePart_apply, toCommPolynomial, hk]
  | mul a b ha hb => simp [-snd_affinePart_apply, -fst_affinePart, ha, hb, hfst]
  | add a b ha hb => simp [-snd_affinePart_apply, ha, hb]

end CommSemiring

section CommRing

variable [CommRing R] {p : κ → FreeAlgebra R (ι ⊕ κ)} {r : κ → WordSeries ι R}

/-- For a proper system, the Jacobian determinant of the equations `zₖ - pₖ(x, z) = 0` at series
without constant terms has constant term `1`. -/
private theorem IsProperSystem.constantCoeff_aeval_jacobian_eq_one [Fintype κ] [DecidableEq κ]
    (hp : IsProperSystem p) (hr : ∀ k, constantCoeff (r k) = 0) :
    MvPowerSeries.constantCoeff (aeval (fun k => abelianize (r k))
      (jacobian fun k => .X k - toCommPolynomial (p k))) = 1 := by
  rw [aeval_jacobian, RingHom.map_det, ← Matrix.det_one (n := κ)]
  congr 1
  ext i j
  have hz := constantCoeff_aeval_pderiv_toCommPolynomial hr j (p i)
  rw [snd_affinePart_apply, hp.repr_of_inr] at hz
  rcases eq_or_ne i j with rfl | hij
  · simp [hz]
  · simp [hz, hij]

variable [IsDomain R]

/-- The abelianizations of the components of the solution of a finite proper system are
algebraic. -/
private theorem IsSolution.isAlgebraic_abelianize [Finite κ] (hr : IsSolution p r)
    (hp : IsProperSystem p) (k : κ) : IsAlgebraic (MvPolynomial ι R) (abelianize (r k)) := by
  classical
  have := Fintype.ofFinite κ
  -- When letters and unknowns commute, the abelianized solution is a common zero of the polynomials
  -- `zₖ - pₖ(x, z)` in the unknowns, and the Jacobian criterion applies.
  refine isAlgebraic_of_aeval_jacobian_mem_nonZeroDivisors (x := fun k => abelianize (r k))
    (p := fun k => .X k - toCommPolynomial (p k)) (fun k => ?_) (IsUnit.mem_nonZeroDivisors ?_) k
  · rw [map_sub, MvPolynomial.aeval_X, aeval_toCommPolynomial, ← hr.eq_substSystem, sub_self]
  · rw [MvPowerSeries.isUnit_iff_constantCoeff,
      hp.constantCoeff_aeval_jacobian_eq_one hr.constantCoeff_eq_zero]
    exact isUnit_one

/-- **The abelianization of an algebraic series is algebraic**: over an integral domain `R`, the
commutative image of an algebraic series in noncommuting letters `ι` is a power series algebraic
over the polynomial ring `MvPolynomial ι R`. -/
theorem IsAlgebraicSeries.isAlgebraic_abelianize {f : WordSeries ι R} (hf : IsAlgebraicSeries f) :
    IsAlgebraic (MvPolynomial ι R) (abelianize f) := by
  obtain ⟨κ, _, p, r, k, hp, hr, hf⟩ := isAlgebraicSeries_def.1 hf
  rw [← hf, map_add, ← algebraMap_eq_C, AlgHom.commutes,
    IsScalarTower.algebraMap_apply R (MvPolynomial ι R)]
  exact (isAlgebraic_algebraMap _).add (hr.isAlgebraic_abelianize hp k)

end CommRing

end TauCeti.WordSeries
