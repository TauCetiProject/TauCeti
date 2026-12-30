/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.Combinatorics.Young.StandardTableau.Skew.Descent
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Skew
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.PrincipalSpecialization
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Skew.Schur
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic
import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.PrincipalSpecialization
import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.SkewSchur
import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.PrincipalSpecialization
import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.SkewSchur
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Skew.Descent

/-!
# The major index of standard skew tableaux and the principal specializations

For a skew shape `λ/μ` with `n` cells, the values of the skew Schur function `s_(λ/μ)` at finite and
infinite geometric progressions are sums over the standard tableaux `T` of shape `λ/μ`, through the
number `des(T)` of descents and the major index `maj(T)`, the sum of `i + 1` over the descents `i`:

* `s_(λ/μ)(1, q, …, q^(m-1)) = ∑_T q^(maj(T)) [m + n - 1 - des(T), n]_q`, with the Gaussian
  binomial coefficients (`TauCeti.gaussianBinomial`), for every `m`;
* `s_(λ/μ)(1, q, q², …) · (q; q)_n = ∑_T q^(maj(T))`.

Gessel's expansion writes `s_(λ/μ)` as the sum of the fundamental quasisymmetric functions of the
descent sets of the standard tableaux, and gives both formulas with the comajor index
`∑ (n - 1 - i)` in place of the major index: for a single fundamental quasisymmetric function only
the comajor index is right. The descent sets of the standard tableaux of shape `λ/μ` are
equidistributed with their mirror images (`TauCeti.SkewStandardYoungTableau.sum_image_descents`),
and mirroring the descent set exchanges the two indices.

For example, the shape `(2, 1) / (1)` has two standard tableaux, with major indices `0` and `1`, and
`s_((2,1)/(1)) = h₁²` has the value `(1 + q) / ((1 - q) (1 - q²)) = 1 / (1 - q)²`.

## Main results

* `TauCeti.SkewStandardYoungTableau.sum_pow_majorIndex_eq_sum_pow_comajorIndex`: the major and
  comajor indices are equidistributed on the standard tableaux of a skew shape.
* `TauCeti.aeval_pow_skewSchurPoly_eq_sum_majorIndex` and
  `TauCeti.BoundedSkewSSYT.sum_pow_sum_eq_sum_majorIndex`: the finite principal specialization, and
  the same identity for the generating function of the semistandard tableaux in `m` letters by the
  sum of their entries.
* `TauCeti.SymmetricFunction.stablePrincipalSpecialization_skewSchur_mul_qPochhammer`: the stable
  principal specialization.

## References

* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.19, Propositions 7.19.11 and 7.19.12.
* C. Defant (AxiomProver), AxiomMath/EnumerativeCombinatorics, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache 2.0), file
  `EnumerativeCombinatorics/SymmetricFunction/QuasiSymmetric/PrincipalSpecialization.lean`: the
  equidistribution of the two indices and the finite and stable principal specializations are its
  theorems `sum_pow_sytComaj_eq_sum_pow_sytMaj`, `principalSpecializationFin_skewSchurFun` and
  `principalSpecialization_skewSchurFun_mul_bracketFactorial`, deduced there too from Gessel's
  expansion and the mirror images of the descent sets.
-/

public section

open Finset MvPolynomial

namespace TauCeti

variable (inner outer : YoungDiagram)

namespace SkewStandardYoungTableau

/-- **Statistics by comajor index and number of descents are statistics by major index and number of
descents**: over the standard tableaux of a skew shape, `∑_T G(comaj(T), des(T))` is
`∑_T G(maj(T), des(T))`. -/
theorem sum_comajorIndex_card_descents_eq_sum_majorIndex {M : Type*} [AddCommMonoid M]
    (G : ℕ → ℕ → M) :
    ∑ T : SkewStandardYoungTableau inner outer, G T.comajorIndex #T.descents =
      ∑ T : SkewStandardYoungTableau inner outer, G T.majorIndex #T.descents := by
  simp only [comajorIndex_eq_comaj, majorIndex_eq_maj]
  rw [← sum_image_descents inner outer fun D => G (comaj D (outer.card - inner.card)) #D]
  refine sum_congr rfl fun T _ => ?_
  rw [comaj_image_sub T.descents_subset_range, card_image_of_injOn fun i hi j hj hij => ?_]
  have := mem_range.mp (T.descents_subset_range hi)
  have := mem_range.mp (T.descents_subset_range hj)
  omega

/-- **The major and comajor indices are equidistributed** on the standard tableaux of a skew
shape. -/
theorem sum_pow_majorIndex_eq_sum_pow_comajorIndex {A : Type*} [Semiring A] (q : A) :
    ∑ T : SkewStandardYoungTableau inner outer, q ^ T.majorIndex =
      ∑ T : SkewStandardYoungTableau inner outer, q ^ T.comajorIndex :=
  (sum_comajorIndex_card_descents_eq_sum_majorIndex inner outer fun a _ => q ^ a).symm

end SkewStandardYoungTableau

section Finite

variable {A : Type*} [CommSemiring A] (q : A) (m : ℕ)

/-- **The principal specialization of a skew Schur polynomial by the major index**: for a skew shape
`λ/μ` with `n` cells, `s_(λ/μ)(1, q, …, q^(m-1)) = ∑_T q^(maj(T)) [m + n - 1 - des(T), n]_q`, the
sum over the standard tableaux `T` of shape `λ/μ`. The subtractions are those of natural numbers. If
`μ ≤ λ` fails, both sides vanish. -/
theorem aeval_pow_skewSchurPoly_eq_sum_majorIndex {R : Type*} [CommSemiring R] [Algebra R A] :
    aeval (fun i : Fin m => q ^ (i : ℕ)) (skewSchurPoly m R inner outer) =
      ∑ T : SkewStandardYoungTableau inner outer, q ^ T.majorIndex *
        gaussianBinomial q (m + (outer.card - inner.card) - 1 - #T.descents)
          (outer.card - inner.card) := by
  rw [← SkewStandardYoungTableau.sum_comajorIndex_card_descents_eq_sum_majorIndex inner outer
      fun a d => q ^ a *
        gaussianBinomial q (m + (outer.card - inner.card) - 1 - d) (outer.card - inner.card),
    skewSchurPoly_eq_sum_fundamentalQuasisymmetric, map_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [T.descentComposition_eq_ofDescentSet, T.comajorIndex_eq_comaj,
    aeval_pow_fundamentalQuasisymmetric_ofDescentSet q T.descents_subset_range]

/-- **Semistandard skew tableaux by the sum of their entries**: for a skew shape `λ/μ` with `n`
cells, the generating function `∑_S q^(∑_c S(c))` of the semistandard tableaux `S` of shape `λ/μ`
with entries in `{0, …, m - 1}` is `∑_T q^(maj(T)) [m + n - 1 - des(T), n]_q`, the sum over the
standard tableaux `T` of shape `λ/μ`. -/
theorem BoundedSkewSSYT.sum_pow_sum_eq_sum_majorIndex :
    ∑ S : BoundedSkewSSYT m inner outer, q ^ ∑ c ∈ outer.cells \ inner.cells, S.val c.1 c.2 =
      ∑ T : SkewStandardYoungTableau inner outer, q ^ T.majorIndex *
        gaussianBinomial q (m + (outer.card - inner.card) - 1 - #T.descents)
          (outer.card - inner.card) := by
  rw [← aeval_pow_skewSchurPoly (R := ℕ), aeval_pow_skewSchurPoly_eq_sum_majorIndex]

end Finite

/-- **The stable principal specialization of a skew Schur function**: for a skew shape `λ/μ` with
`n` cells, `s_(λ/μ)(1, q, q², …) · (q; q)_n = ∑_T q^(maj(T))`, the sum over the standard tableaux
`T` of shape `λ/μ`. If `μ ≤ λ` fails, both sides vanish. -/
theorem SymmetricFunction.stablePrincipalSpecialization_skewSchur_mul_qPochhammer {R : Type*}
    [CommRing R] :
    stablePrincipalSpecialization R (skewSchur R inner outer) *
        qPochhammer PowerSeries.X PowerSeries.X (outer.card - inner.card) =
      ∑ T : SkewStandardYoungTableau inner outer, PowerSeries.X ^ T.majorIndex := by
  rw [SkewStandardYoungTableau.sum_pow_majorIndex_eq_sum_pow_comajorIndex, qPochhammer_self,
    ← QuasisymmetricFunction.stablePrincipalSpecialization_toQuasisymmetricFunction,
    toQuasisymmetricFunction_skewSchur, map_sum, sum_mul]
  refine sum_congr rfl fun T _ => ?_
  rw [T.descentComposition_eq_ofDescentSet, T.comajorIndex_eq_comaj]
  open QuasisymmetricFunction in
  exact stablePrincipalSpecialization_of_stableFundamentalQuasisymmetric_mul_prod _ _

end TauCeti
