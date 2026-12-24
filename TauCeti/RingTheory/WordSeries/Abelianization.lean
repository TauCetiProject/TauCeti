/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.FreeMonoid.Content
public import TauCeti.RingTheory.WordSeries.Filtration
public import Mathlib.RingTheory.MvPowerSeries.Order
import TauCeti.LinearAlgebra.Finsupp.TendstoCofinite

/-!
# The abelianization of a word series

Letting the letters of a series in noncommuting variables commute gives a power series in commuting
variables: the coefficient of the abelianization at a monomial is the sum of the coefficients at all
the words with that content. The sum is finite over every alphabet, because a content has finitely
many words. Over a commutative semiring `R` this is an algebra homomorphism
`TauCeti.WordSeries.abelianize` from `WordSeries ι R` to `MvPowerSeries ι R`, which sends each
letter to its variable.

## Main definitions

* `TauCeti.WordSeries.abelianize`: the abelianization, as an algebra homomorphism.

## Main results

* `TauCeti.WordSeries.coeff_abelianize`, `TauCeti.WordSeries.coeff_abelianize_eq_finsum`: its
  coefficients.
* `TauCeti.WordSeries.abelianize_monomial`, `TauCeti.WordSeries.abelianize_X`: its values on
  monomials and letters.
* `TauCeti.WordSeries.constantCoeff_abelianize`: it preserves constant coefficients.
* `TauCeti.WordSeries.le_order_abelianize`: it sends the `n`-th step of the degree filtration to
  power series of order at least `n`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999, §6.5,
  p. 197.
* A. Salomaa, M. Soittola, *Automata-Theoretic Aspects of Formal Power Series*, Springer, 1978,
  Chapter IV.
* The abelianization and the proof that it is multiplicative are adapted from the Axiom
  formalization of Stanley's book, https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, by Colin Defant (Apache-2.0):
  `NCPowerSeries.abelianize` in `EnumerativeCombinatorics/Definitions.lean`;
  `NCPowerSeries.abelianize_mul`, `NCPowerSeries.abelianize_ofLetter` and
  `NCPowerSeries.abelianizeAlgHom` in `EnumerativeCombinatorics/NoncommutativeSeries/Basic.lean`;
  `NCPowerSeries.coeff_abelianize` in
  `EnumerativeCombinatorics/NoncommutativeSeries/Abelianization.lean`; and
  `NCPowerSeries.constantCoeff_abelianize` in
  `EnumerativeCombinatorics/NoncommutativeSeries/Jacobian.lean`.
-/

public section

noncomputable section

namespace TauCeti.WordSeries

open Finset FreeMonoid Multiplicative

variable {ι R : Type*}

section Semiring

variable [Semiring R]

/-- The sum of the coefficients of `f * g` over the words of content `n` is the sum, over the pairs
`p` with `p.1 + p.2 = n`, of the products of the corresponding sums for `f` and `g`. -/
private theorem sum_wordsOfContent_mul [DecidableEq ι] (n : ι →₀ ℕ) (f g : WordSeries ι R) :
    ∑ w ∈ wordsOfContent n, coeff w (f * g) =
      ∑ p ∈ antidiagonal n, (∑ u ∈ wordsOfContent p.1, coeff u f) *
        ∑ v ∈ wordsOfContent p.2, coeff v g := by
  simp only [coeff_mul, sum_mul_sum, ← sum_product', sum_sigma']
  refine sum_nbij' (fun x => ⟨((content x.2.1).toAdd, (content x.2.2).toAdd), x.2⟩)
    (fun x => ⟨x.2.1 * x.2.2, x.2⟩) ?_ ?_ ?_ ?_ fun _ _ => rfl
  · simp +contextual [← toAdd_mul, ← map_mul]
  · simp +contextual [← ofAdd_add]
  · simp +contextual
  · simp +contextual

/-- The underlying linear map of `abelianize`: the coefficients are pushed forward along the content
map. -/
private def abelianizeLinearMap : WordSeries ι R →ₗ[R] MvPowerSeries ι R :=
  LinearMap.funLeft R R ofAdd ∘ₗ Filter.TendstoCofinite.lmapDomain R R content ∘ₗ
    LinearMap.pi fun w => { toFun := coeff w, map_add' := coeff_add w, map_smul' := coeff_smul w }

private theorem coeff_abelianizeLinearMap (n : ι →₀ ℕ) (f : WordSeries ι R) :
    MvPowerSeries.coeff n (abelianizeLinearMap f) = ∑ w ∈ wordsOfContent n, coeff w f := by
  -- The left side is by definition the pushforward evaluated at `ofAdd n`, because
  -- `MvPowerSeries ι R` is the type of functions `(ι →₀ ℕ) → R`. `LinearMap.comp_apply` does not
  -- rewrite here: the composite has values in `MvPowerSeries ι R` instead of that function type.
  refine (congrFun (Filter.TendstoCofinite.lmapDomain_apply content (coeff · f)) (ofAdd n)).trans ?_
  rw [Filter.TendstoCofinite.mapDomain_apply]
  exact sum_congr (by ext w; simp) fun _ _ => rfl

end Semiring

variable [CommSemiring R]

/-- The abelianization of a word series, obtained by letting the letters commute: its coefficient at
a monomial is the sum of the coefficients at the words of that content. -/
def abelianize : WordSeries ι R →ₐ[R] MvPowerSeries ι R :=
  AlgHom.ofLinearMap abelianizeLinearMap
    (MvPowerSeries.ext fun n => by
      classical
      simp [coeff_abelianizeLinearMap, MvPowerSeries.coeff_one, ← ofAdd_zero, eq_comm (a := n)])
    (fun f g => MvPowerSeries.ext fun n => by
      classical
      simp [coeff_abelianizeLinearMap, MvPowerSeries.coeff_mul, sum_wordsOfContent_mul])

/-- The coefficient of the abelianization at a monomial is the sum of the coefficients at the words
of that content. -/
@[simp] theorem coeff_abelianize (n : ι →₀ ℕ) (f : WordSeries ι R) :
    MvPowerSeries.coeff n (abelianize f) = ∑ w ∈ wordsOfContent n, coeff w f := by
  simp [abelianize, coeff_abelianizeLinearMap]

/-- The coefficient of the abelianization at a monomial, as a `finsum` over the words of that
content. -/
theorem coeff_abelianize_eq_finsum (n : ι →₀ ℕ) (f : WordSeries ι R) :
    MvPowerSeries.coeff n (abelianize f) =
      ∑ᶠ (w : FreeMonoid ι) (_ : content w = ofAdd n), coeff w f := by
  simp only [coeff_abelianize, ← mem_wordsOfContent, finsum_mem_finset_eq_sum]

/-- The abelianization of a monomial is the monomial of the content of its word. -/
@[simp] theorem abelianize_monomial (w : FreeMonoid ι) (r : R) :
    abelianize (monomial w r) = MvPowerSeries.monomial (content w).toAdd r := by
  classical
  ext n
  obtain ⟨m, hm⟩ := ofAdd.surjective (content w)
  simp [MvPowerSeries.coeff_monomial, ← hm, eq_comm (a := n)]

/-- The abelianization sends each letter to its variable. -/
@[simp] theorem abelianize_X (i : ι) : abelianize (X i : WordSeries ι R) = MvPowerSeries.X i := by
  simpa [MvPowerSeries.X_def] using congrArg abelianize (list_prod_X (R := R) [i])

/-- The abelianization of a constant series is the constant power series with the same value. -/
@[simp] theorem abelianize_C (r : R) : abelianize (C r : WordSeries ι R) = MvPowerSeries.C r := by
  rw [← algebraMap_eq_C, AlgHom.commutes, MvPowerSeries.c_eq_algebraMap]

/-- The abelianization preserves constant coefficients. -/
@[simp] theorem constantCoeff_abelianize (f : WordSeries ι R) :
    MvPowerSeries.constantCoeff (abelianize f) = constantCoeff f := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_abelianize, wordsOfContent_zero,
    sum_singleton, constantCoeff_apply]

/-- The abelianization sends a series vanishing on the words of length less than `n` to a power
series vanishing in total degree less than `n`. -/
theorem le_order_abelianize {f : WordSeries ι R} {n : ℕ} (hf : f ∈ filtration n) :
    n ≤ (abelianize f).order := by
  refine MvPowerSeries.nat_le_order fun d hd => ?_
  rw [coeff_abelianize]
  refine sum_eq_zero fun w hw => (mem_filtration f n).mp hf w ?_
  rwa [← degree_toAdd_content, mem_wordsOfContent.mp hw, toAdd_ofAdd]

end TauCeti.WordSeries
