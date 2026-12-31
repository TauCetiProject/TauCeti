/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.FreeMonoid.Content
public import TauCeti.RingTheory.WordSeries.Filtration
public import TauCeti.RingTheory.WordSeries.Polynomial
public import Mathlib.RingTheory.MvPowerSeries.Order
import TauCeti.Order.Filter.TendstoCofinite
import TauCeti.RingTheory.WordSeries.Inverse

/-!
# The abelianization of word series

Letting the letters of a series in noncommuting variables commute gives a formal power series in
commuting variables: the coefficient of the monomial `xⁿ` is the sum of the coefficients of the
words that contain each letter `i` exactly `n i` times. There are finitely many such words over
every alphabet, so no summability condition is needed. Over a commutative semiring `R` this is the
`R`-algebra homomorphism `TauCeti.WordSeries.abelianize : WordSeries ι R →ₐ[R] MvPowerSeries ι R`,
which sends each letter to the variable of the same name.

It preserves constant coefficients (`TauCeti.WordSeries.constantCoeff_abelianize`), and it sends
series without terms of length less than `m` to power series without terms of total degree less
than `m` (`TauCeti.WordSeries.coeff_abelianize_eq_zero_of_mem_filtration`), that is, to power series
of order at least `m` (`TauCeti.WordSeries.le_order_abelianize`).

On noncommutative polynomials it is the homomorphism to commutative polynomials that sends each
generator to the variable of the same name (`FreeAlgebra.abelianize_ofFreeAlgebra`). Over a
commutative ring a word series is a unit exactly when its abelianization is
(`TauCeti.WordSeries.isLocalHom_abelianize`), and the abelianization commutes with inverses
(`TauCeti.WordSeries.abelianize_inverse`).

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999,
  Section 6.5, p. 197.
* A. Salomaa, M. Soittola, *Automata-Theoretic Aspects of Formal Power Series*, Springer, 1978,
  Chapter IV.
* C. Defant, https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa (Apache-2.0). In the namespace
  `EnumerativeCombinatorics.NCPowerSeries`, the construction is adapted from `abelianize` in
  `EnumerativeCombinatorics/Definitions.lean` and from `abelianize_mul`, `abelianize_ofLetter` and
  `abelianizeAlgHom` in `EnumerativeCombinatorics/NoncommutativeSeries/Basic.lean`. The other
  statements adapted from `EnumerativeCombinatorics/NoncommutativeSeries/` are `coeff_abelianize` in
  `Abelianization.lean`, `abelianize_ofWord` in `DiagonalSpecialization.lean` and
  `constantCoeff_abelianize` in `Jacobian.lean`. The formula for polynomials makes
  `exists_abelianize_eq_coe_of_mem_polynomials` in `Abelianization.lean` explicit; there the
  abelianization of a polynomial is shown to be some commutative polynomial.
* The fiber sum along the content follows Mathlib's `MvPowerSeries.rename`.
-/

public section

noncomputable section

open Filter (TendstoCofinite)
open FreeMonoid (content finite_setOfPred_content_eq mem_wordsOfContent wordsOfContent)
open Multiplicative (ofAdd)
open scoped Ring

namespace TauCeti.WordSeries

variable {ι R : Type*}

section Semiring

variable [Semiring R]

/-- The function underlying `TauCeti.WordSeries.abelianize`. -/
private def abelianizeFun (f : WordSeries ι R) : MvPowerSeries ι R :=
  TendstoCofinite.mapDomain (fun w => (content w).toAdd) fun w => coeff w f

private theorem coeff_abelianizeFun (n : ι →₀ ℕ) (f : WordSeries ι R) :
    MvPowerSeries.coeff n (abelianizeFun f) =
      ∑ w ∈ (TendstoCofinite.finite_preimage_singleton
        (fun w : FreeMonoid ι => (content w).toAdd) n).toFinset, coeff w f := by
  rw [MvPowerSeries.coeff_apply, abelianizeFun, TendstoCofinite.mapDomain_apply]

private theorem abelianizeFun_monomial (w : FreeMonoid ι) (r : R) :
    abelianizeFun (monomial w r) = MvPowerSeries.monomial (content w).toAdd r := by
  classical
  ext n
  simp [coeff_abelianizeFun, MvPowerSeries.coeff_monomial, eq_comm (a := n)]

private theorem abelianizeFun_mul (f g : WordSeries ι R) :
    abelianizeFun (f * g) = abelianizeFun f * abelianizeFun g := by
  classical
  ext n
  simp only [MvPowerSeries.coeff_mul, coeff_abelianizeFun, coeff_mul, Finset.sum_mul_sum,
    ← Finset.sum_product', Finset.sum_sigma']
  -- Both sides sum over the pairs of words whose product has content `n`.
  refine Finset.sum_nbij' (fun x => ⟨((content x.2.1).toAdd, (content x.2.2).toAdd), x.2⟩)
    (fun x => ⟨x.2.1 * x.2.2, x.2⟩) ?_ ?_ ?_ ?_ ?_
  all_goals simp +contextual [Sigma.forall, ← toAdd_mul]

end Semiring

section CommSemiring

variable [CommSemiring R]

/-- The abelianization of a word series: its image when the letters are made to commute. The
coefficient at `n : ι →₀ ℕ` is the sum of the coefficients of the finitely many words of
content `n`. -/
def abelianize : WordSeries ι R →ₐ[R] MvPowerSeries ι R :=
  AlgHom.ofLinearMap
    { toFun := abelianizeFun
      -- Both kinds of series are functions with pointwise addition and scalar multiplication, so
      -- linearity is that of the fiber sum.
      map_add' f g := by
        simp only [abelianizeFun, coeff_add]
        exact TendstoCofinite.mapDomain_add _ (coeff · f) (coeff · g)
      map_smul' r f := by
        simp only [abelianizeFun, coeff_smul]
        exact TendstoCofinite.mapDomain_smul _ r (coeff · f) }
    (by
      have h : (1 : WordSeries ι R) = monomial 1 1 := by ext w; simp
      exact (congrArg abelianizeFun h).trans <| (abelianizeFun_monomial 1 1).trans (by simp))
    abelianizeFun_mul

private theorem abelianize_eq_abelianizeFun (f : WordSeries ι R) :
    abelianize f = abelianizeFun f := rfl

/-- The coefficient of `xⁿ` in the abelianization of `f` is the sum of the coefficients of `f` at
the words of content `n`. The sum has finitely many terms, by
`FreeMonoid.finite_setOfPred_content_eq`. -/
theorem coeff_abelianize (n : ι →₀ ℕ) (f : WordSeries ι R) :
    MvPowerSeries.coeff n (abelianize f) =
      ∑ᶠ w ∈ {w : FreeMonoid ι | content w = ofAdd n}, coeff w f := by
  rw [abelianize_eq_abelianizeFun, coeff_abelianizeFun,
    finsum_mem_eq_finite_toFinset_sum _ (finite_setOfPred_content_eq n)]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext w
  simp [← ofAdd.symm_apply_eq]

/-- The coefficient of `xⁿ` in the abelianization of `f`, as a sum over the finite set
`FreeMonoid.wordsOfContent n` of the words of content `n`. -/
@[simp] theorem coeff_abelianize_eq_sum (n : ι →₀ ℕ) (f : WordSeries ι R) :
    MvPowerSeries.coeff n (abelianize f) = ∑ w ∈ wordsOfContent n, coeff w f := by
  simp only [coeff_abelianize, Set.mem_ofPred, ← mem_wordsOfContent, finsum_mem_finset_eq_sum]

/-- The abelianization of the monomial of a word is the monomial of its content. -/
@[simp] theorem abelianize_monomial (w : FreeMonoid ι) (r : R) :
    abelianize (monomial w r) = MvPowerSeries.monomial (content w).toAdd r := by
  rw [abelianize_eq_abelianizeFun, abelianizeFun_monomial]

/-- The abelianization sends each letter to the variable of the same name. -/
@[simp] theorem abelianize_X (i : ι) :
    abelianize (X i : WordSeries ι R) = MvPowerSeries.X i := by
  have h : (X i : WordSeries ι R) = monomial (.of i) 1 := by ext w; simp
  simp [h, MvPowerSeries.X_def]

/-- The abelianization sends each constant series to the constant power series. -/
@[simp] theorem abelianize_C (r : R) :
    abelianize (C r : WordSeries ι R) = MvPowerSeries.C r := by
  rw [← algebraMap_eq_C, AlgHom.commutes, MvPowerSeries.c_eq_algebraMap]

/-- The abelianization preserves constant coefficients. -/
@[simp] theorem constantCoeff_abelianize (f : WordSeries ι R) :
    MvPowerSeries.constantCoeff (abelianize f) = constantCoeff f := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_abelianize, constantCoeff_apply]
  simp

/-- If `f` has no terms of length less than `m`, its abelianization has no terms of total degree
less than `m`. -/
theorem coeff_abelianize_eq_zero_of_mem_filtration {f : WordSeries ι R} {m : ℕ}
    (hf : f ∈ filtration m) {n : ι →₀ ℕ} (hn : n.degree < m) :
    MvPowerSeries.coeff n (abelianize f) = 0 := by
  rw [coeff_abelianize]
  refine finsum_mem_eq_zero_of_forall_eq_zero fun w hw => (mem_filtration f m).1 hf w ?_
  rwa [← FreeMonoid.degree_toAdd_content, Set.mem_ofPred.1 hw, toAdd_ofAdd]

/-- If `f` has no terms of length less than `m`, its abelianization has order at least `m`. -/
theorem le_order_abelianize {f : WordSeries ι R} {m : ℕ} (hf : f ∈ filtration m) :
    m ≤ (abelianize f).order :=
  MvPowerSeries.nat_le_order fun _ hd => coeff_abelianize_eq_zero_of_mem_filtration hf hd

/-- The abelianization of a noncommutative polynomial is its image under the homomorphism to
commutative polynomials that sends each generator to the variable of the same name. -/
@[simp] theorem _root_.FreeAlgebra.abelianize_ofFreeAlgebra (p : FreeAlgebra R ι) :
    abelianize (ofFreeAlgebra R ι p) =
      (FreeAlgebra.lift R (MvPolynomial.X : ι → MvPolynomial ι R) p : MvPowerSeries ι R) := by
  have h : abelianize.comp (ofFreeAlgebra R ι) =
      (MvPolynomial.coeToMvPowerSeries.algHom R).comp (FreeAlgebra.lift R MvPolynomial.X) := by
    ext1
    funext i
    simp
  simpa using DFunLike.congr_fun h p

end CommSemiring

section CommRing

variable [CommRing R]

/-- Over a commutative ring, a word series is a unit if its abelianization is a unit. -/
instance isLocalHom_abelianize : IsLocalHom (abelianize : WordSeries ι R →ₐ[R] _) where
  map_nonunit f hf := isUnit_iff_isUnit_constantCoeff.2 <| by
    simpa using hf.map MvPowerSeries.constantCoeff

/-- The abelianization commutes with inverses. If `f` is not a unit, both sides are `0`. -/
@[simp] theorem abelianize_inverse (f : WordSeries ι R) :
    abelianize f⁻¹ʳ = (abelianize f)⁻¹ʳ :=
  map_ringInverse abelianize f

end CommRing

end TauCeti.WordSeries
