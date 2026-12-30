/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.Smooth.Locus
public import TauCeti.RingTheory.Derivation.Localization
public import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.Localization.AtPrime.Quotient
import TauCeti.RingTheory.Smooth.Regular

/-!
# The Jacobian criterion for hypersurfaces

Let `f ∈ A`, and let `P` be a prime of the hypersurface ring `A ⧸ (f)` lying over a prime `Q` of
`A` at which `A` is regular, i.e. `A_Q` is a regular local ring. If `f` lies outside the square of
the maximal ideal of `A_Q`, it is a regular parameter there, so the local ring `(A ⧸ (f))_P`, which
is `A_Q ⧸ (f)`, is regular. This applies in particular if some derivation `D` of `A` has
`D f ∉ Q`.

It also applies if `A` is smooth over a ring `R` and `ε : A → R` is a retraction whose kernel lies
in `Q`, with `R` regular at `p = P ∩ R`: then `f` is a regular parameter as soon as its value `ε f`
lies outside the square of the maximal ideal of `R_p`, even where the fibre of `A ⧸ (f)` over `p` is
singular.

For `A = k[X, Y]` over a field `k` and the partial derivatives `∂f/∂X` and `∂f/∂Y`, this is the
Jacobian criterion for plane curves: if `f` is irreducible and `f`, `∂f/∂X`, `∂f/∂Y` generate
the unit ideal, so that the affine curve `f = 0` has no singular point over any extension of `k`,
then the local ring of `k[X, Y] ⧸ (f)` at every nonzero prime is a discrete valuation ring and
`k[X, Y] ⧸ (f)` is a Dedekind domain. In particular the coordinate ring of a smooth affine plane
curve is integrally closed in the function field of the curve; this is what identifies it with
the integral closure of `k[x]` when `y` is integral over `k[x]`, the setting in which differents
of the function field over `k(x)` are computed from `∂f/∂Y`.

## Main results

* `Ideal.isRegularLocalRing_localization_of_notMem_sq`: the localization of `A ⧸ (f)` at a prime
  over `Q` is a regular local ring when `A_Q` is regular and `f` is not in the square of its maximal
  ideal.
* `Ideal.isRegularLocalRing_localization_of_derivation_notMem`: the localization of
  `A ⧸ (f)` at a prime over `Q` is a regular local ring when `A_Q` is regular and `D f ∉ Q`.
* `Ideal.isRegularLocalRing_localization_of_algHom_notMem_sq`: the localization of `A ⧸ (f)` at a
  prime `P` through which a section `ε : A → R` passes is a regular local ring when `A` is smooth
  over `R` there, `R` is regular at `p = P ∩ R`, and `ε f` is not in the square of the maximal ideal
  of `R_p`.
* `MvPolynomial.isDedekindDomain_quotient_span_singleton`: the coordinate ring of a smooth
  irreducible affine plane curve over a field is a Dedekind domain.
* `MvPolynomial.isIntegrallyClosed_adjoin_singleton`: if the minimal polynomial of `y` over `k[X]`
  is the equation of a smooth affine plane curve, then `k[X][y]` is integrally closed.

## References

* [Stacks Project, Lemma 10.106.3](https://stacks.math.columbia.edu/tag/00NQ): the quotient of a
  regular local ring by a regular parameter is regular.
* W. Fulton, *Algebraic Curves*, Section 3.2, Theorem 1: a point of a plane curve is simple
  exactly when its local ring is a discrete valuation ring.
-/

public section

open Ideal IsLocalRing

namespace Ideal

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- **Regularity of a hypersurface.** Let `f ∈ A` and let `P` be a prime of `A ⧸ (f)` lying over the
prime `Q` of `A`, with `A_Q` a regular local ring. If `f` does not lie in the square of the maximal
ideal of `A_Q`, then the localization of `A ⧸ (f)` at `P` is a regular local ring. -/
theorem isRegularLocalRing_localization_of_notMem_sq {f : A} (P : Ideal (A ⧸ span {f})) [P.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime (P.comap (Ideal.Quotient.mk (span {f}))))]
    (hf : algebraMap A (Localization.AtPrime (P.comap (Ideal.Quotient.mk (span {f})))) f ∉
      maximalIdeal (Localization.AtPrime (P.comap (Ideal.Quotient.mk (span {f})))) ^ 2) :
    IsRegularLocalRing (Localization.AtPrime P) := by
  set Q := P.comap (Ideal.Quotient.mk (span {f}))
  set B := Localization.AtPrime Q
  -- `f` is a regular parameter of the regular local ring `A_Q`
  have hfm : algebraMap A B f ∈ maximalIdeal B := by
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q]
    simp [Q, Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self f)]
  have := TauCeti.IsRegularLocalRing.quotient_span_singleton hfm hf
  -- `A_Q ⧸ (f)` is the localization of `A ⧸ (f)` at `P`
  have hspan : (span {f}).map (algebraMap A B) = span {algebraMap A B f} := by
    rw [Ideal.map_span, Set.image_singleton]
  have : P.LiesOver Q := ⟨by rw [under_def, Ideal.Quotient.algebraMap_eq]⟩
  exact .of_ringEquiv ((quotEquivOfEq hspan).symm.trans
    (Localization.AtPrime.quotientEquiv _ Q P).toRingEquiv.symm)

/-- **The Jacobian criterion for a hypersurface.** Let `f ∈ A` and let `P` be a prime of
`A ⧸ (f)` lying over the prime `Q` of `A`, with `A_Q` a regular local ring. If some derivation `D`
of `A` maps `f` outside `Q`, then the localization of `A ⧸ (f)` at `P` is a regular local ring. -/
theorem isRegularLocalRing_localization_of_derivation_notMem {f : A}
    (P : Ideal (A ⧸ span {f})) [P.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime (P.comap (Ideal.Quotient.mk (span {f}))))]
    {D : Derivation R A A} (hD : D f ∉ P.comap (Ideal.Quotient.mk _)) :
    IsRegularLocalRing (Localization.AtPrime P) :=
  isRegularLocalRing_localization_of_notMem_sq P (D.algebraMap_notMem_maximalIdeal_sq hD)

/-- **Regularity of a hypersurface along a section.** Let `A` be an `R`-algebra essentially of
finite type with a retraction `ε : A → R`, let `f ∈ A`, and let `P` be a prime of `A ⧸ (f)` whose
preimage in `A` contains the kernel of `ε`, with `A` smooth over `R` at that preimage. If the local
ring of `R` at `p = P ∩ R` is regular and `ε f` does not lie in the square of its maximal ideal,
then the localization of `A ⧸ (f)` at `P` is a regular local ring. -/
theorem isRegularLocalRing_localization_of_algHom_notMem_sq [Algebra.EssFiniteType R A]
    (ε : A →ₐ[R] R) {f : A} (P : Ideal (A ⧸ span {f})) [P.IsPrime]
    [Algebra.IsSmoothAt R (P.comap (Ideal.Quotient.mk (span {f})))]
    [IsRegularLocalRing (Localization.AtPrime (P.under R))]
    (hP : RingHom.ker (ε : A →+* R) ≤ P.comap (Ideal.Quotient.mk (span {f})))
    (hf : algebraMap R (Localization.AtPrime (P.under R)) (ε f) ∉
      maximalIdeal (Localization.AtPrime (P.under R)) ^ 2) :
    IsRegularLocalRing (Localization.AtPrime P) := by
  have hunder : P.under R = (P.comap (Ideal.Quotient.mk (span {f}))).under R := by
    rw [under_def, under_def, comap_comap, ← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_eq]
  -- the prime of `A` below `P` is the preimage of `p` under `ε`
  have hQ : P.comap (Ideal.Quotient.mk (span {f})) = (P.under R).comap (ε : A →+* R) := by
    ext a
    have ha : a - algebraMap R A (ε a) ∈ RingHom.ker (ε : A →+* R) := by simp
    have h := (P.comap (Ideal.Quotient.mk (span {f}))).add_mem_iff_right
      (b := algebraMap R A (ε a)) (hP ha)
    rw [sub_add_cancel] at h
    rw [h, hunder]
    simp only [under_def, mem_comap, RingHom.coe_coe]
  -- `A` is smooth over `R` at this prime, so it is regular there, as `R` is regular at `p`
  have : IsRegularLocalRing (Localization.AtPrime (P.comap (Ideal.Quotient.mk (span {f})))) := by
    let q : PrimeSpectrum A := ⟨P.comap (Ideal.Quotient.mk (span {f})), inferInstance⟩
    have hq : PrimeSpectrum.comap (algebraMap R A) q = ⟨P.under R, inferInstance⟩ :=
      PrimeSpectrum.ext hunder.symm
    exact TauCeti.Excellence.mem_regularLocus.mp
      (TauCeti.Excellence.mem_regularLocus_of_mem_smoothLocus (R := R) (q := q)
        (hq ▸ TauCeti.Excellence.mem_regularLocus.mpr ‹_›) ‹_›)
  -- so `ε` induces a local homomorphism of the local rings, which sends `f` to `ε f`
  let φ := Localization.localRingHom _ _ (ε : A →+* R) hQ
  refine isRegularLocalRing_localization_of_notMem_sq P fun hF ↦ hf ?_
  have h := mem_map_of_mem φ hF
  rw [Ideal.map_pow, Localization.localRingHom_to_map, RingHom.coe_coe] at h
  have : IsLocalHom φ := Localization.isLocalHom_localRingHom ..
  exact pow_right_mono (map_maximalIdeal_le φ) 2 h

end Ideal

namespace MvPolynomial

variable {k : Type*} [Field k]

/-- **The coordinate ring of a smooth affine plane curve is a Dedekind domain.** If
`f ∈ k[X, Y]` is irreducible and `f`, `∂f/∂X`, `∂f/∂Y` generate the unit ideal, that is the curve
`f = 0` has no singular point, then `k[X, Y] ⧸ (f)` is a Dedekind domain. -/
theorem isDedekindDomain_quotient_span_singleton {f : MvPolynomial (Fin 2) k} (hf : Irreducible f)
    (hsm : span {f, pderiv 0 f, pderiv 1 f} = ⊤) :
    IsDedekindDomain (MvPolynomial (Fin 2) k ⧸ span {f}) := by
  have hprime : (span {f}).IsPrime := (span_singleton_prime hf.ne_zero).mpr hf.prime
  -- the curve has dimension at most one, `f` being a nonzerodivisor of the plane `k[X, Y]`
  have hdim : ringKrullDim (MvPolynomial (Fin 2) k ⧸ span {f}) + 1 ≤ 2 := by
    simpa [ringKrullDim_eq_zero_of_field] using
      ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hf.ne_zero)
  refine (isDedekindDomain_iff_isDiscreteValuationRing_atPrime).mpr
    ⟨inferInstance, fun P hP _ ↦ ?_⟩
  -- some partial derivative of `f` does not vanish at `P`
  obtain ⟨i, hi⟩ : ∃ i, pderiv i f ∉ P.comap (Ideal.Quotient.mk (span {f})) := by
    by_contra! h
    refine (Ideal.IsPrime.comap (Ideal.Quotient.mk (span {f})) (hK := ‹_›)).ne_top ?_
    rw [eq_top_iff, ← hsm, span_le, Set.insert_subset_iff, Set.pair_subset_iff]
    exact ⟨by simp [Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self f)], h 0, h 1⟩
  -- so the local ring at `P` is regular, of dimension the height of `P`, which is one
  have := P.isRegularLocalRing_localization_of_derivation_notMem hi
  have hheight : P.height = 1 := by
    have h1 : ((P.height + 1 : ℕ∞) : WithBot ℕ∞) ≤ ((1 + 1 : ℕ∞) : WithBot ℕ∞) := by
      push_cast
      rw [one_add_one_eq_two]
      exact (by gcongr; exact height_le_ringKrullDim_of_isPrime :
        (P.height : WithBot ℕ∞) + 1 ≤ _ + 1).trans hdim
    exact le_antisymm ((ENat.add_le_add_iff_right ENat.one_ne_top).mp (WithBot.coe_le_coe.mp h1))
      (Order.one_le_iff_ne_zero.mpr (height_eq_zero_iff_eq_bot.not.mpr hP))
  rw [TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one,
    IsLocalization.AtPrime.ringKrullDim_eq_height P, hheight]
  rfl

open scoped Polynomial in
/-- **The coordinate ring `k[x][y]` of a smooth affine plane curve is integrally closed.** Let `y`
be integral over `k[X]`, and suppose its minimal polynomial, read as a polynomial `f ∈ k[X, Y]`,
has `f`, `∂f/∂X`, `∂f/∂Y` generating the unit ideal. Then `k[X][y] ≅ k[X, Y] ⧸ (f)` is integrally
closed. -/
theorem isIntegrallyClosed_adjoin_singleton {S : Type*} [CommRing S] [IsDomain S] [Algebra k[X] S]
    [Module.IsTorsionFree k[X] S] {f : MvPolynomial (Fin 2) k} {y : S}
    (hy : IsIntegral k[X] y) (hf : Polynomial.Bivariate.equivMvPolynomial k (minpoly k[X] y) = f)
    (hsm : span {f, pderiv 0 f, pderiv 1 f} = ⊤) :
    IsIntegrallyClosed (Algebra.adjoin k[X] {y}) := by
  let e₁ : Algebra.adjoin k[X] {y} ≃ₐ[k[X]] k[X][X] ⧸ span {minpoly k[X] y} :=
    (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval k[X] y)).trans
      ((Ideal.quotientKerEquivRange (Polynomial.aeval y)).symm.trans
        (Ideal.quotientEquivAlgOfEq k[X] (by exact minpoly.ker_eval hy)))
  let e₂ : k[X][X] ⧸ span {minpoly k[X] y} ≃+* MvPolynomial (Fin 2) k ⧸ span {f} :=
    Ideal.quotientEquiv _ _ (Polynomial.Bivariate.equivMvPolynomial k).toRingEquiv <| by
      rw [Ideal.map_span, Set.image_singleton]
      exact congrArg (fun p ↦ span {p}) hf.symm
  have := isDedekindDomain_quotient_span_singleton
    (hf ▸ (MulEquiv.irreducible_iff (Polynomial.Bivariate.equivMvPolynomial k)).mpr
      (minpoly.irreducible hy)) hsm
  exact .of_equiv (e₁.toRingEquiv.trans e₂).symm

end MvPolynomial
