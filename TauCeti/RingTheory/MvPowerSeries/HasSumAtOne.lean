/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Algebraic.Defs
public import TauCeti.RingTheory.HahnSeries.MvPolynomial
import TauCeti.RingTheory.Algebraic.Specialization
import TauCeti.RingTheory.HahnSeries.NonZeroDivisors
import TauCeti.RingTheory.HahnSeries.Summable
import TauCeti.RingTheory.MvPolynomial.Kronecker

/-!
# Setting the variables of a power series to one

Let `y` be a power series in the variables `σ` whose coefficients are Hahn series over `R`, or lie
in a ring `S` mapped to the Hahn series, such as the rational functions `K(t)` inside `K((t))`. The
value `y(1, 1, …)` is defined when the coefficients of `y` form a summable family of Hahn series,
and it is then the formal sum of the family. This is the relation `MvPowerSeries.HasSumAtOne y z`.

The values at `1` are compatible with sums and products, and they agree with the usual ones on
polynomials. This holds over every semiring `R`. When `R` is commutative, such a series, with its
coefficients read as Hahn series, comes from a unique Hahn series over the polynomial ring
`MvPolynomial σ R`, and its value at `1` is taken coefficientwise there
(`MvPowerSeries.hasSumAtOne_iff_exists_hahnSeries` and
`HahnSeries.toMvPowerSeriesOfMvPolynomial_injective`).

The main theorem says that specialization at `1` preserves algebraicity: if `y` is algebraic over
the polynomials `MvPolynomial σ F` and `y(1, 1, …) = z`, then `z` is algebraic over `F`. For
`S = F = K(t)` and `z ∈ K((t))` this is Stanley's Proposition 6.1.12, for power series. It holds in
every characteristic and for infinitely many variables. The ring `R` need not be commutative: the
images of the coefficients of `y` in the Hahn series are central, and this reduces the theorem to
Hahn series over the center of `R`.

## Main definitions

* `MvPowerSeries.HasSumAtOne y z`: the coefficients of `y` form a summable family of Hahn series
  with sum `z`.

## Main results

* `MvPowerSeries.HasSumAtOne.unique`: there is at most one value at `1`.
* `MvPowerSeries.HasSumAtOne.add`, `MvPowerSeries.HasSumAtOne.smul`,
  `MvPowerSeries.HasSumAtOne.mul`: compatibility with sums, scalars and products.
* `MvPolynomial.hasSumAtOne_coe`: the value at `1` of a polynomial.
* `MvPowerSeries.HasSumAtOne.isAlgebraic`: the value at `1` of a series algebraic over
  `MvPolynomial σ F` is algebraic over `F`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  Proposition 6.1.12, p. 168.
* The definition `MvPowerSeries.HasSumAtOne` follows `EnumerativeCombinatorics.HasEvalOne`, and
  `MvPowerSeries.HasSumAtOne.isAlgebraic` generalizes
  `EnumerativeCombinatorics.isAlgebraic_hsum_of_mvPowerSeries` and the power series case of
  `EnumerativeCombinatorics.isAlgebraic_of_summable_coeff`, in
  [`AxiomMath/EnumerativeCombinatorics`](https://github.com/AxiomMath/EnumerativeCombinatorics) by
  Colin Defant, `EnumerativeCombinatorics/Definitions.lean` and
  `EnumerativeCombinatorics/AlgebraicSeries/EvalOne.lean`, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache 2.0). The proof there sets the variables to `1`
  one at a time; here a Kronecker substitution first reduces to one variable, where the
  cancellation of `X - 1` is the same.
-/

public section

open HahnSeries

namespace MvPowerSeries

variable {Γ R S σ : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]

section Semiring

variable [Semiring R] [CommSemiring S] [Algebra S R⟦Γ⟧]

/-- `HasSumAtOne y z` says that setting all variables of the power series `y` to `1` is defined
and gives the Hahn series `z`: the coefficients of `y`, read in `R⟦Γ⟧`, form a summable family with
formal sum `z`. -/
def HasSumAtOne (y : MvPowerSeries σ S) (z : R⟦Γ⟧) : Prop :=
  ∃ s : SummableFamily Γ R (σ →₀ ℕ), (∀ m, s m = algebraMap S R⟦Γ⟧ (coeff m y)) ∧ s.hsum = z

/-- The defining property of `HasSumAtOne`, in terms of a summable family. -/
theorem hasSumAtOne_iff {y : MvPowerSeries σ S} {z : R⟦Γ⟧} :
    HasSumAtOne y z ↔ ∃ s : SummableFamily Γ R (σ →₀ ℕ),
      (∀ m, s m = algebraMap S R⟦Γ⟧ (coeff m y)) ∧ s.hsum = z :=
  Iff.rfl

/-- A power series has at most one value at `1`. -/
theorem HasSumAtOne.unique {y : MvPowerSeries σ S} {z z' : R⟦Γ⟧} (h : HasSumAtOne y z)
    (h' : HasSumAtOne y z') : z = z' := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := h'
  rw [SummableFamily.ext fun m ↦ (hs m).trans (ht m).symm]

/-- Setting the variables to `1` is additive. -/
theorem HasSumAtOne.add {y y' : MvPowerSeries σ S} {z z' : R⟦Γ⟧} (h : HasSumAtOne y z)
    (h' : HasSumAtOne y' z') : HasSumAtOne (y + y') (z + z') := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := h'
  exact ⟨s + t, fun m ↦ by simp [hs, ht], SummableFamily.hsum_add⟩

/-- Setting the variables to `1` is compatible with scalars. -/
theorem HasSumAtOne.smul {y : MvPowerSeries σ S} {z : R⟦Γ⟧} (r : S) (h : HasSumAtOne y z) :
    HasSumAtOne (r • y) (r • z) := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨algebraMap S R⟦Γ⟧ r • s, fun m ↦ by simp [hs, of_symm_smul_of_eq_mul], by
    rw [SummableFamily.hsum_smul, Algebra.smul_def]⟩

/-- Setting the variables to `1` is multiplicative. In particular the value of a product at `1` is
defined when those of the factors are. The semiring `R⟦Γ⟧` need not be commutative. -/
theorem HasSumAtOne.mul {y y' : MvPowerSeries σ S} {z z' : R⟦Γ⟧} (h : HasSumAtOne y z)
    (h' : HasSumAtOne y' z') : HasSumAtOne (y * y') (z * z') := by
  classical
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := h'
  refine ⟨(s.mul t).mapDomain fun p ↦ p.1 + p.2, fun m ↦ ?_, by
    rw [SummableFamily.hsum_mapDomain, SummableFamily.hsum_mul]⟩
  rw [SummableFamily.mapDomain_apply_eq_sum _ _ fun _ ↦ Finset.HasAntidiagonal.mem_antidiagonal]
  simp [hs, ht, coeff_mul]

/-- The value at `1` of a polynomial, regarded as a power series, is its usual value. -/
theorem _root_.MvPolynomial.hasSumAtOne_coe (p : MvPolynomial σ S) :
    HasSumAtOne (p : MvPowerSeries σ S) (algebraMap S R⟦Γ⟧ (MvPolynomial.eval 1 p)) :=
  ⟨.ofFinsupp (p.coeff.mapRange (algebraMap S R⟦Γ⟧) (map_zero _)), fun m ↦ by simp, by
    rw [SummableFamily.hsum_ofFinsupp, Finsupp.sum_mapRange_index fun _ ↦ rfl]
    simp [MvPolynomial.eval_eq, MvPolynomial.finsupp_support_eq_support, Finsupp.sum]⟩

@[simp]
theorem hasSumAtOne_zero : HasSumAtOne (0 : MvPowerSeries σ S) (0 : R⟦Γ⟧) := by
  simpa using MvPolynomial.hasSumAtOne_coe (R := R) (Γ := Γ) (0 : MvPolynomial σ S)

@[simp]
theorem hasSumAtOne_one : HasSumAtOne (1 : MvPowerSeries σ S) (1 : R⟦Γ⟧) := by
  simpa using MvPolynomial.hasSumAtOne_coe (R := R) (Γ := Γ) (1 : MvPolynomial σ S)

@[simp]
theorem hasSumAtOne_C (r : S) :
    HasSumAtOne (C r : MvPowerSeries σ S) (algebraMap S R⟦Γ⟧ r) := by
  simpa using MvPolynomial.hasSumAtOne_coe (R := R) (Γ := Γ) (MvPolynomial.C r : MvPolynomial σ S)

@[simp]
theorem hasSumAtOne_X (i : σ) : HasSumAtOne (X i : MvPowerSeries σ S) (1 : R⟦Γ⟧) := by
  simpa using MvPolynomial.hasSumAtOne_coe (R := R) (Γ := Γ) (MvPolynomial.X i : MvPolynomial σ S)

end Semiring

section Ring

variable [Ring R] [CommRing S] [Algebra S R⟦Γ⟧] {y y' : MvPowerSeries σ S} {z z' : R⟦Γ⟧}

/-- Setting the variables to `1` commutes with subtraction. -/
theorem HasSumAtOne.sub (h : HasSumAtOne y z) (h' : HasSumAtOne y' z') :
    HasSumAtOne (y - y') (z - z') := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := h'
  exact ⟨s - t, fun m ↦ by simp [hs, ht], SummableFamily.hsum_sub⟩

/-- Setting the variables to `1` commutes with negation. -/
theorem HasSumAtOne.neg (h : HasSumAtOne y z) : HasSumAtOne (-y) (-z) := by
  simpa only [zero_sub] using hasSumAtOne_zero.sub h

end Ring

section CommSemiring

variable [CommSemiring R] [CommSemiring S] [Algebra S R⟦Γ⟧]

/-- The value of `y` at `1` is `z` exactly when `y`, with its coefficients read in `R⟦Γ⟧`, comes
from a Hahn series over `MvPolynomial σ R` whose coefficientwise value at `1` is `z`. -/
theorem hasSumAtOne_iff_exists_hahnSeries {y : MvPowerSeries σ S} {z : R⟦Γ⟧} :
    HasSumAtOne y z ↔ ∃ x : (MvPolynomial σ R)⟦Γ⟧,
      toMvPowerSeriesOfMvPolynomial x = map (algebraMap S R⟦Γ⟧) y ∧
        mapRingHom (MvPolynomial.eval 1) x = z := by
  rw [HasSumAtOne, summableFamilyEquivAddMonoidAlgebra.surjective.exists]
  simp [MvPowerSeries.ext_iff]

end CommSemiring

section CommRing

open scoped Polynomial

variable {F : Type*} [CommRing F] [CommRing R] [Algebra F R⟦Γ⟧]

/-- Setting the variable to `1` in a Hahn series over `R[X]` that is algebraic over `F[X]` gives a
Hahn series algebraic over `F`. -/
private theorem isAlgebraic_mapRingHom_eval_one {x : R[X]⟦Γ⟧} {P : F[X][X]} (hP : P ≠ 0)
    (hPx : P.eval₂ (AddMonoidAlgebra.toHahnSeries (algebraMap F R⟦Γ⟧)) x = 0) :
    IsAlgebraic F (mapRingHom (Polynomial.evalRingHom 1) x) := by
  -- below, `algebraMap F[X] R[X]⟦Γ⟧` is by definition `toHahnSeries (algebraMap F R⟦Γ⟧)`
  let := (AddMonoidAlgebra.toHahnSeries (algebraMap F R⟦Γ⟧) : F[X] →+* R[X]⟦Γ⟧).toAlgebra
  have h1 : (mapRingHom (Polynomial.evalRingHom 1)).comp
        (AddMonoidAlgebra.toHahnSeries (algebraMap F R⟦Γ⟧)) =
      (algebraMap F R⟦Γ⟧).comp (Polynomial.evalRingHom 1) :=
    Polynomial.ringHom_ext (fun r ↦ by ext; simp) (by simp)
  have hx : IsAlgebraic F[X] x := ⟨P, hP, (Polynomial.aeval_def _ _).trans hPx⟩
  refine hx.map_of_algebraMap_eval (a := 1) ?_ _ fun p ↦ congr($h1 p)
  have h2 : algebraMap F[X] R[X]⟦Γ⟧ (Polynomial.X - Polynomial.C 1) =
      single 0 (Polynomial.X - Polynomial.C 1) := by
    simp [RingHom.algebraMap_toAlgebra]
  rw [h2, single_mem_nonZeroDivisors]
  exact (Polynomial.monic_X_sub_C 1).mem_nonZeroDivisors

/-- The case of `HasSumAtOne.isAlgebraic` in which `R` is commutative. -/
private theorem HasSumAtOne.isAlgebraic_of_commRing [CommRing S] [Algebra F S] [Algebra S R⟦Γ⟧]
    [IsScalarTower F S R⟦Γ⟧] {y : MvPowerSeries σ S} {z : R⟦Γ⟧} (h : HasSumAtOne y z)
    (hy : IsAlgebraic (MvPolynomial σ F) y) : IsAlgebraic F z := by
  obtain ⟨x, hx, rfl⟩ := hasSumAtOne_iff_exists_hahnSeries.mp h
  obtain ⟨P, hP, hPy⟩ := hy
  have hPx : P.eval₂ (AddMonoidAlgebra.toHahnSeries (algebraMap F R⟦Γ⟧)) x = 0 := by
    apply toMvPowerSeriesOfMvPolynomial_injective
    have hcomp : toMvPowerSeriesOfMvPolynomial.comp
        (AddMonoidAlgebra.toHahnSeries (algebraMap F R⟦Γ⟧)) =
          (map (algebraMap S R⟦Γ⟧)).comp (algebraMap (MvPolynomial σ F) (MvPowerSeries σ S)) := by
      refine RingHom.ext fun p ↦ ?_
      simp only [RingHom.comp_apply, algebraMap_apply',
        MvPolynomial.toMvPowerSeriesOfMvPolynomial_toHahnSeries,
        IsScalarTower.algebraMap_eq F S R⟦Γ⟧, map_comp]
    rw [Polynomial.hom_eval₂, hcomp, hx, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hPy,
      map_zero, map_zero]
  obtain ⟨e, he⟩ := Finsupp.exists_injOn_weight P.leadingCoeff.support
  let κF : MvPolynomial σ F →ₐ[F] F[X] := MvPolynomial.aeval fun s ↦ Polynomial.X ^ e s
  let κR : MvPolynomial σ R →ₐ[R] R[X] := MvPolynomial.aeval fun s ↦ Polynomial.X ^ e s
  have hκR : (Polynomial.evalRingHom 1).comp κR.toRingHom = MvPolynomial.eval (1 : σ → R) :=
    MvPolynomial.ringHom_ext (by simp [κR]) (by simp [κR])
  rw [← hκR, mapRingHom_comp, RingHom.comp_apply]
  refine isAlgebraic_mapRingHom_eval_one (P := P.map κF.toRingHom) ?_ ?_
  · intro h0
    refine Polynomial.leadingCoeff_ne_zero.mpr hP (MvPolynomial.injOn_aeval_X_pow he ?_ ?_ ?_)
    · exact (MvPolynomial.mem_restrictSupport_iff F).mpr subset_rfl
    · exact zero_mem _
    · simpa [κF] using congr(($h0).coeff P.natDegree)
  · rw [Polynomial.eval₂_map, ← MvPolynomial.mapRingHom_aeval_X_pow_comp_toHahnSeries,
      ← Polynomial.hom_eval₂, hPx, map_zero]

end CommRing

section Center

variable [Ring R] [CommRing S] [Algebra S R⟦Γ⟧]

/-- **Specialization at `1` preserves algebraicity.** Let `y` be a power series over `S` that is
algebraic over the polynomials `MvPolynomial σ F`. If setting all variables to `1` is defined and
gives the Hahn series `z`, then `z` is algebraic over `F`. The coefficient ring `R` need not be
commutative. The case `S = F = K(t)`, `R⟦Γ⟧ = K((t))` is Stanley's Proposition 6.1.12 for power
series. -/
theorem HasSumAtOne.isAlgebraic {F : Type*} [CommRing F] [Algebra F S] [Algebra F R⟦Γ⟧]
    [IsScalarTower F S R⟦Γ⟧] {y : MvPowerSeries σ S} {z : R⟦Γ⟧} (h : HasSumAtOne y z)
    (hy : IsAlgebraic (MvPolynomial σ F) y) : IsAlgebraic F z := by
  obtain ⟨ψ, hψ⟩ := exists_mapRingHom_center_comp_eq (φ := algebraMap S R⟦Γ⟧)
    fun r c ↦ Algebra.commutes r (HahnSeries.C c)
  let ι : (Subring.center R)⟦Γ⟧ →+* R⟦Γ⟧ := mapRingHom (Subring.center R).subtype
  have hι : Function.Injective (Subring.center R).subtype := Subtype.val_injective
  let := ψ.toAlgebra
  let := (ψ.comp (algebraMap F S)).toAlgebra
  have : IsScalarTower F S (Subring.center R)⟦Γ⟧ := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨s, hs, rfl⟩ := h
  have hs' (m : σ →₀ ℕ) : s m = ι (ψ (coeff m y)) := (hs m).trans congr($hψ.symm _)
  let t : SummableFamily Γ (Subring.center R) (σ →₀ ℕ) :=
    { toFun m := ψ (coeff m y)
      isPWO_iUnion_support' := by
        simpa only [hs', ι, support_mapRingHom_of_injective _ hι] using s.isPWO_iUnion_support
      finite_co_support' g := (s.finite_co_support g).subset fun m hm ↦ by simpa [hs', ι] using hm }
  have ht : ι t.hsum = s.hsum := by
    ext g
    simp only [ι, coeff_mapRingHom, SummableFamily.coeff_hsum, hs']
    exact AddMonoidHom.map_finsum_of_injective (Subring.center R).subtype.toAddMonoidHom hι _
  have hz : IsAlgebraic F t.hsum := HasSumAtOne.isAlgebraic_of_commRing ⟨t, fun _ ↦ rfl, rfl⟩ hy
  let ιF : (Subring.center R)⟦Γ⟧ →ₐ[F] R⟦Γ⟧ :=
    { ι with commutes' r := congr($hψ _).trans (IsScalarTower.algebraMap_apply F S R⟦Γ⟧ r).symm }
  exact ht ▸ hz.algHom ιF

end Center

end MvPowerSeries
