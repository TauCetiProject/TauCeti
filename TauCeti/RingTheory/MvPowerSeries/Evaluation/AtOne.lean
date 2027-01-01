/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.HahnSeries.MvPolynomial
import TauCeti.RingTheory.Algebraic.Specialization
import TauCeti.RingTheory.HahnSeries.NonZeroDivisors
import TauCeti.RingTheory.HahnSeries.Summable
import TauCeti.RingTheory.MvPolynomial.Kronecker
import TauCeti.RingTheory.MvPowerSeries.Kronecker

/-!
# Specializing a multivariate power series at one

Let `y` be a power series in the variables `X s`, `s : σ`, whose coefficients lie in a commutative
semiring `S` mapped to the Hahn series `R⟦Γ⟧`, such as the rational functions `K(t)` inside the
Laurent series `K((t))`. The value `y(1, …, 1)` should be the sum of all coefficients of `y`, which
need not make sense. The relation `MvPowerSeries.HasSumAtOne y z` says that the coefficients, read
in `R⟦Γ⟧`, form a summable family of Hahn series, and that its formal sum is `z`. This value is
unique when it exists, and it is additive and multiplicative.

When `R` is commutative, a series with a value at one, with its coefficients read as Hahn series,
comes from a unique Hahn series over the polynomial ring `MvPolynomial σ R`, and its value at one is
taken coefficientwise there (`MvPowerSeries.hasSumAtOne_iff_exists_hahnSeries` and
`HahnSeries.toMvPowerSeriesOfMvPolynomial_injective`).

The main theorem is that specialization at one preserves algebraicity
(`MvPowerSeries.HasSumAtOne.isAlgebraic`): if `y` is algebraic over the polynomials
`MvPolynomial σ F` and `y(1, 1, …) = z`, then `z` is algebraic over `F`. The commutative ring `F`
need not be the coefficient ring `S` of `y`: the coefficients of `y` may lie in `K((t))` while the
relation is over `K(t)`. There may be infinitely many variables. In one variable `X`, a nonzero
relation is divided by the largest power of `X - 1` that divides all its coefficients, and the
result specializes to a nonzero relation for `z` (`IsAlgebraic.map_of_algebraMap_eval`). Several
variables are reduced to one by the Kronecker substitution `X s ↦ X ^ e s`, applied to the
coefficients of the Hahn series over `MvPolynomial σ R`: it keeps the value at one, and for a
suitable choice of the exponents `e s` it does not kill a given nonzero polynomial
(`Finsupp.exists_injOn_weight`). The ring `R` need not be commutative: the images of the
coefficients of `y` in the Hahn series are central, and this reduces the theorem to Hahn series over
the center of `R`.

## Main definitions

* `MvPowerSeries.HasSumAtOne y z`: the value of `y` at `(1, …, 1)` is defined and equal to `z`.

## Main results

* `MvPowerSeries.HasSumAtOne.unique`, `MvPowerSeries.HasSumAtOne.add`,
  `MvPowerSeries.HasSumAtOne.mul`, `MvPowerSeries.HasSumAtOne.pow`: the value at one is unique,
  additive and multiplicative.
* `MvPowerSeries.HasSumAtOne.smul`, `MvPowerSeries.HasSumAtOne.sub`,
  `MvPowerSeries.HasSumAtOne.neg`: compatibility with scalars, subtraction and negation.
* `MvPowerSeries.hasSumAtOne_monomial`, `MvPowerSeries.hasSumAtOne_C`,
  `MvPowerSeries.hasSumAtOne_X`: the values of monomials, constants and variables.
* `MvPowerSeries.HasSumAtOne.subst_X_pow`: the Kronecker substitution `X s ↦ X ^ e s`, with
  positive exponents, keeps the value at one.
* `Polynomial.hasSumAtOne_coe`, `MvPolynomial.hasSumAtOne_coe`: the value at one of a polynomial is
  its evaluation at one.
* `MvPowerSeries.HasSumAtOne.isAlgebraic`: the value at one of an algebraic series is algebraic.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999,
  Proposition 6.1.12, p. 168, over a field. The proof there sets the variables to one one at a
  time; here a single Kronecker substitution reduces to one variable.
* C. Defant, https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa (Apache-2.0). `MvPowerSeries.HasSumAtOne` follows
  `EnumerativeCombinatorics.HasEvalOne` in `EnumerativeCombinatorics/Definitions.lean`, and
  `MvPowerSeries.HasSumAtOne.isAlgebraic` generalizes
  `EnumerativeCombinatorics.isAlgebraic_hsum_of_mvPowerSeries` and the power series case of
  `EnumerativeCombinatorics.isAlgebraic_of_summable_coeff` in
  `EnumerativeCombinatorics/AlgebraicSeries/EvalOne.lean`.
-/

public section

noncomputable section

open HahnSeries

namespace MvPowerSeries

variable {σ Γ R S : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]

section Semiring

variable [Semiring R] [CommSemiring S] [Algebra S R⟦Γ⟧]
variable {y y' : MvPowerSeries σ S} {z z' : R⟦Γ⟧}

/-- `HasSumAtOne y z` says that the value of `y` at `(1, …, 1)` is defined and equal to `z`: the
coefficients of `y`, read in `R⟦Γ⟧`, form a summable family with formal sum `z`. -/
def HasSumAtOne (y : MvPowerSeries σ S) (z : R⟦Γ⟧) : Prop :=
  ∃ s : SummableFamily Γ R (σ →₀ ℕ), (∀ d, s d = algebraMap S R⟦Γ⟧ (coeff d y)) ∧ s.hsum = z

/-- The defining property of `HasSumAtOne`, in terms of a summable family. -/
theorem hasSumAtOne_iff :
    HasSumAtOne y z ↔ ∃ s : SummableFamily Γ R (σ →₀ ℕ),
      (∀ d, s d = algebraMap S R⟦Γ⟧ (coeff d y)) ∧ s.hsum = z :=
  .rfl

namespace HasSumAtOne

/-- A power series has at most one value at one. -/
theorem unique (h : HasSumAtOne y z) (h' : HasSumAtOne y z') : z = z' := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := h'
  rw [SummableFamily.ext fun d => (hs d).trans (ht d).symm]

/-- The value at one is additive. -/
theorem add (h : HasSumAtOne y z) (h' : HasSumAtOne y' z') :
    HasSumAtOne (y + y') (z + z') := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := h'
  exact ⟨s + t, fun d => by simp [hs, ht], SummableFamily.hsum_add⟩

/-- The value at one is compatible with scalars. -/
theorem smul (r : S) (h : HasSumAtOne y z) : HasSumAtOne (r • y) (r • z) := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨algebraMap S R⟦Γ⟧ r • s, fun m => by simp [hs, of_symm_smul_of_eq_mul], by
    rw [SummableFamily.hsum_smul, Algebra.smul_def]⟩

/-- The value at one is multiplicative. -/
theorem mul (h : HasSumAtOne y z) (h' : HasSumAtOne y' z') :
    HasSumAtOne (y * y') (z * z') := by
  classical
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := h'
  -- Sum the products of the members of the two families over the antidiagonals.
  refine ⟨(s.mul t).mapDomain fun p => p.1 + p.2, fun d => ?_, by
    rw [SummableFamily.hsum_mapDomain, SummableFamily.hsum_mul]⟩
  rw [SummableFamily.mapDomain_apply _ fun _ => Finset.HasAntidiagonal.mem_antidiagonal,
    coeff_mul, map_sum]
  simp [hs, ht]

end HasSumAtOne

/-- The value at one of a monomial is its coefficient. -/
theorem hasSumAtOne_monomial (d : σ →₀ ℕ) (c : S) :
    HasSumAtOne (monomial d c) (algebraMap S R⟦Γ⟧ c) := by
  classical
  refine ⟨SummableFamily.single d (algebraMap S R⟦Γ⟧ c), fun d' => ?_,
    SummableFamily.hsum_single _ _⟩
  rw [coeff_monomial]
  split_ifs with h <;> simp [h]

/-- The value at one of a constant series is the constant. -/
theorem hasSumAtOne_C (c : S) : HasSumAtOne (C c : MvPowerSeries σ S) (algebraMap S R⟦Γ⟧ c) := by
  simpa [monomial_zero_eq_C_apply] using hasSumAtOne_monomial (R := R) (Γ := Γ) (0 : σ →₀ ℕ) c

/-- The value at one of a variable is one. -/
theorem hasSumAtOne_X (s : σ) : HasSumAtOne (X s : MvPowerSeries σ S) (1 : R⟦Γ⟧) := by
  simpa [X] using hasSumAtOne_monomial (R := R) (Γ := Γ) (Finsupp.single s 1) (1 : S)

/-- The value at one of the zero series is zero. -/
@[simp] theorem hasSumAtOne_zero : HasSumAtOne (0 : MvPowerSeries σ S) (0 : R⟦Γ⟧) := by
  simpa using hasSumAtOne_C (σ := σ) (R := R) (Γ := Γ) (0 : S)

/-- The value at one of the series `1` is one. -/
@[simp] theorem hasSumAtOne_one : HasSumAtOne (1 : MvPowerSeries σ S) (1 : R⟦Γ⟧) := by
  simpa using hasSumAtOne_C (σ := σ) (R := R) (Γ := Γ) (1 : S)

/-- The value at one is compatible with powers. -/
theorem HasSumAtOne.pow (h : HasSumAtOne y z) (n : ℕ) : HasSumAtOne (y ^ n) (z ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => simpa [pow_succ] using ih.mul h

/-- The value at one of a polynomial in any variables is its evaluation at one. -/
theorem _root_.MvPolynomial.hasSumAtOne_coe (p : MvPolynomial σ S) :
    HasSumAtOne (p : MvPowerSeries σ S) (algebraMap S R⟦Γ⟧ (MvPolynomial.eval 1 p)) :=
  ⟨.ofFinsupp (p.coeff.mapRange (algebraMap S R⟦Γ⟧) (map_zero _)), fun m => by simp, by
    rw [SummableFamily.hsum_ofFinsupp, Finsupp.sum_mapRange_index fun _ => rfl]
    simp [MvPolynomial.eval_eq, MvPolynomial.finsupp_support_eq_support, Finsupp.sum]⟩

end Semiring

section Ring

variable [Ring R] [CommRing S] [Algebra S R⟦Γ⟧] {y y' : MvPowerSeries σ S} {z z' : R⟦Γ⟧}

/-- The value at one is compatible with subtraction. -/
theorem HasSumAtOne.sub (h : HasSumAtOne y z) (h' : HasSumAtOne y' z') :
    HasSumAtOne (y - y') (z - z') := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := h'
  exact ⟨s - t, fun m => by simp [hs, ht], SummableFamily.hsum_sub⟩

/-- The value at one is compatible with negation. -/
theorem HasSumAtOne.neg (h : HasSumAtOne y z) : HasSumAtOne (-y) (-z) := by
  simpa only [zero_sub] using hasSumAtOne_zero.sub h

end Ring

section CommSemiring

variable [CommSemiring R] [CommSemiring S] [Algebra S R⟦Γ⟧]

/-- The value of `y` at one is `z` exactly when `y`, with its coefficients read in `R⟦Γ⟧`, comes
from a Hahn series over `MvPolynomial σ R` whose coefficientwise value at one is `z`. -/
theorem hasSumAtOne_iff_exists_hahnSeries {y : MvPowerSeries σ S} {z : R⟦Γ⟧} :
    HasSumAtOne y z ↔ ∃ x : (MvPolynomial σ R)⟦Γ⟧,
      toMvPowerSeriesOfMvPolynomial x = map (algebraMap S R⟦Γ⟧) y ∧
        mapRingHom (MvPolynomial.eval 1) x = z := by
  rw [HasSumAtOne, summableFamilyEquivAddMonoidAlgebra.surjective.exists]
  simp [MvPowerSeries.ext_iff]

end CommSemiring

section Substitution

variable [Semiring R] [CommRing S] [Algebra S R⟦Γ⟧] [Finite σ] {y : MvPowerSeries σ S}
  {z : R⟦Γ⟧} {e : σ → ℕ}

/-- The Kronecker substitution `X s ↦ X ^ e s`, with positive exponents, from series in finitely
many variables to series in one variable, keeps the value at one. -/
theorem HasSumAtOne.subst_X_pow (he : ∀ s, 0 < e s) (h : HasSumAtOne y z) :
    HasSumAtOne (subst (fun s => (PowerSeries.X : PowerSeries S) ^ e s) y :
      PowerSeries S) z := by
  obtain ⟨s, hs, rfl⟩ := h
  have hf (n : Unit →₀ ℕ) :
      ((fun d : σ →₀ ℕ => Finsupp.single () (Finsupp.weight e d)) ⁻¹' {n}).Finite :=
    (Finsupp.finite_of_nat_weight_eq e (fun s => (he s).ne') (n ())).subset fun d hd => by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hd
      simp [← hd]
  refine ⟨s.mapDomain fun d => Finsupp.single () (Finsupp.weight e d), fun n => ?_,
    s.hsum_mapDomain _⟩
  have ht (d : σ →₀ ℕ) : d ∈ (hf n).toFinset ↔ Finsupp.single () (Finsupp.weight e d) = n := by
    simp
  rw [coeff_subst_powerSeries_X_pow he y ht, map_sum, SummableFamily.mapDomain_apply _ ht]
  simp [hs]

end Substitution

end MvPowerSeries

namespace Polynomial

open MvPowerSeries

variable {Γ R S : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]
  [Semiring R] [CommSemiring S] [Algebra S R⟦Γ⟧]

/-- The value at one of a polynomial in one variable is its evaluation at one. -/
theorem hasSumAtOne_coe (p : Polynomial S) :
    HasSumAtOne (p : PowerSeries S) (algebraMap S R⟦Γ⟧ (p.eval 1)) := by
  induction p using Polynomial.induction_on with
  | C a =>
    simpa [coe_C, PowerSeries.C_apply] using hasSumAtOne_C (σ := Unit) (R := R) (Γ := Γ) a
  | add p q hp hq => simpa using hp.add hq
  | monomial n a h =>
    simpa [pow_succ, ← mul_assoc, PowerSeries.X_apply] using
      h.mul (hasSumAtOne_X (R := R) (Γ := Γ) ())

end Polynomial

namespace MvPowerSeries

variable {σ Γ R S : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]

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
    Polynomial.ringHom_ext (fun r => by ext; simp) (by simp)
  have hx : IsAlgebraic F[X] x := ⟨P, hP, (Polynomial.aeval_def _ _).trans hPx⟩
  refine hx.map_of_algebraMap_eval (a := 1) ?_ _ fun p => by
    rw [RingHom.algebraMap_toAlgebra, ← RingHom.comp_apply, h1, RingHom.comp_apply,
      Polynomial.coe_evalRingHom]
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
      refine RingHom.ext fun p => ?_
      simp only [RingHom.comp_apply, algebraMap_apply',
        MvPolynomial.toMvPowerSeriesOfMvPolynomial_toHahnSeries,
        IsScalarTower.algebraMap_eq F S R⟦Γ⟧, map_comp]
    rw [Polynomial.hom_eval₂, hcomp, hx, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hPy,
      map_zero, map_zero]
  obtain ⟨e, -, he⟩ := Finsupp.exists_injOn_weight P.leadingCoeff.support
  let κF : MvPolynomial σ F →ₐ[F] F[X] := MvPolynomial.aeval fun s => Polynomial.X ^ e s
  let κR : MvPolynomial σ R →ₐ[R] R[X] := MvPolynomial.aeval fun s => Polynomial.X ^ e s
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
    fun r c => Algebra.commutes r (HahnSeries.C c)
  let ι : (Subring.center R)⟦Γ⟧ →+* R⟦Γ⟧ := mapRingHom (Subring.center R).subtype
  have hι : Function.Injective (Subring.center R).subtype := Subring.subtype_injective _
  let := ψ.toAlgebra
  let := ((algebraMap S (Subring.center R)⟦Γ⟧).comp (algebraMap F S)).toAlgebra
  have : IsScalarTower F S (Subring.center R)⟦Γ⟧ :=
    .of_algebraMap_eq' (RingHom.algebraMap_toAlgebra _)
  have hιS (r : S) : ι (algebraMap S (Subring.center R)⟦Γ⟧ r) = algebraMap S R⟦Γ⟧ r := by
    rw [RingHom.algebraMap_toAlgebra, ← RingHom.comp_apply, hψ]
  have hιF (r : F) : ι (algebraMap F (Subring.center R)⟦Γ⟧ r) = algebraMap F R⟦Γ⟧ r := by
    rw [IsScalarTower.algebraMap_apply F S (Subring.center R)⟦Γ⟧, hιS,
      ← IsScalarTower.algebraMap_apply]
  obtain ⟨s, hs, rfl⟩ := h
  have hs' (m : σ →₀ ℕ) : s m = ι (algebraMap S (Subring.center R)⟦Γ⟧ (coeff m y)) :=
    (hs m).trans (hιS _).symm
  let t : SummableFamily Γ (Subring.center R) (σ →₀ ℕ) :=
    { toFun m := algebraMap S (Subring.center R)⟦Γ⟧ (coeff m y)
      isPWO_iUnion_support' := by
        simpa only [hs', ι, support_mapRingHom_of_injective _ hι] using s.isPWO_iUnion_support
      finite_co_support' g :=
        (s.finite_co_support g).subset fun m hm => by simpa [hs', ι] using hm }
  have ht' (m : σ →₀ ℕ) : t m = algebraMap S (Subring.center R)⟦Γ⟧ (coeff m y) :=
    congrFun (SummableFamily.coe_mk ..) m
  have ht : ι t.hsum = s.hsum := by
    ext g
    simp only [ι, coeff_mapRingHom, SummableFamily.coeff_hsum, hs', ht']
    -- `RingHom.toAddMonoidHom` keeps the underlying function
    exact AddMonoidHom.map_finsum_of_injective (Subring.center R).subtype.toAddMonoidHom hι _
  have hz : IsAlgebraic F t.hsum := HasSumAtOne.isAlgebraic_of_commRing ⟨t, ht', rfl⟩ hy
  rw [← ht]
  exact hz.ringHom_of_comp_eq (RingHom.id F) ι Function.injective_id
    (RingHom.ext fun r => by simp only [RingHom.comp_apply, RingHom.coe_coe, RingHom.id_apply, hιF])

end Center

end MvPowerSeries
