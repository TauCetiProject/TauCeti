/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.MvPowerSeries.Expand
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Basic
import TauCeti.RingTheory.MvPowerSeries.Derivative
import TauCeti.RingTheory.MvPowerSeries.Order
import TauCeti.RingTheory.MvPowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Lubin–Tate series and Lubin–Tate interpolation

Let `O` be a local ring and `π ∈ O`. A *Lubin–Tate series* for `π` and `q`
(`TauCeti.IsLubinTateSeries π q f`) is a power series `f ∈ O⟦X⟧` with zero constant term, linear
coefficient `π`, and reduction `X ^ q` modulo the maximal ideal; the standard example is
`π X + X ^ q` (`TauCeti.isLubinTateSeries_C_mul_X_add_X_pow`). When `O` is a discrete valuation
ring with finite residue field of cardinality `q` and `π` is a uniformizer, these are the series
from which Lubin and Tate build the formal groups of local class field theory.

The basic tool is **Lubin–Tate interpolation** (`TauCeti.exists_lubinTate_interpolation`): for
Lubin–Tate series `f` and `g` for the same `π` and `a₁, …, aₙ ∈ O`, there is a unique series
`H ∈ O⟦X₁, …, Xₙ⟧` with zero constant term and linear part `∑ aᵢ Xᵢ` such that

  `f(H(X₁, …, Xₙ)) = H(g(X₁), …, g(Xₙ))`,

and it is also the only such series with coefficients in the fraction field of `O`. In arity one
this gives the homomorphisms `[a]_(f, g)` between Lubin–Tate formal groups, and in arity two, with
linear part `X + Y` and `f = g`, the Lubin–Tate formal group law itself.

The series is built degree by degree. If `H` solves the equation below degree `r ≥ 2`, then
modifying `H` by a homogeneous `Δ` of degree `r` changes the degree-`r` part of
`f(H) - H(g(X))` by `(π - πʳ) Δ`, because `f` and `g` have linear coefficient `π`. The error is
divisible by `π`: modulo the maximal ideal `f(H) - H(g(X))` reduces to `h ^ q - h(X ^ q)`, where
`h` is the reduction of `H`, and this vanishes since the residue field has `q` elements. As
`π - πʳ` is `π` times a unit, the error can be cancelled. Uniqueness, over any coefficient ring
in which every `π - πʳ` with `r ≥ 2` is regular, is the same computation
(`TauCeti.eq_of_lubinTate_functional_equation`).

The solutions form a calculus (`TauCeti.IsLubinTateInterpolant`). Substituting solutions into a
solution gives a solution, and on linear forms this is matrix multiplication
(`TauCeti.IsLubinTateInterpolant.subst`). By uniqueness, identities between the interpolated
series follow from the corresponding identities of linear forms.

## Main definitions

* `TauCeti.IsLubinTateSeries π q f`: `f` is a Lubin–Tate series for `π` and `q`.
* `TauCeti.IsLubinTatePolynomial π q f`: `f` is a monic polynomial which is a Lubin–Tate series
  for `π` and `q`.
* `TauCeti.IsLubinTateInterpolant f g a H`: `H` solves the interpolation problem for `f`, `g` and
  the linear form `a`.
* `TauCeti.IsLubinTateSeries.interpolant`: the solution of the interpolation problem.

## Main results

* `TauCeti.isLubinTateSeries_C_mul_X_add_X_pow`: `π X + X ^ q` is a Lubin–Tate series when `π` is
  in the maximal ideal and `q ≥ 2`.
* `TauCeti.IsLubinTatePolynomial.map`: mapping coefficients along a local ring homomorphism
  sending `π` to `π′` preserves the Lubin–Tate condition with the same `q`.
* `TauCeti.eq_of_lubinTate_functional_equation`: two solutions of `f(H) = H(g(X))` with the same
  linear part are equal, when `f` and `g` have linear coefficient `π` and every `π - πʳ`, `r ≥ 2`,
  is a left-regular element.
* `TauCeti.exists_lubinTate_interpolation`: **Lubin–Tate interpolation**, existence and uniqueness
  over `O` and over its fraction field.
* `TauCeti.IsLubinTateSeries.exponent_eq`: a Lubin–Tate series determines its exponent `q`.
* `TauCeti.IsLubinTateSeries.map`: mapping coefficients along a local ring homomorphism sending
  `π` to `π′` carries Lubin–Tate series for `π` to Lubin–Tate series for `π′`.
* `TauCeti.IsLubinTateSeries.map_of_irreducible`: for a uniformizer of a DVR, a coefficient map
  carrying one Lubin–Tate series to a Lubin–Tate series carries all of them, without assuming
  that the map is local.
* `TauCeti.IsLubinTateSeries.map_eq_X_pow`: a Lubin–Tate series becomes `X ^ q` along every ring
  homomorphism that kills the maximal ideal.
* `TauCeti.IsLubinTateInterpolant.subst`: substitution of solutions into a solution.
* `TauCeti.IsLubinTateInterpolant.unique`: uniqueness of solutions.

## References

* J. Lubin and J. Tate, *Formal complex multiplication in local fields*, Ann. of Math. 81
  (1965), 380–387, §1, Lemma 1 and the remarks following it.
* J.-P. Serre, *Local class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.),
  *Algebraic Number Theory*, Academic Press (1967), §3.5, Proposition 5.
-/

public section

noncomputable section

open PowerSeries IsLocalRing

namespace TauCeti

section Series

variable {O : Type*} [CommRing O] [IsLocalRing O]

/-- A *Lubin–Tate series* for `π` and `q`: a power series with zero constant coefficient, linear
coefficient `π`, and reduction `X ^ q` modulo the maximal ideal. For a discrete valuation ring with
residue field of cardinality `q` and a uniformizer `π`, these are the series of Lubin and Tate
(LT65, §1, condition (1)). -/
structure IsLubinTateSeries (π : O) (q : ℕ) (f : O⟦X⟧) : Prop where
  /-- A Lubin–Tate series has zero constant coefficient. -/
  constantCoeff_eq_zero : constantCoeff f = 0
  /-- The linear coefficient of a Lubin–Tate series for `π` is `π`. -/
  coeff_one : coeff 1 f = π
  /-- A Lubin–Tate series for `q` reduces to `X ^ q` modulo the maximal ideal. -/
  map_residue : map (residue O) f = X ^ q

/-- The reduction exponent is nonzero since reduction preserves the zero constant term. -/
theorem IsLubinTateSeries.exponent_ne_zero {π : O} {q : ℕ} {f : O⟦X⟧}
    (hf : IsLubinTateSeries π q f) : q ≠ 0 := by
  rintro rfl
  have h := congrArg (coeff 0) hf.map_residue
  simp [coeff_map, coeff_zero_eq_constantCoeff_apply, hf.constantCoeff_eq_zero] at h

/-- A local ring admitting a Lubin–Tate series whose exponent is its residue-field cardinality
has finite residue field. -/
theorem IsLubinTateSeries.finite_residueField {π : O} {f : O⟦X⟧}
    (hf : IsLubinTateSeries π (Nat.card (ResidueField O)) f) : Finite (ResidueField O) :=
  Nat.finite_of_card_ne_zero hf.exponent_ne_zero

/-- A Lubin–Tate series can be substituted into power series. -/
theorem IsLubinTateSeries.hasSubst {π : O} {q : ℕ} {f : O⟦X⟧} (hf : IsLubinTateSeries π q f) :
    HasSubst f :=
  .of_constantCoeff_zero' hf.constantCoeff_eq_zero

/-- `π X + X ^ q` is a Lubin–Tate series for `π` and `q`, when `π` lies in the maximal ideal and
`q ≥ 2`. -/
theorem isLubinTateSeries_C_mul_X_add_X_pow {π : O} (hπ : π ∈ maximalIdeal O) {q : ℕ}
    (hq : 2 ≤ q) : IsLubinTateSeries π q (C π * X + X ^ q) where
  constantCoeff_eq_zero := by simp [zero_pow (by omega : q ≠ 0)]
  coeff_one := by simp [coeff_X_pow]; omega
  map_residue := by simp [(residue_eq_zero_iff π).mpr hπ]

/-- A Lubin–Tate series determines its reduction exponent: `X ^ q` and `X ^ q'` agree over the
residue field only when `q = q'`. -/
theorem IsLubinTateSeries.exponent_eq {π π' : O} {q q' : ℕ} {f : O⟦X⟧}
    (hf : IsLubinTateSeries π q f) (hf' : IsLubinTateSeries π' q' f) : q = q' := by
  simpa [coeff_X_pow] using congrArg (coeff q) (hf'.map_residue.symm.trans hf.map_residue)

/-- Mapping the coefficients of a Lubin–Tate series along a local ring homomorphism `φ` that sends
`π` to `π′` gives a Lubin–Tate series for `π′` with the same exponent `q`. In particular the
condition is transported along ring isomorphisms of local rings. -/
theorem IsLubinTateSeries.map {π : O} {q : ℕ} {f : O⟦X⟧} (hf : IsLubinTateSeries π q f)
    {O' : Type*} [CommRing O'] [IsLocalRing O'] (φ : O →+* O') [IsLocalHom φ] {π' : O'}
    (hπ : φ π = π') : IsLubinTateSeries π' q (f.map φ) where
  constantCoeff_eq_zero := by rw [constantCoeff_map, hf.constantCoeff_eq_zero, map_zero]
  coeff_one := by rw [coeff_map, hf.coeff_one, hπ]
  map_residue := by
    rw [← RingHom.comp_apply, ← PowerSeries.map_comp, ← ResidueField.map_comp_residue,
      PowerSeries.map_comp, RingHom.comp_apply, hf.map_residue, map_pow, map_X]

/-- A Lubin–Tate series with exponent `q` becomes `X ^ q` along every ring homomorphism that kills
the maximal ideal. -/
theorem IsLubinTateSeries.map_eq_X_pow {π : O} {q : ℕ} {f : O⟦X⟧} (hf : IsLubinTateSeries π q f)
    {S : Type*} [CommRing S] {φ : O →+* S} (hφ : maximalIdeal O ≤ RingHom.ker φ) :
    f.map φ = X ^ q := by
  -- The residue map is by definition the quotient map by the maximal ideal, so `φ` factors
  -- through it.
  obtain ⟨ψ, rfl⟩ : ∃ ψ : ResidueField O →+* S, ψ.comp (residue O) = φ :=
    ⟨Ideal.Quotient.lift (maximalIdeal O) φ fun _ h ↦ hφ h, Ideal.Quotient.lift_comp_mk _ _ _⟩
  rw [PowerSeries.map_comp, RingHom.comp_apply, hf.map_residue, map_pow, map_X]

/-- A coefficient map from a DVR that carries one Lubin–Tate series for a uniformizer
to a Lubin–Tate series also carries every series for that uniformizer and residue exponent. -/
theorem IsLubinTateSeries.map_of_irreducible {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {π : R} {f g : PowerSeries R} (hπ : Irreducible π)
    {S : Type*} [CommRing S] [IsLocalRing S] {q q' : ℕ}
    (φ : R →+* S) (hg : IsLubinTateSeries π q g) (hf₀ : IsLubinTateSeries π q f)
    (hf₁ : IsLubinTateSeries (φ π) q' (f.map φ)) :
    IsLubinTateSeries (φ π) q' (g.map φ) := by
  have hres : residue S (φ π) = if 1 = q' then 1 else 0 := by
    simpa only [PowerSeries.coeff_map, hf₁.coeff_one, PowerSeries.coeff_X_pow] using
      congrArg (PowerSeries.coeff 1) hf₁.map_residue
  have hzero : residue S (φ π) = 0 := by
    split at hres
    · have hunit : IsUnit (1 - π) := isUnit_one_sub_self_of_mem_nonunits _ hπ.not_isUnit
      have hne : residue S (φ (1 - π)) ≠ 0 :=
        (residue_ne_zero_iff_isUnit _).2 (hunit.map φ)
      exact (hne (by simp only [map_sub, map_one, hres, sub_self])).elim
    · exact hres
  have hnonunit : ¬ IsUnit (φ π) := fun hu ↦ (residue_ne_zero_iff_isUnit _).2 hu hzero
  have := TauCeti.IsDiscreteValuationRing.isLocalHom_of_not_isUnit_map φ hπ hnonunit
  obtain rfl := (hf₀.map φ rfl).exponent_eq hf₁
  exact hg.map φ rfl

/-- A *Lubin–Tate polynomial* for `π` and `q`: a monic polynomial which, as a power series, is a
Lubin–Tate series for `π` and `q`. Its constant coefficient is `0`, its linear coefficient is
`π`, its reduction modulo the maximal ideal is `X ^ q`, and so its degree is `q`
(LT65, §1, condition (1)). -/
structure IsLubinTatePolynomial (π : O) (q : ℕ) (f : Polynomial O) : Prop where
  /-- A Lubin–Tate polynomial is monic. -/
  monic : f.Monic
  /-- As a power series, a Lubin–Tate polynomial is a Lubin–Tate series. -/
  isLubinTateSeries : IsLubinTateSeries π q (f : O⟦X⟧)

namespace IsLubinTatePolynomial

variable {π : O} {q : ℕ} {f : Polynomial O}

theorem coeff_zero (hf : IsLubinTatePolynomial π q f) : f.coeff 0 = 0 := by
  simpa using hf.isLubinTateSeries.constantCoeff_eq_zero

theorem coeff_one (hf : IsLubinTatePolynomial π q f) : f.coeff 1 = π := by
  simpa using hf.isLubinTateSeries.coeff_one

theorem map_residue (hf : IsLubinTatePolynomial π q f) :
    f.map (residue O) = Polynomial.X ^ q := by
  apply Polynomial.coe_injective
  rw [Polynomial.polynomial_map_coe, hf.isLubinTateSeries.map_residue, Polynomial.coe_pow,
    Polynomial.coe_X]

theorem natDegree_eq (hf : IsLubinTatePolynomial π q f) : f.natDegree = q := by
  rw [← hf.monic.natDegree_map (residue O), hf.map_residue, Polynomial.natDegree_X_pow]

/-- A monic polynomial with zero constant coefficient, linear coefficient `π` and reduction
`X ^ q` is a Lubin–Tate polynomial. -/
theorem of_coeff (hmonic : f.Monic) (h₀ : f.coeff 0 = 0) (h₁ : f.coeff 1 = π)
    (hred : f.map (residue O) = Polynomial.X ^ q) : IsLubinTatePolynomial π q f where
  monic := hmonic
  isLubinTateSeries :=
    ⟨by simpa using h₀, by simpa using h₁, by
      rw [← Polynomial.polynomial_map_coe, hred, Polynomial.coe_pow, Polynomial.coe_X]⟩

/-- Mapping the coefficients of a Lubin–Tate polynomial along a local ring homomorphism `e` that
sends `π` to `π′` preserves the Lubin–Tate condition with the same exponent `q`. -/
theorem map (hf : IsLubinTatePolynomial π q f) {O' : Type*} [CommRing O']
    [IsLocalRing O'] (e : O →+* O') [IsLocalHom e] {π' : O'} (hπ : e π = π') :
    IsLubinTatePolynomial π' q (f.map e) where
  monic := hf.monic.map e
  isLubinTateSeries := by
    rw [Polynomial.polynomial_map_coe]
    exact hf.isLubinTateSeries.map e hπ

end IsLubinTatePolynomial

end Series

section Interpolation

variable {σ R : Type*} [CommRing R]

/-- The defect `f(H) - H(g(X₁), g(X₂), …)` of the Lubin–Tate functional equation. -/
private def defect (f g : R⟦X⟧) (H : MvPowerSeries σ R) : MvPowerSeries σ R :=
  f.subst H - H.subst fun i ↦ g.subst (MvPowerSeries.X i)

variable [Finite σ]

/-- **The variation of the defect.** If `H` and `H'` have zero constant coefficient, then in each
degree `m` at most the order of `H' - H`, the defect changes by `(c - dᵐ)` times the change of `H`,
where `c` and `d` are the linear coefficients of `f` and `g`. -/
private theorem coeff_defect_sub_defect (f : R⟦X⟧) {g : R⟦X⟧} (hg₀ : constantCoeff g = 0)
    {H H' : MvPowerSeries σ R} (hH : MvPowerSeries.constantCoeff H = 0)
    (hH' : MvPowerSeries.constantCoeff H' = 0) {e : σ →₀ ℕ}
    (he : (e.degree : ℕ∞) ≤ (H' - H).order) :
    MvPowerSeries.coeff e (defect f g H' - defect f g H) =
      (coeff 1 f - coeff 1 g ^ e.degree) * MvPowerSeries.coeff e (H' - H) := by
  have hf := MvPowerSeries.coeff_subst_sub_subst_of_degree_le (σ := Unit) f
    (a := fun _ ↦ H') (b := fun _ ↦ H) (fun _ ↦ hH') (fun _ ↦ hH) (fun _ ↦ he) le_rfl
  have hg := MvPowerSeries.coeff_subst_toMvPowerSeries_of_le_order he hg₀
  simp only [toMvPowerSeries_eq_subst] at hg
  rw [MvPowerSeries.subst_sub (PowerSeries.hasSubst_subst_X hg₀), Algebra.algebraMap_self,
    RingHom.id_apply] at hg
  rw [Fintype.sum_unique, coeff_coeToMvPowerSeries, smul_eq_mul, ← subst_def, ← subst_def] at hf
  rw [defect, defect, sub_sub_sub_comm, map_sub, hf, hg, sub_mul]

/-- Modulo the maximal ideal the defect vanishes: there both `f(H)` and `H(g(X))` reduce to the
`q`-th power of the reduction of `H`, the second because the residue field has `q` elements. -/
private theorem map_residue_defect {O : Type*} [CommRing O] [IsLocalRing O]
    [Finite (ResidueField O)] {f g : O⟦X⟧}
    (hf : map (residue O) f = X ^ Nat.card (ResidueField O)) (hg₀ : constantCoeff g = 0)
    (hg : map (residue O) g = X ^ Nat.card (ResidueField O)) {H : MvPowerSeries σ O}
    (hH : MvPowerSeries.constantCoeff H = 0) :
    MvPowerSeries.map (residue O) (defect f g H) = 0 := by
  have := Fintype.ofFinite (ResidueField O)
  rw [Nat.card_eq_fintype_card] at hf hg
  have hHs : HasSubst H := .of_constantCoeff_zero hH
  have hHs' : HasSubst (MvPowerSeries.map (residue O) H) := .of_constantCoeff_zero (by simp [hH])
  have hG (i : σ) : MvPowerSeries.map (residue O) (g.subst (MvPowerSeries.X i)) =
      MvPowerSeries.X i ^ Fintype.card (ResidueField O) := by
    rw [PowerSeries.map_subst (.X i), hg, MvPowerSeries.map_X, subst_pow (.X i), subst_X (.X i)]
  rw [defect, map_sub, PowerSeries.map_subst hHs, hf, subst_pow hHs', subst_X hHs',
    MvPowerSeries.map_subst (PowerSeries.hasSubst_subst_X hg₀)]
  simp_rw [hG]
  rw [← FiniteField.MvPowerSeries.expand_card, MvPowerSeries.expand,
    MvPowerSeries.coe_substAlgHom, sub_self]

/-- **Two solutions with the same linear part are equal.** Let `f` and `g` have linear coefficient
`π`, with `g` of zero constant coefficient, and suppose that `π - πʳ` is left-regular for every
`r ≥ 2`. If `H` and `H'` have zero constant coefficient and the same linear coefficients, and both
satisfy `f(H) = H(g(X₁), g(X₂), …)`, then `H = H'`. -/
theorem eq_of_lubinTate_functional_equation {π : R}
    (hπ : ∀ r, 2 ≤ r → IsLeftRegular (π - π ^ r)) {f g : R⟦X⟧} (hf : coeff 1 f = π)
    (hg₀ : constantCoeff g = 0) (hg : coeff 1 g = π) {H H' : MvPowerSeries σ R}
    (hH₀ : MvPowerSeries.constantCoeff H = 0) (hH'₀ : MvPowerSeries.constantCoeff H' = 0)
    (hlin : ∀ i, MvPowerSeries.coeff (Finsupp.single i 1) H =
      MvPowerSeries.coeff (Finsupp.single i 1) H')
    (hH : f.subst H = H.subst fun i ↦ g.subst (MvPowerSeries.X i))
    (hH' : f.subst H' = H'.subst fun i ↦ g.subst (MvPowerSeries.X i)) : H = H' := by
  have hd : defect f g H' - defect f g H = 0 := by simp [defect, hH, hH']
  -- by induction on `k`, `H` and `H'` agree below degree `k`
  have key (k : ℕ) : ∀ d : σ →₀ ℕ, d.degree < k → MvPowerSeries.coeff d (H' - H) = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro d hdk
      rcases (Nat.lt_succ_iff.mp hdk).lt_or_eq with hlt | rfl
      · exact ih d hlt
      rcases lt_or_ge d.degree 2 with h2 | h2
      · rcases (by omega : d.degree = 0 ∨ d.degree = 1) with h0 | h1
        · rw [(Finsupp.degree_eq_zero_iff d).mp h0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
            map_sub, hH₀, hH'₀, sub_self]
        · obtain ⟨i, rfl⟩ := (Set.ext_iff.mp Finsupp.range_single_one d).mpr h1
          rw [map_sub, hlin, sub_self]
      · have hle : (d.degree : ℕ∞) ≤ (H' - H).order :=
          MvPowerSeries.le_order fun e he ↦ ih e (by exact_mod_cast he)
        have h := coeff_defect_sub_defect f hg₀ hH₀ hH'₀ hle
        rw [hd, map_zero, hf, hg] at h
        exact (hπ _ h2).mul_left_eq_zero_iff.mp h.symm
  ext d
  exact (sub_eq_zero.mp (key _ d d.degree.lt_succ_self)).symm

/-- The linear series `∑ aᵢ Xᵢ` solves the functional equation below degree two, when `f` and
`g` have zero constant coefficient and the same linear coefficient. -/
private theorem exists_two_le_order_defect {f g : R⟦X⟧} (hf₀ : constantCoeff f = 0)
    (hg₀ : constantCoeff g = 0) (hfg : coeff 1 f = coeff 1 g) (a : σ → R) :
    ∃ L : MvPowerSeries σ R, MvPowerSeries.constantCoeff L = 0 ∧
      (∀ i, MvPowerSeries.coeff (Finsupp.single i 1) L = a i) ∧
      2 ≤ (defect f g L).order := by
  classical
  have := Fintype.ofFinite σ
  let L : MvPowerSeries σ R := ∑ i, MvPowerSeries.C (a i) * MvPowerSeries.X i
  have hL₀ : MvPowerSeries.constantCoeff L = 0 := by simp [L]
  refine ⟨L, hL₀, fun i ↦ by simp [L, MvPowerSeries.coeff_X, Finsupp.single_eq_single_iff],
    MvPowerSeries.nat_le_order (n := 2) fun e he ↦ ?_⟩
  -- compare with the zero series, whose defect vanishes
  have hdef0 : defect f g (0 : MvPowerSeries σ R) = 0 := by
    rw [defect, subst_def, ← Pi.zero_def, MvPowerSeries.subst_zero_of_constantCoeff_zero hf₀,
      ← MvPowerSeries.coe_substAlgHom (PowerSeries.hasSubst_subst_X hg₀), map_zero, sub_zero]
  have hle : (e.degree : ℕ∞) ≤ (L - 0).order := by
    rw [sub_zero]
    exact (MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr hL₀).trans'
      (by exact_mod_cast (by omega : e.degree ≤ 1))
  have h := coeff_defect_sub_defect f hg₀ (map_zero _) hL₀ hle
  rw [hdef0, sub_zero, sub_zero, hfg] at h
  rw [h]
  rcases (by omega : e.degree = 0 ∨ e.degree = 1) with h0 | h1
  · rw [(Finsupp.degree_eq_zero_iff e).mp h0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      hL₀, mul_zero]
  · rw [h1, pow_one, sub_self, zero_mul]

/-- **Passage to the limit.** If the stages `S n` have zero constant coefficient and linear part
`a`, solve the functional equation below degree `n + 2`, and agree with the next stage below
degree `n`, then their limit solves the equation. -/
private theorem exists_defect_eq_zero_of_stages {f g : R⟦X⟧} (hg₀ : constantCoeff g = 0)
    {a : σ → R} {S : ℕ → MvPowerSeries σ R} (h₀ : ∀ n, MvPowerSeries.constantCoeff (S n) = 0)
    (h₁ : ∀ n i, MvPowerSeries.coeff (Finsupp.single i 1) (S n) = a i)
    (hd : ∀ n, ((n + 2 : ℕ) : ℕ∞) ≤ (defect f g (S n)).order)
    (hS : ∀ n : ℕ, (n : ℕ∞) ≤ (S (n + 1) - S n).order) :
    ∃ H : MvPowerSeries σ R, MvPowerSeries.constantCoeff H = 0 ∧
      (∀ i, MvPowerSeries.coeff (Finsupp.single i 1) H = a i) ∧ defect f g H = 0 := by
  obtain ⟨H, hH⟩ := MvPowerSeries.exists_forall_le_order_sub hS
  -- `H` agrees with `S (n + 1)` below degree `n + 1`
  have hagree (n : ℕ) {e : σ →₀ ℕ} (he : e.degree ≤ n) :
      MvPowerSeries.coeff e H = MvPowerSeries.coeff e (S (n + 1)) := by
    rw [← sub_eq_zero, ← map_sub]
    exact MvPowerSeries.coeff_of_lt_order ((hH (n + 1)).trans_lt' (by exact_mod_cast by omega))
  have hH₀ : MvPowerSeries.constantCoeff H = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hagree 0 (by simp),
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h₀]
  refine ⟨H, hH₀, fun i ↦ by rw [hagree 1 (by simp), h₁], ?_⟩
  ext e
  have h := coeff_defect_sub_defect f hg₀ (h₀ (e.degree + 1)) hH₀
    ((hH (e.degree + 1)).trans' (by exact_mod_cast e.degree.le_succ))
  rw [map_sub, sub_eq_iff_eq_add, MvPowerSeries.coeff_of_lt_order
    ((hd _).trans_lt' (by exact_mod_cast by omega)), add_zero, map_sub,
    hagree e.degree le_rfl, sub_self, mul_zero] at h
  rw [h, map_zero]

section Existence

variable {O : Type*} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)] {π : O}
  {f g : O⟦X⟧}

/-- One step of the construction: a series `H` solving the functional equation below degree
`n + 2` can be corrected in degree `n + 2` so that it solves it below degree `n + 3`. The
correction is the error divided by `π - π ^ (n + 2)`, which is possible because the error is
divisible by `π` and `π - π ^ (n + 2)` is `π` times a unit. -/
private theorem exists_le_order_defect_add (hπ : maximalIdeal O = Ideal.span {π})
    (hf : IsLubinTateSeries π (Nat.card (ResidueField O)) f)
    (hg : IsLubinTateSeries π (Nat.card (ResidueField O)) g) (n : ℕ) {H : MvPowerSeries σ O}
    (hH : MvPowerSeries.constantCoeff H = 0)
    (hd : ((n + 2 : ℕ) : ℕ∞) ≤ (defect f g H).order) :
    ∃ Δ : MvPowerSeries σ O, ((n + 2 : ℕ) : ℕ∞) ≤ Δ.order ∧
      ((n + 3 : ℕ) : ℕ∞) ≤ (defect f g (H + Δ)).order := by
  have hu := IsLocalRing.isUnit_one_sub_pow_of_mem_maximalIdeal
    (hπ ▸ Ideal.mem_span_singleton_self π) n.add_one_ne_zero
  -- every coefficient of the defect is divisible by `π`
  have hdiv (e : σ →₀ ℕ) : ∃ y, y * π = MvPowerSeries.coeff e (defect f g H) := by
    rw [← Ideal.mem_span_singleton', ← hπ, ← residue_eq_zero_iff, ← MvPowerSeries.coeff_map,
      map_residue_defect hf.map_residue hg.constantCoeff_eq_zero hg.map_residue hH, map_zero]
  choose y hy using hdiv
  -- the correction, homogeneous of degree `n + 2`
  let Δ : MvPowerSeries σ O := fun e ↦ if e.degree = n + 2 then -(y e * ↑hu.unit⁻¹) else 0
  have hΔ (e : σ →₀ ℕ) : MvPowerSeries.coeff e Δ =
      if e.degree = n + 2 then -(y e * ↑hu.unit⁻¹) else 0 :=
    MvPowerSeries.coeff_apply Δ e
  have hΔo : ((n + 2 : ℕ) : ℕ∞) ≤ Δ.order :=
    MvPowerSeries.nat_le_order fun e he ↦ by rw [hΔ, ite_eq_right he.ne]
  refine ⟨Δ, hΔo, MvPowerSeries.nat_le_order fun e he ↦ ?_⟩
  have hΔ₀ := MvPowerSeries.constantCoeff_eq_zero_of_le_order (by simp) hΔo
  have hle : (e.degree : ℕ∞) ≤ (H + Δ - H).order := by
    rw [add_sub_cancel_left]
    exact hΔo.trans' (by exact_mod_cast (by omega : e.degree ≤ n + 2))
  have hv := coeff_defect_sub_defect f hg.constantCoeff_eq_zero hH
    (by rw [map_add, hH, hΔ₀, add_zero]) hle
  rw [map_sub, sub_eq_iff_eq_add, add_sub_cancel_left, hf.coeff_one, hg.coeff_one] at hv
  rw [hv, hΔ]
  rcases (Nat.lt_succ_iff.mp he).lt_or_eq with hlt | heq
  · rw [ite_eq_right hlt.ne, mul_zero, zero_add]
    exact MvPowerSeries.coeff_of_lt_order (hd.trans_lt' (by exact_mod_cast hlt))
  · rw [ite_eq_left heq, heq, ← hy]
    linear_combination (-π * y e) * hu.mul_val_inv

/-- **Existence of the interpolating series** over a local ring whose maximal ideal is generated
by `π` and whose residue field has `q` elements. -/
private theorem exists_defect_eq_zero (hπ : maximalIdeal O = Ideal.span {π})
    (hf : IsLubinTateSeries π (Nat.card (ResidueField O)) f)
    (hg : IsLubinTateSeries π (Nat.card (ResidueField O)) g) (a : σ → O) :
    ∃ H : MvPowerSeries σ O, MvPowerSeries.constantCoeff H = 0 ∧
      (∀ i, MvPowerSeries.coeff (Finsupp.single i 1) H = a i) ∧ defect f g H = 0 := by
  obtain ⟨L, hL₀, hL₁, hL⟩ := exists_two_le_order_defect hf.constantCoeff_eq_zero
    hg.constantCoeff_eq_zero (hf.coeff_one.trans hg.coeff_one.symm) a
  -- the corrections, chosen at every stage
  have step (n : ℕ) (H : MvPowerSeries σ O) : ∃ Δ : MvPowerSeries σ O,
      ((n + 2 : ℕ) : ℕ∞) ≤ Δ.order ∧ (MvPowerSeries.constantCoeff H = 0 →
        ((n + 2 : ℕ) : ℕ∞) ≤ (defect f g H).order →
          ((n + 3 : ℕ) : ℕ∞) ≤ (defect f g (H + Δ)).order) := by
    by_cases h : MvPowerSeries.constantCoeff H = 0 ∧ ((n + 2 : ℕ) : ℕ∞) ≤ (defect f g H).order
    · obtain ⟨Δ, h₁, h₂⟩ := exists_le_order_defect_add hπ hf hg n h.1 h.2
      exact ⟨Δ, h₁, fun _ _ ↦ h₂⟩
    · exact ⟨0, by simp, fun h₁ h₂ ↦ (h ⟨h₁, h₂⟩).elim⟩
  choose Δ hΔ hΔd using step
  obtain ⟨S, hS₀, hS⟩ : ∃ S : ℕ → MvPowerSeries σ O, S 0 = L ∧ ∀ n, S (n + 1) = S n + Δ n (S n) :=
    ⟨fun n ↦ Nat.rec L (fun k Hk ↦ Hk + Δ k Hk) n, rfl, fun _ ↦ rfl⟩
  have hΔ₀ (n : ℕ) (H : MvPowerSeries σ O) : MvPowerSeries.constantCoeff (Δ n H) = 0 :=
    MvPowerSeries.constantCoeff_eq_zero_of_le_order (by simp) (hΔ n H)
  -- the stages keep the linear part and solve the equation in increasing degree
  have hinv (n : ℕ) : MvPowerSeries.constantCoeff (S n) = 0 ∧
      (∀ i, MvPowerSeries.coeff (Finsupp.single i 1) (S n) = a i) ∧
      ((n + 2 : ℕ) : ℕ∞) ≤ (defect f g (S n)).order := by
    induction n with
    | zero => exact hS₀ ▸ ⟨hL₀, hL₁, by simpa using hL⟩
    | succ n ih =>
      refine hS n ▸ ⟨by rw [map_add, ih.1, hΔ₀, add_zero], fun i ↦ ?_, hΔd n _ ih.1 ih.2.2⟩
      rw [map_add, ih.2.1, MvPowerSeries.coeff_of_lt_order ((hΔ n _).trans_lt'
        (by rw [Finsupp.degree_single]; exact_mod_cast (by omega : 1 < n + 2))), add_zero]
  refine exists_defect_eq_zero_of_stages hg.constantCoeff_eq_zero (fun n ↦ (hinv n).1)
    (fun n ↦ (hinv n).2.1) (fun n ↦ (hinv n).2.2) fun n ↦ ?_
  rw [hS, add_sub_cancel_left]
  exact (hΔ n _).trans' (by exact_mod_cast (by omega : n ≤ n + 2))

end Existence

/-- **Lubin–Tate interpolation** (LT65, Lemma 1 and the remarks after it). Let `O` be a discrete
valuation ring with finite residue field of cardinality `q`, `π` a uniformizer, `f` and `g`
Lubin–Tate series for `π` and `q`, and `K` a fraction field of `O`. For every finite family
`(aᵢ)` in `O` there is a unique `H ∈ O⟦Xᵢ⟧` with zero constant term and linear part `∑ aᵢ Xᵢ`
such that `f(H) = H(g(X₁), g(X₂), …)`, and every series over `K` with zero constant term, the same
linear part and the same functional equation for the images of `f` and `g` is the image of `H`.
-/
theorem exists_lubinTate_interpolation {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Finite (ResidueField O)] {π : O} (hπ : Irreducible π)
    {f g : O⟦X⟧} (hf : IsLubinTateSeries π (Nat.card (ResidueField O)) f)
    (hg : IsLubinTateSeries π (Nat.card (ResidueField O)) g)
    (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K] (a : σ → O) :
    ∃ H : MvPowerSeries σ O,
      (MvPowerSeries.constantCoeff H = 0 ∧
        (∀ i, MvPowerSeries.coeff (Finsupp.single i 1) H = a i) ∧
        f.subst H = H.subst fun i ↦ g.subst (MvPowerSeries.X i)) ∧
      (∀ H₁ : MvPowerSeries σ O, MvPowerSeries.constantCoeff H₁ = 0 →
        (∀ i, MvPowerSeries.coeff (Finsupp.single i 1) H₁ = a i) →
        f.subst H₁ = H₁.subst (fun i ↦ g.subst (MvPowerSeries.X i)) → H₁ = H) ∧
      ∀ H' : MvPowerSeries σ K, MvPowerSeries.constantCoeff H' = 0 →
        (∀ i, MvPowerSeries.coeff (Finsupp.single i 1) H' = algebraMap O K (a i)) →
        (f.map (algebraMap O K)).subst H' =
          H'.subst (fun i ↦ (g.map (algebraMap O K)).subst (MvPowerSeries.X i)) →
        H' = MvPowerSeries.map (algebraMap O K) H := by
  have hπm := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
  obtain ⟨H, hH₀, hH₁, hH⟩ := exists_defect_eq_zero hπm hf hg a
  rw [defect, sub_eq_zero] at hH
  have hg₀ := hg.constantCoeff_eq_zero
  -- `π - πʳ = π (1 - πʳ⁻¹)` is a nonzero element of `O` for `r ≥ 2`
  have hne (r : ℕ) (hr : 2 ≤ r) : π - π ^ r ≠ 0 := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
    rw [show π - π ^ (s + 2) = π * (1 - π ^ (s + 1)) by ring]
    exact mul_ne_zero hπ.ne_zero
      (IsLocalRing.isUnit_one_sub_pow_of_mem_maximalIdeal
        (hπm ▸ Ideal.mem_span_singleton_self π) s.add_one_ne_zero).ne_zero
  refine ⟨H, ⟨hH₀, hH₁, hH⟩, fun H₁ h₀ h₁ h ↦ ?_, fun H' h₀ h₁ h ↦ ?_⟩
  · exact eq_of_lubinTate_functional_equation
      (fun r hr ↦ IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (hne r hr))
      hf.coeff_one hg₀ hg.coeff_one h₀ hH₀ (fun i ↦ (h₁ i).trans (hH₁ i).symm) h hH
  -- the image of `H` solves the equation over `K`
  have hHK : (f.map (algebraMap O K)).subst (MvPowerSeries.map (algebraMap O K) H) =
      (MvPowerSeries.map (algebraMap O K) H).subst
        fun i ↦ (g.map (algebraMap O K)).subst (MvPowerSeries.X i) := by
    have hmap := congrArg (MvPowerSeries.map (algebraMap O K)) hH
    rw [PowerSeries.map_subst (.of_constantCoeff_zero hH₀),
      MvPowerSeries.map_subst (PowerSeries.hasSubst_subst_X hg₀)] at hmap
    simpa only [PowerSeries.map_subst (.X _), MvPowerSeries.map_X] using hmap
  refine eq_of_lubinTate_functional_equation (π := algebraMap O K π) (fun r hr ↦ ?_)
    (by rw [coeff_map, hf.coeff_one])
    (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      hg₀, map_zero])
    (by rw [coeff_map, hg.coeff_one]) h₀ (by simp [hH₀]) (fun i ↦ by simp [h₁, hH₁]) h hHK
  rw [← map_pow, ← map_sub]
  exact IsLeftCancelMulZero.mul_left_cancel_of_ne_zero
    ((map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr (hne r hr))

end Interpolation

section Interpolant

variable {O σ τ : Type*} [CommRing O]

/-- A solution `H` of the Lubin–Tate interpolation problem for the series `f` and `g` and the
linear form `a`: `H` has zero constant term and linear part `∑ aᵢ Xᵢ`, and
`f(H) = H(g(X₁), g(X₂), …)`. -/
structure IsLubinTateInterpolant (f g : O⟦X⟧) (a : σ → O) (H : MvPowerSeries σ O) : Prop where
  /-- A solution has zero constant term. -/
  constantCoeff_eq_zero : MvPowerSeries.constantCoeff H = 0
  /-- The linear part of a solution is `∑ aᵢ Xᵢ`. -/
  coeff_single (i : σ) : MvPowerSeries.coeff (Finsupp.single i 1) H = a i
  /-- A solution satisfies `f(H) = H(g(X₁), g(X₂), …)`. -/
  subst_eq : f.subst H = H.subst fun i ↦ g.toMvPowerSeries i

/-- The variable `Xᵢ` solves the interpolation problem for `f` and `f` and the `i`-th coordinate
form. -/
theorem isLubinTateInterpolant_X [DecidableEq σ] {f : O⟦X⟧} (hf : constantCoeff f = 0) (i : σ) :
    IsLubinTateInterpolant f f (fun j ↦ if j = i then 1 else 0) (MvPowerSeries.X i) :=
  ⟨MvPowerSeries.constantCoeff_X i, fun j ↦ MvPowerSeries.coeff_index_single_X i j, by
    rw [MvPowerSeries.subst_X (.toMvPowerSeries hf), toMvPowerSeries_eq_subst]⟩

namespace IsLubinTateInterpolant

/-- Substituting solutions for `g` and `h` into a solution for `f` and `g` gives a solution for
`f` and `h`, whose linear form is the product of the linear forms. -/
theorem subst [Fintype σ] {f g h : O⟦X⟧} (hg : constantCoeff g = 0)
    (hh : constantCoeff h = 0) {a : σ → O} {H : MvPowerSeries σ O}
    (hH : IsLubinTateInterpolant f g a H) {b : σ → τ → O} {G : σ → MvPowerSeries τ O}
    (hG : ∀ i, IsLubinTateInterpolant g h (b i) (G i)) :
    IsLubinTateInterpolant f h (fun j ↦ ∑ i, a i * b i j) (H.subst G) := by
  have hG₀ := fun i ↦ (hG i).constantCoeff_eq_zero
  have hs := MvPowerSeries.hasSubst_of_constantCoeff_zero hG₀
  refine ⟨MvPowerSeries.constantCoeff_subst_eq_zero hs hG₀ hH.constantCoeff_eq_zero,
    fun j ↦ ?_, ?_⟩
  · have hd := congrArg MvPowerSeries.constantCoeff (MvPowerSeries.pderiv_subst hs H j)
    simp only [map_sum, map_mul, MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero hs hG₀,
      Algebra.algebraMap_self_apply, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPowerSeries.coeff_pderiv, zero_add, zero_apply, Nat.cast_zero, mul_one,
      hH.coeff_single, (hG _).coeff_single] at hd
    exact hd
  · rw [← MvPowerSeries.subst_powerSeriesSubst hs
        (.of_constantCoeff_zero hH.constantCoeff_eq_zero), hH.subst_eq,
      MvPowerSeries.subst_comp_subst_apply (.toMvPowerSeries hg) hs,
      MvPowerSeries.subst_comp_subst_apply hs (.toMvPowerSeries hh)]
    congr 1
    funext i
    rw [subst_toMvPowerSeries hs, (hG i).subst_eq]

/-- Substituting two solutions for `f` and `g` into a solution for `f` and `f` with linear form
`X + Y` gives a solution for `f` and `g` whose linear form is the sum. -/
theorem subst_pair {f g : O⟦X⟧} (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    {F : MvPowerSeries (Fin 2) O} (hF : IsLubinTateInterpolant f f (fun _ ↦ 1) F) {a b : τ → O}
    {x y : MvPowerSeries τ O} (hx : IsLubinTateInterpolant f g a x)
    (hy : IsLubinTateInterpolant f g b y) :
    IsLubinTateInterpolant f g (fun j ↦ a j + b j) (F.subst ![x, y]) := by
  have h : ∀ i : Fin 2, IsLubinTateInterpolant f g (![a, b] i) (![x, y] i) :=
    Fin.forall_fin_two.mpr ⟨hx, hy⟩
  simpa [Fin.sum_univ_two] using hF.subst hf hg h

/-- Substituting a solution for `g` and `h` into a one-variable solution for `f` and `g` gives a
solution for `f` and `h`. -/
theorem powerSeries_subst {f g h : O⟦X⟧} (hg : constantCoeff g = 0) (hh : constantCoeff h = 0)
    {a : O} {u : O⟦X⟧} (hu : IsLubinTateInterpolant f g (fun _ : Unit ↦ a) u) {b : τ → O}
    {x : MvPowerSeries τ O} (hx : IsLubinTateInterpolant g h b x) :
    IsLubinTateInterpolant f h (fun j ↦ a * b j) (u.subst x) := by
  simpa [PowerSeries.subst_def] using hu.subst hg hh (fun _ ↦ hx)

end IsLubinTateInterpolant

variable [IsDomain O] [IsDiscreteValuationRing O] {π : O} {f g : O⟦X⟧}

/-- The interpolation problem for two Lubin–Tate series for a uniformizer has exactly one
solution. -/
theorem IsLubinTateSeries.existsUnique_isLubinTateInterpolant [Finite σ]
    (hf : IsLubinTateSeries π (Nat.card (ResidueField O)) f)
    (hg : IsLubinTateSeries π (Nat.card (ResidueField O)) g) (hπ : Irreducible π) (a : σ → O) :
    ∃! H, IsLubinTateInterpolant f g a H := by
  have := hf.finite_residueField
  obtain ⟨H, h, hu, _⟩ := exists_lubinTate_interpolation hπ hf hg (FractionRing O) a
  simp only [← toMvPowerSeries_eq_subst] at h hu
  exact ⟨H, ⟨h.1, h.2.1, h.2.2⟩, fun G hG ↦
    hu G hG.constantCoeff_eq_zero hG.coeff_single hG.subst_eq⟩

/-- The solution of the interpolation problem for two Lubin–Tate series `f` and `g` for a
uniformizer and the linear form `a`. -/
def IsLubinTateSeries.interpolant [Finite σ]
    (hf : IsLubinTateSeries π (Nat.card (ResidueField O)) f)
    (hg : IsLubinTateSeries π (Nat.card (ResidueField O)) g) (hπ : Irreducible π) (a : σ → O) :
    MvPowerSeries σ O :=
  (hf.existsUnique_isLubinTateInterpolant hg hπ a).choose

/-- `TauCeti.IsLubinTateSeries.interpolant` solves the interpolation problem. -/
theorem IsLubinTateSeries.isLubinTateInterpolant_interpolant [Finite σ]
    (hf : IsLubinTateSeries π (Nat.card (ResidueField O)) f)
    (hg : IsLubinTateSeries π (Nat.card (ResidueField O)) g) (hπ : Irreducible π) (a : σ → O) :
    IsLubinTateInterpolant f g a (hf.interpolant hg hπ a) :=
  (hf.existsUnique_isLubinTateInterpolant hg hπ a).choose_spec.1

/-- Two solutions of the interpolation problem for Lubin–Tate series for a uniformizer agree. -/
theorem IsLubinTateInterpolant.unique [Finite σ]
    (hf : IsLubinTateSeries π (Nat.card (ResidueField O)) f)
    (hg : IsLubinTateSeries π (Nat.card (ResidueField O)) g) (hπ : Irreducible π) {a : σ → O}
    {H G : MvPowerSeries σ O} (hH : IsLubinTateInterpolant f g a H)
    (hG : IsLubinTateInterpolant f g a G) : H = G :=
  (hf.existsUnique_isLubinTateInterpolant hg hπ a).unique hH hG

end Interpolant

end TauCeti
