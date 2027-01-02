/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.MvPowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.AdicCompletion.CompleteFiltration
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Basic
import TauCeti.RingTheory.LocalRing.ResidueField.Map
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import TauCeti.RingTheory.MvPowerSeries.Cotangent
import TauCeti.RingTheory.MvPowerSeries.Equiv
import TauCeti.RingTheory.MvPowerSeries.InverseFunction
import TauCeti.RingTheory.MvPowerSeries.Order
import TauCeti.RingTheory.MvPowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Dvd

/-!
# Lubin–Tate series and Lubin–Tate interpolation

Let `O` be a local ring and `π ∈ O`. A *Lubin–Tate series* for `π` and `q`
(`TauCeti.IsLubinTateSeries π q f`) is a power series `f ∈ O⟦X⟧` with zero constant term, linear
coefficient `π`, and reduction `X ^ q` modulo the maximal ideal; the standard example is
`π X + X ^ q` (`TauCeti.isLubinTateSeries_C_mul_X_add_X_pow`). When `O` is a discrete valuation
ring with finite residue field of cardinality `q` and `π` is a uniformizer, these are the series
from which Lubin and Tate build the formal groups of local class field theory.

The basic tool is **Lubin–Tate interpolation** (`TauCeti.exists_lubinTate_interpolation`): for such
`O`, `q` and `π`, Lubin–Tate series `f` and `g` for `π` and `q`, and `a₁, …, aₙ ∈ O`, there is a
unique series `H ∈ O⟦X₁, …, Xₙ⟧` with zero constant term and linear part `∑ aᵢ Xᵢ` such that

  `f(H(X₁, …, Xₙ)) = H(g(X₁), …, g(Xₙ))`,

and it is also the only such series with coefficients in the fraction field of `O`, or in any other
torsion-free commutative `O`-algebra. In arity one this gives the homomorphisms `[a]_(f, g)` between
Lubin–Tate formal groups, and in arity two, with linear part `X + Y` and `f = g`, the Lubin–Tate
formal group law itself. The argument works for any set of variables, finite or not.

The series is built degree by degree. If `H` solves the equation below degree `r ≥ 2`, then
modifying `H` by a homogeneous `Δ` of degree `r` changes the degree-`r` part of
`f(H) - H(g(X))` by `(π - πʳ) Δ`, because `f` and `g` have linear coefficient `π`. The error is
divisible by `π`: modulo the maximal ideal `f(H) - H(g(X))` reduces to `h ^ q - h(X ^ q)`, where
`h` is the reduction of `H`, and this vanishes since the residue field has `q` elements. As
`π - πʳ` is `π` times a unit, the error can be cancelled. Uniqueness, over any coefficient ring
in which every `π - πʳ` with `r ≥ 2` is regular, is the same computation
(`TauCeti.eq_of_lubinTate_functional_equation`).

The solutions form a calculus (`TauCeti.IsLubinTateInterpolant`). Substituting solutions for `g`
and `h`, in any set of variables, into a solution for `f` and `g` in finitely many variables gives a
solution for `f` and `h` when `h(0) = 0`, and on linear forms this is matrix multiplication
(`TauCeti.IsLubinTateInterpolant.subst`). By uniqueness, identities between the interpolated series
follow from the corresponding identities of linear forms.

To compare Lubin–Tate series for different uniformizers one needs a **semilinear** form of the
problem (`TauCeti.IsSemilinearLubinTateInterpolant`). There `φ` is an endomorphism of `O` lifting
the `q`-power Frobenius of the residue field, which may now be infinite, `f` and `g` have linear
coefficients `π` and `d`, and the equation is

  `f(H(X₁, …, Xₙ)) = H^φ(g(X₁), …, g(Xₙ))`,

where `H^φ` is `H` with `φ` applied to its coefficients. In degree one it says `π aᵢ = d φ(aᵢ)`, a
condition on the linear form. In degree `r ≥ 2` a change of `H` by `Δ` changes the error by
`π Δ - dʳ φ(Δ)`. Since `d` is divisible by `π`, this is `π (Δ - b φ(Δ))` with `b` in the maximal
ideal, and `Δ ↦ Δ - b φ(Δ)` is bijective when `O` is complete. So the same construction works. The
linear problem is the case `φ = id` and `d = π`, where completeness is not needed.

## Main definitions

* `TauCeti.IsLubinTateSeries π q f`: `f` is a Lubin–Tate series for `π` and `q`.
* `TauCeti.IsLubinTatePolynomial π q f`: `f` is a monic polynomial which is a Lubin–Tate series
  for `π` and `q`.
* `TauCeti.IsLubinTateInterpolant f g a H`: `H` solves the interpolation problem for `f`, `g` and
  the linear form `a`.
* `TauCeti.IsSemilinearLubinTateInterpolant φ f g a H`: `H` solves the semilinear interpolation
  problem for the endomorphism `φ` of the coefficient ring.
* `TauCeti.IsLubinTateSeries.interpolant`: the solution of the interpolation problem.

## Main results

* `TauCeti.isLubinTateSeries_C_mul_X_add_X_pow`: `π X + X ^ q` is a Lubin–Tate series when `π` is
  in the maximal ideal and `q ≥ 2`.
* `TauCeti.IsLubinTatePolynomial.map`: mapping coefficients along a local ring homomorphism
  sending `π` to `π′` preserves the Lubin–Tate condition with the same `q`.
* `TauCeti.eq_of_lubinTate_functional_equation`: two solutions of `f(H) = H(g(X))` with zero
  constant term and the same linear part are equal, when `g(0) = 0`, `f` and `g` have linear
  coefficient `π`, and every `π - πʳ`, `r ≥ 2`, is a left-regular element.
* `TauCeti.eq_of_lubinTate_semilinear_functional_equation`: two solutions of `f(H) = H^φ(g(X))` with
  zero constant term and the same linear part are equal, when `g(0) = 0` and, for the linear
  coefficients `c` of `f` and `d` of `g` and every `r ≥ 2`, `c x = dʳ φ(x)` only for `x = 0`.
* `TauCeti.exists_lubinTate_interpolation`: **Lubin–Tate interpolation**, existence and uniqueness
  over `O`, and uniqueness over every torsion-free commutative `O`-algebra.
* `TauCeti.IsLubinTateSeries.exponent_eq`: a Lubin–Tate series determines its exponent `q`.
* `TauCeti.IsLubinTateSeries.map`: mapping coefficients along a local ring homomorphism sending
  `π` to `π′` carries Lubin–Tate series for `π` to Lubin–Tate series for `π′`.
* `TauCeti.IsLubinTateSeries.map_of_irreducible`: for a uniformizer of a DVR, a coefficient map
  carrying one Lubin–Tate series to a Lubin–Tate series carries all of them, without assuming
  that the map is local.
* `TauCeti.IsLubinTateSeries.map_eq_X_pow`: a Lubin–Tate series becomes `X ^ q` along every ring
  homomorphism that kills the maximal ideal.
* `TauCeti.IsLubinTateSeries.C_dvd_subst_sub_pow`: substituting a Lubin–Tate series `g` lifts the
  Frobenius, `p(g(X)) ≡ p(X) ^ q` modulo `π` for every power series `p`, if `q` is the cardinality
  of the residue field and the maximal ideal is contained in `(π)`.
* `TauCeti.IsLubinTateInterpolant.subst`: substitution of solutions for `g` and `h`, where
  `h(0) = 0`, into a solution for `f` and `g` in finitely many variables.
* `TauCeti.IsSemilinearLubinTateInterpolant.map` and `TauCeti.IsLubinTateInterpolant.map`: change of
  coefficients in solutions for `f` and `g`, where `g(0) = 0`, along a ring homomorphism, which in
  the semilinear case intertwines the endomorphisms of the two coefficient rings.
* `TauCeti.IsLubinTateInterpolant.eq_of_irreducible`: uniqueness of solutions over a torsion-free
  algebra over a domain, when `g(0) = 0` and the linear coefficient of `f` and of `g` is the image
  of one irreducible element of the domain. `TauCeti.IsLubinTateInterpolant.unique` is the case of
  two Lubin–Tate series over `O`.
* `TauCeti.IsLubinTateSeries.existsUnique_isSemilinearLubinTateInterpolant`: existence and
  uniqueness in semilinear interpolation for two Lubin–Tate series, the first one for a uniformizer,
  over a complete discrete valuation ring with a lift `φ` of Frobenius, for linear forms which
  satisfy the equation in degree one.
* `TauCeti.isSemilinearLubinTateInterpolant_unit_iff`: the one-variable semilinear problem in terms
  of univariate power series.

## References

* J. Lubin and J. Tate, *Formal complex multiplication in local fields*, Ann. of Math. 81
  (1965), 380–387, §1, Lemma 1 and the remarks following it, and §2, Lemma 2.
* J.-P. Serre, *Local class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.),
  *Algebraic Number Theory*, Academic Press (1967), §3.5, Proposition 5, and §3.7, Lemma 9.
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

/-- **Substituting a Lubin–Tate series lifts the Frobenius.** If `g` is a Lubin–Tate series for the
cardinality `q` of the residue field, and the maximal ideal is contained in `(π)`, then
`p(g(X)) ≡ p(X) ^ q` modulo `π` for every power series `p`. -/
theorem IsLubinTateSeries.C_dvd_subst_sub_pow {π π' : O} (hπ : maximalIdeal O ≤ Ideal.span {π})
    {g : O⟦X⟧} (hg : IsLubinTateSeries π' (Nat.card (ResidueField O)) g) (p : O⟦X⟧) :
    C π ∣ p.subst g - p ^ Nat.card (ResidueField O) := by
  have := hg.finite_residueField
  let _ := Fintype.ofFinite (ResidueField O)
  have h : map (residue O) (p.subst g - p ^ Nat.card (ResidueField O)) = 0 := by
    -- `PowerSeries.map` is by definition `MvPowerSeries.map` in one variable.
    have hsub : map (residue O) (p.subst g) = (map (residue O) p).subst (map (residue O) g) :=
      PowerSeries.map_subst hg.hasSubst p
    rw [map_sub, hsub, map_pow, sub_eq_zero, hg.map_residue, Nat.card_eq_fintype_card,
      ← expand_apply _ Fintype.card_ne_zero, FiniteField.PowerSeries.expand_card]
  rw [C_dvd_iff_dvd_coeff]
  exact fun n ↦ Ideal.mem_span_singleton.1 <| hπ <| (residue_eq_zero_iff _).1 <| by
    rw [← coeff_map, h, map_zero]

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

/-- A Lubin–Tate series with exponent `q` becomes `X ^ q` along every ring homomorphism that kills
the maximal ideal. -/
theorem IsLubinTateSeries.map_eq_X_pow {π : O} {q : ℕ} {f : O⟦X⟧} (hf : IsLubinTateSeries π q f)
    {S : Type*} [CommRing S] {φ : O →+* S} (hφ : maximalIdeal O ≤ RingHom.ker φ) :
    f.map φ = X ^ q := by
  obtain ⟨ψ, rfl⟩ : ∃ ψ : ResidueField O →+* S, ψ.comp (residue O) = φ :=
    ⟨residueFieldLift φ hφ, RingHom.ext (residueFieldLift_residue φ hφ)⟩
  rw [PowerSeries.map_comp, RingHom.comp_apply, hf.map_residue, map_pow, map_X]

/-- Mapping the coefficients of a Lubin–Tate series along a local ring homomorphism `φ` that sends
`π` to `π′` gives a Lubin–Tate series for `π′` with the same exponent `q`. In particular the
condition is transported along ring isomorphisms of local rings. -/
theorem IsLubinTateSeries.map {π : O} {q : ℕ} {f : O⟦X⟧} (hf : IsLubinTateSeries π q f)
    {O' : Type*} [CommRing O'] [IsLocalRing O'] (φ : O →+* O') [IsLocalHom φ] {π' : O'}
    (hπ : φ π = π') : IsLubinTateSeries π' q (f.map φ) where
  constantCoeff_eq_zero := by rw [constantCoeff_map, hf.constantCoeff_eq_zero, map_zero]
  coeff_one := by rw [coeff_map, hf.coeff_one, hπ]
  map_residue := by
    rw [← RingHom.comp_apply, ← PowerSeries.map_comp]
    exact hf.map_eq_X_pow fun x hx ↦ by
      rw [RingHom.mem_ker, RingHom.comp_apply, residue_eq_zero_iff]
      exact map_nonunit φ x hx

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

/-- The defect `f(H) - H^φ(g(X₁), g(X₂), …)` of the Lubin–Tate functional equation, where `H^φ` is
`H` with `φ` applied to its coefficients. -/
private def defect (φ : R →+* R) (f g : R⟦X⟧) (H : MvPowerSeries σ R) : MvPowerSeries σ R :=
  f.subst H - (H.map φ).subst fun i ↦ g.subst (MvPowerSeries.X i)

variable {φ : R →+* R}

/-- **The variation of the defect.** If `g`, `H` and `H'` have zero constant coefficient, then in
each degree `m` at most the order of `H' - H`, the defect changes by `c x - dᵐ φ(x)` when the
coefficient of `H` changes by `x`, where `c` and `d` are the linear coefficients of `f` and `g`. -/
private theorem coeff_defect_sub_defect (f : R⟦X⟧) {g : R⟦X⟧} (hg₀ : constantCoeff g = 0)
    {H H' : MvPowerSeries σ R} (hH : MvPowerSeries.constantCoeff H = 0)
    (hH' : MvPowerSeries.constantCoeff H' = 0) {e : σ →₀ ℕ}
    (he : (e.degree : ℕ∞) ≤ (H' - H).order) :
    MvPowerSeries.coeff e (defect φ f g H' - defect φ f g H) =
      coeff 1 f * MvPowerSeries.coeff e (H' - H) -
        coeff 1 g ^ e.degree * φ (MvPowerSeries.coeff e (H' - H)) := by
  have hf := MvPowerSeries.coeff_subst_sub_subst_of_degree_le (σ := Unit) f
    (a := fun _ ↦ H') (b := fun _ ↦ H) (fun _ ↦ hH') (fun _ ↦ hH) (fun _ ↦ he) le_rfl
  have hg := MvPowerSeries.coeff_subst_toMvPowerSeries_of_le_order
    (he.trans (MvPowerSeries.le_order_map φ)) hg₀
  rw [map_sub (MvPowerSeries.map φ), MvPowerSeries.subst_sub (.toMvPowerSeries hg₀),
    ← map_sub (MvPowerSeries.map φ), Algebra.algebraMap_self, RingHom.id_apply,
    MvPowerSeries.coeff_map] at hg
  simp only [toMvPowerSeries_eq_subst] at hg
  rw [Fintype.sum_unique, coeff_coeToMvPowerSeries, smul_eq_mul, ← subst_def, ← subst_def] at hf
  rw [defect, defect, sub_sub_sub_comm, map_sub, hf, hg]

/-- **Two solutions of a semilinear functional equation with the same linear part are equal.** Let
`φ` be an endomorphism of `R`, let `c` and `d` be the linear coefficients of `f` and `g`, with `g`
of zero constant coefficient, and suppose that `c x = dʳ φ(x)` only for `x = 0`, for every `r ≥ 2`.
If `H` and `H'` have zero constant coefficient and the same linear coefficients, and both satisfy
`f(H) = H^φ(g(X₁), g(X₂), …)`, where `φ` is applied to the coefficients, then `H = H'`. -/
theorem eq_of_lubinTate_semilinear_functional_equation {f g : R⟦X⟧}
    (hφ : ∀ r, 2 ≤ r → ∀ x, coeff 1 f * x = coeff 1 g ^ r * φ x → x = 0)
    (hg₀ : constantCoeff g = 0) {H H' : MvPowerSeries σ R}
    (hH₀ : MvPowerSeries.constantCoeff H = 0) (hH'₀ : MvPowerSeries.constantCoeff H' = 0)
    (hlin : ∀ i, MvPowerSeries.coeff (Finsupp.single i 1) H =
      MvPowerSeries.coeff (Finsupp.single i 1) H')
    (hH : f.subst H = (H.map φ).subst fun i ↦ g.subst (MvPowerSeries.X i))
    (hH' : f.subst H' = (H'.map φ).subst fun i ↦ g.subst (MvPowerSeries.X i)) : H = H' := by
  have hd : defect φ f g H' - defect φ f g H = 0 := by simp [defect, hH, hH']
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
        have h := coeff_defect_sub_defect (φ := φ) f hg₀ hH₀ hH'₀ hle
        rw [hd, map_zero, eq_comm, sub_eq_zero] at h
        exact hφ _ h2 _ h
  ext d
  exact (sub_eq_zero.mp (key _ d d.degree.lt_succ_self)).symm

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
    (hH' : f.subst H' = H'.subst fun i ↦ g.subst (MvPowerSeries.X i)) : H = H' :=
  eq_of_lubinTate_semilinear_functional_equation (φ := .id R)
    (fun r hr x hx ↦ (hπ r hr).mul_left_eq_zero_iff.mp <| by
      rw [sub_mul, sub_eq_zero, ← hf, hx, hf, hg, RingHom.id_apply])
    hg₀ hH₀ hH'₀ hlin (by simpa using hH) (by simpa using hH')

/-- A series with zero constant coefficient and linear part `∑ aᵢ Xᵢ` exists and solves the
functional equation below degree two, when `f` and `g` have zero constant coefficient and linear
coefficients `c` and `d` with `c aᵢ = d φ(aᵢ)`. -/
private theorem exists_two_le_order_defect {f g : R⟦X⟧} (hf₀ : constantCoeff f = 0)
    (hg₀ : constantCoeff g = 0) {a : σ → R} (ha : ∀ i, coeff 1 f * a i = coeff 1 g * φ (a i)) :
    ∃ L : MvPowerSeries σ R, MvPowerSeries.constantCoeff L = 0 ∧
      (∀ i, MvPowerSeries.coeff (Finsupp.single i 1) L = a i) ∧
      2 ≤ (defect φ f g L).order := by
  obtain ⟨z, hz⟩ := cotangentCoeff_surjective a
  obtain ⟨⟨L, hL⟩, rfl⟩ := Ideal.toCotangent_surjective _ z
  have hL₀ : MvPowerSeries.constantCoeff L = 0 := RingHom.mem_ker.mp hL
  have hL₁ (i : σ) : MvPowerSeries.coeff (Finsupp.single i 1) L = a i := by
    rw [← hz, cotangentCoeff_toCotangent]
  refine ⟨L, hL₀, hL₁, MvPowerSeries.nat_le_order (n := 2) fun e he ↦ ?_⟩
  -- compare with the zero series, whose defect vanishes
  have hdef0 : defect φ f g (0 : MvPowerSeries σ R) = 0 := by
    simp_rw [defect, ← toMvPowerSeries_eq_subst]
    rw [subst_def, ← Pi.zero_def, MvPowerSeries.subst_zero_of_constantCoeff_zero hf₀,
      map_zero, ← MvPowerSeries.coe_substAlgHom (.toMvPowerSeries hg₀), map_zero, sub_zero]
  have hle : (e.degree : ℕ∞) ≤ (L - 0).order := by
    rw [sub_zero]
    exact (MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr hL₀).trans'
      (by exact_mod_cast (by omega : e.degree ≤ 1))
  have h := coeff_defect_sub_defect (φ := φ) f hg₀ (map_zero _) hL₀ hle
  rw [hdef0, sub_zero, sub_zero] at h
  rw [h]
  rcases (by omega : e.degree = 0 ∨ e.degree = 1) with h0 | h1
  · obtain rfl := (Finsupp.degree_eq_zero_iff e).mp h0
    simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hL₀]
  · obtain ⟨i, rfl⟩ := (Set.ext_iff.mp Finsupp.range_single_one e).mpr h1
    rw [h1, pow_one, hL₁, ha, sub_self]

/-- **Passage to the limit.** Let `g` have zero constant coefficient. If the stages `S n` have zero
constant coefficient and linear part `a`, solve the functional equation below degree `n + 2`, and
agree with the next stage below degree `n`, then their limit solves the equation. -/
private theorem exists_defect_eq_zero_of_stages {f g : R⟦X⟧} (hg₀ : constantCoeff g = 0)
    {a : σ → R} {S : ℕ → MvPowerSeries σ R} (h₀ : ∀ n, MvPowerSeries.constantCoeff (S n) = 0)
    (h₁ : ∀ n i, MvPowerSeries.coeff (Finsupp.single i 1) (S n) = a i)
    (hd : ∀ n, ((n + 2 : ℕ) : ℕ∞) ≤ (defect φ f g (S n)).order)
    (hS : ∀ n : ℕ, (n : ℕ∞) ≤ (S (n + 1) - S n).order) :
    ∃ H : MvPowerSeries σ R, MvPowerSeries.constantCoeff H = 0 ∧
      (∀ i, MvPowerSeries.coeff (Finsupp.single i 1) H = a i) ∧ defect φ f g H = 0 := by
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
  have h := coeff_defect_sub_defect (φ := φ) f hg₀ (h₀ (e.degree + 1)) hH₀
    ((hH (e.degree + 1)).trans' (by exact_mod_cast e.degree.le_succ))
  rw [map_sub, sub_eq_iff_eq_add, MvPowerSeries.coeff_of_lt_order
    ((hd _).trans_lt' (by exact_mod_cast by omega)), add_zero, map_sub,
    hagree e.degree le_rfl, sub_self, map_zero, mul_zero, mul_zero, sub_self] at h
  rw [h, map_zero]

section Existence

variable {O : Type*} [CommRing O] [IsLocalRing O] {p n : ℕ} [ExpChar (ResidueField O) p]
  {φ : O →+* O} {c d : O} {f g : O⟦X⟧}

/-- Modulo the maximal ideal the defect of a series `H` with zero constant coefficient vanishes when
`φ` lifts the `p ^ n`-power map and `f` and `g` are Lubin–Tate series with exponent `p ^ n`: there
both `f(H)` and `H^φ(g(X))` reduce to the `p ^ n`-th power of the reduction of `H`. -/
private theorem map_residue_defect (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ n)
    (hf : IsLubinTateSeries c (p ^ n) f) (hg : IsLubinTateSeries d (p ^ n) g)
    {H : MvPowerSeries σ O} (hH : MvPowerSeries.constantCoeff H = 0) :
    MvPowerSeries.map (residue O) (defect φ f g H) = 0 := by
  have hp : p ≠ 0 := expChar_ne_zero (ResidueField O) p
  have hHs : HasSubst H := .of_constantCoeff_zero hH
  have hHs' : HasSubst (MvPowerSeries.map (residue O) H) := .of_constantCoeff_zero (by simp [hH])
  have hG (i : σ) : MvPowerSeries.map (residue O) (g.toMvPowerSeries i) =
      MvPowerSeries.X i ^ p ^ n := by
    rw [map_toMvPowerSeries, hg.map_residue, map_pow, toMvPowerSeries_X]
  have hHφ : (H.map φ).map (residue O) =
      (H.map (residue O)).map (iterateFrobenius (ResidueField O) p n) := by
    ext e
    simp [hφ, iterateFrobenius_def]
  simp_rw [defect, ← toMvPowerSeries_eq_subst]
  rw [map_sub, PowerSeries.map_subst hHs, hf.map_residue, subst_pow hHs', subst_X hHs',
    MvPowerSeries.map_subst (.toMvPowerSeries hg.constantCoeff_eq_zero), hHφ]
  simp_rw [hG]
  rw [← MvPowerSeries.map_iterateFrobenius_expand p hp, MvPowerSeries.map_expand,
    MvPowerSeries.expand, MvPowerSeries.coe_substAlgHom, sub_self]

/-- One step of the construction, for Lubin–Tate series `f` and `g` and a lift `φ` of the
`p ^ n`-power map: a series `H` with zero constant coefficient solving the functional equation below
degree `k + 2` can be corrected in degree `k + 2` so that it solves it below degree `k + 3`. The
maximal ideal is generated by `c`, so the coefficients of the error are divisible by `c`, and the
correction exists as soon as every equation `c x - d ^ (k + 2) φ(x) = c y` has a solution. -/
private theorem exists_le_order_defect_add (hc : maximalIdeal O = Ideal.span {c})
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ n) (hf : IsLubinTateSeries c (p ^ n) f)
    (hg : IsLubinTateSeries d (p ^ n) g) (k : ℕ)
    (hsolve : ∀ y, ∃ x, c * x - d ^ (k + 2) * φ x = c * y) {H : MvPowerSeries σ O}
    (hH : MvPowerSeries.constantCoeff H = 0)
    (hd : ((k + 2 : ℕ) : ℕ∞) ≤ (defect φ f g H).order) :
    ∃ Δ : MvPowerSeries σ O, ((k + 2 : ℕ) : ℕ∞) ≤ Δ.order ∧
      ((k + 3 : ℕ) : ℕ∞) ≤ (defect φ f g (H + Δ)).order := by
  -- every coefficient of the defect is divisible by `c`, so it can be cancelled
  have hdiv (e : σ →₀ ℕ) :
      ∃ x, c * x - d ^ (k + 2) * φ x = -MvPowerSeries.coeff e (defect φ f g H) := by
    obtain ⟨y, hy⟩ : ∃ y, y * c = MvPowerSeries.coeff e (defect φ f g H) := by
      rw [← Ideal.mem_span_singleton', ← hc, ← residue_eq_zero_iff, ← MvPowerSeries.coeff_map,
        map_residue_defect hφ hf hg hH, map_zero]
    exact (hsolve (-y)).imp fun x hx ↦ by rw [hx, ← hy]; ring
  choose x hx using hdiv
  -- the correction, homogeneous of degree `k + 2`
  let Δ : MvPowerSeries σ O := fun e ↦ if e.degree = k + 2 then x e else 0
  have hΔ (e : σ →₀ ℕ) : MvPowerSeries.coeff e Δ = if e.degree = k + 2 then x e else 0 :=
    MvPowerSeries.coeff_apply Δ e
  have hΔo : ((k + 2 : ℕ) : ℕ∞) ≤ Δ.order :=
    MvPowerSeries.nat_le_order fun e he ↦ by rw [hΔ, ite_eq_right he.ne]
  refine ⟨Δ, hΔo, MvPowerSeries.nat_le_order fun e he ↦ ?_⟩
  have hΔ₀ := MvPowerSeries.constantCoeff_eq_zero_of_le_order (by simp) hΔo
  have hle : (e.degree : ℕ∞) ≤ (H + Δ - H).order := by
    rw [add_sub_cancel_left]
    exact hΔo.trans' (by exact_mod_cast (by omega : e.degree ≤ k + 2))
  have hv := coeff_defect_sub_defect (φ := φ) f hg.constantCoeff_eq_zero hH
    (by rw [map_add, hH, hΔ₀, add_zero]) hle
  rw [map_sub, sub_eq_iff_eq_add, add_sub_cancel_left, hf.coeff_one, hg.coeff_one] at hv
  rw [hv, hΔ]
  rcases (Nat.lt_succ_iff.mp he).lt_or_eq with hlt | heq
  · rw [ite_eq_right hlt.ne, map_zero, mul_zero, mul_zero, sub_zero, zero_add]
    exact MvPowerSeries.coeff_of_lt_order (hd.trans_lt' (by exact_mod_cast hlt))
  · rw [ite_eq_left heq, heq, hx, neg_add_cancel]

/-- **Existence of the interpolating series** over a local ring with maximal ideal generated by `c`,
for a lift `φ` of the `p ^ n`-power map, Lubin–Tate series `f` and `g` for `c` and `d` with exponent
`p ^ n`, and a linear form with `c aᵢ = d φ(aᵢ)`, when the equations `c x - dʳ φ(x) = c y` with
`r ≥ 2` are solvable. -/
private theorem exists_defect_eq_zero (hc : maximalIdeal O = Ideal.span {c})
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ n) (hf : IsLubinTateSeries c (p ^ n) f)
    (hg : IsLubinTateSeries d (p ^ n) g)
    (hsolve : ∀ k y, ∃ x, c * x - d ^ (k + 2) * φ x = c * y) {a : σ → O}
    (ha : ∀ i, c * a i = d * φ (a i)) :
    ∃ H : MvPowerSeries σ O, MvPowerSeries.constantCoeff H = 0 ∧
      (∀ i, MvPowerSeries.coeff (Finsupp.single i 1) H = a i) ∧ defect φ f g H = 0 := by
  obtain ⟨L, hL₀, hL₁, hL⟩ := exists_two_le_order_defect (a := a) hf.constantCoeff_eq_zero
    hg.constantCoeff_eq_zero (fun i ↦ by rw [hf.coeff_one, hg.coeff_one, ha])
  -- the corrections, chosen at every stage
  have step (k : ℕ) (H : MvPowerSeries σ O) : ∃ Δ : MvPowerSeries σ O,
      ((k + 2 : ℕ) : ℕ∞) ≤ Δ.order ∧ (MvPowerSeries.constantCoeff H = 0 →
        ((k + 2 : ℕ) : ℕ∞) ≤ (defect φ f g H).order →
          ((k + 3 : ℕ) : ℕ∞) ≤ (defect φ f g (H + Δ)).order) := by
    by_cases h : MvPowerSeries.constantCoeff H = 0 ∧ ((k + 2 : ℕ) : ℕ∞) ≤ (defect φ f g H).order
    · obtain ⟨Δ, h₁, h₂⟩ := exists_le_order_defect_add hc hφ hf hg k (hsolve k) h.1 h.2
      exact ⟨Δ, h₁, fun _ _ ↦ h₂⟩
    · exact ⟨0, by simp, fun h₁ h₂ ↦ (h ⟨h₁, h₂⟩).elim⟩
  choose Δ hΔ hΔd using step
  obtain ⟨S, hS₀, hS⟩ : ∃ S : ℕ → MvPowerSeries σ O, S 0 = L ∧ ∀ k, S (k + 1) = S k + Δ k (S k) :=
    ⟨fun k ↦ Nat.rec L (fun k Hk ↦ Hk + Δ k Hk) k, rfl, fun _ ↦ rfl⟩
  have hΔ₀ (k : ℕ) (H : MvPowerSeries σ O) : MvPowerSeries.constantCoeff (Δ k H) = 0 :=
    MvPowerSeries.constantCoeff_eq_zero_of_le_order (by simp) (hΔ k H)
  -- the stages keep the linear part and solve the equation in increasing degree
  have hinv (k : ℕ) : MvPowerSeries.constantCoeff (S k) = 0 ∧
      (∀ i, MvPowerSeries.coeff (Finsupp.single i 1) (S k) = a i) ∧
      ((k + 2 : ℕ) : ℕ∞) ≤ (defect φ f g (S k)).order := by
    induction k with
    | zero => exact hS₀ ▸ ⟨hL₀, hL₁, by simpa using hL⟩
    | succ k ih =>
      refine hS k ▸ ⟨by rw [map_add, ih.1, hΔ₀, add_zero], fun i ↦ ?_, hΔd k _ ih.1 ih.2.2⟩
      rw [map_add, ih.2.1, MvPowerSeries.coeff_of_lt_order ((hΔ k _).trans_lt'
        (by rw [Finsupp.degree_single]; exact_mod_cast (by omega : 1 < k + 2))), add_zero]
  refine exists_defect_eq_zero_of_stages hg.constantCoeff_eq_zero (fun k ↦ (hinv k).1)
    (fun k ↦ (hinv k).2.1) (fun k ↦ (hinv k).2.2) fun k ↦ ?_
  rw [hS, add_sub_cancel_left]
  exact (hΔ k _).trans' (by exact_mod_cast (by omega : k ≤ k + 2))

end Existence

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

/-- If `f(0) = 0`, the variable `Xᵢ` solves the interpolation problem for `f` and `f` and the `i`-th
coordinate form. -/
theorem isLubinTateInterpolant_X [DecidableEq σ] {f : O⟦X⟧} (hf : constantCoeff f = 0) (i : σ) :
    IsLubinTateInterpolant f f (fun j ↦ if j = i then 1 else 0) (MvPowerSeries.X i) :=
  ⟨MvPowerSeries.constantCoeff_X i, fun j ↦ MvPowerSeries.coeff_index_single_X i j, by
    rw [MvPowerSeries.subst_X (.toMvPowerSeries hf), toMvPowerSeries_eq_subst]⟩

/-- A solution `H` of the *semilinear* Lubin–Tate interpolation problem for an endomorphism `φ` of
the coefficient ring, the series `f` and `g` and the linear form `a`: `H` has zero constant term and
linear part `∑ aᵢ Xᵢ`, and `f(H) = H^φ(g(X₁), g(X₂), …)`, where `H^φ` is `H` with `φ` applied to its
coefficients. For `φ = id` this is `TauCeti.IsLubinTateInterpolant`
(`TauCeti.isSemilinearLubinTateInterpolant_id_iff`). -/
structure IsSemilinearLubinTateInterpolant (φ : O →+* O) (f g : O⟦X⟧) (a : σ → O)
    (H : MvPowerSeries σ O) : Prop where
  /-- A solution has zero constant term. -/
  constantCoeff_eq_zero : MvPowerSeries.constantCoeff H = 0
  /-- The linear part of a solution is `∑ aᵢ Xᵢ`. -/
  coeff_single (i : σ) : MvPowerSeries.coeff (Finsupp.single i 1) H = a i
  /-- A solution satisfies `f(H) = H^φ(g(X₁), g(X₂), …)`. -/
  subst_eq : f.subst H = (H.map φ).subst fun i ↦ g.toMvPowerSeries i

/-- For the identity of the coefficient ring, the semilinear interpolation problem is the
interpolation problem. -/
@[simp]
theorem isSemilinearLubinTateInterpolant_id_iff {f g : O⟦X⟧} {a : σ → O} {H : MvPowerSeries σ O} :
    IsSemilinearLubinTateInterpolant (.id O) f g a H ↔ IsLubinTateInterpolant f g a H :=
  ⟨fun h ↦ ⟨h.constantCoeff_eq_zero, h.coeff_single, by simpa using h.subst_eq⟩,
    fun h ↦ ⟨h.constantCoeff_eq_zero, h.coeff_single, by simpa using h.subst_eq⟩⟩

/-- In one variable, the semilinear interpolation problem is the equation `f(u) = u^φ(g)` for a
series `u` with zero constant term and linear coefficient `a`. -/
theorem isSemilinearLubinTateInterpolant_unit_iff {φ : O →+* O} {f g : O⟦X⟧} {a : O} {u : O⟦X⟧} :
    IsSemilinearLubinTateInterpolant φ f g (fun _ : Unit ↦ a) u ↔
      constantCoeff u = 0 ∧ coeff 1 u = a ∧ f.subst u = (u.map φ).subst g := by
  have h : (u.map φ).subst g =
      (MvPowerSeries.map φ u).subst fun i : Unit ↦ g.toMvPowerSeries i := by
    simp only [toMvPowerSeries_unit, map_eq_mvPowerSeries_map, subst_def]
  rw [h, PowerSeries.constantCoeff_eq, PowerSeries.coeff_def Finsupp.single_eq_same]
  exact ⟨fun H ↦ ⟨H.constantCoeff_eq_zero, H.coeff_single (), H.subst_eq⟩,
    fun H ↦ ⟨H.1, fun _ ↦ H.2.1, H.2.2⟩⟩

/-- In one variable, the interpolation problem is the equation `f(u) = u(g)` for a series `u` with
zero constant term and linear coefficient `a`. -/
theorem isLubinTateInterpolant_unit_iff {f g : O⟦X⟧} {a : O} {u : O⟦X⟧} :
    IsLubinTateInterpolant f g (fun _ : Unit ↦ a) u ↔
      constantCoeff u = 0 ∧ coeff 1 u = a ∧ f.subst u = u.subst g := by
  rw [← isSemilinearLubinTateInterpolant_id_iff, isSemilinearLubinTateInterpolant_unit_iff, map_id,
    id_eq]

namespace IsSemilinearLubinTateInterpolant

variable {φ : O →+* O}

/-- If `h(0) = 0`, substituting solutions of the semilinear problem for `g` and `h`, in any set of
variables, into a solution for `f` and `g` in finitely many variables gives a solution for `f` and
`h`, whose linear form is the product of the linear forms. -/
theorem subst [Fintype σ] {f g h : O⟦X⟧} (hh : constantCoeff h = 0) {a : σ → O}
    {H : MvPowerSeries σ O}
    (hH : IsSemilinearLubinTateInterpolant φ f g a H) {b : σ → τ → O} {G : σ → MvPowerSeries τ O}
    (hG : ∀ i, IsSemilinearLubinTateInterpolant φ g h (b i) (G i)) :
    IsSemilinearLubinTateInterpolant φ f h (fun j ↦ ∑ i, a i * b i j) (H.subst G) := by
  have hG₀ := fun i ↦ (hG i).constantCoeff_eq_zero
  have hs := MvPowerSeries.hasSubst_of_constantCoeff_zero hG₀
  have hs' : MvPowerSeries.HasSubst fun i ↦ (G i).map φ :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by simp [hG₀]
  -- the equation for `G i` forces `g` to have zero constant term
  have hg (i : σ) : constantCoeff g = 0 := by
    rw [← Algebra.algebraMap_self_apply (constantCoeff g),
      ← constantCoeff_subst_of_constantCoeff_zero (hG₀ i) g, (hG i).subst_eq]
    exact MvPowerSeries.constantCoeff_subst_eq_zero (.toMvPowerSeries hh) (by simp [hh])
      (by simp [hG₀])
  refine ⟨MvPowerSeries.constantCoeff_subst_eq_zero hs hG₀ hH.constantCoeff_eq_zero,
    fun j ↦ ?_, ?_⟩
  · simpa [Matrix.mul_apply, hH.coeff_single, (hG _).coeff_single] using
      congrFun₂ (MvPowerSeries.jacobianAtZero_subst (fun _ : Unit ↦ H) hG₀) () j
  · rw [← MvPowerSeries.subst_powerSeriesSubst hs
        (.of_constantCoeff_zero hH.constantCoeff_eq_zero), hH.subst_eq,
      MvPowerSeries.subst_comp_subst_apply
        (MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by simp [hg i]) hs,
      MvPowerSeries.map_subst hs, MvPowerSeries.subst_comp_subst_apply hs' (.toMvPowerSeries hh)]
    congr 1
    funext i
    rw [subst_toMvPowerSeries hs, (hG i).subst_eq]

/-- If `h(0) = 0`, substituting a solution of the semilinear problem for `g` and `h` with linear
form `b` into a one-variable solution for `f` and `g` with linear form `a X` gives a solution for
`f` and `h` with linear form `a b`. -/
theorem powerSeries_subst {f g h : O⟦X⟧} (hh : constantCoeff h = 0) {a : O} {u : O⟦X⟧}
    (hu : IsSemilinearLubinTateInterpolant φ f g (fun _ : Unit ↦ a) u) {b : τ → O}
    {x : MvPowerSeries τ O} (hx : IsSemilinearLubinTateInterpolant φ g h b x) :
    IsSemilinearLubinTateInterpolant φ f h (fun j ↦ a * b j) (u.subst x) := by
  simpa [PowerSeries.subst_def] using hu.subst hh (fun _ ↦ hx)

/-- **Change of coefficients.** Let `g(0) = 0`. A ring homomorphism `ρ : O → S` which intertwines
the endomorphisms `φ` of `O` and `ψ` of `S` carries solutions for `φ`, `f` and `g` to solutions for
`ψ` and the images of `f` and `g` under `ρ`. For `ρ = φ = ψ` this says that `H^φ` solves the problem
for `f^φ` and `g^φ`. -/
theorem map {S : Type*} [CommRing S] {ψ : S →+* S} (ρ : O →+* S) (hρ : ρ.comp φ = ψ.comp ρ)
    {f g : O⟦X⟧} (hg₀ : constantCoeff g = 0) {a : σ → O} {H : MvPowerSeries σ O}
    (hH : IsSemilinearLubinTateInterpolant φ f g a H) :
    IsSemilinearLubinTateInterpolant ψ (f.map ρ) (g.map ρ) (fun i ↦ ρ (a i)) (H.map ρ) where
  constantCoeff_eq_zero := by
    rw [MvPowerSeries.constantCoeff_map, hH.constantCoeff_eq_zero, map_zero]
  coeff_single i := by rw [MvPowerSeries.coeff_map, hH.coeff_single]
  subst_eq := by
    have h := congrArg (MvPowerSeries.map ρ) hH.subst_eq
    rw [PowerSeries.map_subst (.of_constantCoeff_zero hH.constantCoeff_eq_zero),
      MvPowerSeries.map_subst (.toMvPowerSeries hg₀), MvPowerSeries.map_map, hρ,
      ← MvPowerSeries.map_map] at h
    simpa only [map_toMvPowerSeries] using h

end IsSemilinearLubinTateInterpolant

namespace IsLubinTateInterpolant

/-- A solution whose coefficients are fixed by `φ` solves the semilinear problem for `φ`. -/
theorem isSemilinearLubinTateInterpolant {f g : O⟦X⟧} {a : σ → O} {H : MvPowerSeries σ O}
    {φ : O →+* O} (h : IsLubinTateInterpolant f g a H) (hφ : H.map φ = H) :
    IsSemilinearLubinTateInterpolant φ f g a H :=
  ⟨h.constantCoeff_eq_zero, h.coeff_single, by rw [hφ, h.subst_eq]⟩

/-- **Change of coefficients.** If `g(0) = 0`, a ring homomorphism `ρ` carries solutions for `f` and
`g` to solutions for their images under `ρ`. -/
theorem map {S : Type*} [CommRing S] (ρ : O →+* S) {f g : O⟦X⟧} (hg₀ : constantCoeff g = 0)
    {a : σ → O} {H : MvPowerSeries σ O} (hH : IsLubinTateInterpolant f g a H) :
    IsLubinTateInterpolant (f.map ρ) (g.map ρ) (fun i ↦ ρ (a i)) (H.map ρ) := by
  rw [← isSemilinearLubinTateInterpolant_id_iff] at hH ⊢
  exact hH.map ρ (by rw [RingHom.comp_id, RingHom.id_comp]) hg₀

/-- If `h(0) = 0`, substituting solutions for `g` and `h`, in any set of variables, into a solution
for `f` and `g` in finitely many variables gives a solution for `f` and `h`, whose linear form is
the product of the linear forms. -/
theorem subst [Fintype σ] {f g h : O⟦X⟧} (hh : constantCoeff h = 0) {a : σ → O}
    {H : MvPowerSeries σ O}
    (hH : IsLubinTateInterpolant f g a H) {b : σ → τ → O} {G : σ → MvPowerSeries τ O}
    (hG : ∀ i, IsLubinTateInterpolant g h (b i) (G i)) :
    IsLubinTateInterpolant f h (fun j ↦ ∑ i, a i * b i j) (H.subst G) := by
  simp only [← isSemilinearLubinTateInterpolant_id_iff] at hH hG ⊢
  exact hH.subst hh hG

/-- If `g(0) = 0`, substituting two solutions for `f` and `g` into a solution for `f` and `f` with
linear form `X + Y` gives a solution for `f` and `g` whose linear form is the sum. -/
theorem subst_pair {f g : O⟦X⟧} (hg : constantCoeff g = 0)
    {F : MvPowerSeries (Fin 2) O} (hF : IsLubinTateInterpolant f f (fun _ ↦ 1) F) {a b : τ → O}
    {x y : MvPowerSeries τ O} (hx : IsLubinTateInterpolant f g a x)
    (hy : IsLubinTateInterpolant f g b y) :
    IsLubinTateInterpolant f g (fun j ↦ a j + b j) (F.subst ![x, y]) := by
  have h : ∀ i : Fin 2, IsLubinTateInterpolant f g (![a, b] i) (![x, y] i) :=
    Fin.forall_fin_two.mpr ⟨hx, hy⟩
  simpa [Fin.sum_univ_two] using hF.subst hg h

/-- If `h(0) = 0`, substituting a solution for `g` and `h` with linear form `b` into a one-variable
solution for `f` and `g` with linear form `a X` gives a solution for `f` and `h` with linear form
`a b`. -/
theorem powerSeries_subst {f g h : O⟦X⟧} (hh : constantCoeff h = 0) {a : O} {u : O⟦X⟧}
    (hu : IsLubinTateInterpolant f g (fun _ : Unit ↦ a) u) {b : τ → O} {x : MvPowerSeries τ O}
    (hx : IsLubinTateInterpolant g h b x) :
    IsLubinTateInterpolant f h (fun j ↦ a * b j) (u.subst x) := by
  rw [← isSemilinearLubinTateInterpolant_id_iff] at hu hx ⊢
  exact hu.powerSeries_subst hh hx

/-- **Uniqueness of solutions.** Let `K` be a commutative torsion-free algebra over a domain `O`,
and let `f` and `g` be series over `K` whose linear coefficient is the image of an irreducible
element `π` of `O`, with `g(0) = 0`. Then two solutions of the interpolation problem for `f`, `g`
and the same linear form agree. -/
theorem eq_of_irreducible [IsDomain O] {K : Type*} [CommRing K] [Algebra O K]
    [Module.IsTorsionFree O K] {π : O} (hπ : Irreducible π) {f g : K⟦X⟧}
    (hf : coeff 1 f = algebraMap O K π) (hg₀ : constantCoeff g = 0)
    (hg : coeff 1 g = algebraMap O K π) {a : σ → K} {H H' : MvPowerSeries σ K}
    (hH : IsLubinTateInterpolant f g a H) (hH' : IsLubinTateInterpolant f g a H') : H = H' := by
  refine eq_of_lubinTate_functional_equation (fun r hr ↦ ?_) hf hg₀ hg hH.constantCoeff_eq_zero
    hH'.constantCoeff_eq_zero (fun i ↦ (hH.coeff_single i).trans (hH'.coeff_single i).symm)
    (by simpa only [toMvPowerSeries_eq_subst] using hH.subst_eq)
    (by simpa only [toMvPowerSeries_eq_subst] using hH'.subst_eq)
  -- `π - πʳ` is a nonzero element of `O` for `r ≥ 2`, since `πʳ` is not irreducible
  have hne : π - π ^ r ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ not_irreducible_pow (n := r) (by omega) (h ▸ hπ)
  rw [← map_pow, ← map_sub]
  exact ((isSMulRegular_algebraMap_iff K).mpr (.of_ne_zero hne)).isLeftRegular

end IsLubinTateInterpolant

variable [IsDomain O] [IsDiscreteValuationRing O] {π : O} {f g : O⟦X⟧}

/-- **Lubin–Tate interpolation** (LT65, Lemma 1 and the remarks after it). Let `O` be a discrete
valuation ring with finite residue field of cardinality `q`, `π` a uniformizer, `f` and `g`
Lubin–Tate series for `π` and `q`, and `K` a commutative torsion-free `O`-algebra, for example the
fraction field of `O`. For every family `(aᵢ)` in `O`, finite or not, there is a unique `H ∈ O⟦Xᵢ⟧`
with zero constant term and linear part `∑ aᵢ Xᵢ` such that `f(H) = H(g(X₁), g(X₂), …)`, and every
series over `K` with zero constant term, the same linear part and the same functional equation for
the images of `f` and `g` is the image of `H`. -/
theorem exists_lubinTate_interpolation (hπ : Irreducible π)
    (hf : IsLubinTateSeries π (Nat.card (ResidueField O)) f)
    (hg : IsLubinTateSeries π (Nat.card (ResidueField O)) g)
    (K : Type*) [CommRing K] [Algebra O K] [Module.IsTorsionFree O K] (a : σ → O) :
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
  have := hf.finite_residueField
  have := Fintype.ofFinite (ResidueField O)
  obtain ⟨p, _, n, hp, hq⟩ := FiniteField.card' (ResidueField O)
  have := ExpChar.prime (R := ResidueField O) hp
  rw [← Nat.card_eq_fintype_card] at hq
  have hu (k : ℕ) : IsUnit (1 - π ^ (k + 1)) :=
    IsLocalRing.isUnit_one_sub_pow_of_mem_maximalIdeal
      (hπm ▸ Ideal.mem_span_singleton_self π) k.add_one_ne_zero
  -- the identity of `O` lifts the `q`-power map of the residue field, and `π - πʳ` is `π` times a
  -- unit
  obtain ⟨H, hH₀, hH₁, hH⟩ := exists_defect_eq_zero (φ := .id O) (a := a) hπm
    (fun x ↦ by rw [← hq, Nat.card_eq_fintype_card, FiniteField.pow_card, RingHom.id_apply])
    (hq ▸ hf) (hq ▸ hg)
    (fun k y ↦ ⟨↑(hu k).unit⁻¹ * y, by
      rw [RingHom.id_apply]
      linear_combination π * y * (hu k).mul_val_inv⟩) fun _ ↦ rfl
  rw [defect, MvPowerSeries.map_id, RingHom.id_apply, sub_eq_zero] at hH
  have hg₀ := hg.constantCoeff_eq_zero
  have hHO : IsLubinTateInterpolant f g a H :=
    ⟨hH₀, hH₁, by simpa only [toMvPowerSeries_eq_subst] using hH⟩
  refine ⟨H, ⟨hH₀, hH₁, hH⟩, fun H₁ h₀ h₁ h ↦ ?_, fun H' h₀ h₁ h ↦ ?_⟩
  · exact IsLubinTateInterpolant.eq_of_irreducible hπ hf.coeff_one hg₀ hg.coeff_one
      ⟨h₀, h₁, by simpa only [toMvPowerSeries_eq_subst] using h⟩ hHO
  · exact IsLubinTateInterpolant.eq_of_irreducible hπ (by rw [coeff_map, hf.coeff_one])
      (by simp [hg₀]) (by rw [coeff_map, hg.coeff_one])
      ⟨h₀, h₁, by simpa only [toMvPowerSeries_eq_subst] using h⟩ (hHO.map (algebraMap O K) hg₀)

/-- **Semilinear Lubin–Tate interpolation** (LT65, §2, Lemma 2). Let `O` be a complete discrete
valuation ring, `φ` an endomorphism of `O` which lifts the `p ^ n`-power Frobenius of the residue
field, and `f` and `g` Lubin–Tate series with exponent `p ^ n` for a uniformizer `π` and an element
`d`. If `π aᵢ = d φ(aᵢ)` for a family `(aᵢ)` in `O`, then the semilinear interpolation
problem for `f`, `g` and `a` has exactly one solution. The condition on the `aᵢ` is the functional
equation in degree one. -/
theorem IsLubinTateSeries.existsUnique_isSemilinearLubinTateInterpolant
    [IsAdicComplete (maximalIdeal O) O] {p n : ℕ} [ExpChar (ResidueField O) p] {φ : O →+* O}
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ n) (hπ : Irreducible π) {d : O}
    (hf : IsLubinTateSeries π (p ^ n) f) (hg : IsLubinTateSeries d (p ^ n) g) {a : σ → O}
    (ha : ∀ i, π * a i = d * φ (a i)) : ∃! H, IsSemilinearLubinTateInterpolant φ f g a H := by
  have hφm : maximalIdeal O ≤ (maximalIdeal O).comap φ :=
    Ideal.map_le_iff_le_comap.1 <| map_maximalIdeal_le_of_residue_eq
      (τ := iterateFrobenius (ResidueField O) p n) fun x ↦ by rw [hφ, iterateFrobenius_def]
  obtain ⟨e, rfl⟩ : π ∣ d := by
    -- `π` and `d` have the same reduction, the linear coefficient of `X ^ p ^ n`
    have h := congrArg (coeff 1) (hf.map_residue.trans hg.map_residue.symm)
    rw [coeff_map, coeff_map, hf.coeff_one, hg.coeff_one] at h
    rw [← Ideal.mem_span_singleton, ← hπ.maximalIdeal_eq, ← residue_eq_zero_iff, ← h,
      residue_eq_zero_iff]
    exact (mem_maximalIdeal π).mpr hπ.not_isUnit
  -- `d ^ (k + 2) = π b` with `b` in the maximal ideal, so `x ↦ x - b φ(x)` is bijective
  have hb (k : ℕ) : Function.Bijective fun x ↦ x - e * (π * e) ^ (k + 1) * φ x :=
    φ.bijective_id_sub_mul_of_mem hφm <| Ideal.mul_mem_left _ _ <|
      Ideal.pow_mem_of_mem _ (Ideal.mul_mem_right _ _ ((mem_maximalIdeal π).mpr hπ.not_isUnit)) _
        k.succ_pos
  obtain ⟨H, hH₀, hH₁, hH⟩ := exists_defect_eq_zero hπ.maximalIdeal_eq hφ hf hg
    (fun k y ↦ (hb k).surjective y |>.imp fun x hx ↦ by rw [← hx]; ring) ha
  rw [defect, sub_eq_zero] at hH
  simp only [← toMvPowerSeries_eq_subst] at hH
  refine ⟨H, ⟨hH₀, hH₁, hH⟩, fun H' h' ↦ ?_⟩
  refine eq_of_lubinTate_semilinear_functional_equation (φ := φ) (f := f) (fun r hr x hx ↦ ?_)
    hg.constantCoeff_eq_zero h'.constantCoeff_eq_zero hH₀
    (fun i ↦ (h'.coeff_single i).trans (hH₁ i).symm)
    (by simpa only [toMvPowerSeries_eq_subst] using h'.subst_eq)
    (by simpa only [toMvPowerSeries_eq_subst] using hH)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [hf.coeff_one, hg.coeff_one] at hx
  refine (hb k).injective (mul_left_cancel₀ hπ.ne_zero ?_)
  simp only [map_zero, mul_zero, sub_zero]
  linear_combination hx

/-- The interpolation problem for two Lubin–Tate series for a uniformizer and the cardinality of the
residue field, and any linear form, has exactly one solution. -/
theorem IsLubinTateSeries.existsUnique_isLubinTateInterpolant
    (hf : IsLubinTateSeries π (Nat.card (ResidueField O)) f)
    (hg : IsLubinTateSeries π (Nat.card (ResidueField O)) g) (hπ : Irreducible π) (a : σ → O) :
    ∃! H, IsLubinTateInterpolant f g a H := by
  obtain ⟨H, h, hu, _⟩ := exists_lubinTate_interpolation hπ hf hg O a
  simp only [← toMvPowerSeries_eq_subst] at h hu
  exact ⟨H, ⟨h.1, h.2.1, h.2.2⟩, fun G hG ↦
    hu G hG.constantCoeff_eq_zero hG.coeff_single hG.subst_eq⟩

/-- The solution of the interpolation problem for two Lubin–Tate series `f` and `g` for a
uniformizer and the linear form `a`. -/
def IsLubinTateSeries.interpolant (hf : IsLubinTateSeries π (Nat.card (ResidueField O)) f)
    (hg : IsLubinTateSeries π (Nat.card (ResidueField O)) g) (hπ : Irreducible π) (a : σ → O) :
    MvPowerSeries σ O :=
  (hf.existsUnique_isLubinTateInterpolant hg hπ a).choose

/-- `TauCeti.IsLubinTateSeries.interpolant` solves the interpolation problem. -/
theorem IsLubinTateSeries.isLubinTateInterpolant_interpolant
    (hf : IsLubinTateSeries π (Nat.card (ResidueField O)) f)
    (hg : IsLubinTateSeries π (Nat.card (ResidueField O)) g) (hπ : Irreducible π) (a : σ → O) :
    IsLubinTateInterpolant f g a (hf.interpolant hg hπ a) :=
  (hf.existsUnique_isLubinTateInterpolant hg hπ a).choose_spec.1

/-- Two solutions of the interpolation problem for the same linear form and Lubin–Tate series for a
uniformizer and the cardinality of the residue field agree. -/
theorem IsLubinTateInterpolant.unique (hf : IsLubinTateSeries π (Nat.card (ResidueField O)) f)
    (hg : IsLubinTateSeries π (Nat.card (ResidueField O)) g) (hπ : Irreducible π) {a : σ → O}
    {H G : MvPowerSeries σ O} (hH : IsLubinTateInterpolant f g a H)
    (hG : IsLubinTateInterpolant f g a G) : H = G :=
  hH.eq_of_irreducible hπ hf.coeff_one hg.constantCoeff_eq_zero hg.coeff_one hG

end Interpolant

end TauCeti
