/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.LubinTate.Divisor
public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.LubinTate.Eigenspace
import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Injective
import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.StandardCohomology
import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Untilt

/-!
# The fundamental exact sequence of an untilt on global sections

Let `B = B_[r,q s]` be the ring of functions on the relative period annulus with exponents in
`[r, q s]` (`TauCeti.RamifiedWittVector.IntervalRing`), where `r ≤ s`, and for `a : O` let `E(a)` be
the space of functions `b ∈ B` with `φ(b) = a b` (`TauCeti.RamifiedWittVector.frobeniusEigenspace`).
For `a = πⁿ` these are the global sections of `O(n)` on the relative Fargues–Fontaine curve; they
extend uniquely to all larger annuli by
`TauCeti.RamifiedWittVector.bijOn_intervalRingRestrict_frobeniusEigenspace`.

Let `Θ(y) ∈ E(π)` be the section of `O(1)` attached to an element `y`, and let `ξ` be the
distinguished element which generates its divisor near the exponent `ρ` of `ξ`
(`TauCeti.RamifiedWittVector.associated_teichmullerSeries_distinguishedElement`). If
`ρ ∈ [r, q s]`, and moreover `A⁺` contains `{f < 1}` and its `q`-power map is surjective, then
`B ⧸ (ξ)` is the untilt defined by `ξ`
(`TauCeti.RamifiedWittVector.IsDistinguishedAt.isLocalizationAway_quotientToIntervalRingQuotient`).
This file proves, without these two conditions on `A⁺`, that the sequence

`0 → E(a) → E(π a) → B ⧸ (ξ)`,

given by multiplication by `Θ(y)` and by reduction modulo `ξ`, is exact if `ρ ∈ [r, q s]`. For
`a = πⁿ` this is the sequence of global sections of `0 → O(n) → O(n + 1) → O_{S♯} → 0`, the twist by
`O(n)` of the sequence of Fargues and Scholze. For `n > 0` the last map is surjective because
`H¹(O(n)) = 0`. For `n = 0` it need not be surjective, and the sequence continues with `H¹(O)`. The
sequence of sheaves on the curve is not constructed here.

The proof first treats a fundamental annulus with exponents in `[t, q t]` for `t < ρ < q t`. There
`Θ(y)` is a unit times `ξ`, and it is a unit on the circle with exponent `t`, so the general results
on multiplication by an eigenvector apply
(`TauCeti.RamifiedWittVector.exact_frobeniusEigenspaceMul_frobeniusEigenspaceMk`,
`TauCeti.RamifiedWittVector.frobeniusEigenspaceMk_surjective`). The general case follows by
comparison with an annulus which contains both `[r, q s]` and `[t, q t]`: eigenvectors extend to it,
and divisibility by `ξ` can be tested on any annulus which contains the exponent `ρ`.

If `s < ρ < q r`, then two sections of `O(1)` whose divisor on the annulus with exponents in
`[r, q s]` is that of `ξ` differ by a unit `e` with `φ(e) = e`, that is by a unit of `H⁰(O)`. This
is the uniqueness in the description of untilts as sections of `O(1)` up to units.

## Main results

* `TauCeti.RamifiedWittVector.span_singleton_teichmullerSeries_eq`: the zero locus of `Θ(y)` is
  that of `ξ`, if `s < ρ < q r`.
* `TauCeti.RamifiedWittVector.toIntervalRing_distinguishedElement_dvd_teichmullerSeries`: the
  section `Θ(y)` is a multiple of `ξ` on every annulus.
* `TauCeti.RamifiedWittVector.associated_distinguishedElement_iff_exists_units`: the sections of
  `O(1)` with the zero locus of `ξ` are the multiples of `Θ(y)` by units of `H⁰(O)`, if
  `s < ρ < q r`.
* `TauCeti.RamifiedWittVector.frobeniusEigenspaceMul_teichmullerSeries_injective`,
  `TauCeti.RamifiedWittVector.exact_frobeniusEigenspaceMul_teichmullerSeries`,
  `TauCeti.RamifiedWittVector.frobeniusEigenspaceMk_distinguishedElement_surjective`: the exact
  sequence of the untilt defined by `ξ`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Propositions II.2.3 and II.2.4, pp. 60–61.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing
open Ideal (span)

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type*}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c r s ρ : ℝ}
  {hpow : IsPowMul f} {hπ : algebraMap O A π = 0} {hc : c ∈ Set.Ioo 0 1} {hr : 0 < r} {hrs : r ≤ s}
  [PerfectRing A (Nat.card (ResidueField O))] {A' : Subalgebra O A}
  (hA' : ∀ a : A', f (algebraMap A' A a) ≤ 1) {g : PowerSeries O}
  (hlog : HasRamifiedHondaLog π (Nat.card (ResidueField O)) g) {ε : PowerSeries O →ₐ[O] A'}

local notation "q" => Nat.card (ResidueField O)

/-- The interval ring of an interval. -/
local notation "B[" hr ", " hs "]" => IntervalRing hpow hπ hc hr hs

/-- Multiplication by `q` preserves positive exponents. -/
local notation "q*" hr:max => mul_pos (Iff.mpr Nat.cast_pos (Nat.card_pos (α := ResidueField O))) hr

/-- Multiplication by `q` increases positive exponents. -/
local notation "≤q*" hr:max => le_mul_of_one_le_left (le_of_lt hr)
  (Iff.mpr Nat.one_le_cast (Nat.card_pos (α := ResidueField O)))

/-- Multiplication by `q` preserves inequalities of exponents. -/
local notation "mono" hrs:max =>
  mul_le_mul_of_nonneg_left hrs (Nat.cast_nonneg (Nat.card (ResidueField O)))

/-- The Teichmüller series in the interval ring. -/
local notation "Θ[" hr ", " hs "]" => teichmullerSeries hpow hπ hc hr hs

/-- The distinguished element which generates the divisor of `Θ(ε(X))` near its exponent `ρ`. -/
local notation "ξ" => IsLubinTateSeries.distinguishedElement
  (hlog.isLubinTateSeries_natCard_residueField Fact.out Fact.out) ε

/-- The map from integral Witt vectors to the interval ring. -/
local notation "ι[" hr ", " hs "]" => toIntervalRing hpow hπ hc hr hs hA'

include hA' hlog

/-! ### The zero locus of the Teichmüller series -/

/-- On the annulus with exponents in `[r, q s]`, the series `Θ(y)` is a unit times `ξ`, if the
exponent `ρ` of `ξ` satisfies `s < ρ < q r`. -/
private theorem associated_teichmullerSeries_toIntervalRing (h : IsDistinguishedAt f c ρ ξ)
    (hrs : r ≤ s) (hsρ : s < ρ) (hρr : ρ < q * r) :
    Associated (Θ[hr, q*(hr.trans_le hrs)] (ε .X : A)) (ι[hr, q*(hr.trans_le hrs)] ξ) := by
  have hq : (1 : ℝ) < q := Nat.one_lt_cast.2 Finite.one_lt_card
  have hq₀ := one_pos.trans hq
  have hs := hr.trans_le hrs
  exact associated_teichmullerSeries_distinguishedElement hA' hlog h hρr
    ((hρr.trans_le (by gcongr)).trans (lt_mul_of_one_lt_left (mul_pos hq₀ hs) hq))
    ((hrs.trans_lt hsρ).trans (lt_mul_of_one_lt_left (hs.trans hsρ) hq)) (by gcongr)

/-- **The zero locus of the section `Θ(y)` of `O(1)` is that of `ξ`**: the two functions generate
the same ideal of `B_[r,q s]`, if the exponent `ρ` of `ξ` satisfies `s < ρ < q r`. -/
theorem span_singleton_teichmullerSeries_eq (h : IsDistinguishedAt f c ρ ξ) (hrs : r ≤ s)
    (hsρ : s < ρ) (hρr : ρ < q * r) :
    span {Θ[hr, q*(hr.trans_le hrs)] (ε .X : A)} = span {ι[hr, q*(hr.trans_le hrs)] ξ} :=
  have h := associated_teichmullerSeries_toIntervalRing hA' hlog h hrs hsρ hρr
  le_antisymm (Ideal.span_singleton_le_span_singleton.2 h.symm.dvd)
    (Ideal.span_singleton_le_span_singleton.2 h.dvd)

omit [Fact (maximalIdeal O = Ideal.span {π})] [Fact (π ∈ nonZeroDivisors O)]
  [PerfectRing A (Nat.card (ResidueField O))] hlog in
/-- If `x` has exponent `ρ`, then there is a fundamental annulus with exponents in `[t, q t]` and
`t < ρ < q t`. -/
private theorem exists_lt_lt_mul {x : RamifiedWittVector π A'} (h : IsDistinguishedAt f c ρ x)
    (hc : c ∈ Set.Ioo 0 1) : ∃ t : ℝ, 0 < t ∧ t < ρ ∧ ρ < q * t := by
  have hq : (1 : ℝ) < q := Nat.one_lt_cast.2 Finite.one_lt_card
  have hρ := h.exponent_pos (apply_nonneg f _) (by simpa using hA' (x.coeff 0)) hc
  obtain ⟨t, ht, htρ⟩ := exists_between (div_lt_self hρ hq)
  exact ⟨t, (div_pos hρ (one_pos.trans hq)).trans ht, htρ,
    (div_lt_iff₀' (one_pos.trans hq)).1 ht⟩

/-- **The section `Θ(y)` vanishes on the zero locus of `ξ`**: on every annulus, `Θ(y)` is a multiple
of `ξ`. -/
theorem toIntervalRing_distinguishedElement_dvd_teichmullerSeries {hs : 0 < s}
    (h : IsDistinguishedAt f c ρ ξ) (hrs : r ≤ s) : ι[hr, hs] ξ ∣ Θ[hr, hs] (ε .X : A) := by
  obtain ⟨t, ht, htρ, hρt⟩ := exists_lt_lt_mul hA' h hc
  have hR : 0 < min r t := lt_min hr ht
  have hS : 0 < max s (q * t) := lt_max_of_lt_left hs
  -- Compare with `[t, q t]` on an annulus which contains both.
  have hdvd : ι[hR, hS] ξ ∣ Θ[hR, hS] (ε .X : A) := by
    rw [← h.toIntervalRing_dvd_intervalRingRestrict_iff (min_le_right r t) (≤q*ht)
      (le_max_right s (q * t)) (PerfectRing.bijective_frobenius (R := A) (p := q)).surjective
      ⟨htρ.le, hρt.le⟩, intervalRingRestrict_teichmullerSeries]
    exact (associated_teichmullerSeries_toIntervalRing hA' hlog h le_rfl htρ hρt).symm.dvd
  simpa only [intervalRingRestrict_toIntervalRing, intervalRingRestrict_teichmullerSeries] using
    map_dvd (intervalRingRestrict hpow hπ hc hR hS (min_le_left r t) hrs (le_max_left s (q * t)))
      hdvd

/-- The restriction of `Θ(y)` to `[r, s]` is a unit, if `s < ρ < q r`. -/
private theorem isUnit_intervalRingRestrict_teichmullerSeries (h : IsDistinguishedAt f c ρ ξ)
    (hsρ : s < ρ) (hρr : ρ < q * r) :
    IsUnit (intervalRingRestrict hpow hπ hc hr _ le_rfl hrs (≤q*(hr.trans_le hrs))
      (Θ[hr, q*(hr.trans_le hrs)] (ε .X : A))) := by
  rw [intervalRingRestrict_teichmullerSeries]
  exact isUnit_teichmullerSeries hA' hlog h hρr (hρr.trans_le (by gcongr)) (hrs.trans_lt hsρ) hsρ

/-- **Sections of `O(1)` with the same zero locus.** Suppose that the exponent `ρ` of `ξ` satisfies
`s < ρ < q r`. An eigenvector `ϑ'` for the eigenvalue `π` on the annulus with exponents in
`[r, q s]` has the same divisor as `ξ` exactly when it is `Θ(y)` times a unit `e` which is invariant
under the Frobenius. -/
theorem associated_distinguishedElement_iff_exists_units (h : IsDistinguishedAt f c ρ ξ)
    (hsρ : s < ρ) (hρr : ρ < q * r) {ϑ' : B[hr, q*(hr.trans_le hrs)]}
    (hϑ' : ϑ' ∈ frobeniusEigenspace hpow hπ hc hr hrs π) :
    Associated (ι[hr, q*(hr.trans_le hrs)] ξ) ϑ' ↔ ∃ e : (B[hr, q*(hr.trans_le hrs)])ˣ,
      (e : B[hr, q*(hr.trans_le hrs)]) ∈ frobeniusEigenspace hpow hπ hc hr hrs 1 ∧
        Θ[hr, q*(hr.trans_le hrs)] (ε .X : A) * e = ϑ' := by
  rw [← associated_iff_exists_units_mem_frobeniusEigenspace
    (teichmullerSeries_mem_frobeniusEigenspace _) hϑ'
    (isUnit_intervalRingRestrict_teichmullerSeries hA' hlog h hsρ hρr).mem_nonZeroDivisors]
  have h := associated_teichmullerSeries_toIntervalRing (hpow := hpow) (hπ := hπ) (hc := hc)
    (hr := hr) hA' hlog h hrs hsρ hρr
  exact ⟨h.trans, h.symm.trans⟩

/-! ### The fundamental exact sequence -/

/-- **The fundamental exact sequence, injectivity**: multiplication by `Θ(y)` is injective on
eigenvectors, on every annulus with exponents in `[r, q s]`. -/
theorem frobeniusEigenspaceMul_teichmullerSeries_injective (h : IsDistinguishedAt f c ρ ξ) (a : O) :
    Function.Injective (frobeniusEigenspaceMul (hpow := hpow) (hπ := hπ) (hc := hc) (hr := hr)
      (hrs := hrs) (teichmullerSeries_mem_frobeniusEigenspace (ε .X : A)) a) := by
  obtain ⟨t, ht, htρ, hρt⟩ := exists_lt_lt_mul hA' h hc
  have hR : 0 < min r t := lt_min hr ht
  have hRS : min r t ≤ max s t := (min_le_right _ _).trans (le_max_right _ _)
  refine (injective_iff_map_eq_zero _).2 fun b hb ↦ Subtype.ext ?_
  have hb : Θ[hr, q*(hr.trans_le hrs)] (ε .X : A) * (b : B[hr, q*(hr.trans_le hrs)]) = 0 := by
    simpa using congrArg Subtype.val hb
  -- Extend `b` to an annulus which contains the circle with exponent `t`, where `Θ(y)` is a unit.
  obtain ⟨b', -, hb'⟩ := (bijOn_intervalRingRestrict_frobeniusEigenspace (hr := hR) (hrs := hRS) a
    (min_le_left r t) hrs (le_max_left s t)).surjOn b.property
  have hΘ : Θ[hR, q*(hR.trans_le hRS)] (ε .X : A) * b' = 0 := by
    refine intervalRingRestrict_injective (min_le_left r t) (hrs.trans (≤q*(hr.trans_le hrs)))
      (mono (le_max_left s t)) ?_
    rw [map_mul, intervalRingRestrict_teichmullerSeries, hb', hb, map_zero]
  have ht' : t ≤ q * max s t := (le_max_right s t).trans (≤q*(hR.trans_le hRS))
  have hb₀ : b' = 0 := by
    refine intervalRingRestrict_injective (min_le_right r t) le_rfl ht' ?_
    rw [map_zero]
    refine ((isUnit_teichmullerSeries hA' hlog h hρt hρt htρ htρ).mul_right_eq_zero).1 ?_
    rw [← intervalRingRestrict_teichmullerSeries (min_le_right r t) le_rfl ht', ← map_mul, hΘ,
      map_zero]
  rw [← hb', hb₀, map_zero, Submodule.coe_zero]

/-- **The fundamental exact sequence, exactness in the middle**: if the exponent of `ξ` lies in
`[r, q s]`, then an eigenvector on this annulus for the eigenvalue `π a` vanishes modulo `ξ` exactly
when it is `Θ(y)` times an eigenvector for the eigenvalue `a`. -/
theorem exact_frobeniusEigenspaceMul_teichmullerSeries (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∈ Set.Icc r (q * s)) (a : O) :
    Function.Exact (frobeniusEigenspaceMul (teichmullerSeries_mem_frobeniusEigenspace (ε .X : A)) a)
      (frobeniusEigenspaceMk hpow hπ hc hr hrs (span {ι[hr, q*(hr.trans_le hrs)] ξ}) (π * a)) := by
  obtain ⟨t, ht, htρ, hρt⟩ := exists_lt_lt_mul hA' h hc
  have hR : 0 < min r t := lt_min hr ht
  have hRS : min r t ≤ max s t := (min_le_right _ _).trans (le_max_right _ _)
  have hsurj := (PerfectRing.bijective_frobenius (R := A) (p := q)).surjective
  intro b
  rw [frobeniusEigenspaceMk_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  constructor
  · intro hb
    obtain ⟨b', hb'E, hb'⟩ := (bijOn_intervalRingRestrict_frobeniusEigenspace (hr := hR)
      (hrs := hRS) (π * a) (min_le_left r t) hrs (le_max_left s t)).surjOn b.property
    -- Extend `b` to an annulus which contains `[t, q t]`, and divide by `Θ(y)` on `[t, q t]`.
    rw [← hb', h.toIntervalRing_dvd_intervalRingRestrict_iff _ _ _ hsurj hρ,
      ← h.toIntervalRing_dvd_intervalRingRestrict_iff (min_le_right r t) (≤q*ht)
        (mono (le_max_right s t)) hsurj ⟨htρ.le, hρt.le⟩] at hb
    obtain ⟨d, hd⟩ :=
      (associated_teichmullerSeries_toIntervalRing hA' hlog h le_rfl htρ hρt).dvd.trans hb
    have hdE : d ∈ frobeniusEigenspace hpow hπ hc ht le_rfl a := by
      refine (mul_mem_frobeniusEigenspace_iff (teichmullerSeries_mem_frobeniusEigenspace (ε .X : A))
        (isUnit_intervalRingRestrict_teichmullerSeries hA' hlog h htρ hρt).mem_nonZeroDivisors).1 ?_
      rw [← hd]
      exact intervalRingRestrict_mem_frobeniusEigenspace hb'E (min_le_right r t) le_rfl
        (le_max_right s t)
    obtain ⟨d', hd'E, hd'⟩ := (bijOn_intervalRingRestrict_frobeniusEigenspace (hr := hR)
      (hrs := hRS) a (min_le_right r t) le_rfl (le_max_right s t)).surjOn hdE
    have hbd : b' = Θ[hR, q*(hR.trans_le hRS)] (ε .X : A) * d' := by
      refine intervalRingRestrict_injective (min_le_right r t) (≤q*ht)
        (mono (le_max_right s t)) ?_
      rw [map_mul, intervalRingRestrict_teichmullerSeries, hd', hd]
    refine ⟨⟨_, intervalRingRestrict_mem_frobeniusEigenspace hd'E (min_le_left r t) hrs
      (le_max_left s t)⟩, Subtype.ext ?_⟩
    rw [coe_frobeniusEigenspaceMul, ← hb', hbd, map_mul, intervalRingRestrict_teichmullerSeries]
  · rintro ⟨d, rfl⟩
    rw [coe_frobeniusEigenspaceMul]
    exact (toIntervalRing_distinguishedElement_dvd_teichmullerSeries hA' hlog h
      (hrs.trans (≤q*(hr.trans_le hrs)))).mul_right _

/-- The surjectivity of the last map of the fundamental exact sequence on a fundamental annulus with
exponents in `[r, q r]`, for `r < ρ < q r`. -/
private theorem frobeniusEigenspaceMk_distinguishedElement_surjective_aux
    (h : IsDistinguishedAt f c ρ ξ) (hrρ : r < ρ) (hρr : ρ < q * r) {m : ℕ} (hm : 0 < m) :
    Function.Surjective (frobeniusEigenspaceMk hpow hπ hc hr le_rfl
      (span {ι[hr, q*(hr.trans_le le_rfl)] ξ}) (π * π ^ m)) := by
  rw [← span_singleton_teichmullerSeries_eq hA' hlog h le_rfl hrρ hρr]
  refine frobeniusEigenspaceMk_surjective (teichmullerSeries_mem_frobeniusEigenspace _)
    (isUnit_intervalRingRestrict_teichmullerSeries hA' hlog h hrρ hρr) ?_
  simpa only [boundaryFrobenius_apply, boundaryRestrict_apply] using
    boundaryFrobenius_sub_smul_boundaryRestrict_surjective (hpow := hpow) (hπ := hπ) (hc := hc)
      (hr := hr) hm

/-- **The fundamental exact sequence, surjectivity**: for `m > 0`, every element of
`B_[r,q s] ⧸ (ξ)` is the class of an eigenvector for the eigenvalue `π ^ (m + 1)`. -/
theorem frobeniusEigenspaceMk_distinguishedElement_surjective (h : IsDistinguishedAt f c ρ ξ)
    {m : ℕ} (hm : 0 < m) :
    Function.Surjective (frobeniusEigenspaceMk hpow hπ hc hr hrs
      (span {ι[hr, q*(hr.trans_le hrs)] ξ}) (π * π ^ m)) := by
  intro z
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hrs' : r ≤ q * s := hrs.trans (≤q*(hr.trans_le hrs))
  by_cases hρ : ρ ∈ Set.Icc r (q * s)
  swap
  · -- The element `ξ` is a unit, and the quotient is zero.
    refine ⟨0, ?_⟩
    rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_eq_top.2
      (h.isUnit_toIntervalRing hpow hπ hc hr _ hA' (by rwa [Set.uIcc_of_le hrs']))]
    exact Submodule.mem_top
  obtain ⟨t, ht, htρ, hρt⟩ := exists_lt_lt_mul hA' h hc
  have hR : 0 < min r t := lt_min hr ht
  have hRS : min r t ≤ max s t := (min_le_right _ _).trans (le_max_right _ _)
  have hsurj := (PerfectRing.bijective_frobenius (R := A) (p := q)).surjective
  -- Lift `b` modulo `ξ` to an annulus which contains both `[r, q s]` and `[t, q t]`.
  obtain ⟨z, hz⟩ := (h.quotientMap_intervalRingRestrict_bijective hpow hπ hc hR
    (q*(hR.trans_le hRS)) hA' (min_le_left r t) hrs' (mono (le_max_left s t)) hsurj hρ).surjective
    (Ideal.Quotient.mk _ b)
  obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [Ideal.quotientMap_mk, RingHom.coe_coe] at hz
  -- Solve the problem on `[t, q t]`, and extend the solution.
  obtain ⟨e, he⟩ := frobeniusEigenspaceMk_distinguishedElement_surjective_aux (hr := ht) hA' hlog h
    htρ hρt hm (Ideal.Quotient.mk _ (intervalRingRestrict hpow hπ hc hR (q*(hR.trans_le hRS))
      (min_le_right r t) (≤q*ht) (mono (le_max_right s t)) b'))
  obtain ⟨e', he'E, he'⟩ := (bijOn_intervalRingRestrict_frobeniusEigenspace (hr := hR)
    (hrs := hRS) _ (min_le_right r t) le_rfl (le_max_right s t)).surjOn e.property
  rw [frobeniusEigenspaceMk_apply, ← he', Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← map_sub,
    Ideal.mem_span_singleton, h.toIntervalRing_dvd_intervalRingRestrict_iff _ _ _ hsurj
      ⟨htρ.le, hρt.le⟩] at he
  have he := map_dvd (intervalRingRestrict hpow hπ hc hR (q*(hR.trans_le hRS)) (min_le_left r t)
    hrs' (mono (le_max_left s t))) he
  rw [map_sub, intervalRingRestrict_toIntervalRing] at he
  refine ⟨⟨_, intervalRingRestrict_mem_frobeniusEigenspace he'E (min_le_left r t) hrs
    (le_max_left s t)⟩, ?_⟩
  rw [frobeniusEigenspaceMk_apply, ← hz]
  exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 (Ideal.mem_span_singleton.2 he)

end TauCeti.RamifiedWittVector
