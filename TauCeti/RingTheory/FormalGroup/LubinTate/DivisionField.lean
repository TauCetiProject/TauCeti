/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.Polynomial.Eisenstein.Distinguished
public import TauCeti.RingTheory.FormalGroup.LubinTate.FormalModule
public import TauCeti.RingTheory.FormalGroup.LubinTate.PrimitiveDivisionPolynomial
public import TauCeti.RingTheory.PowerSeries.Weierstrass.AevalRoot
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.RingTheory.Polynomial.Distinguished
import TauCeti.RingTheory.FormalGroup.Basic

/-!
# Lubin–Tate division fields

Let `O` be a discrete valuation ring with fraction field `K`, residue field of cardinality `q`
and uniformizer `π`, and let `f` be a Lubin–Tate polynomial for `π`: monic of degree `q`, with
zero constant coefficient, linear coefficient `π` and reduction `X ^ q`. Write `f^{∘m}` for its
`m`-th iterate. Let `t` be a root of `f^{∘m}` in an extension of `K` that is not a root of
`f^{∘(m-1)}`. Then:

* `K(t)` has degree `(q - 1) q ^ (m - 1)` over `K`
  (`TauCeti.IsLubinTatePolynomial.finrank_adjoin_eq`). Writing `f = X h`, the point
  `f^{∘(m-1)}(t)` is a nonzero root of `f`, so `t` is a root of `h(f^{∘(m-1)})`, which is
  Eisenstein of that degree: it reduces to a power of `X` and has constant coefficient `π`.
* When `O` is complete, every root of `f^{∘m}` is a polynomial in `t` with coefficients in `O`
  (`TauCeti.IsLubinTatePolynomial.mem_adjoin_of_aeval_iterate_eq_zero`), so `K(t)` contains all
  of them. The roots of `f^{∘m}` are the `π ^ m`-torsion of the Lubin–Tate formal module `F_f`,
  on which `a ∈ O` acts by evaluating its endomorphism `[a]_f`. Since `f^{∘m}` is distinguished,
  power series over `O` can be evaluated at its roots
  (`Polynomial.IsDistinguishedAt.aevalRoot`), and `a ↦ [a]_f(t)` is a map from `O` to the roots
  of `f^{∘m}`. It is injective modulo `π ^ m`: since `F_f(X, Y) - Y` is `X` times a unit,
  `[a]_f(t) - [b]_f(t)` is a unit multiple of `[a - b]_f(t)`, and `[π ^ k u]_f(t)` with `u` a unit
  and `k < m` is nonzero because `[π ^ k]_f(t) = f^{∘k}(t)` is. As `O ⧸ (π ^ m)` has `q ^ m`
  elements and `f^{∘m}` has at most `q ^ m` roots, every root is some `[a]_f(t)`, and these are
  polynomials in `t`.

For a nonarchimedean local field `K` these give `finrank_adjoin_primitive_lubinTate_root`, the
degree and splitting statement of Lubin and Tate's Theorem 2. For `K = ℚ_p` and
`f = (1 + X) ^ p - 1` it is the irreducibility of the `p ^ m`-th cyclotomic polynomial over `ℚ_p`.

## Main results

* `TauCeti.IsLubinTatePolynomial.finrank_adjoin_eq`: the degree of a primitive root.
* `TauCeti.IsLubinTatePolynomial.formalModule_act_pow`: `[π ^ k]_f` is the `k`-th iterate of `f`.
* `TauCeti.IsLubinTatePolynomial.aeval_aevalRoot_formalModule_act`,
  `TauCeti.IsLubinTatePolynomial.aevalRoot_formalModule_act_mul`: `[a]_f` maps roots of the
  `m`-th iterate to roots, and `[a b]_f(s) = [a]_f([b]_f(s))`.
* `TauCeti.IsLubinTatePolynomial.sub_mem_of_aevalRoot_act_eq`: for a primitive root `t`,
  `[a]_f(t)` determines `a` modulo `π ^ m`.
* `TauCeti.IsLubinTatePolynomial.exists_aevalRoot_formalModule_act_eq`: every root of the
  iterate is `[a]_f(t)` for a primitive root `t` and some `a ∈ O`.
* `TauCeti.IsLubinTatePolynomial.mem_adjoin_of_aeval_iterate_eq_zero`: a primitive root
  generates all roots of the iterate.
* `TauCeti.finrank_adjoin_primitive_lubinTate_root`: both statements over a nonarchimedean local
  field, inside an algebraic closure.

## References

* J. Lubin and J. Tate, *Formal complex multiplication in local fields*, Ann. of Math. 81
  (1965), 380–387, Theorem 2 and its proof.
* T. Yoshida, *Local class field theory via Lubin–Tate theory*, Ann. Fac. Sci. Toulouse Math.
  (6) 17 (2008), 411–438, Lemma 3.4.
-/

public section

noncomputable section

open Polynomial IsLocalRing
open scoped IntermediateField

namespace TauCeti

/-- The binomial `X ^ q + π X` is a Lubin–Tate polynomial for `π` when `π` lies in the maximal
ideal and `q ≥ 2`. -/
theorem isLubinTatePolynomial_uniformizerPolynomial {O : Type*} [CommRing O] [IsLocalRing O]
    {π : O} (hπ : π ∈ maximalIdeal O) {q : ℕ} (hq : 2 ≤ q) :
    IsLubinTatePolynomial π q (LubinTate.uniformizerPolynomial π q) where
  monic := by
    simpa using (LubinTate.isMonicOfDegree_iterate_comp_uniformizerPolynomial π q 1 hq).monic
  isLubinTateSeries := by
    rw [LubinTate.coe_uniformizerPolynomial]
    exact isLubinTateSeries_C_mul_X_add_X_pow hπ hq

namespace IsLubinTatePolynomial

/-! ### Iterates -/

section Iterate

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {q : ℕ} {f : O[X]}
  {B : Type*} [CommRing B] [Algebra O B]

/-- The `m`-th iterate of a Lubin–Tate polynomial of degree `q` is monic of degree `q ^ m`. -/
theorem isMonicOfDegree_iterate (hf : IsLubinTatePolynomial π q f) (m : ℕ) :
    (f.comp^[m] X).IsMonicOfDegree (q ^ m) :=
  IsMonicOfDegree.iterate_comp ⟨hf.natDegree_eq, hf.monic⟩ m

/-- The `m`-th iterate of a Lubin–Tate polynomial reduces to `X ^ q ^ m`. -/
theorem map_residue_iterate (hf : IsLubinTatePolynomial π q f) (m : ℕ) :
    (f.comp^[m] X).map (residue O) = X ^ q ^ m := by
  rw [map_iterate_comp, hf.map_residue, map_X, iterate_comp_X_pow]

/-- A root of an iterate of a Lubin–Tate polynomial is a root of every higher iterate. -/
theorem aeval_iterate_eq_zero_of_le (hf : IsLubinTatePolynomial π q f) {k n : ℕ} (hkn : k ≤ n)
    {t : B} (ht : aeval t (f.comp^[k] X) = 0) : aeval t (f.comp^[n] X) = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hkn
  rw [Function.iterate_add_apply, aeval_def, iterate_comp_eval₂, ← aeval_def, ht]
  exact Function.iterate_fixed (by simp [eval₂_at_zero, hf.coeff_zero]) j

/-- The iterates of a Lubin–Tate polynomial vanish at `0`. -/
theorem aeval_zero_iterate (hf : IsLubinTatePolynomial π q f) (n : ℕ) :
    aeval (0 : B) (f.comp^[n] X) = 0 :=
  hf.aeval_iterate_eq_zero_of_le n.zero_le (aeval_X 0)

/-- A Lubin–Tate polynomial for a nonunit has degree at least `2`. -/
theorem two_le (hπ : ¬IsUnit π) (hf : IsLubinTatePolynomial π q f) : 2 ≤ q := by
  have hq := hf.isLubinTateSeries.exponent_ne_zero
  by_contra h
  obtain rfl : q = 1 := by omega
  apply hπ
  rw [← hf.coeff_one, ← hf.natDegree_eq, coeff_natDegree, hf.monic.leadingCoeff]
  exact isUnit_one

/-- The iterates of a Lubin–Tate polynomial are distinguished at the maximal ideal. -/
theorem isDistinguishedAt_iterate (hf : IsLubinTatePolynomial π q f) (m : ℕ) :
    Polynomial.IsDistinguishedAt (f.comp^[m] X) (maximalIdeal O) :=
  .of_monic_of_map_residue_eq_X_pow (hf.isMonicOfDegree_iterate m).monic
    (by rw [hf.map_residue_iterate, (hf.isMonicOfDegree_iterate m).natDegree_eq])

end Iterate

/-! ### The degree of a primitive root -/

section Degree

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {π : O} {q : ℕ}
  {f : O[X]}

/-- The primitive factor: the level-`m + 1` iterate is the level-`m` iterate times an Eisenstein
polynomial of degree `(q - 1) q ^ m`. -/
private theorem exists_isEisensteinAt_factor (hπ : Irreducible π)
    (hf : IsLubinTatePolynomial π q f) (m : ℕ) :
    ∃ g : O[X], g.IsMonicOfDegree ((q - 1) * q ^ m) ∧ g.IsEisensteinAt (maximalIdeal O) ∧
      f.comp^[m + 1] X = f.comp^[m] X * g := by
  obtain ⟨h, hfh⟩ := X_dvd_iff.mpr hf.coeff_zero
  have hq : q ≠ 0 := hf.isLubinTateSeries.exponent_ne_zero
  have hdeg : h.IsMonicOfDegree (q - 1) := by
    refine (isMonicOfDegree_X O).of_mul_left ?_
    rw [← hfh, Nat.add_sub_cancel' (Nat.one_le_iff_ne_zero.mpr hq)]
    exact ⟨hf.natDegree_eq, hf.monic⟩
  have hred : h.map (residue O) = X ^ (q - 1) := by
    have h₁ := hf.map_residue
    rw [hfh, Polynomial.map_mul, map_X] at h₁
    refine mul_left_cancel₀ (X_ne_zero (R := ResidueField O)) ?_
    rw [h₁, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hq)]
  have h₀ : h.coeff 0 = π := by simpa [hfh, coeff_X_mul] using hf.coeff_one
  have hg := hdeg.comp (pow_ne_zero m hq) (hf.isMonicOfDegree_iterate m)
  have hgred : (h.comp (f.comp^[m] X)).map (residue O) = X ^ ((q - 1) * q ^ m) := by
    rw [map_comp, hred, hf.map_residue_iterate, X_pow_comp, ← pow_mul, mul_comm]
  refine ⟨_, hg, hg.monic.isEisensteinAt_of_mem_of_notMem (maximalIdeal.isMaximal O).ne_top
    (fun hi ↦ coeff_mem_maximalIdeal_of_map_residue_eq_X_pow hgred (hi.trans_eq hg.natDegree_eq))
    ?_, ?_⟩
  · have h0 : (f.comp^[m] X).eval 0 = 0 := by
      rw [← coe_aeval_eq_eval]
      exact hf.aeval_zero_iterate m
    rw [coeff_zero_eq_eval_zero, eval_comp, h0, ← coeff_zero_eq_eval_zero, h₀]
    exact hπ.notMem_maximalIdeal_sq
  · rw [Function.iterate_succ_apply', hfh, mul_comp, X_comp]

/-- **The degree of a primitive Lubin–Tate root.** If `t` is a root of the `m`-th iterate of a
Lubin–Tate polynomial for a uniformizer `π`, but not of the `(m - 1)`-st, then `K(t)` has degree
`(q - 1) q ^ (m - 1)` over the fraction field `K` of `O`. -/
theorem finrank_adjoin_eq {K L : Type*} [Field K] [Algebra O K] [IsFractionRing O K] [Field L]
    [Algebra O L] [Algebra K L] [IsScalarTower O K L] (hπ : Irreducible π)
    (hf : IsLubinTatePolynomial π q f) {m : ℕ} {t : L} (ht : aeval t (f.comp^[m] X) = 0)
    (ht' : aeval t (f.comp^[m - 1] X) ≠ 0) :
    Module.finrank K K⟮t⟯ = (q - 1) * q ^ (m - 1) := by
  obtain _ | m := m
  · exact absurd ht ht'
  obtain ⟨g, hg, hgE, hfg⟩ := exists_isEisensteinAt_factor hπ hf m
  have hgt : aeval t g = 0 := by
    rw [hfg, map_mul] at ht
    exact (mul_eq_zero.mp ht).resolve_left (by simpa using ht')
  have hq := hf.two_le hπ.not_isUnit
  have hirr : Irreducible (g.map (algebraMap O K)) :=
    hg.monic.irreducible_iff_irreducible_map_fraction_map.mp
      (hgE.irreducible (maximalIdeal.isMaximal O).isPrime hg.monic.isPrimitive
        (by rw [hg.natDegree_eq]; exact Nat.mul_pos (by omega) (by positivity)))
  have hgt' : aeval t (g.map (algebraMap O K)) = 0 := by rwa [aeval_map_algebraMap]
  rw [IntermediateField.adjoin.finrank ⟨_, hg.monic.map _, by rwa [← aeval_def]⟩,
    ← minpoly.eq_of_irreducible_of_monic hirr hgt' (hg.monic.map _), hg.monic.natDegree_map,
    hg.natDegree_eq, Nat.add_sub_cancel]

end Degree

/-! ### All roots of the iterate are polynomials in a primitive root -/

section Splitting

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {π : O} {q : ℕ}
  {f : O[X]} {B : Type*} [CommRing B] [Algebra O B]

variable (hπ : Irreducible π) (hf : IsLubinTatePolynomial π (Nat.card (ResidueField O)) f)
include hπ hf

/-- `[π ^ k]_f` is the `k`-th iterate of `f`. -/
theorem formalModule_act_pow (k : ℕ) :
    ((hf.isLubinTateSeries.formalModule hπ).act (π ^ k)).toPowerSeries =
      ((f.comp^[k] X : O[X]) : PowerSeries O) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : PowerSeries.HasSubst ((f.comp^[k] X : O[X]) : PowerSeries O) :=
      .of_constantCoeff_zero' (by
        simpa [coeff_zero_eq_eval_zero] using hf.aeval_zero_iterate (B := O) k)
    rw [pow_succ', FormalModule.act_mul_toPowerSeries, ih,
      IsLubinTateSeries.formalModule_act_uniformizer, PowerSeries.subst_coe hk,
      Function.iterate_succ_apply', comp_eq_aeval]
    simpa [coeToPowerSeries.algHom_apply] using
      aeval_algHom_apply (coeToPowerSeries.algHom (R := O) O) (f.comp^[k] X) f

variable [IsAdicComplete (maximalIdeal O) O] {m : ℕ}

/-- `[a]_f` maps roots of the `m`-th iterate to roots of the `m`-th iterate. -/
theorem aeval_aevalRoot_formalModule_act {s : B} (hs : aeval s (f.comp^[m] X) = 0) (a : O) :
    aeval ((hf.isDistinguishedAt_iterate m).aevalRoot hs
      ((hf.isLubinTateSeries.formalModule hπ).act a).toPowerSeries) (f.comp^[m] X) = 0 := by
  set ρ := hf.isLubinTateSeries.formalModule hπ
  rw [Polynomial.IsDistinguishedAt.aeval_aevalRoot _ _ _ (ρ.act a).hasSubst,
    ← formalModule_act_pow hπ hf, ← ρ.act_mul_toPowerSeries, mul_comm, ρ.act_mul_toPowerSeries,
    Polynomial.IsDistinguishedAt.aevalRoot_subst _ _ (ρ.act _).hasSubst (by
      rw [formalModule_act_pow hπ hf, Polynomial.IsDistinguishedAt.aevalRoot_coe, hs,
        hf.aeval_zero_iterate])]
  exact (hf.isDistinguishedAt_iterate m).aevalRoot_eq_zero _
    (by rw [formalModule_act_pow hπ hf, Polynomial.IsDistinguishedAt.aevalRoot_coe, hs])
    (ρ.act a).zero_constantCoeff

/-- Evaluating `[a b]_f` at a root `s` of the `m`-th iterate is evaluating `[a]_f` at `[b]_f(s)`.
-/
theorem aevalRoot_formalModule_act_mul {s : B} (hs : aeval s (f.comp^[m] X) = 0) (a b : O) :
    (hf.isDistinguishedAt_iterate m).aevalRoot hs
        ((hf.isLubinTateSeries.formalModule hπ).act (a * b)).toPowerSeries =
      (hf.isDistinguishedAt_iterate m).aevalRoot (aeval_aevalRoot_formalModule_act hπ hf hs b)
        ((hf.isLubinTateSeries.formalModule hπ).act a).toPowerSeries := by
  rw [FormalModule.act_mul_toPowerSeries, Polynomial.IsDistinguishedAt.aevalRoot_subst _ _
    ((hf.isLubinTateSeries.formalModule hπ).act b).hasSubst]

/-- If `t` is a root of the `m`-th iterate but not of the `(m - 1)`-st, then `[a]_f(t)` determines
`a` modulo `π ^ m`. -/
theorem sub_mem_of_aevalRoot_act_eq [IsDomain B] {t : B}
    (ht : aeval t (f.comp^[m] X) = 0) (ht' : aeval t (f.comp^[m - 1] X) ≠ 0) {a b : O}
    (hab : (hf.isDistinguishedAt_iterate m).aevalRoot ht
        ((hf.isLubinTateSeries.formalModule hπ).act a).toPowerSeries =
      (hf.isDistinguishedAt_iterate m).aevalRoot ht
        ((hf.isLubinTateSeries.formalModule hπ).act b).toPowerSeries) :
    a - b ∈ Ideal.span {π ^ m} := by
  set H := hf.isDistinguishedAt_iterate m
  set ρ := hf.isLubinTateSeries.formalModule hπ
  obtain ⟨u, hu, h⟩ := ρ.exists_act_sub_act_eq_mul a b
  have h₀ : H.aevalRoot ht (ρ.act (a - b)).toPowerSeries = 0 := by
    have h' := congrArg (H.aevalRoot ht) h
    rw [map_sub, hab, sub_self, map_mul, eq_comm] at h'
    exact (mul_eq_zero.mp h').resolve_right (hu.map _).ne_zero
  by_contra hmem
  have hne : a - b ≠ 0 := fun h ↦ hmem (by rw [h]; exact zero_mem _)
  obtain ⟨k, c, hck⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hne hπ
  have hk : k < m := by
    by_contra hk
    exact hmem (Ideal.mem_span_singleton.mpr
      (by rw [hck]; exact (pow_dvd_pow π (not_lt.mp hk)).mul_left _))
  have hπk : aeval t (f.comp^[k] X) = 0 := by
    rw [← H.aevalRoot_coe ht, ← formalModule_act_pow hπ hf, show π ^ k = ↑c⁻¹ * (a - b) by
      rw [hck, ← mul_assoc, Units.inv_mul, one_mul], aevalRoot_formalModule_act_mul hπ hf]
    exact H.aevalRoot_eq_zero _ h₀ (ρ.act _).zero_constantCoeff
  exact ht' (hf.aeval_iterate_eq_zero_of_le (by omega) hπk)

/-- **Every root of the iterate is in the orbit of a primitive root.** Let `O` be a complete
discrete valuation ring with uniformizer `π` and residue field of cardinality `q`, and `f` a
Lubin–Tate polynomial for `π`. If `t` is a root of the `m`-th iterate of `f` in a domain `B`, but
not of the `(m - 1)`-st, then every root `s` of the `m`-th iterate in `B` is `[a]_f(t)` for some
`a ∈ O`. -/
theorem exists_aevalRoot_formalModule_act_eq [IsDomain B] {t : B}
    (ht : aeval t (f.comp^[m] X) = 0) (ht' : aeval t (f.comp^[m - 1] X) ≠ 0) {s : B}
    (hs : aeval s (f.comp^[m] X) = 0) :
    ∃ a : O, (hf.isDistinguishedAt_iterate m).aevalRoot ht
      ((hf.isLubinTateSeries.formalModule hπ).act a).toPowerSeries = s := by
  classical
  set H := hf.isDistinguishedAt_iterate m
  have hq : Nat.card (ResidueField O) ≠ 0 := hf.isLubinTateSeries.exponent_ne_zero
  have hI : Nat.card (O ⧸ Ideal.span {π ^ m}) = Nat.card (ResidueField O) ^ m := by
    rw [← Ideal.span_singleton_pow, ← hπ.maximalIdeal_eq,
      TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow]
  have : Finite (O ⧸ Ideal.span {π ^ m}) := Nat.finite_of_card_ne_zero (by simp [hI, hq])
  let := Fintype.ofFinite (O ⧸ Ideal.span {π ^ m})
  -- The orbit map `x ↦ [x]_f(t)` on `O ⧸ (π ^ m)`, through a choice of representatives.
  let φ : O ⧸ Ideal.span {π ^ m} → B := fun x ↦
    H.aevalRoot ht ((hf.isLubinTateSeries.formalModule hπ).act
      (Function.surjInv Ideal.Quotient.mk_surjective x)).toPowerSeries
  have hφ : Function.Injective φ := fun x y hxy ↦ by
    rw [← Function.surjInv_eq Ideal.Quotient.mk_surjective x,
      ← Function.surjInv_eq Ideal.Quotient.mk_surjective y]
    exact Ideal.Quotient.eq.mpr (sub_mem_of_aevalRoot_act_eq hπ hf ht ht' hxy)
  have hF := (hf.isMonicOfDegree_iterate m).monic.map (algebraMap O B)
  set R := ((f.comp^[m] X).map (algebraMap O B)).roots.toFinset
  have hmem {r : B} (hr : aeval r (f.comp^[m] X) = 0) : r ∈ R := by
    rwa [Multiset.mem_toFinset, mem_roots hF.ne_zero, IsRoot.def, eval_map_algebraMap]
  have himage : Finset.univ.image φ = R := by
    refine Finset.eq_of_subset_of_card_le (fun r hr ↦ ?_) ?_
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hr
      exact hmem (aeval_aevalRoot_formalModule_act hπ hf ht _)
    · rw [Finset.card_image_of_injective _ hφ, Finset.card_univ, ← Nat.card_eq_fintype_card, hI]
      calc R.card ≤ _ := Multiset.toFinset_card_le _
        _ ≤ _ := card_roots' _
        _ ≤ (f.comp^[m] X).natDegree := natDegree_map_le
        _ = _ := (hf.isMonicOfDegree_iterate m).natDegree_eq
  obtain ⟨x, -, hx⟩ := Finset.mem_image.mp (himage ▸ hmem hs)
  exact ⟨_, hx⟩

/-- **A primitive Lubin–Tate root generates all roots of the iterate.** Let `O` be a complete
discrete valuation ring with uniformizer `π` and residue field of cardinality `q`, and `f` a
Lubin–Tate polynomial for `π`. If `t` is a root of the `m`-th iterate of `f` in a domain `B`, but
not of the `(m - 1)`-st, then every root of the `m`-th iterate in `B` is a polynomial in `t` with
coefficients in `O`. -/
theorem mem_adjoin_of_aeval_iterate_eq_zero [IsDomain B] {t : B}
    (ht : aeval t (f.comp^[m] X) = 0) (ht' : aeval t (f.comp^[m - 1] X) ≠ 0) {s : B}
    (hs : aeval s (f.comp^[m] X) = 0) : s ∈ Algebra.adjoin O {t} := by
  obtain ⟨a, rfl⟩ := exists_aevalRoot_formalModule_act_eq hπ hf ht ht' hs
  obtain ⟨p, hp⟩ := (hf.isDistinguishedAt_iterate m).exists_aevalRoot_eq_aeval ht
    ((hf.isLubinTateSeries.formalModule hπ).act a).toPowerSeries
  rw [hp]
  exact aeval_mem_adjoin_singleton O t

end Splitting

end IsLubinTatePolynomial

open ValuativeRel

/-- **Lubin–Tate division fields** (LT65, Theorem 2). Let `K` be a nonarchimedean local field with
residue field of cardinality `q`, `π` a uniformizer and `f` a Lubin–Tate polynomial for `π`. If
`t` is a root of the `m`-th iterate of `f` but not of the `(m - 1)`-st, then `K(t)` has degree
`(q - 1) q ^ (m - 1)` over `K` and contains every root of the `m`-th iterate. -/
theorem finrank_adjoin_primitive_lubinTate_root {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {π : 𝒪[K]} (hπ : Irreducible π)
    {f : 𝒪[K][X]} (hf : IsLubinTatePolynomial π (Nat.card 𝓀[K]) f) {m : ℕ}
    {t : AlgebraicClosure K} (ht : aeval t (f.comp^[m] X) = 0)
    (ht' : aeval t (f.comp^[m - 1] X) ≠ 0) :
    Module.finrank K K⟮t⟯ = (Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ (m - 1) ∧
      ∀ s : AlgebraicClosure K, aeval s (f.comp^[m] X) = 0 → s ∈ K⟮t⟯ := by
  refine ⟨hf.finrank_adjoin_eq hπ ht ht', fun s hs ↦ ?_⟩
  -- Mathlib records the completeness of `𝒪[K]` for the uniformity of the additive group `K`.
  let _ := IsTopologicalAddGroup.rightUniformSpace K
  let _ := isUniformAddGroup_of_addCommGroup (G := K)
  have hle : Algebra.adjoin 𝒪[K] {t} ≤ (K⟮t⟯.toSubalgebra.restrictScalars 𝒪[K]) :=
    Algebra.adjoin_le <| Set.singleton_subset_iff.mpr <|
      IntermediateField.mem_adjoin_simple_self K t
  exact hle (hf.mem_adjoin_of_aeval_iterate_eq_zero hπ ht ht' hs)

end TauCeti
