/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.Polynomial.Eisenstein.Distinguished
public import TauCeti.RingTheory.FormalGroup.LubinTate.FormalModule
public import TauCeti.RingTheory.PowerSeries.Weierstrass.AevalRoot
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.Algebra.Polynomial.Degree.Map
import TauCeti.Algebra.Polynomial.IterateComp
import TauCeti.Algebra.Polynomial.Splits
import TauCeti.NumberTheory.LocalField.Henselian
import TauCeti.RingTheory.PowerSeries.Basic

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
* Conversely `[a]_f(s)` depends only on `a` modulo `π ^ m`. The count also shows that `f^{∘m}`
  has `q ^ m` distinct roots in any domain containing a primitive root, so it splits there with
  simple roots. Since every root of the Eisenstein factor `h(f^{∘(m-1)})` is primitive, a
  primitive root exists in an algebraic closure, and `f^{∘m}` is separable over `K`, in every
  characteristic.

For a nonarchimedean local field `K` these give `finrank_adjoin_primitive_lubinTate_root`, the
degree and splitting statement of Lubin and Tate's Theorem 2. For `K = ℚ_p` and
`f = (1 + X) ^ p - 1` it is the irreducibility of the `p ^ m`-th cyclotomic polynomial over `ℚ_p`.

The `m`-th division field of `f` in an extension `L/K` is generated over `K` by all roots of
`f^{∘m}` in `L`. It is `K(t)` when `L` contains a root `t` as above, and it depends on `π` but not
on `f`.

## Main definitions

* `TauCeti.IsLubinTatePolynomial.formalModuleOrbitMap`: evaluation of the classes of `O ⧸ (π ^ m)`
  at a root of `f^{∘m}`.
* `TauCeti.LubinTate.divisionField`: the field generated over `K` by the roots of `f^{∘m}`.

## Main results

* `TauCeti.IsLubinTatePolynomial.exists_isEisensteinAt_aeval_eq_zero`: a primitive root is a root
  of a monic Eisenstein polynomial of degree `(q - 1) q ^ (m - 1)` with constant coefficient `π`;
  `TauCeti.IsLubinTatePolynomial.exists_minpoly_eq_map`: its minimal polynomial over `K` is the
  image of such a polynomial.
* `TauCeti.IsLubinTatePolynomial.finrank_adjoin_eq`: the degree of a primitive root.
* `TauCeti.IsLubinTatePolynomial.aeval_aevalRoot_formalModule_act`,
  `TauCeti.IsLubinTatePolynomial.aevalRoot_formalModule_act_mul`: `[a]_f` maps roots of the
  `m`-th iterate to roots, and `[a b]_f(s) = [a]_f([b]_f(s))`.
* `TauCeti.IsLubinTatePolynomial.sub_mem_of_aevalRoot_formalModule_act_eq`: for a primitive
  root `t`, `[a]_f(t)` determines `a` modulo `π ^ m`.
* `TauCeti.IsLubinTatePolynomial.formalModuleOrbitMap_bijective`: evaluation at a primitive root
  identifies the classes of `O ⧸ (π ^ m)` with all roots.
* `TauCeti.IsLubinTatePolynomial.exists_aevalRoot_formalModule_act_eq`: every root of the
  iterate is `[a]_f(t)` for a primitive root `t` and some `a ∈ O`.
* `TauCeti.IsLubinTatePolynomial.mem_adjoin_of_aeval_iterate_eq_zero`,
  `TauCeti.IsLubinTatePolynomial.mem_adjoin_simple_of_aeval_iterate_eq_zero`: a primitive root
  generates all roots of the iterate.
* `TauCeti.IsLubinTatePolynomial.aevalRoot_formalModule_act_eq_of_sub_mem`: `[a]_f(s)` depends
  only on `a` modulo `π ^ m`.
* `TauCeti.IsLubinTatePolynomial.eq_of_forall_aevalRoot_formalModule_act_eq`: `a` is determined by
  the action of `[a]_f` on the roots of all iterates, when these split.
* `TauCeti.IsLubinTatePolynomial.algHom_apply_eq_aevalRoot_formalModule_act`: an `O`-algebra
  endomorphism acts on the roots of the iterate as a single `[a]_f`.
* `TauCeti.IsLubinTatePolynomial.aeval_aevalRoot_formalModuleHom`: for two Lubin–Tate polynomials
  `f` and `g`, the homomorphism `[a]_(f, g)` maps roots of the iterates of `g` to roots of the
  iterates of `f`.
* `TauCeti.IsLubinTatePolynomial.aeval_aevalRoot_iterate_eq_zero_iff`: over a complete local ring
  with an endomorphism `φ`, let `P` be a Lubin–Tate polynomial and `Q` a polynomial, both with
  coefficients fixed by `φ`. A series `θ` with `θ(0) = 0`, invertible linear coefficient and
  `Q(θ) = θ^φ(P)` maps the roots of the iterates of `P` to roots of the iterates of `Q` of the same
  exact level.
* `TauCeti.IsLubinTatePolynomial.map_iterate_eq_X_pow_of_not_faithfulSMul`,
  `TauCeti.IsLubinTatePolynomial.faithfulSMul_of_aeval_iterate_ne_zero`: over a domain not
  containing `O` the iterates are powers of `X`, so a domain with a primitive root contains `O`.
* `TauCeti.IsLubinTatePolynomial.exists_aeval_iterate_succ_eq_zero_and_ne_zero`: primitive roots
  exist in every `O`-algebra over which the iterate splits and in which `π` is not nilpotent, for
  every nonunit `π` of a local ring `O`.
* `TauCeti.IsLubinTatePolynomial.card_roots_toFinset_map_iterate`,
  `TauCeti.IsLubinTatePolynomial.splits_map_iterate`,
  `TauCeti.IsLubinTatePolynomial.nodup_roots_map_iterate`: in a domain containing a primitive
  root, the iterate has `q ^ m` simple roots and splits.
* `TauCeti.IsLubinTatePolynomial.separable_map_iterate`,
  `TauCeti.IsLubinTatePolynomial.splits_map_iterate_of_isSepClosed`: the iterates are separable
  over `K`, so they split over a separably closed field.
* `TauCeti.LubinTate.divisionField_le_iff`: the division field is the smallest intermediate field
  containing the roots of the iterate.
* `TauCeti.IsLubinTatePolynomial.divisionField_eq_adjoin_simple`: a primitive root generates the
  division field.
* `TauCeti.IsLubinTatePolynomial.divisionField_eq_divisionField`: the division fields depend on
  `π`, but not on `f`.
* `TauCeti.IsLubinTatePolynomial.finrank_divisionField_succ`: the degree of the division fields.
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

namespace IsLubinTatePolynomial

/-! ### Existence of primitive roots -/

section Existence

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {q : ℕ} {f : O[X]}

/-- The primitive factor: the level-`m + 1` iterate is the level-`m` iterate times a monic
polynomial of degree `(q - 1) q ^ m` which reduces to a power of `X` and is of the form
`h ∘ f^{∘m}` with `h(0) = π`. -/
private theorem exists_isMonicOfDegree_factor (hf : IsLubinTatePolynomial π q f) (m : ℕ) :
    ∃ h : O[X], h.coeff 0 = π ∧ (h.comp (f.comp^[m] X)).IsMonicOfDegree ((q - 1) * q ^ m) ∧
      (h.comp (f.comp^[m] X)).map (residue O) = X ^ ((q - 1) * q ^ m) ∧
      f.comp^[m + 1] X = f.comp^[m] X * h.comp (f.comp^[m] X) := by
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
  refine ⟨h, by simpa [hfh, coeff_X_mul] using hf.coeff_one,
    hdeg.comp (pow_ne_zero m hq) (hf.isMonicOfDegree_iterate m), ?_, ?_⟩
  · rw [map_comp, hred, hf.map_residue_iterate, X_pow_comp, ← pow_mul, mul_comm]
  · rw [Function.iterate_succ_apply', hfh, mul_comp, X_comp]

/-- The case of a domain in `exists_aeval_iterate_succ_eq_zero_and_ne_zero`. -/
private theorem exists_aeval_iterate_succ_eq_zero_and_ne_zero_of_isDomain {B : Type*}
    [CommRing B] [IsDomain B] [Algebra O B] (hπ₀ : algebraMap O B π ≠ 0) (hπ : ¬IsUnit π)
    (hf : IsLubinTatePolynomial π q f) {m : ℕ}
    (hB : ((f.comp^[m + 1] X).map (algebraMap O B)).Splits) :
    ∃ t : B, aeval t (f.comp^[m + 1] X) = 0 ∧ aeval t (f.comp^[m] X) ≠ 0 := by
  obtain ⟨h, h₀, hg, -, hfg⟩ := exists_isMonicOfDegree_factor hf m
  have hq := hf.two_le hπ
  have hsplit : ((h.comp (f.comp^[m] X)).map (algebraMap O B)).Splits :=
    hB.of_dvd ((hf.isMonicOfDegree_iterate _).monic.map _).ne_zero
      (Polynomial.map_dvd _ (hfg ▸ dvd_mul_left _ _))
  obtain ⟨t, ht⟩ := hsplit.exists_eval_eq_zero <| by
    rw [hg.monic.degree_map, degree_eq_natDegree hg.monic.ne_zero, hg.natDegree_eq]
    exact_mod_cast (Nat.mul_pos (by omega) (by positivity)).ne'
  rw [eval_map_algebraMap] at ht
  refine ⟨t, by rw [hfg, map_mul, ht, mul_zero], fun ht' ↦ hπ₀ ?_⟩
  rwa [aeval_comp, ht', ← coeff_zero_eq_aeval_zero', h₀] at ht

/-- **Primitive Lubin–Tate roots exist.** Let `f` be a Lubin–Tate polynomial for a nonunit `π` of a
local ring `O`, and `B` a commutative `O`-algebra in which the image of `π` is not nilpotent, such
as an algebra containing `O` for `O` a domain and `π ≠ 0`. If the `(m + 1)`-st iterate of `f`
splits over `B`, then it has a root in `B` which is not a root of the `m`-th iterate. -/
theorem exists_aeval_iterate_succ_eq_zero_and_ne_zero {B : Type*} [CommRing B] [Algebra O B]
    (hπ₀ : ¬IsNilpotent (algebraMap O B π)) (hπ : ¬IsUnit π)
    (hf : IsLubinTatePolynomial π q f) {m : ℕ}
    (hB : ((f.comp^[m + 1] X).map (algebraMap O B)).Splits) :
    ∃ t : B, aeval t (f.comp^[m + 1] X) = 0 ∧ aeval t (f.comp^[m] X) ≠ 0 := by
  -- Find a primitive root in a quotient domain `B ⧸ P` in which `π` is nonzero, and lift it to a
  -- root in `B`.
  obtain ⟨P, hP, hπP⟩ : ∃ P : Ideal B, P.IsPrime ∧ algebraMap O B π ∉ P := by
    simpa only [nilpotent_iff_mem_prime, not_forall, exists_prop] using hπ₀
  obtain ⟨t, ht, ht'⟩ := exists_aeval_iterate_succ_eq_zero_and_ne_zero_of_isDomain (B := B ⧸ P)
    (by rwa [← Ideal.Quotient.mk_algebraMap, ne_eq, Ideal.Quotient.eq_zero_iff_mem]) hπ hf
    (hB.of_isScalarTower (B ⧸ P))
  have hmonic := (hf.isMonicOfDegree_iterate (m + 1)).monic.map (algebraMap O B)
  obtain ⟨s, hs, rfl⟩ := hB.exists_isRoot_of_eval₂_eq_zero (algebraMap B (B ⧸ P))
    (by rw [hmonic.leadingCoeff, map_one]; exact one_ne_zero)
    (by rwa [← eval_map, Polynomial.map_map, ← IsScalarTower.algebraMap_eq, eval_map_algebraMap])
  rw [aeval_algebraMap_apply] at ht'
  exact ⟨s, by rwa [IsRoot, eval_map_algebraMap] at hs, fun h ↦ ht' (by rw [h, map_zero])⟩

end Existence

/-! ### The degree of a primitive root -/

section Degree

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {π : O} {q : ℕ}
  {f : O[X]}

/-- **A primitive Lubin–Tate root is Eisenstein.** If `t` is a root of the `m`-th iterate of a
Lubin–Tate polynomial for a uniformizer `π` in a domain, but not of the `(m - 1)`-st, then `t` is a
root of a monic Eisenstein polynomial over `O` of degree `(q - 1) q ^ (m - 1)` with constant
coefficient `π`. -/
theorem exists_isEisensteinAt_aeval_eq_zero {B : Type*} [CommRing B] [IsDomain B] [Algebra O B]
    (hπ : Irreducible π) (hf : IsLubinTatePolynomial π q f) {m : ℕ} {t : B}
    (ht : aeval t (f.comp^[m] X) = 0) (ht' : aeval t (f.comp^[m - 1] X) ≠ 0) :
    ∃ g : O[X], g.IsMonicOfDegree ((q - 1) * q ^ (m - 1)) ∧ g.IsEisensteinAt (maximalIdeal O) ∧
      g.coeff 0 = π ∧ aeval t g = 0 := by
  obtain _ | m := m
  · exact absurd ht ht'
  obtain ⟨h, h₀, hg, hgred, hfg⟩ := exists_isMonicOfDegree_factor hf m
  have hg₀ : (h.comp (f.comp^[m] X)).coeff 0 = π := by
    have h0 : (f.comp^[m] X).eval 0 = 0 := by
      rw [← coe_aeval_eq_eval]
      exact hf.aeval_zero_iterate m
    rw [coeff_zero_eq_eval_zero, eval_comp, h0, ← coeff_zero_eq_eval_zero, h₀]
  refine ⟨_, hg, hg.monic.isEisensteinAt_of_mem_of_notMem (maximalIdeal.isMaximal O).ne_top
    (fun hi ↦ (residue_eq_zero_iff _).1
      (map_coeff_eq_zero_of_map_eq_X_pow hgred (hi.trans_eq hg.natDegree_eq).ne))
    (hg₀ ▸ hπ.notMem_maximalIdeal_sq), hg₀, ?_⟩
  rw [hfg, map_mul] at ht
  exact (mul_eq_zero.mp ht).resolve_left (by simpa using ht')

/-- **The minimal polynomial of a primitive Lubin–Tate root.** If `t` is a root of the `m`-th
iterate of a Lubin–Tate polynomial for a uniformizer `π`, but not of the `(m - 1)`-st, then its
minimal polynomial over the fraction field `K` of `O` is the image of a monic Eisenstein
polynomial over `O` of degree `(q - 1) q ^ (m - 1)` with constant coefficient `π`. -/
theorem exists_minpoly_eq_map {K L : Type*} [Field K] [Algebra O K] [IsFractionRing O K]
    [Field L] [Algebra O L] [Algebra K L] [IsScalarTower O K L] (hπ : Irreducible π)
    (hf : IsLubinTatePolynomial π q f) {m : ℕ} {t : L} (ht : aeval t (f.comp^[m] X) = 0)
    (ht' : aeval t (f.comp^[m - 1] X) ≠ 0) :
    ∃ g : O[X], g.IsMonicOfDegree ((q - 1) * q ^ (m - 1)) ∧ g.IsEisensteinAt (maximalIdeal O) ∧
      g.coeff 0 = π ∧ minpoly K t = g.map (algebraMap O K) := by
  obtain ⟨g, hg, hgE, hg₀, hgt⟩ := exists_isEisensteinAt_aeval_eq_zero hπ hf ht ht'
  have hq := hf.two_le hπ.not_isUnit
  have hirr : Irreducible (g.map (algebraMap O K)) :=
    hg.monic.irreducible_iff_irreducible_map_fraction_map.mp
      (hgE.irreducible (maximalIdeal.isMaximal O).isPrime hg.monic.isPrimitive
        (by rw [hg.natDegree_eq]; exact Nat.mul_pos (by omega) (by positivity)))
  refine ⟨g, hg, hgE, hg₀, (minpoly.eq_of_irreducible_of_monic hirr ?_ (hg.monic.map _)).symm⟩
  rwa [aeval_map_algebraMap]

/-- **The degree of a primitive Lubin–Tate root.** If `t` is a root of the `m`-th iterate of a
Lubin–Tate polynomial for a uniformizer `π`, but not of the `(m - 1)`-st, then `K(t)` has degree
`(q - 1) q ^ (m - 1)` over the fraction field `K` of `O`. -/
theorem finrank_adjoin_eq {K L : Type*} [Field K] [Algebra O K] [IsFractionRing O K] [Field L]
    [Algebra O L] [Algebra K L] [IsScalarTower O K L] (hπ : Irreducible π)
    (hf : IsLubinTatePolynomial π q f) {m : ℕ} {t : L} (ht : aeval t (f.comp^[m] X) = 0)
    (ht' : aeval t (f.comp^[m - 1] X) ≠ 0) :
    Module.finrank K K⟮t⟯ = (q - 1) * q ^ (m - 1) := by
  obtain ⟨g, hg, -, -, hmin⟩ := exists_minpoly_eq_map (K := K) hπ hf ht ht'
  have hgt : aeval t (g.map (algebraMap O K)) = 0 := hmin ▸ minpoly.aeval K t
  rw [IntermediateField.adjoin.finrank ⟨_, hg.monic.map _, by rwa [← aeval_def]⟩, hmin,
    hg.monic.natDegree_map, hg.natDegree_eq]

/-- If a domain `B` over `O` does not contain `O`, then the maximal ideal vanishes in `B`, and the
`m`-th iterate of `f` becomes the power `X ^ q ^ m` over `B`. -/
theorem map_iterate_eq_X_pow_of_not_faithfulSMul {B : Type*} [CommRing B] [IsDomain B] [Algebra O B]
    (hf : IsLubinTatePolynomial π q f) (hB : ¬ FaithfulSMul O B) (m : ℕ) :
    (f.comp^[m] X).map (algebraMap O B) = X ^ q ^ m := by
  have hker : RingHom.ker (algebraMap O B) ≠ ⊥ := fun h ↦
    hB <| (faithfulSMul_iff_algebraMap_injective O B).mpr <|
      (RingHom.injective_iff_ker_eq_bot _).mpr h
  have hmap : f.map (algebraMap O B) = X ^ q := by
    apply Polynomial.coe_injective B
    rw [polynomial_map_coe, hf.isLubinTateSeries.map_eq_X_pow
      (IsLocalRing.eq_maximalIdeal ((RingHom.ker_isPrime (algebraMap O B)).isMaximal hker)).ge,
      coe_pow, coe_X]
  rw [map_iterate_comp, hmap, map_X, iterate_comp_X_pow]

/-- A domain over `O` in which some root of an iterate of `f` is not a root of the preceding one
contains `O`. -/
theorem faithfulSMul_of_aeval_iterate_ne_zero {B : Type*} [CommRing B] [IsDomain B] [Algebra O B]
    (hf : IsLubinTatePolynomial π q f) {m : ℕ} {t : B} (ht : aeval t (f.comp^[m] X) = 0)
    (ht' : aeval t (f.comp^[m - 1] X) ≠ 0) : FaithfulSMul O B := by
  by_contra hB
  rw [← eval_map_algebraMap, hf.map_iterate_eq_X_pow_of_not_faithfulSMul hB, eval_pow,
    eval_X] at ht
  exact ht' (by rw [eq_zero_of_pow_eq_zero ht, hf.aeval_zero_iterate])

end Degree

/-! ### Torsion levels under solutions of the semilinear interpolation problem -/

/-- **A semilinear solution preserves torsion levels.** Let `A` be a complete local ring, `P` a
Lubin–Tate polynomial and `Q` a polynomial over `A`, `φ` an endomorphism of `A` fixing their
coefficients, and `θ` a series with `θ(0) = 0` and invertible linear coefficient `a` such that
`Q(θ) = θ^φ(P)`, where `θ^φ` is `θ` with `φ` applied to its coefficients. Then a root `t` of some
iterate of `P` is a root of the `k`-th iterate of `P` exactly when `θ(t)` is a root of the `k`-th
iterate of `Q`. -/
theorem aeval_aevalRoot_iterate_eq_zero_iff {A B : Type*} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] [CommRing B] [Algebra A B] {φ : A →+* A} {c : A} {q : ℕ}
    {P Q : A[X]} (hP : IsLubinTatePolynomial c q P) (hPφ : P.map φ = P) (hQφ : Q.map φ = Q)
    {a : A} (ha : IsUnit a) {θ : PowerSeries A}
    (hθ : IsSemilinearLubinTateInterpolant φ (Q : PowerSeries A) (P : PowerSeries A)
      (fun _ : Unit ↦ a) θ) (k : ℕ) {m : ℕ} {t : B} (ht : aeval t (P.comp^[m] X) = 0) :
    aeval ((hP.isDistinguishedAt_iterate m).aevalRoot ht θ) (Q.comp^[k] X) = 0 ↔
      aeval t (P.comp^[k] X) = 0 := by
  have H := hP.isDistinguishedAt_iterate m
  induction k generalizing a θ t with
  | zero =>
    obtain ⟨hθ₀, hθ₁, -⟩ := isSemilinearLubinTateInterpolant_unit_iff.mp hθ
    simpa using (H.associated_aevalRoot ht hθ₀ (hθ₁ ▸ ha)).eq_zero_iff.symm
  | succ k ih =>
    obtain ⟨hθ₀, -, hθe⟩ := isSemilinearLubinTateInterpolant_unit_iff.mp hθ
    have hP₀ := hP.isLubinTateSeries
    have hsucc (R : A[X]) (s : B) (j : ℕ) :
        aeval s (R.comp^[j + 1] X) = aeval (aeval s R) (R.comp^[j] X) := by
      rw [Function.iterate_succ_apply, comp_X, aeval_iterate_comp]
    -- `Q(θ(t)) = θ^φ(P(t))`, and `θ^φ` satisfies the same hypotheses as `θ`
    have ht' : aeval (H.aevalRoot ht (P : PowerSeries A)) (P.comp^[m] X) = 0 := by
      rw [H.aevalRoot_coe, ← hsucc]
      exact hP.aeval_iterate_eq_zero_of_le m.le_succ ht
    have hθ' : IsSemilinearLubinTateInterpolant φ (Q : PowerSeries A) (P : PowerSeries A)
        (fun _ : Unit ↦ φ a) (θ.map φ) := by
      rw [PowerSeries.map_eq_mvPowerSeries_map]
      simpa only [← polynomial_map_coe, hQφ, hPφ] using
        hθ.map φ rfl hP₀.constantCoeff_eq_zero
    rw [hsucc, hsucc, H.aeval_aevalRoot ht Q (.of_constantCoeff_zero' hθ₀), hθe,
      H.aevalRoot_subst ht H hP₀.hasSubst ht', ← H.aevalRoot_coe ht]
    exact ih (ha.map φ) hθ' ht'

/-! ### All roots of the iterate are polynomials in a primitive root -/

section Splitting

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {π : O} {q : ℕ}
  {f : O[X]} {B : Type*} [CommRing B] [Algebra O B]

variable (hπ : Irreducible π) (hf : IsLubinTatePolynomial π (Nat.card (ResidueField O)) f)
include hπ hf

variable [IsAdicComplete (maximalIdeal O) O] {m : ℕ}

/-- The homomorphism `[a]_(f, g) : F_g → F_f` of Lubin–Tate modules maps roots of the `m`-th
iterate of `g` to roots of the `m`-th iterate of `f`. -/
theorem aeval_aevalRoot_formalModuleHom {g : O[X]}
    (hg : IsLubinTatePolynomial π (Nat.card (ResidueField O)) g) {s : B}
    (hs : aeval s (g.comp^[m] X) = 0) (a : O) :
    aeval ((hg.isDistinguishedAt_iterate m).aevalRoot hs
      (hf.isLubinTateSeries.formalModuleHom hg.isLubinTateSeries hπ a).toPowerSeries)
        (f.comp^[m] X) = 0 := by
  set φ := hf.isLubinTateSeries.formalModuleHom hg.isLubinTateSeries hπ a
  rw [Polynomial.IsDistinguishedAt.aeval_aevalRoot _ _ _ φ.hasSubst,
    ← hf.formalModule_act_uniformizer_pow hπ, ← φ.comp_act_toPowerSeries,
    Polynomial.IsDistinguishedAt.aevalRoot_subst _ _ (hg.isDistinguishedAt_iterate m)
      (FormalModule.act _ _).hasSubst (by
        rw [hg.formalModule_act_uniformizer_pow hπ, Polynomial.IsDistinguishedAt.aevalRoot_coe, hs,
          hg.aeval_zero_iterate])]
  exact (hg.isDistinguishedAt_iterate m).aevalRoot_eq_zero _
    (by rw [hg.formalModule_act_uniformizer_pow hπ, Polynomial.IsDistinguishedAt.aevalRoot_coe,
      hs])
    φ.zero_constantCoeff

/-- `[a]_f` maps roots of the `m`-th iterate to roots of the `m`-th iterate. -/
theorem aeval_aevalRoot_formalModule_act {s : B} (hs : aeval s (f.comp^[m] X) = 0) (a : O) :
    aeval ((hf.isDistinguishedAt_iterate m).aevalRoot hs
      ((hf.isLubinTateSeries.formalModule hπ).act a).toPowerSeries) (f.comp^[m] X) = 0 := by
  simpa only [IsLubinTateSeries.formalModuleHom_self_toFormalGroupHom] using
    aeval_aevalRoot_formalModuleHom hπ hf hf hs a

/-- For Lubin–Tate polynomials `f`, `g`, `h`, evaluating `[a b]_(f, h)` at a root `s` of the
`m`-th iterate of `h` is evaluating `[a]_(f, g)` at `[b]_(g, h)(s)`. -/
theorem aevalRoot_formalModuleHom_mul {g h : O[X]}
    (hg : IsLubinTatePolynomial π (Nat.card (ResidueField O)) g)
    (hh : IsLubinTatePolynomial π (Nat.card (ResidueField O)) h) {s : B}
    (hs : aeval s (h.comp^[m] X) = 0) (a b : O) :
    (hh.isDistinguishedAt_iterate m).aevalRoot hs
        (hf.isLubinTateSeries.formalModuleHom hh.isLubinTateSeries hπ (a * b)).toPowerSeries =
      (hg.isDistinguishedAt_iterate m).aevalRoot (aeval_aevalRoot_formalModuleHom hπ hg hh hs b)
        (hf.isLubinTateSeries.formalModuleHom hg.isLubinTateSeries hπ a).toPowerSeries := by
  rw [← hf.isLubinTateSeries.formalModuleHom_comp_formalModuleHom hg.isLubinTateSeries,
    FormalModule.Hom.comp_toFormalGroupHom, FormalGroupHom.comp_toPowerSeries,
    Polynomial.IsDistinguishedAt.aevalRoot_subst]
  exact FormalGroupHom.hasSubst _

/-- Evaluating `[a b]_f` at a root `s` of the `m`-th iterate is evaluating `[a]_f` at `[b]_f(s)`.
-/
theorem aevalRoot_formalModule_act_mul {s : B} (hs : aeval s (f.comp^[m] X) = 0) (a b : O) :
    (hf.isDistinguishedAt_iterate m).aevalRoot hs
        ((hf.isLubinTateSeries.formalModule hπ).act (a * b)).toPowerSeries =
      (hf.isDistinguishedAt_iterate m).aevalRoot (aeval_aevalRoot_formalModule_act hπ hf hs b)
        ((hf.isLubinTateSeries.formalModule hπ).act a).toPowerSeries := by
  simpa only [IsLubinTateSeries.formalModuleHom_self_toFormalGroupHom] using
    aevalRoot_formalModuleHom_mul hπ hf hf hf hs a b

/-- The comparisons `[1]_(f, g)` and `[1]_(g, f)` of two Lubin–Tate modules are inverse to each
other on torsion points: `[1]_(f, g)([1]_(g, f)(s)) = s` for a root `s` of an iterate of `f`. -/
@[simp]
theorem aevalRoot_formalModuleHom_one_aevalRoot {g : O[X]}
    (hg : IsLubinTatePolynomial π (Nat.card (ResidueField O)) g) {s : B}
    (hs : aeval s (f.comp^[m] X) = 0) :
    (hg.isDistinguishedAt_iterate m).aevalRoot (aeval_aevalRoot_formalModuleHom hπ hg hf hs 1)
      (hf.isLubinTateSeries.formalModuleHom hg.isLubinTateSeries hπ 1).toPowerSeries = s := by
  rw [← aevalRoot_formalModuleHom_mul hπ hf hg hf hs, one_mul,
    IsLubinTateSeries.formalModuleHom_self_one, FormalModule.Hom.id_toFormalGroupHom,
    FormalGroupHom.id_toPowerSeries, Polynomial.IsDistinguishedAt.aevalRoot_X]

/-- If `t` is a root of the `m`-th iterate but not of the `(m - 1)`-st, then `[a]_f(t)` determines
`a` modulo `π ^ m`. -/
theorem sub_mem_of_aevalRoot_formalModule_act_eq [IsDomain B] {t : B}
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
    rw [← H.aevalRoot_coe ht, ← hf.formalModule_act_uniformizer_pow hπ,
      show π ^ k = ↑c⁻¹ * (a - b) by rw [hck, ← mul_assoc, Units.inv_mul, one_mul],
      aevalRoot_formalModule_act_mul hπ hf]
    exact H.aevalRoot_eq_zero _ h₀ (ρ.act _).zero_constantCoeff
  exact ht' (hf.aeval_iterate_eq_zero_of_le (by omega) hπk)

/-- A scalar `a ∈ O` is determined by the action of `[a]_f` on the roots of all iterates of
`f`, over a domain containing `O` in which they split. -/
theorem eq_of_forall_aevalRoot_formalModule_act_eq [IsDomain B] [FaithfulSMul O B]
    (hB : ∀ m, ((f.comp^[m] X).map (algebraMap O B)).Splits) {a b : O}
    (h : ∀ (m : ℕ) (s : B) (hs : aeval s (f.comp^[m] X) = 0),
      (hf.isDistinguishedAt_iterate m).aevalRoot hs
          ((hf.isLubinTateSeries.formalModule hπ).act a).toPowerSeries =
        (hf.isDistinguishedAt_iterate m).aevalRoot hs
          ((hf.isLubinTateSeries.formalModule hπ).act b).toPowerSeries) : a = b := by
  refine (IsHausdorff.eq_iff_smodEq (I := maximalIdeal O)).mpr fun m ↦ SModEq.sub_mem.mpr ?_
  obtain ⟨t, ht, ht'⟩ := exists_aeval_iterate_succ_eq_zero_and_ne_zero
    (by simpa using hπ.ne_zero) hπ.not_isUnit hf (hB (m + 1))
  rw [smul_eq_mul, Ideal.mul_top, ← hπ.span_pow_eq_maximalIdeal_pow m]
  exact Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow π m.le_succ)
    (sub_mem_of_aevalRoot_formalModule_act_eq hπ hf ht ht' (h _ t ht))

/-- `[a]_f(s)` depends only on `a` modulo `π ^ m`, for a root `s` of the `m`-th iterate. -/
theorem aevalRoot_formalModule_act_eq_of_sub_mem {s : B} (hs : aeval s (f.comp^[m] X) = 0)
    {a b : O} (hab : a - b ∈ Ideal.span {π ^ m}) :
    (hf.isDistinguishedAt_iterate m).aevalRoot hs
        ((hf.isLubinTateSeries.formalModule hπ).act a).toPowerSeries =
      (hf.isDistinguishedAt_iterate m).aevalRoot hs
        ((hf.isLubinTateSeries.formalModule hπ).act b).toPowerSeries := by
  set H := hf.isDistinguishedAt_iterate m
  set ρ := hf.isLubinTateSeries.formalModule hπ
  obtain ⟨u, -, h⟩ := ρ.exists_act_sub_act_eq_mul a b
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hab
  have h₀ : H.aevalRoot hs (ρ.act (π ^ m)).toPowerSeries = 0 := by
    rw [hf.formalModule_act_uniformizer_pow hπ, H.aevalRoot_coe, hs]
  rw [← sub_eq_zero, ← map_sub, h, map_mul, ← hc, aevalRoot_formalModule_act_mul hπ hf hs,
    H.aevalRoot_eq_zero _ h₀ (ρ.act c).zero_constantCoeff, zero_mul]

omit hπ [IsAdicComplete (maximalIdeal O) O] in
/-- The `m`-th iterate has at most `q ^ m` roots in a domain. -/
private theorem card_roots_toFinset_le [IsDomain B] [DecidableEq B] :
    ((f.comp^[m] X).map (algebraMap O B)).roots.toFinset.card ≤
      Nat.card (ResidueField O) ^ m :=
  calc _ ≤ _ := Multiset.toFinset_card_le _
    _ ≤ _ := card_roots' _
    _ ≤ (f.comp^[m] X).natDegree := natDegree_map_le
    _ = _ := (hf.isMonicOfDegree_iterate m).natDegree_eq

omit hπ [IsAdicComplete (maximalIdeal O) O] in
/-- In a domain, the finite set of roots of the `m`-th iterate consists of its roots. -/
private theorem mem_roots_toFinset_iff_aeval_eq_zero [IsDomain B] [DecidableEq B] {s : B} :
    s ∈ ((f.comp^[m] X).map (algebraMap O B)).roots.toFinset ↔
      aeval s (f.comp^[m] X) = 0 := by
  rw [Multiset.mem_toFinset, mem_roots ((hf.isMonicOfDegree_iterate m).monic.map _).ne_zero,
    IsRoot.def, eval_map_algebraMap]

/-- Evaluation of the formal-module action at a root `s`, descended to `O ⧸ (π ^ m)`.
Its values are roots of the `m`-th iterate. -/
def formalModuleOrbitMap {s : B} (hs : aeval s (f.comp^[m] X) = 0)
    (x : O ⧸ Ideal.span {π ^ m}) : {s : B // aeval s (f.comp^[m] X) = 0} :=
  ⟨(hf.isDistinguishedAt_iterate m).aevalRoot hs ((hf.isLubinTateSeries.formalModule hπ).act
    (Function.surjInv Ideal.Quotient.mk_surjective x)).toPowerSeries,
    aeval_aevalRoot_formalModule_act hπ hf hs _⟩

/-- On the class of `a`, the orbit map is evaluation of `[a]_f`. -/
@[simp]
theorem formalModuleOrbitMap_mk {s : B} (hs : aeval s (f.comp^[m] X) = 0) (a : O) :
    (formalModuleOrbitMap hπ hf hs (Ideal.Quotient.mk _ a) : B) =
      (hf.isDistinguishedAt_iterate m).aevalRoot hs
        ((hf.isLubinTateSeries.formalModule hπ).act a).toPowerSeries :=
  aevalRoot_formalModule_act_eq_of_sub_mem hπ hf hs
    (Ideal.Quotient.eq.mp (Function.surjInv_eq Ideal.Quotient.mk_surjective _))

/-- At a primitive root, the orbit map is injective. -/
theorem formalModuleOrbitMap_injective [IsDomain B] {t : B}
    (ht : aeval t (f.comp^[m] X) = 0) (ht' : aeval t (f.comp^[m - 1] X) ≠ 0) :
    Function.Injective (formalModuleOrbitMap hπ hf ht) := fun x y hxy ↦ by
  rw [← Function.surjInv_eq Ideal.Quotient.mk_surjective x,
    ← Function.surjInv_eq Ideal.Quotient.mk_surjective y]
  exact Ideal.Quotient.eq.mpr
    (sub_mem_of_aevalRoot_formalModule_act_eq hπ hf ht ht' (congrArg Subtype.val hxy))

/-- **The number of roots of the iterate.** If the `m`-th iterate of `f` has a root `t` in a
domain `B` which is not a root of the `(m - 1)`-st, then it has exactly `q ^ m` distinct roots
in `B`, the values `[a]_f(t)` for `a` in `O ⧸ (π ^ m)`. -/
theorem card_roots_toFinset_map_iterate [IsDomain B] [DecidableEq B] {t : B}
    (ht : aeval t (f.comp^[m] X) = 0) (ht' : aeval t (f.comp^[m - 1] X) ≠ 0) :
    ((f.comp^[m] X).map (algebraMap O B)).roots.toFinset.card = Nat.card (ResidueField O) ^ m := by
  refine (card_roots_toFinset_le hf).antisymm ?_
  have := hf.isLubinTateSeries.finite_residueField
  have : Finite (O ⧸ Ideal.span {π ^ m}) := by
    rw [hπ.span_pow_eq_maximalIdeal_pow]
    infer_instance
  rw [← TauCeti.IsDiscreteValuationRing.cardQuot_span_pow hπ,
    Submodule.cardQuot_apply, ← Nat.card_eq_finsetCard]
  exact Nat.card_le_card_of_injective
    (fun x ↦ ⟨_, (mem_roots_toFinset_iff_aeval_eq_zero hf).mpr
      (formalModuleOrbitMap hπ hf ht x).property⟩)
    fun x y hxy ↦ formalModuleOrbitMap_injective hπ hf ht ht' (Subtype.ext (Subtype.mk.inj hxy))

/-- At a primitive root, evaluation of quotient classes is a bijection onto all roots of the
`m`-th iterate. -/
theorem formalModuleOrbitMap_bijective [IsDomain B] {t : B}
    (ht : aeval t (f.comp^[m] X) = 0) (ht' : aeval t (f.comp^[m - 1] X) ≠ 0) :
    Function.Bijective (formalModuleOrbitMap hπ hf ht) := by
  classical
  let R := ((f.comp^[m] X).map (algebraMap O B)).roots.toFinset
  let e : {s : B // aeval s (f.comp^[m] X) = 0} ≃ R :=
    Equiv.subtypeEquivRight fun _ ↦ (mem_roots_toFinset_iff_aeval_eq_zero hf).symm
  have := Finite.of_equiv R e.symm
  apply (formalModuleOrbitMap_injective hπ hf ht ht').bijective_of_nat_card_le
  rw [Nat.card_congr e, Nat.card_eq_finsetCard, card_roots_toFinset_map_iterate hπ hf ht ht',
    ← Submodule.cardQuot_apply, TauCeti.IsDiscreteValuationRing.cardQuot_span_pow hπ]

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
  obtain ⟨x, hx⟩ := (formalModuleOrbitMap_bijective hπ hf ht ht').surjective ⟨s, hs⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨a, (formalModuleOrbitMap_mk hπ hf ht a).symm.trans (congrArg Subtype.val hx)⟩

/-- **Algebra endomorphisms act on the torsion through scalars.** If an `O`-algebra endomorphism `ψ`
of a domain sends one root `t` of the `m`-th iterate, not a root of the `(m - 1)`-st, to `[a]_f(t)`,
then it acts as `[a]_f` on every root of the `m`-th iterate. -/
theorem algHom_apply_eq_aevalRoot_formalModule_act [IsDomain B] {t : B}
    (ht : aeval t (f.comp^[m] X) = 0) (ht' : aeval t (f.comp^[m - 1] X) ≠ 0) (ψ : B →ₐ[O] B)
    {a : O} (ha : ψ t = (hf.isDistinguishedAt_iterate m).aevalRoot ht
      ((hf.isLubinTateSeries.formalModule hπ).act a).toPowerSeries)
    {s : B} (hs : aeval s (f.comp^[m] X) = 0) :
    ψ s = (hf.isDistinguishedAt_iterate m).aevalRoot hs
      ((hf.isLubinTateSeries.formalModule hπ).act a).toPowerSeries := by
  -- Write `s = [b]_f(t)`; then `ψ(s) = [b]_f(ψ t) = [b]_f([a]_f(t)) = [a]_f([b]_f(t))`.
  obtain ⟨b, rfl⟩ := exists_aevalRoot_formalModule_act_eq hπ hf ht ht' hs
  have H := hf.isDistinguishedAt_iterate m
  rw [H.map_aevalRoot, H.aevalRoot_congr _ H (aeval_aevalRoot_formalModule_act hπ hf ht a) ha,
    ← aevalRoot_formalModule_act_mul hπ hf, mul_comm, aevalRoot_formalModule_act_mul hπ hf]

/-- If the `m`-th iterate of `f` has a root in a domain `B` which is not a root of the
`(m - 1)`-st, then it splits over `B`. -/
theorem splits_map_iterate [IsDomain B] {t : B} (ht : aeval t (f.comp^[m] X) = 0)
    (ht' : aeval t (f.comp^[m - 1] X) ≠ 0) :
    ((f.comp^[m] X).map (algebraMap O B)).Splits := by
  classical
  refine splits_iff_card_roots.mpr (le_antisymm (card_roots' _) ?_)
  rw [(hf.isMonicOfDegree_iterate m).monic.natDegree_map,
    (hf.isMonicOfDegree_iterate m).natDegree_eq, ← card_roots_toFinset_map_iterate hπ hf ht ht']
  exact Multiset.toFinset_card_le _

/-- **Splitting does not depend on the Lubin–Tate polynomial.** If the `m`-th iterate of a
Lubin–Tate polynomial `f` splits over a domain `B`, then so does the `m`-th iterate of every other
Lubin–Tate polynomial for the same uniformizer. -/
theorem splits_map_iterate_of_splits [IsDomain B] {g : O[X]}
    (hg : IsLubinTatePolynomial π (Nat.card (ResidueField O)) g)
    (hB : ((f.comp^[m] X).map (algebraMap O B)).Splits) :
    ((g.comp^[m] X).map (algebraMap O B)).Splits := by
  by_cases hO : FaithfulSMul O B
  swap
  · rw [hg.map_iterate_eq_X_pow_of_not_faithfulSMul hO]
    exact .X_pow _
  obtain _ | m := m
  · simp
  -- The comparison `[1]_(g, f)` carries a primitive root for `f` to a primitive root for `g`.
  obtain ⟨t, ht, ht'⟩ := exists_aeval_iterate_succ_eq_zero_and_ne_zero
    (by simpa using hπ.ne_zero) hπ.not_isUnit hf hB
  refine splits_map_iterate hπ hg (aeval_aevalRoot_formalModuleHom hπ hg hf ht 1) fun h ↦ ht' ?_
  have h' := aeval_aevalRoot_formalModuleHom hπ hf hg h 1
  rwa [(hg.isDistinguishedAt_iterate _).aevalRoot_congr _ (hg.isDistinguishedAt_iterate _)
    (aeval_aevalRoot_formalModuleHom hπ hg hf ht 1) rfl,
    aevalRoot_formalModuleHom_one_aevalRoot hπ hf hg ht] at h'

/-- If the `m`-th iterate of `f` has a root in a domain `B` which is not a root of the
`(m - 1)`-st, then its roots in `B` are simple. -/
theorem nodup_roots_map_iterate [IsDomain B] {t : B} (ht : aeval t (f.comp^[m] X) = 0)
    (ht' : aeval t (f.comp^[m - 1] X) ≠ 0) :
    ((f.comp^[m] X).map (algebraMap O B)).roots.Nodup := by
  classical
  refine Multiset.toFinset_card_eq_card_iff_nodup.mp (le_antisymm (Multiset.toFinset_card_le _) ?_)
  rw [card_roots_toFinset_map_iterate hπ hf ht ht', ← (hf.isMonicOfDegree_iterate m).natDegree_eq,
    ← ((hf.isMonicOfDegree_iterate m).monic.natDegree_map (algebraMap O B))]
  exact card_roots' _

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

/-- **The iterates of a Lubin–Tate polynomial are separable.** Let `O` be a complete discrete
valuation ring with uniformizer `π` and residue field of cardinality `q`, `f` a Lubin–Tate
polynomial for `π`, and `K` a field containing `O`, such as its fraction field. Then every iterate
`f^{∘m}` is separable over `K`, in every characteristic. -/
theorem separable_map_iterate (K : Type*) [Field K] [Algebra O K] [FaithfulSMul O K] :
    ((f.comp^[m] X).map (algebraMap O K)).Separable := by
  obtain _ | m := m
  · simpa using separable_X
  let L := AlgebraicClosure K
  have : FaithfulSMul O L := (faithfulSMul_iff_algebraMap_injective O L).mpr <| by
    rw [IsScalarTower.algebraMap_eq O K L]
    exact (algebraMap K L).injective.comp (FaithfulSMul.algebraMap_injective O K)
  obtain ⟨t, ht, ht'⟩ := exists_aeval_iterate_succ_eq_zero_and_ne_zero
    (by simpa using hπ.ne_zero) hπ.not_isUnit hf
    (IsAlgClosed.splits ((f.comp^[m + 1] X).map (algebraMap O L)))
  rw [← separable_map (algebraMap K L), map_map, ← IsScalarTower.algebraMap_eq,
    ← nodup_roots_iff_of_splits ((hf.isMonicOfDegree_iterate _).monic.map _).ne_zero
      (splits_map_iterate hπ hf ht ht')]
  exact nodup_roots_map_iterate hπ hf ht ht'

/-- Every iterate of a Lubin–Tate polynomial splits over a separably closed field, in every
characteristic. -/
theorem splits_map_iterate_of_isSepClosed (L : Type*) [Field L] [Algebra O L] [IsSepClosed L]
    (m : ℕ) : ((f.comp^[m] X).map (algebraMap O L)).Splits := by
  by_cases hO : FaithfulSMul O L
  · exact IsSepClosed.splits_of_separable _ (separable_map_iterate hπ hf L)
  · rw [hf.map_iterate_eq_X_pow_of_not_faithfulSMul hO]
    exact .X_pow _

end Splitting

section Field

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] {π : O} {f : O[X]} {K L : Type*} [Field K] [Algebra O K]
  [Field L] [Algebra O L] [Algebra K L] [IsScalarTower O K L]

/-- **A primitive Lubin–Tate root generates the division field.** Let `O` be a complete discrete
valuation ring with uniformizer `π` and residue field of cardinality `q`, and `f` a Lubin–Tate
polynomial for `π`. If `t` is a root of the `m`-th iterate of `f` in a field `L` containing `K`,
but not of the `(m - 1)`-st, then every root of the `m`-th iterate in `L` lies in `K(t)`. -/
theorem mem_adjoin_simple_of_aeval_iterate_eq_zero (hπ : Irreducible π)
    (hf : IsLubinTatePolynomial π (Nat.card (ResidueField O)) f) {m : ℕ} {t : L}
    (ht : aeval t (f.comp^[m] X) = 0) (ht' : aeval t (f.comp^[m - 1] X) ≠ 0) {s : L}
    (hs : aeval s (f.comp^[m] X) = 0) : s ∈ K⟮t⟯ := by
  have hle : Algebra.adjoin O {t} ≤ (K⟮t⟯.toSubalgebra.restrictScalars O) :=
    Algebra.adjoin_le <| Set.singleton_subset_iff.mpr <|
      IntermediateField.mem_adjoin_simple_self K t
  exact hle (hf.mem_adjoin_of_aeval_iterate_eq_zero hπ ht ht' hs)

end Field

end IsLubinTatePolynomial

/-! ### The division fields -/

namespace LubinTate

open IntermediateField

variable {O : Type*} [CommRing O] (K L : Type*) [Field K] [Field L] [Algebra O L] [Algebra K L]
  (f : O[X])

/-- The `m`-th division field of `f` in an extension `L/K`: the subfield generated over `K` by the
roots of the iterate `f^{∘m}`. For a Lubin–Tate polynomial `f` these are the `π ^ m`-torsion points
of its formal module. -/
def divisionField (m : ℕ) : IntermediateField K L :=
  adjoin K {s | aeval s (f.comp^[m] X) = 0}

/-- Unfolds `divisionField` to the subfield generated by the roots of the iterate. -/
theorem divisionField_def (m : ℕ) :
    divisionField K L f m = adjoin K {s | aeval s (f.comp^[m] X) = 0} :=
  (rfl)

/-- The division field of level `0` is the base field. -/
@[simp]
theorem divisionField_zero : divisionField K L f 0 = ⊥ := by
  simp [divisionField_def]

variable {K L f}

/-- The `m`-th division field is the smallest intermediate field containing the roots of the
`m`-th iterate. -/
theorem divisionField_le_iff {m : ℕ} {E : IntermediateField K L} :
    divisionField K L f m ≤ E ↔ ∀ s : L, aeval s (f.comp^[m] X) = 0 → s ∈ E := by
  simp [divisionField_def, adjoin_le_iff, Set.subset_def]

/-- A root of an iterate lies in the corresponding division field. -/
theorem mem_divisionField {m : ℕ} {s : L} (hs : aeval s (f.comp^[m] X) = 0) :
    s ∈ divisionField K L f m :=
  divisionField_le_iff.mp le_rfl s hs

/-- An automorphism fixes the `m`-th division field exactly when it fixes the roots of the `m`-th
iterate. -/
theorem mem_fixingSubgroup_divisionField_iff {m : ℕ} {σ : Gal(L/K)} :
    σ ∈ (divisionField K L f m).fixingSubgroup ↔
      ∀ s : L, aeval s (f.comp^[m] X) = 0 → σ s = s := by
  simpa [divisionField_def] using
    forall_mem_adjoin_smul_eq_self_iff K (S := {s : L | aeval s (f.comp^[m] X) = 0}) σ

end LubinTate

namespace IsLubinTatePolynomial

open IntermediateField LubinTate

/-- The division fields of a Lubin–Tate polynomial increase with the level. -/
theorem monotone_divisionField {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {q : ℕ} {f : O[X]}
    (K L : Type*) [Field K] [Field L] [Algebra O L] [Algebra K L]
    (hf : IsLubinTatePolynomial π q f) : Monotone (divisionField K L f) := fun _ _ h ↦
  divisionField_le_iff.mpr fun _ hs ↦ mem_divisionField (hf.aeval_iterate_eq_zero_of_le h hs)

/-- If every root in `L` of the `(m + 1)`-st iterate is a root of the `m`-th, then the division
fields of levels `m + 1` and `m` in `L` agree. -/
theorem divisionField_succ_eq_of_forall {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {q : ℕ}
    {f : O[X]} (K : Type*) {L : Type*} [Field K] [Field L] [Algebra O L] [Algebra K L]
    (hf : IsLubinTatePolynomial π q f) {m : ℕ}
    (h : ∀ s : L, aeval s (f.comp^[m + 1] X) = 0 → aeval s (f.comp^[m] X) = 0) :
    divisionField K L f (m + 1) = divisionField K L f m :=
  (divisionField_le_iff.mpr fun s hs ↦ mem_divisionField (h s hs)).antisymm
    (hf.monotone_divisionField K L m.le_succ)

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {π : O} {f g : O[X]}
  (K : Type*) {L : Type*} [Field K] [Algebra O K] [Field L] [Algebra O L] [Algebra K L]
  [IsScalarTower O K L]

variable [IsAdicComplete (maximalIdeal O) O]

variable (hπ : Irreducible π) (hf : IsLubinTatePolynomial π (Nat.card (ResidueField O)) f)
include hπ hf

/-- The `m`-th division field is generated by any root of the `m`-th iterate which is not a root of
the `(m - 1)`-st. -/
theorem divisionField_eq_adjoin_simple {m : ℕ} {t : L} (ht : aeval t (f.comp^[m] X) = 0)
    (ht' : aeval t (f.comp^[m - 1] X) ≠ 0) : divisionField K L f m = K⟮t⟯ :=
  le_antisymm
    (divisionField_le_iff.mpr fun _ ↦ hf.mem_adjoin_simple_of_aeval_iterate_eq_zero hπ ht ht')
    (adjoin_simple_le_iff.mpr (mem_divisionField ht))

/-- One of the two inclusions between the division fields of two Lubin–Tate polynomials. -/
private theorem divisionField_le_divisionField
    (hg : IsLubinTatePolynomial π (Nat.card (ResidueField O)) g) (m : ℕ) :
    divisionField K L f m ≤ divisionField K L g m := by
  refine divisionField_le_iff.mpr fun s hs ↦ ?_
  -- `s = [1]_(f, g)(s')` for the root `s' = [1]_(g, f)(s)`, so `s` is a polynomial in `s'`.
  have hs' := mem_divisionField (K := K) (aeval_aevalRoot_formalModuleHom hπ hg hf hs 1)
  rw [← aevalRoot_formalModuleHom_one_aevalRoot hπ hf hg hs]
  obtain ⟨p, hp⟩ := (hg.isDistinguishedAt_iterate m).exists_aevalRoot_eq_aeval
    (aeval_aevalRoot_formalModuleHom hπ hg hf hs 1)
    (hf.isLubinTateSeries.formalModuleHom hg.isLubinTateSeries hπ 1).toPowerSeries
  rw [hp]
  exact IntermediateField.aeval_coe (divisionField K L g m) ⟨_, hs'⟩ p ▸ Subtype.property _

variable (L) in
/-- **The division fields do not depend on the Lubin–Tate polynomial**: two Lubin–Tate polynomials
for the same uniformizer have the same division fields. -/
theorem divisionField_eq_divisionField
    (hg : IsLubinTatePolynomial π (Nat.card (ResidueField O)) g) (m : ℕ) :
    divisionField K L f m = divisionField K L g m :=
  (divisionField_le_divisionField K hπ hf hg m).antisymm
    (divisionField_le_divisionField K hπ hg hf m)

omit [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] hπ hf in
variable (L) in
/-- The division fields of a Lubin–Tate polynomial are finite extensions of `K`. -/
theorem finiteDimensional_divisionField [IsLocalRing O] {q : ℕ}
    (hf : IsLubinTatePolynomial π q f) (m : ℕ) : FiniteDimensional K (divisionField K L f m) := by
  have hm := (hf.isMonicOfDegree_iterate m).monic
  have : Finite {s : L | aeval s (f.comp^[m] X) = 0} :=
    ((f.comp^[m] X).rootSet_finite L).subset fun s hs ↦
      mem_rootSet'.mpr ⟨(hm.map (algebraMap O L)).ne_zero, hs⟩
  rw [divisionField_def]
  exact finiteDimensional_adjoin fun s hs ↦ .tower_top (R := O) ⟨_, hm, hs⟩

/-- **The degree of the division fields**: if the `(m + 1)`-st iterate of `f` splits over `L`, then
the division field of level `m + 1` has degree `(q - 1) q ^ m` over `K`. -/
theorem finrank_divisionField_succ [IsFractionRing O K] {m : ℕ}
    (hL : ((f.comp^[m + 1] X).map (algebraMap O L)).Splits) :
    Module.finrank K (divisionField K L f (m + 1)) =
      (Nat.card (ResidueField O) - 1) * Nat.card (ResidueField O) ^ m := by
  have : FaithfulSMul O L := .trans O K L
  obtain ⟨t, ht, ht'⟩ := hf.exists_aeval_iterate_succ_eq_zero_and_ne_zero
    (by simpa using hπ.ne_zero) hπ.not_isUnit hL
  rw [hf.divisionField_eq_adjoin_simple K hπ ht ht', hf.finrank_adjoin_eq hπ ht ht',
    Nat.add_sub_cancel]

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
  exact ⟨hf.finrank_adjoin_eq hπ ht ht',
    fun s hs ↦ hf.mem_adjoin_simple_of_aeval_iterate_eq_zero hπ ht ht' hs⟩

end TauCeti
