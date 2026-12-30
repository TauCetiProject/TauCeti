/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Frobenius splittings and compatible ideals

For a prime `p`, a Frobenius splitting of a commutative ring of characteristic `p` is an
additive map `σ`
with `σ(a ^ p * b) = a * σ(b)` and `σ(1) = 1`. The scalar identity expresses linearity
from the Frobenius pushforward: its underlying additive group is the ring, with scalar
multiplication `a • b = a ^ p * b`. The equation `(p : R) = 0` is stored rather than
an exact-characteristic instance, so the zero ring and quotients by the unit ideal are included.

An ideal is compatible with a specified splitting when `σ(I) ⊆ I`. Compatible ideals are
closed under sums and intersections and are radical. Thus the scheme-theoretic intersection
and union of two compatibly split affine closed subschemes are reduced. Compatibility is
with one fixed splitting; radical ideals alone need not have radical sums.

The splitting descends to every compatible quotient. Perfect rings supply examples by
inverse Frobenius; no perfection, finiteness or Noetherian hypothesis is used in the ideal
theorems.

Every field of characteristic `p` has a splitting, and a splitting `σ` of `R` gives one of the
polynomial ring `R[X]`, which sends `c * X ^ (p * n)` to `σ c * X ^ n` and `c * X ^ n` to `0` if `p`
does not divide `n`. An additive map of a domain with `φ (a ^ p * x) = a * φ x`, normalized at one
or not, extends to the field of fractions.

## Main declarations

* `TauCeti.FrobeniusSplitting`: Frobenius splittings.
* `TauCeti.FrobeniusSplitting.IsCompatible`: compatibility of an ideal with a splitting.
* `TauCeti.FrobeniusSplitting.ofPerfect`: the splitting of a perfect ring.
* `TauCeti.FrobeniusSplitting.nonempty_of_field`: every field of characteristic `p` has a splitting.
* `TauCeti.FrobeniusSplitting.polynomial`: the splitting of `R[X]` given by a splitting of `R`.
* `TauCeti.exists_map_pow_mul_and_map_algebraMap`: extension to the field of fractions.

## References

* M. Brion and S. Kumar, *Frobenius splitting methods in geometry and representation theory*,
  Birkhäuser (2005), §1.1.
-/

public section

namespace TauCeti

variable (R : Type*) [CommRing R] (p : ℕ)

/-- A retraction of Frobenius that is linear for the Frobenius-twisted scalar action
on its source. -/
structure FrobeniusSplitting (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] where
  /-- The ring has characteristic dividing `p`, including the zero ring. -/
  char_eq_zero : (p : R) = 0
  /-- The additive map underlying the splitting. -/
  toAddMonoidHom : R →+ R
  /-- Linearity for the scalar action on the Frobenius pushforward. -/
  map_pow_mul' (a b : R) : toAddMonoidHom (a ^ p * b) = a * toAddMonoidHom b
  /-- The splitting is normalized at one. -/
  map_one' : toAddMonoidHom 1 = 1

namespace FrobeniusSplitting

variable {R p} [Fact p.Prime]

instance : FunLike (FrobeniusSplitting R p) R R where
  coe σ := σ.toAddMonoidHom
  coe_injective σ τ h := by
    cases σ
    cases τ
    congr
    exact DFunLike.coe_injective h

instance : AddMonoidHomClass (FrobeniusSplitting R p) R R where
  map_zero σ := σ.toAddMonoidHom.map_zero
  map_add σ := σ.toAddMonoidHom.map_add

instance : OneHomClass (FrobeniusSplitting R p) R R where
  map_one σ := σ.map_one'

@[simp]
theorem coe_toAddMonoidHom (σ : FrobeniusSplitting R p) : ⇑σ.toAddMonoidHom = σ := (rfl)

@[ext]
theorem ext {σ τ : FrobeniusSplitting R p} (h : ∀ a, σ a = τ a) : σ = τ :=
  DFunLike.ext _ _ h

variable (σ : FrobeniusSplitting R p)

/-- Linearity for the Frobenius-twisted scalar action. -/
@[simp]
theorem map_pow_mul (a b : R) : σ (a ^ p * b) = a * σ b := σ.map_pow_mul' a b

/-- A Frobenius splitting retracts the `p`-th power map. -/
@[simp]
theorem apply_pow (a : R) : σ (a ^ p) = a := by
  have h := σ.map_pow_mul a 1
  simp only [mul_one, map_one] at h
  exact h

variable [CharP R p] in
/-- The underlying function is a left inverse to Frobenius. -/
theorem leftInverse_frobenius : Function.LeftInverse σ (frobenius R p) :=
  σ.apply_pow

variable [CharP R p] in
include σ in
/-- Frobenius is injective on a Frobenius-split ring. -/
theorem frobenius_injective : Function.Injective (frobenius R p) :=
  (leftInverse_frobenius σ).injective

/-- An ideal is compatible with `σ` if the splitting preserves it. -/
def IsCompatible (I : Ideal R) : Prop := ∀ a ∈ I, σ a ∈ I

/-- Compatibility means preservation of ideal membership by the splitting. -/
theorem isCompatible_iff (I : Ideal R) :
    σ.IsCompatible I ↔ ∀ a ∈ I, σ a ∈ I := Iff.rfl

/-- The zero ideal is compatible with every splitting. -/
@[simp]
theorem isCompatible_bot : σ.IsCompatible ⊥ := by
  intro a ha
  simp only [Ideal.mem_bot, (Ideal.mem_bot.mp ha), map_zero]

/-- The unit ideal is compatible with every splitting. -/
@[simp]
theorem isCompatible_top : σ.IsCompatible ⊤ := fun _ _ ↦ Submodule.mem_top

namespace IsCompatible

variable {σ} {I J : Ideal R}

/-- Intersections preserve compatibility with the same splitting. -/
theorem inf (hI : σ.IsCompatible I) (hJ : σ.IsCompatible J) :
    σ.IsCompatible (I ⊓ J) :=
  fun a ha ↦ ⟨hI a ha.1, hJ a ha.2⟩

/-- Sums preserve compatibility with the same splitting. -/
theorem sup (hI : σ.IsCompatible I) (hJ : σ.IsCompatible J) :
    σ.IsCompatible (I ⊔ J) := by
  intro a ha
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp ha
  rw [map_add]
  exact (I ⊔ J).add_mem (Submodule.mem_sup_left (hI x hx))
    (Submodule.mem_sup_right (hJ y hy))

/-- Arbitrary intersections preserve compatibility, including the empty intersection. -/
theorem iInf {ι : Sort*} {I : ι → Ideal R} (hI : ∀ i, σ.IsCompatible (I i)) :
    σ.IsCompatible (⨅ i, I i) := by
  intro a ha
  simp only [Ideal.mem_iInf] at ha ⊢
  exact fun i ↦ hI i a (ha i)

/-- A compatible ideal is closed under taking `p`-th roots. -/
theorem mem_of_pow_mem (hI : σ.IsCompatible I) {a : R} (ha : a ^ p ∈ I) : a ∈ I := by
  simpa only [σ.apply_pow] using hI (a ^ p) ha

/-- Compatibly split ideals are radical. -/
theorem isRadical (hI : σ.IsCompatible I) : I.IsRadical :=
  (Ideal.isRadical_iff_pow_one_lt p (Fact.out : p.Prime).one_lt).mpr
    fun _ ha ↦ hI.mem_of_pow_mem ha

/-- A compatible closed subscheme is reduced. -/
theorem isReduced_quotient (hI : σ.IsCompatible I) : IsReduced (R ⧸ I) :=
  (Ideal.isRadical_iff_quotient_reduced I).mp hI.isRadical

/-- Descend a splitting to a compatible quotient. The additive quotient map is used;
the splitting itself is not a ring homomorphism. -/
def quotient (hI : σ.IsCompatible I) : FrobeniusSplitting (R ⧸ I) p where
  char_eq_zero := by
    rw [← map_natCast (Ideal.Quotient.mk I) p, σ.char_eq_zero, map_zero]
  toAddMonoidHom := QuotientAddGroup.map I.toAddSubgroup I.toAddSubgroup σ.toAddMonoidHom hI
  map_pow_mul' a b := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    -- The ring quotient and additive quotient have the same representatives.
    exact congrArg (Ideal.Quotient.mk I) (σ.map_pow_mul a b)
  map_one' := congrArg (Ideal.Quotient.mk I) (map_one σ)

/-- The descended splitting acts on a residue class by splitting a representative. -/
@[simp]
theorem quotient_mk (hI : σ.IsCompatible I) (a : R) :
    hI.quotient (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I (σ a) := (rfl)

/-- Compatibility of an ideal in a compatible quotient is equivalent to compatibility
of its inverse image in the original ring. -/
theorem quotient_isCompatible_iff (hI : σ.IsCompatible I) (J : Ideal (R ⧸ I)) :
    hI.quotient.IsCompatible J ↔ σ.IsCompatible (J.comap (Ideal.Quotient.mk I)) := by
  constructor
  · intro h a ha
    exact h (Ideal.Quotient.mk I a) ha
  · intro h a ha
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact h a ha

end IsCompatible

include σ in
/-- Every Frobenius-split ring is reduced. -/
theorem isReduced : IsReduced R :=
  Ideal.isRadical_bot_iff.mp (IsCompatible.isRadical (isCompatible_bot σ))

section Perfect

variable [CharP R p] [PerfectRing R p]

/-- Inverse Frobenius gives the canonical splitting of a perfect ring. -/
noncomputable def ofPerfect : FrobeniusSplitting R p where
  char_eq_zero := CharP.cast_eq_zero R p
  toAddMonoidHom := (frobeniusEquiv R p).symm.toAddMonoidHom
  map_pow_mul' a b := by
    -- The additive homomorphism here is the underlying map of inverse Frobenius.
    exact ((frobeniusEquiv R p).symm.map_mul (a ^ p) b).trans
      (congrArg (· * (frobeniusEquiv R p).symm b) (frobeniusEquiv_symm_pow R p a))
  map_one' := (frobeniusEquiv R p).symm.map_one

/-- The canonical perfect-ring splitting is inverse Frobenius. -/
@[simp]
theorem ofPerfect_apply (a : R) :
    ofPerfect (R := R) (p := p) a = (frobeniusEquiv R p).symm a := (rfl)

/-- On a perfect ring, compatibility with inverse Frobenius is exactly radicality. -/
theorem ofPerfect_isCompatible_iff (I : Ideal R) :
    (ofPerfect (R := R) (p := p)).IsCompatible I ↔ I.IsRadical := by
  refine ⟨fun h ↦ h.isRadical, fun h a ha ↦ ?_⟩
  apply (Ideal.isRadical_iff_pow_one_lt p (Fact.out : p.Prime).one_lt).mp h
  simpa only [ofPerfect_apply, frobeniusEquiv_symm_pow_p] using ha

end Perfect

/-- Every field of characteristic `p` has a Frobenius splitting. The field can have infinite degree
over its subfield of `p`-th powers. -/
theorem nonempty_of_field (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] :
    Nonempty (FrobeniusSplitting k p) := by
  -- A linear retraction of `k` onto its subfield of `p`-th powers, followed by the `p`-th root.
  let k₀ := (frobenius k p).fieldRange
  let e : k ≃+* k₀ := (frobenius k p).rangeRestrictFieldEquiv
  obtain ⟨g, hg⟩ := (Algebra.linearMap k₀ k).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap k₀ k).injective)
  have hg1 : g 1 = 1 := by simpa using LinearMap.congr_fun hg 1
  refine ⟨CharP.cast_eq_zero k p, e.symm.toAddMonoidHom.comp g.toAddMonoidHom, fun a x ↦ ?_, ?_⟩
  · have h : a ^ p * x = e a • x := by
      rw [Subfield.smul_def, RingHom.rangeRestrictFieldEquiv_apply_coe, frobenius_def, smul_eq_mul]
    simp [h]
  · simp [hg1]

section Polynomial

open Polynomial

/-- The additive map underlying `TauCeti.FrobeniusSplitting.polynomial`. -/
private noncomputable def polynomialAux : R[X] →+ R[X] :=
  (lsum fun n ↦ if p ∣ n then
    ((monomial (n / p)).toAddMonoidHom.comp σ.toAddMonoidHom).toNatLinearMap else 0).toAddMonoidHom

private theorem polynomialAux_monomial (n : ℕ) (c : R) :
    σ.polynomialAux (monomial n c) = if p ∣ n then monomial (n / p) (σ c) else 0 := by
  simp only [polynomialAux, LinearMap.toAddMonoidHom_coe, lsum_apply]
  rw [sum_monomial_index _ _ (by simp)]
  split_ifs <;> simp

private theorem polynomialAux_pow_mul (a x : R[X]) :
    σ.polynomialAux (a ^ p * x) = a * σ.polynomialAux x := by
  obtain _ | _ := subsingleton_or_nontrivial R
  · exact Subsingleton.elim _ _
  have hp : p.Prime := Fact.out
  have : CharP R p := (CharP.charP_iff_prime_eq_zero hp).mpr σ.char_eq_zero
  induction a using Polynomial.induction_on' with
  | add a b ha hb => rw [add_pow_char, add_mul, map_add, ha, hb, add_mul]
  | monomial m a =>
    induction x using Polynomial.induction_on' with
    | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
    | monomial n c =>
      simp only [monomial_pow, monomial_mul_monomial, polynomialAux_monomial, map_pow_mul,
        Nat.dvd_add_right (dvd_mul_left p m)]
      split_ifs
      · rw [monomial_mul_monomial, mul_comm m p, Nat.mul_add_div hp.pos]
      · rw [mul_zero]

/-- The Frobenius splitting of the polynomial ring `R[X]` given by a splitting `σ` of `R`. It sends
`c * X ^ (p * n)` to `σ c * X ^ n`, and `c * X ^ n` to `0` if `p` does not divide `n`. -/
noncomputable def polynomial : FrobeniusSplitting R[X] p where
  char_eq_zero := by rw [← map_natCast C, σ.char_eq_zero, map_zero]
  toAddMonoidHom := σ.polynomialAux
  map_pow_mul' := σ.polynomialAux_pow_mul
  map_one' := by rw [← monomial_zero_one, polynomialAux_monomial]; simp

/-- The value of the splitting of `R[X]` at a monomial. -/
@[simp]
theorem polynomial_monomial (n : ℕ) (c : R) :
    σ.polynomial (monomial n c) = if p ∣ n then monomial (n / p) (σ c) else 0 :=
  σ.polynomialAux_monomial n c

/-- The splitting of `R[X]` extends that of `R`. -/
@[simp]
theorem polynomial_C (c : R) : σ.polynomial (C c) = C (σ c) := by
  rw [← monomial_zero_left, polynomial_monomial]
  simp

end Polynomial

end FrobeniusSplitting

section FractionField

variable {A K : Type*} [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K]

/-- An additive map `φ₀` of a domain `A` with `φ₀ (a ^ p * x) = a * φ₀ x` extends to an additive map
of its field of fractions with the same property. -/
theorem exists_map_pow_mul_and_map_algebraMap {p : ℕ} (hp : p ≠ 0) (φ₀ : A →+ A)
    (hφ₀ : ∀ a x, φ₀ (a ^ p * x) = a * φ₀ x) :
    ∃ φ : K →+ K, (∀ a x, φ (a ^ p * x) = a * φ x) ∧
      ∀ a, φ (algebraMap A K a) = algebraMap A K (φ₀ a) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hp
  have hinj := IsFractionRing.injective A K
  have : IsDomain A := Function.Injective.isDomain (algebraMap A K) hinj
  choose u v hv huv using IsFractionRing.div_surjective A (K := K)
  let f (x : K) : K := algebraMap A K (φ₀ (u x * v x ^ n)) / algebraMap A K (v x)
  -- The formula for `f` holds for every way of writing `x` as a fraction.
  have hf (a b : A) (hb : b ≠ 0) : f (algebraMap A K a / algebraMap A K b) =
      algebraMap A K (φ₀ (a * b ^ n)) / algebraMap A K b := by
    generalize hx : algebraMap A K a / algebraMap A K b = x
    have hvx : v x ≠ 0 := nonZeroDivisors.ne_zero (hv x)
    have hvx' : algebraMap A K (v x) ≠ 0 := by simpa using hvx
    have hb' : algebraMap A K b ≠ 0 := by simpa using hb
    have h : u x * b = a * v x := by
      rw [← huv x, div_eq_div_iff hb' hvx', ← map_mul, ← map_mul] at hx
      exact (hinj hx).symm
    rw [div_eq_div_iff hvx' hb', ← map_mul, ← map_mul, mul_comm _ b, mul_comm _ (v x), ← hφ₀,
      ← hφ₀]
    congr 2
    linear_combination b ^ n * v x ^ n * h
  have hadd (x y : K) : f (x + y) = f x + f y := by
    have hvx := nonZeroDivisors.ne_zero (hv x)
    have hvy := nonZeroDivisors.ne_zero (hv y)
    have hvx' : algebraMap A K (v x) ≠ 0 := by simpa using hvx
    have hvy' : algebraMap A K (v y) ≠ 0 := by simpa using hvy
    have hx : x = algebraMap A K (u x * v y) / algebraMap A K (v x * v y) := by
      rw [map_mul, map_mul, mul_div_mul_right _ _ hvy', huv]
    have hy : y = algebraMap A K (u y * v x) / algebraMap A K (v x * v y) := by
      rw [map_mul, map_mul, mul_comm (algebraMap A K (v x)), mul_div_mul_right _ _ hvx', huv]
    have hxy : x + y = algebraMap A K (u x * v y + u y * v x) / algebraMap A K (v x * v y) := by
      rw [map_add, add_div, ← hx, ← hy]
    have h0 := mul_ne_zero hvx hvy
    rw [hxy, hf _ _ h0, add_mul, map_add, map_add, add_div, ← hf _ _ h0, ← hf _ _ h0, ← hx, ← hy]
  have hmul (a : A) (x : K) : f (algebraMap A K a ^ (n + 1) * x) = algebraMap A K a * f x := by
    have hvx := nonZeroDivisors.ne_zero (hv x)
    conv_lhs => rw [← huv x, ← mul_div_assoc, ← map_pow, ← map_mul, hf _ _ hvx, mul_assoc, hφ₀]
    rw [map_mul, mul_div_assoc]
  refine ⟨.mk' f hadd, fun a x ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨b, c, hc, rfl⟩ := IsFractionRing.div_surjective A a
    have hc' : algebraMap A K c ≠ 0 := by simpa using nonZeroDivisors.ne_zero hc
    simp only [AddMonoidHom.mk'_apply]
    rw [← mul_right_inj' hc', ← hmul, ← mul_assoc, ← mul_pow, ← mul_assoc,
      mul_div_cancel₀ _ hc', hmul]
  · simpa using hf a 1 one_ne_zero

end FractionField

end TauCeti
