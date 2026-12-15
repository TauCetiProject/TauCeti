/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import TauCeti.RingTheory.DeltaRing.Basic
public import TauCeti.RingTheory.RationalSubring
import TauCeti.Data.Int.Fermat

/-!
# Additive `p`-derivations

Fix a prime `p`. An *additive `p`-derivation* on a commutative ring `R` (`TauCeti.AddPDerivation`,
defined with its sum-rule API in `TauCeti.RingTheory.DeltaRing.Basic`) is a function
`δ : R → R` with `δ 1 = 0` and `δ (x + y) = δ x + δ y + (x ^ p + y ^ p - (x + y) ^ p) / p`, where
the quotient is the integral polynomial `TauCeti.DeltaRing.addCorrection p x y`. Unlike the
`δ`-operation of a `δ`-ring, no product rule is required. Additive `p`-derivations arise as the
semiadditive power operations on the endomorphism ring of the unit of a stable `1`-semiadditive
symmetric monoidal `∞`-category, where they detect higher semiadditivity.

On `ℚ` the *Fermat quotient* `t ↦ (t - t ^ p) / p` is an additive `p`-derivation, and it is the
only one. It preserves the subring `ℤ[S⁻¹]` of rationals whose denominator is invertible in a ring
`R`, and every additive `p`-derivation `δ` on `R` is compatible with it on rational multiples:
`δ (t * x) = t * δ x + (t - t ^ p) / p * x ^ p` for `t ∈ ℤ[S⁻¹]`. Moreover the Fermat quotient
lowers the `p`-adic valuation of rationals of positive valuation by exactly one.

## Main definitions

* `TauCeti.AddPDerivation.fermatQuotient p`: the Fermat quotient `t ↦ (t - t ^ p) / p` on `ℚ`.
* `TauCeti.AddPDerivation.quotient`: the additive `p`-derivation induced on `R ⧸ I` when `δ`
  maps the ideal `I` into itself.

## Main results

* `TauCeti.AddPDerivation.fermatQuotient_mem_unitDenSubring`: the Fermat quotient preserves
  `ℤ[S⁻¹]`.
* `TauCeti.AddPDerivation.map_unitDenSubringHom_mul`: the formula for `δ (t * x)` with `t`
  rational, and its integral case `TauCeti.AddPDerivation.map_intCast_mul`.
* `TauCeti.AddPDerivation.map_unitDenSubringHom`: `δ` restricts to the Fermat quotient on the
  rational elements.
* `TauCeti.AddPDerivation.eq_fermatQuotient`: the Fermat quotient is the only additive
  `p`-derivation on `ℚ`.
* `TauCeti.AddPDerivation.padicValRat_fermatQuotient`: if `0 < v_p(t)` then the Fermat quotient
  of `t` has valuation `v_p(t) - 1`.

## References

* S. Carmeli, T. M. Schlank and L. Yanovski, *Ambidexterity in chromatic homotopy theory*,
  Invent. Math. 228 (2022), §4.1: Definition 4.1.1, Example 4.1.5, Lemmas 4.1.7 and 4.1.9 and
  Proposition 4.1.11.
-/

public section

namespace TauCeti

open DeltaRing

namespace AddPDerivation

section FermatQuotient

variable (p : ℕ) [hp : Fact p.Prime]

/-- The *Fermat quotient* `t ↦ (t - t ^ p) / p`, an additive `p`-derivation on `ℚ` (Carmeli,
Schlank and Yanovski, Example 4.1.5); it is the only one (`eq_fermatQuotient`). On integers it is
the `δ`-operation `n ↦ (n - n ^ p) / p` of `ℤ` (`fermatQuotient_intCast`). This normalization
follows Carmeli, Schlank and Yanovski; it is `-t` times the classical Fermat quotient
`(t ^ (p - 1) - 1) / p`. -/
noncomputable def fermatQuotient : AddPDerivation p ℚ where
  toFun t := (t - t ^ p) / p
  map_add' x y := by
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have h := natCast_mul_addCorrection (p := p) x y
    field_simp
    linear_combination -h
  map_one_eq_zero' := by simp

variable {p}

theorem fermatQuotient_apply (t : ℚ) : fermatQuotient p t = (t - t ^ p) / p :=
  (rfl)

/-- `p` times the Fermat quotient of `t` is `t - t ^ p`. -/
theorem natCast_mul_fermatQuotient (t : ℚ) : (p : ℚ) * fermatQuotient p t = t - t ^ p := by
  rw [fermatQuotient_apply, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)]

/-- On integers, the Fermat quotient is the exact integer quotient `(n - n ^ p) / p`. -/
theorem fermatQuotient_intCast (n : ℤ) :
    fermatQuotient p n = ((n - n ^ p) / p : ℤ) := by
  rw [fermatQuotient_apply, Int.cast_div (Int.ModEq.pow_prime_eq_self hp.out n).dvd
    (by exact_mod_cast hp.out.ne_zero)]
  simp only [Int.cast_sub, Int.cast_pow, Int.cast_natCast]

/-- The Fermat quotient preserves the subring `ℤ[S⁻¹]` of rationals whose denominator is
invertible in `R`. If `p` is invertible in `R` this is clear; otherwise `p` does not divide the
denominator `b` of `t = a / b`, and the Fermat quotient is `c / b ^ p` with
`p * c = a * b ^ (p - 1) - a ^ p`. -/
theorem fermatQuotient_mem_unitDenSubring {S : Type*} [Semiring S] {t : ℚ}
    (ht : t ∈ unitDenSubring S) : fermatQuotient p t ∈ unitDenSubring S := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  by_cases hpu : IsUnit (p : S)
  · -- Here `1 / p ∈ ℤ[S⁻¹]`, and `t - t ^ p ∈ ℤ[S⁻¹]`.
    have hinv : (p : ℚ)⁻¹ ∈ unitDenSubring S :=
      mem_unitDenSubring_iff.mpr (by simpa [Rat.inv_natCast_den, hp.out.ne_zero] using hpu)
    rw [fermatQuotient_apply, div_eq_mul_inv]
    exact (unitDenSubring S).mul_mem
      ((unitDenSubring S).sub_mem ht ((unitDenSubring S).pow_mem ht p)) hinv
  · -- Here `p` does not divide the denominator of `t`, since that denominator is a unit.
    have hden := mem_unitDenSubring_iff.mp ht
    have hb : ¬ (p : ℤ) ∣ (t.den : ℤ) := fun h ↦
      hpu (hden.natCast_of_dvd (Int.natCast_dvd_natCast.mp h))
    obtain ⟨c, hc⟩ := Int.natCast_dvd_mul_pow_sub_pow (a := t.num) hb
    have hmem := intCast_div_natCast_mem_unitDenSubring (R := S) (n := t.den ^ p)
      (by simpa using hden.pow p) c
    convert hmem using 1
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.out.one_le).symm⟩
    have hb0 : (t.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr t.den_ne_zero
    -- Clear denominators, writing `t.num = t * t.den` in `p * c = a * b ^ (p - 1) - a ^ p`.
    have hc' : ((k + 1 : ℕ) : ℚ) * c = t.num * (t.den : ℚ) ^ k - (t.num : ℚ) ^ (k + 1) := by
      rw [Nat.add_sub_cancel] at hc
      exact_mod_cast hc.symm
    rw [← Rat.mul_den_eq_num t] at hc'
    rw [fermatQuotient_apply, Nat.cast_pow, eq_div_iff (pow_ne_zero _ hb0), div_mul_eq_mul_div,
      div_eq_iff hp0]
    push_cast at hc' ⊢
    linear_combination -hc'

end FermatQuotient

variable {p : ℕ} {R : Type*} [CommRing R]

section Quotient

variable (δ : AddPDerivation p R) {I : Ideal R}

/-- `Quotient.lift` computes on `Ideal.Quotient.mk I a`: the latter is by definition the class of
`a` for the setoid `Submodule.quotientRel I`, on which `Quotient.lift` reduces. -/
private theorem lift_mk {β : Sort*} (f : R → β)
    (hf : ∀ a b, (Submodule.quotientRel I).r a b → f a = f b) (a : R) :
    Quotient.lift (s := Submodule.quotientRel I) f hf (Ideal.Quotient.mk I a) = f a :=
  (rfl)

variable (I) in
/-- The additive `p`-derivation induced on `R ⧸ I` by an additive `p`-derivation `δ` with
`δ I ⊆ I`. It is the only one making the quotient map compatible with `δ`, since that map is
surjective. -/
def quotient (hI : ∀ x ∈ I, δ x ∈ I) : AddPDerivation p (R ⧸ I) where
  toFun := Quotient.lift (s := Submodule.quotientRel I) (fun a ↦ Ideal.Quotient.mk I (δ a))
    fun a b h ↦ Ideal.Quotient.eq.mpr <|
      δ.map_sub_map_mem hI <| (Submodule.quotientRel_def I).mp h
  map_add' x y := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← _root_.map_add, lift_mk, lift_mk, lift_mk, δ.map_add, _root_.map_add, _root_.map_add,
      map_addCorrection]
  map_one_eq_zero' := by
    rw [← _root_.map_one (Ideal.Quotient.mk I), lift_mk, δ.map_one_eq_zero, _root_.map_zero]

/-- The induced additive `p`-derivation on `R ⧸ I` sends the class of `x` to the class of
`δ x`. -/
@[simp]
theorem quotient_mk (hI : ∀ x ∈ I, δ x ∈ I) (x : R) :
    δ.quotient I hI (Ideal.Quotient.mk I x) = Ideal.Quotient.mk I (δ x) :=
  lift_mk _ (fun _ _ h ↦ Ideal.Quotient.eq.mpr <|
    δ.map_sub_map_mem hI <| (Submodule.quotientRel_def I).mp h) x

end Quotient

section Rational

variable [hp : Fact p.Prime] (δ : AddPDerivation p R)

/-- **Rational multiples** (Carmeli, Schlank and Yanovski, Lemma 4.1.9): for `t ∈ ℤ[S⁻¹]` with
image `t` in `R` and every `x : R`, `δ (t * x) = t * δ x + (t - t ^ p) / p * x ^ p`, where the
Fermat quotient `(t - t ^ p) / p` is again taken in `ℤ[S⁻¹]` and mapped to `R`. -/
theorem map_unitDenSubringHom_mul (t : unitDenSubring R) (x : R) :
    δ (unitDenSubringHom R t * x) =
      unitDenSubringHom R t * δ x +
        unitDenSubringHom R ⟨fermatQuotient p t, fermatQuotient_mem_unitDenSubring t.property⟩ *
          x ^ p := by
  set φ := unitDenSubringHom R
  /- The map `s ↦ δ (s * x) - (s - s ^ p) / p * x ^ p` is additive, because `addCorrection` is
  homogeneous of degree `p` and the Fermat quotient satisfies the same sum rule as `δ`; an additive
  map out of `ℤ[S⁻¹]` is multiplication by its value at `1`, which is `δ x`. -/
  let fq : unitDenSubring R → unitDenSubring R :=
    fun s ↦ ⟨fermatQuotient p s, fermatQuotient_mem_unitDenSubring s.property⟩
  have fq_add (s u : unitDenSubring R) : fq (s + u) = fq s + fq u + addCorrection p s u :=
    Subtype.ext <| by
      have h := map_addCorrection (p := p) (unitDenSubring R).subtype s u
      simp only [Subring.coe_subtype] at h
      simp [fq, h, map_add]
  let ψ : unitDenSubring R →+ R :=
    { toFun s := δ (φ s * x) - φ (fq s) * x ^ p
      map_zero' := by
        have : fq 0 = 0 := Subtype.ext (by simp [fq])
        simp [this]
      map_add' s u := by
        rw [fq_add, _root_.map_add φ, add_mul, δ.map_add, addCorrection_mul_right,
          ← map_addCorrection]
        simp only [_root_.map_add]
        ring }
  have h := ψ.map_eq_unitDenSubringHom_mul t
  have h1 : fq 1 = 0 := Subtype.ext (by simp [fq])
  simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, _root_.map_one, one_mul, h1,
    _root_.map_zero, zero_mul, sub_zero] at h
  linear_combination h

/-- `δ` sends the image in `R` of `t ∈ ℤ[S⁻¹]` to the image of its Fermat quotient
`(t - t ^ p) / p` (Carmeli, Schlank and Yanovski, Proposition 4.1.11). -/
theorem map_unitDenSubringHom (t : unitDenSubring R) :
    δ (unitDenSubringHom R t) =
      unitDenSubringHom R ⟨fermatQuotient p t, fermatQuotient_mem_unitDenSubring t.property⟩ := by
  simpa using δ.map_unitDenSubringHom_mul t 1

/-- **Integer multiples**: `δ (n * x) = n * δ x + (n - n ^ p) / p * x ^ p` for every integer `n`,
where `(n - n ^ p) / p` is an exact integer quotient. -/
theorem map_intCast_mul (n : ℤ) (x : R) :
    δ (n * x) = n * δ x + ((n - n ^ p) / p : ℤ) * x ^ p := by
  have h := δ.map_unitDenSubringHom_mul n x
  have hfq : (⟨fermatQuotient p (n : unitDenSubring R),
      fermatQuotient_mem_unitDenSubring (n : unitDenSubring R).property⟩ : unitDenSubring R) =
      (((n - n ^ p) / p : ℤ) : unitDenSubring R) :=
    Subtype.ext (by simp [fermatQuotient_intCast])
  rwa [hfq, map_intCast, map_intCast] at h

end Rational

section Rat

variable [hp : Fact p.Prime]

/-- The Fermat quotient is the only additive `p`-derivation on `ℚ` (Carmeli, Schlank and
Yanovski, Proposition 4.1.11). -/
theorem eq_fermatQuotient (δ : AddPDerivation p ℚ) : δ = fermatQuotient p := by
  -- Every rational lies in `ℤ[S⁻¹]` for `S = ℚ`, whose homomorphism to `ℚ` is the inclusion.
  have hφ : ∀ s : unitDenSubring ℚ, unitDenSubringHom ℚ s = s := fun s ↦
    RingHom.congr_fun (Subsingleton.elim (unitDenSubringHom ℚ) (unitDenSubring ℚ).subtype) s
  ext t
  have ht : t ∈ unitDenSubring ℚ :=
    mem_unitDenSubring_iff.mpr (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr t.den_ne_zero))
  simpa [hφ] using δ.map_unitDenSubringHom ⟨t, ht⟩

instance : Subsingleton (AddPDerivation p ℚ) :=
  ⟨fun δ₁ δ₂ ↦ (eq_fermatQuotient δ₁).trans (eq_fermatQuotient δ₂).symm⟩

/-- The Fermat quotient of a rational of positive `p`-adic valuation is nonzero. -/
theorem fermatQuotient_ne_zero {t : ℚ} (ht : 0 < padicValRat p t) : fermatQuotient p t ≠ 0 := by
  rw [fermatQuotient_apply]
  refine div_ne_zero (fun h ↦ ?_) (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  -- Otherwise `t = t ^ p`, so `v_p(t) = p * v_p(t)`, forcing `v_p(t) = 0`.
  have hv := congrArg (padicValRat p) (sub_eq_zero.mp h)
  rw [padicValRat.pow] at hv
  have : (2 : ℤ) ≤ p := by exact_mod_cast hp.out.two_le
  nlinarith

/-- **The Fermat quotient lowers valuation by one** (Carmeli, Schlank and Yanovski, Lemma 4.1.7):
if `0 < v_p(t)` then `v_p((t - t ^ p) / p) = v_p(t) - 1`. -/
theorem padicValRat_fermatQuotient {t : ℚ} (ht : 0 < padicValRat p t) :
    padicValRat p (fermatQuotient p t) = padicValRat p t - 1 := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at ht
  have hsub0 : t - t ^ p ≠ 0 := fun h ↦
    fermatQuotient_ne_zero ht (by rw [fermatQuotient_apply, h, zero_div])
  -- `v_p(t ^ p) = p * v_p(t) > v_p(t)`, so `v_p(t - t ^ p) = v_p(t)`.
  have hlt : padicValRat p t < padicValRat p (-t ^ p) := by
    rw [padicValRat.neg, padicValRat.pow]
    have : (2 : ℤ) ≤ p := by exact_mod_cast hp.out.two_le
    nlinarith
  have hsub : padicValRat p (t - t ^ p) = padicValRat p t := by
    rw [sub_eq_add_neg]
    exact padicValRat.add_eq_of_lt (by rwa [← sub_eq_add_neg]) ht0
      (neg_ne_zero.mpr (pow_ne_zero _ ht0)) hlt
  rw [fermatQuotient_apply, padicValRat.div hsub0 (Nat.cast_ne_zero.mpr hp.out.ne_zero), hsub,
    padicValRat.self hp.out.one_lt]

end Rat

end AddPDerivation

end TauCeti
