/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.WittVector.ArtinSchreier.Quotient
public import TauCeti.RingTheory.WittVector.Truncated.Teichmuller

import TauCeti.FieldTheory.Finite.ArtinSchreier
import TauCeti.LinearAlgebra.Finsupp.MapRange
import TauCeti.LinearAlgebra.Trace.RestrictScalars
import TauCeti.RingTheory.LaurentSeries.ArtinSchreier
import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial
import TauCeti.RingTheory.LaurentSeries.Ramified
import TauCeti.RingTheory.WittVector.Units

/-!
# Reduced Artin–Schreier–Witt classes of Laurent series

For a finite field `k` of characteristic `p`, the length-`n` classes over `k((X))` have a
constant coordinate in `ℤ/pⁿ` and finitely many nonzero polar coefficients in `Wₙ(k)`. We index
the polar terms by negative exponents prime to `p`. A constant of nonzero absolute trace fixes
the generator for the constant coordinate. The additive map `TauCeti.aswReduced` reassembles
the class from these data. The inverse of `TauCeti.aswReducedEquiv` recovers the unique
coefficients of each class (`TauCeti.aswReduced_exists_unique_length`).
The map `TauCeti.aswReducedTransition` reduces the constant and truncates each polar
coefficient. Both reassembly (`TauCeti.aswQuotient.truncate_aswReduced`) and coefficient
extraction (`TauCeti.aswReducedEquiv_symm_truncate`) commute with truncation. By
`TauCeti.aswReduced_truncate`, any full Witt lifts of the coefficients give the same class via
`TauCeti.aswLaurentSum`. This is the finite-length statement only.

The first Witt coordinate of `TauCeti.aswLaurentSum` has constant term given by
`TauCeti.coeff_zero_coeff_zero_aswLaurentSum` and polar coefficients given by
`TauCeti.coeff_val_coeff_zero_aswLaurentSum`.

The proof proceeds by induction on length. The constant term of the first Witt coordinate
is reduced by the field trace and its poles by ordinary Artin–Schreier reduction. On the
remaining digits Verschiebung acts as multiplication by `p` in the quotient.

## References

* M. Kosters and D. Wan, *On the arithmetic of ℤ_p-extensions*, Proposition 4.3 and Lemma 4.13.
-/

public section

noncomputable section

open scoped LaurentSeries
open HahnSeries WittVector

namespace TauCeti

local notation "𝕎" => _root_.WittVector
local notation "Wₙ" => TruncatedWittVector

section Sum

variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [CommRing k] [Algebra (ZMod p) k]

/-- Exponents of the polar monomials in a reduced Artin–Schreier–Witt representative. -/
abbrev aswExponents (p : ℕ) := {i : ℤ // i < 0 ∧ ¬(p : ℤ) ∣ i}

variable (p)

/-- Reassemble a constant and a finite family of polar coefficients using Witt addition.
The first component multiplies the Teichmüller lift of `α`. -/
def aswLaurentSum (α : k) :
    𝕎 p (ZMod p) × (aswExponents p →₀ 𝕎 p k) →+ 𝕎 p k⸨X⸩ :=
  AddMonoidHom.coprod
    ((WittVector.map C).toAddMonoidHom.comp ((AddMonoidHom.mulRight (teichmuller p α)).comp
      (WittVector.map (algebraMap (ZMod p) k)).toAddMonoidHom))
    (Finsupp.liftAddHom fun i ↦ (AddMonoidHom.mulRight
      (teichmuller p (single i.val 1))).comp (WittVector.map C).toAddMonoidHom)

variable {p}

/-- The Witt sum of the constant term and the reduced polar terms. -/
theorem aswLaurentSum_apply (α : k) (d : 𝕎 p (ZMod p) × (aswExponents p →₀ 𝕎 p k)) :
    aswLaurentSum p α d =
      WittVector.map C (WittVector.map (algebraMap (ZMod p) k) d.1 * teichmuller p α) +
        d.2.sum fun i b ↦ WittVector.map C b * teichmuller p (single i.val 1) := by
  simp [aswLaurentSum, Finsupp.liftAddHom_apply, Function.comp_def]

variable (p)

/-- The finite-length class of the reduced sum, computed directly in the truncated Witt ring. -/
def aswReduced (α : k) (n : ℕ) :
    ZMod (p ^ n) × (aswExponents p →₀ Wₙ p n k) →+ aswQuotient p k⸨X⸩ n :=
  let f := (TruncatedWittVector.map n (C : k →+* k⸨X⸩) (p := p)).toAddMonoidHom
  let g := (TruncatedWittVector.map n (algebraMap (ZMod p) k)).comp
    (TruncatedWittVector.zmodEquivTrunc p n).toRingHom
  (aswQuotient.mkTruncated n).comp (AddMonoidHom.coprod
    (f.comp ((AddMonoidHom.mulRight (TruncatedWittVector.teichmuller p n α)).comp g.toAddMonoidHom))
    (Finsupp.liftAddHom fun i ↦ (AddMonoidHom.mulRight
      (TruncatedWittVector.teichmuller p n (single i.val 1))).comp f))

variable {p}

/-- The reduced class as a sum in the truncated Witt ring, with no choice of lifts. -/
theorem aswReduced_apply (α : k) (n : ℕ) (c : ZMod (p ^ n))
    (f : aswExponents p →₀ Wₙ p n k) :
    aswReduced p α n (c, f) = aswQuotient.mkTruncated n
      (TruncatedWittVector.map n (C : k →+* k⸨X⸩)
        (TruncatedWittVector.map n (algebraMap (ZMod p) k)
          (TruncatedWittVector.zmodEquivTrunc p n c) * TruncatedWittVector.teichmuller p n α) +
       f.sum fun i b ↦ TruncatedWittVector.map n (C : k →+* k⸨X⸩) b *
         TruncatedWittVector.teichmuller p n (single i.val 1)) := by
  simp [aswReduced, Finsupp.liftAddHom_apply, Function.comp_def]

/-- At length zero every reduced expansion gives the zero class. -/
@[simp↓ low] -- Simplify before pow_zero changes the domain, after the rule for full lifts.
theorem aswReduced_zero_apply (α : k) (d : ZMod (p ^ 0) × (aswExponents p →₀ Wₙ p 0 k)) :
    aswReduced p α 0 d = 0 :=
  Subsingleton.elim _ _

/-- Reassembly at length `n` agrees with the class of the sum formed from any full Witt lifts. -/
@[simp↓]
theorem aswReduced_truncate (α : k) (n : ℕ)
    (a : 𝕎 p (ZMod p)) (b : aswExponents p →₀ 𝕎 p k) :
    aswReduced p α n (toZModPow p n a, b.mapRange (truncate n) (map_zero _)) =
      QuotientAddGroup.mk (aswLaurentSum p α (a, b)) := by
  rw [aswReduced_apply]
  refine Eq.trans (congrArg (aswQuotient.mkTruncated n) ?_)
    (aswQuotient.mkTruncated_truncate n _)
  -- In toZModPow the inverse of zmodEquivTrunc follows Witt truncation.
  simp [toZModPow, aswLaurentSum_apply, map_finsuppSum, Finsupp.sum_mapRange_index,
    TruncatedWittVector.map_wittVector_truncate]

section Transition

omit [Algebra (ZMod p) k]
variable {m n : ℕ}

/-- Restrict finite reduced coefficients from length `n` to length `m`. -/
def aswReducedTransition (h : m ≤ n) :
    ZMod (p ^ n) × (aswExponents p →₀ Wₙ p n k) →+
      ZMod (p ^ m) × (aswExponents p →₀ Wₙ p m k) :=
  (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))).toAddMonoidHom.prodMap
    (Finsupp.mapRange.addMonoidHom (TruncatedWittVector.truncate h).toAddMonoidHom)

/-- The transition reduces the constant modulo `p ^ m`. -/
@[simp↓] -- Match before pow_zero changes the coefficient type at length zero.
theorem aswReducedTransition_fst (h : m ≤ n)
    (d : ZMod (p ^ n) × (aswExponents p →₀ Wₙ p n k)) :
    (aswReducedTransition h d).1 = ZMod.castHom (pow_dvd_pow p h) _ d.1 := by
  simp [aswReducedTransition]

/-- The transition truncates each polar coefficient to length `m`. -/
@[simp↓]
theorem aswReducedTransition_snd (h : m ≤ n)
    (d : ZMod (p ^ n) × (aswExponents p →₀ Wₙ p n k)) :
    (aswReducedTransition h d).2 =
      d.2.mapRange (TruncatedWittVector.truncate h) (map_zero _) := by
  simp [aswReducedTransition]

/-- The transition reduces the constant and truncates the finitely supported polar family. -/
@[simp↓ low] -- Match before pow_zero, but give priority to the identity transition.
theorem aswReducedTransition_mk (h : m ≤ n) (c : ZMod (p ^ n))
    (f : aswExponents p →₀ Wₙ p n k) :
    aswReducedTransition h (c, f) = (ZMod.castHom (pow_dvd_pow p h) _ c,
      f.mapRange (TruncatedWittVector.truncate h) (map_zero _)) :=
  Prod.ext (aswReducedTransition_fst h (c, f)) (aswReducedTransition_snd h (c, f))

-- Match before pow_zero changes the coefficient type and after extraction exposes transitions.
/-- The transition from length `n` to itself fixes every reduced coefficient. -/
@[simp, simp↓]
theorem aswReducedTransition_refl (d : ZMod (p ^ n) × (aswExponents p →₀ Wₙ p n k)) :
    aswReducedTransition (le_refl n) d = d := by
  ext i : 2 <;> simp

/-- Two successive transitions agree with the direct transition. -/
@[simp, simp↓]
theorem aswReducedTransition_aswReducedTransition {l : ℕ} (hlm : l ≤ m) (hmn : m ≤ n)
    (d : ZMod (p ^ n) × (aswExponents p →₀ Wₙ p n k)) :
    aswReducedTransition hlm (aswReducedTransition hmn d) =
      aswReducedTransition (hlm.trans hmn) d := by
  ext i : 2
  · simp only [aswReducedTransition_fst, ← RingHom.comp_apply, ZMod.castHom_comp]
  · simp only [aswReducedTransition_snd, Finsupp.mapRange_apply,
      TruncatedWittVector.truncate_truncate]

end Transition

/-- Reassembling the reduced coefficients at length `m` gives the projection of the
length-`n` class. -/
@[simp]
theorem aswQuotient.truncate_aswReduced (α : k) {m n : ℕ} (h : m ≤ n)
    (d : ZMod (p ^ n) × (aswExponents p →₀ Wₙ p n k)) :
    aswQuotient.truncate h (aswReduced p α n d) =
      aswReduced p α m (aswReducedTransition h d) := by
  obtain ⟨c, f⟩ := d
  simp [aswReduced_apply, map_finsuppSum, Finsupp.sum_mapRange_index,
    ← TruncatedWittVector.map_truncate, TruncatedWittVector.commutes']

/-- The Laurent coefficients of the first Witt coordinate use the zeroth digits of the input. -/
theorem coeff_coeff_zero_aswLaurentSum (α : k)
    (d : 𝕎 p (ZMod p) × (aswExponents p →₀ 𝕎 p k)) (j : ℤ) :
    ((aswLaurentSum p α d).coeff 0).coeff j =
      (if j = 0 then d.1.coeff 0 • α else 0) +
        if h : j < 0 ∧ ¬(p : ℤ) ∣ j then (d.2 ⟨j, h⟩).coeff 0 else 0 := by
  simp only [aswLaurentSum_apply, add_coeff_zero, WittVector.map_coeff, mul_coeff_zero,
    teichmuller_coeff_zero, coeff_add, C_apply, coeff_single, ← Algebra.smul_def]
  refine congrArg₂ (· + ·) (by split_ifs <;> rfl) ?_
  rw [← HahnSeries.coeff.addMonoidHom_apply, ← constantCoeff_apply]
  simp only [map_finsuppSum]
  simp only [HahnSeries.coeff.addMonoidHom_apply, constantCoeff_apply, mul_coeff_zero,
    WittVector.map_coeff, teichmuller_coeff_zero, C_apply, single_mul_single, zero_add, mul_one]
  split_ifs with hj
  · rw [Finsupp.sum_eq_single (⟨j, hj⟩ : aswExponents p)]
    · exact coeff_single_same _ _
    · intro i _ hi
      exact coeff_single_of_ne fun h ↦ hi (Subtype.ext h.symm)
    · simp
  · rw [Finsupp.sum]
    exact Finset.sum_eq_zero fun i _ ↦ coeff_single_of_ne fun h ↦ hj (h.symm ▸ i.property)

/-- The constant term of the first Witt coordinate is the first digit of the scalar times `α`. -/
@[simp]
theorem coeff_zero_coeff_zero_aswLaurentSum (α : k)
    (d : 𝕎 p (ZMod p) × (aswExponents p →₀ 𝕎 p k)) :
    ((aswLaurentSum p α d).coeff 0).coeff 0 = d.1.coeff 0 • α := by
  simp [coeff_coeff_zero_aswLaurentSum]

/-- At an allowed exponent, the first Witt coordinate reads off the first digit of the
corresponding polar coefficient. -/
@[simp]
theorem coeff_val_coeff_zero_aswLaurentSum (α : k)
    (d : 𝕎 p (ZMod p) × (aswExponents p →₀ 𝕎 p k)) (i : aswExponents p) :
    ((aswLaurentSum p α d).coeff 0).coeff i.val = (d.2 i).coeff 0 := by
  simp [coeff_coeff_zero_aswLaurentSum, i.property, i.property.1.ne]

end Sum

section Reduction

variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k] [Algebra (ZMod p) k]

variable {α : k}

private theorem exists_aswLaurentSum_coeff_zero (hα : Algebra.trace (ZMod p) k α ≠ 0)
    (x : k⸨X⸩) :
    ∃ (d : 𝕎 p (ZMod p) × (aswExponents p →₀ 𝕎 p k)) (w : k⸨X⸩),
      x - (aswLaurentSum p α d).coeff 0 = w ^ p - w := by
  have : Finite k := Algebra.finite_of_trace_ne_zero hα
  have : CharP k p := charP_of_injective_algebraMap' (ZMod p) p
  let c := Algebra.trace (ZMod p) k (x.coeff 0) / Algebra.trace (ZMod p) k α
  have ht : Algebra.trace (ZMod p) k (x.coeff 0 - c • α) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hα, sub_self]
  obtain ⟨b, hb⟩ := (FiniteField.exists_pow_card_sub_eq_iff_trace_eq_zero (F := ZMod p) _).2 ht
  rw [ZMod.card] at hb
  have hx : (x - single 0 (c • α)).coeff 0 = b ^ p - b := by
    rw [coeff_sub, coeff_single_same, hb]
  obtain ⟨w, hw⟩ :=
    LaurentSeries.exists_sub_pow_sub_self_mem_artinSchreierReduced_of_coeff_zero_eq_pow_sub_self
      hp.out.one_lt (surjective_frobenius k p) hx
  let r := x - single 0 (c • α) - (w ^ p - w)
  -- Restrict the polar Laurent polynomial to the allowed exponents.
  let f : aswExponents p →₀ 𝕎 p k :=
    ((_root_.LaurentSeries.trunc 0 r).coeff.subtypeDomain _).mapRange
      (teichmuller p) (by simp)
  refine ⟨(teichmuller p c, f), w, ?_⟩
  suffices he : (aswLaurentSum p α (teichmuller p c, f)).coeff 0 = single 0 (c • α) + r by
    rw [he]
    unfold r
    abel
  ext j
  rw [coeff_coeff_zero_aswLaurentSum, coeff_add, coeff_single]
  refine congrArg₂ (· + ·) (by simp) ?_
  split_ifs with hj
  · simp [f, hj.1]
  · simpa only [r] using
      (LaurentSeries.mem_artinSchreierReduced_iff.mp hw j (by grind)).symm

private theorem coeff_zero_eq_zero_of_aswLaurentSum (hα : Algebra.trace (ZMod p) k α ≠ 0)
    (d : 𝕎 p (ZMod p) × (aswExponents p →₀ 𝕎 p k)) {w : k⸨X⸩}
    (hw : (aswLaurentSum p α d).coeff 0 = w ^ p - w) :
    d.1.coeff 0 = 0 ∧ ∀ i, (d.2 i).coeff 0 = 0 := by
  have : Finite k := Algebra.finite_of_trace_ne_zero hα
  have : CharP k p := charP_of_injective_algebraMap' (ZMod p) p
  have hc : d.1.coeff 0 = 0 := by
    have h := congrArg (fun u : k⸨X⸩ ↦ u.coeff 0) hw
    have ht := (FiniteField.exists_pow_card_sub_eq_iff_trace_eq_zero (F := ZMod p)
      (d.1.coeff 0 • α)).mp ⟨w.coeff 0, by simpa [coeff_sub] using h.symm⟩
    rw [map_smul, smul_eq_mul] at ht
    exact (mul_eq_zero.mp ht).resolve_right hα
  have hz : w ^ p - w = 0 := by
    apply LaurentSeries.pow_sub_self_eq_zero_of_mem_artinSchreierReduced hp.out.ne_zero
    rw [← hw, LaurentSeries.mem_artinSchreierReduced_iff]
    intro j hj
    rw [coeff_coeff_zero_aswLaurentSum, dite_eq_right (by grind)]
    simp [hc]
  refine ⟨hc, fun i ↦ ?_⟩
  have h := congrArg (fun u : k⸨X⸩ ↦ u.coeff i.val) (hw.trans hz)
  simpa using h

private theorem exists_p_nsmul_of_aswLaurentSum (hα : Algebra.trace (ZMod p) k α ≠ 0)
    (d : 𝕎 p (ZMod p) × (aswExponents p →₀ 𝕎 p k)) {w : k⸨X⸩}
    (hw : (aswLaurentSum p α d).coeff 0 = w ^ p - w) : ∃ e, p • e = d := by
  have : Finite k := Algebra.finite_of_trace_ne_zero hα
  have : CharP k p := charP_of_injective_algebraMap' (ZMod p) p
  obtain ⟨hc, hf⟩ := coeff_zero_eq_zero_of_aswLaurentSum hα d hw
  obtain ⟨c, hc⟩ := (coeff_zero_eq_zero_iff_p_dvd p (surjective_frobenius _ p) _).mp hc
  have h : d.2.mapRange constantCoeff (map_zero _) = 0 := by
    ext i : 1
    simp [constantCoeff_apply, hf]
  obtain ⟨f, hf⟩ :=
    (Finsupp.exact_smul_mapRange_of_ker_eq_span_singleton ker_constantCoeff d.2).mp h
  refine ⟨(c, f), Prod.ext (by simp [nsmul_eq_mul, hc]) ?_⟩
  simpa only [Prod.smul_snd, Nat.cast_smul_eq_nsmul] using hf

private theorem exists_pow_nsmul_of_aswLaurentSum_eq_zero
    (hα : Algebra.trace (ZMod p) k α ≠ 0) (n : ℕ)
    (d : 𝕎 p (ZMod p) × (aswExponents p →₀ 𝕎 p k))
    (hd : (QuotientAddGroup.mk (aswLaurentSum p α d) : aswQuotient p k⸨X⸩ n) = 0) :
    ∃ e, p ^ n • e = d := by
  have : CharP k p := charP_of_injective_algebraMap' (ZMod p) p
  have : CharP k⸨X⸩ p := charP_of_injective_ringHom C_injective p
  induction n generalizing d with
  | zero => exact ⟨d, by simp⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := (aswQuotient.mk_eq_zero_iff _).mp hd
    have h := congrArg (fun z : Wₙ p (n + 1) k⸨X⸩ ↦ z.coeff 0) hy
    simp only [coeff_truncate, Fin.val_zero, coeff_zero_artinSchreierWitt] at h
    obtain ⟨e, rfl⟩ := exists_p_nsmul_of_aswLaurentSum hα d h.symm
    rw [map_nsmul, QuotientAddGroup.mk_nsmul, aswQuotient.p_nsmul_mk_eq_zero_iff] at hd
    obtain ⟨u, rfl⟩ := ih e hd
    exact ⟨u, by rw [pow_succ', mul_smul]⟩

private theorem exists_aswLaurentSum (hα : Algebra.trace (ZMod p) k α ≠ 0) (n : ℕ)
    (x : 𝕎 p k⸨X⸩) :
    ∃ d, (QuotientAddGroup.mk (aswLaurentSum p α d) : aswQuotient p k⸨X⸩ n) =
      QuotientAddGroup.mk x := by
  have : CharP k p := charP_of_injective_algebraMap' (ZMod p) p
  have : CharP k⸨X⸩ p := charP_of_injective_ringHom C_injective p
  induction n generalizing x with
  | zero => exact ⟨0, Subsingleton.elim _ _⟩
  | succ n ih =>
    -- Subtract the first digit and its coboundary. The remainder is a Verschiebung.
    obtain ⟨d, w, hw⟩ := exists_aswLaurentSum_coeff_zero hα (x.coeff 0)
    let z := x - aswLaurentSum p α d - artinSchreierWitt p _ (teichmuller p w)
    have hz : z = verschiebung (z.shift 1) := by
      simpa using eq_iterate_verschiebung (x := z) (n := 1) (by simp [z, sub_coeff_zero, hw])
    obtain ⟨e, he⟩ := ih (z.shift 1)
    -- In the quotient V acts as p, so the shorter expansion supplies the remaining digits.
    refine ⟨d + p • e, ?_⟩
    have h : p • (QuotientAddGroup.mk (aswLaurentSum p α e) : aswQuotient p k⸨X⸩ (n + 1)) =
        QuotientAddGroup.mk z := by
      rw [hz, ← aswQuotient.p_nsmul_mk, ← sub_eq_zero, ← nsmul_sub, ← QuotientAddGroup.mk_sub,
        aswQuotient.p_nsmul_mk_eq_zero_iff, QuotientAddGroup.mk_sub, he, sub_self]
    have hb : (QuotientAddGroup.mk (artinSchreierWitt p k⸨X⸩ (teichmuller p w)) :
        aswQuotient p k⸨X⸩ (n + 1)) = 0 := (aswQuotient.mk_eq_zero_iff _).mpr ⟨_, rfl⟩
    simp [QuotientAddGroup.mk_add, h, z, QuotientAddGroup.mk_sub, hb]

/-- Let `k` be a field over `𝔽_p` and `α` an element of nonzero absolute trace, which implies
that `k` is finite. Every length-`n` Artin–Schreier–Witt class over `k((X))` has a unique
reduced expansion. The first component multiplies `[α]`, and the finitely supported second
component gives the coefficients of `[Xⁱ]` for negative `i` prime to `p`. This includes `n = 0`. -/
theorem aswReduced_exists_unique_length (hα : Algebra.trace (ZMod p) k α ≠ 0) (n : ℕ)
    (x : aswQuotient p k⸨X⸩ n) :
    ∃! d : ZMod (p ^ n) × (aswExponents p →₀ Wₙ p n k), aswReduced p α n d = x := by
  have : CharP k p := charP_of_injective_algebraMap' (ZMod p) p
  apply Function.Bijective.existsUnique
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨c, f⟩ h
    obtain ⟨a, rfl⟩ := ZMod.ringHom_surjective (toZModPow p n) c
    obtain ⟨b, rfl⟩ := Finsupp.mapRange_surjective _ (map_zero _) (truncate_surjective p n k) f
    rw [aswReduced_truncate] at h
    obtain ⟨e, he⟩ := exists_pow_nsmul_of_aswLaurentSum_eq_zero hα n (a, b) h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp he
    refine Prod.ext ?_ (Finsupp.ext fun i ↦ ?_) <;>
      simp only [Prod.smul_fst, Prod.smul_snd, Finsupp.mapRange_apply, smul_apply,
        nsmul_eq_mul, map_mul, map_natCast, Prod.fst_zero, Prod.snd_zero,
        zero_apply, CharP.cast_eq_zero, zero_mul]
  · intro y
    induction y using QuotientAddGroup.induction_on with
    | H u =>
      obtain ⟨⟨a, b⟩, hd⟩ := exists_aswLaurentSum hα n u
      exact ⟨_, (aswReduced_truncate α n a b).trans hd⟩

/-- For `α` of nonzero absolute trace, reassembly is an additive equivalence. Its inverse
returns the constant coordinate and the finitely supported family of polar coefficients. -/
def aswReducedEquiv (hα : Algebra.trace (ZMod p) k α ≠ 0) (n : ℕ) :
    ZMod (p ^ n) × (aswExponents p →₀ Wₙ p n k) ≃+ aswQuotient p k⸨X⸩ n :=
  AddEquiv.ofBijective (aswReduced p α n)
    ((Function.bijective_iff_existsUnique _).mpr (aswReduced_exists_unique_length hα n))

/-- The forward equivalence reassembles the class from its reduced coefficients. -/
@[simp↓] -- Match before pow_zero changes the domain at length zero.
theorem aswReducedEquiv_apply (hα : Algebra.trace (ZMod p) k α ≠ 0) (n : ℕ)
    (d : ZMod (p ^ n) × (aswExponents p →₀ Wₙ p n k)) :
    aswReducedEquiv hα n d = aswReduced p α n d := by
  rw [aswReducedEquiv, AddEquiv.ofBijective_apply]

/-- Reassembling the reduced coefficients of a class recovers that class. -/
@[simp↓]
theorem aswReduced_aswReducedEquiv_symm (hα : Algebra.trace (ZMod p) k α ≠ 0) (n : ℕ)
    (x : aswQuotient p k⸨X⸩ n) :
    aswReduced p α n ((aswReducedEquiv hα n).symm x) = x := by
  rw [← aswReducedEquiv_apply hα, AddEquiv.apply_symm_apply]

/-- Extracting coefficients after reassembly recovers the original reduced data. -/
@[simp↓] -- Cancel before reassembly simplifies at length zero or on full lifts.
theorem aswReducedEquiv_symm_aswReduced (hα : Algebra.trace (ZMod p) k α ≠ 0) (n : ℕ)
    (d : ZMod (p ^ n) × (aswExponents p →₀ Wₙ p n k)) :
    (aswReducedEquiv hα n).symm (aswReduced p α n d) = d := by
  rw [← aswReducedEquiv_apply hα, AddEquiv.symm_apply_apply]

/-- For `α` of nonzero absolute trace, extracting reduced coefficients commutes with truncation. -/
@[simp↓] -- Match before pow_zero changes the codomain at length zero.
theorem aswReducedEquiv_symm_truncate (hα : Algebra.trace (ZMod p) k α ≠ 0)
    {m n : ℕ} (h : m ≤ n) (x : aswQuotient p k⸨X⸩ n) :
    (aswReducedEquiv hα m).symm (aswQuotient.truncate h x) =
      aswReducedTransition h ((aswReducedEquiv hα n).symm x) := by
  rw [AddEquiv.symm_apply_eq, aswReducedEquiv_apply, ← aswQuotient.truncate_aswReduced,
    aswReduced_aswReducedEquiv_symm]

end Reduction

end TauCeti
