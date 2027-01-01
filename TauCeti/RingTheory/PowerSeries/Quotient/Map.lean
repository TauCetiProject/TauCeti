/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.Localization.Away.Quotient

import Mathlib.Algebra.Ring.Pi
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Ideal.Span.Comap
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Dvd

/-!
# Quotients of power series rings under change of coefficients

Let `φ : O →+* O'` be a homomorphism of commutative rings and `f : O⟦X⟧` a power series with
constant coefficient `ϖ`. In `O⟦X⟧ ⧸ (f)` the element `ϖ` is a multiple of `X`, so this quotient is
already complete in the direction of `ϖ`, and it only sees `O` through `O ⧸ (ϖ)`. This file makes
that precise: if `φ` induces an isomorphism `O ⧸ (ϖ) ≃ O' ⧸ (φ ϖ)` and `φ ϖ` is not a zero divisor,
then `O⟦X⟧ ⧸ (f) ≃ O'⟦X⟧ ⧸ (φ f)`, and the same holds after `X` is inverted.

The main example is `O = ℤ`, `O' = ℤ_p` and a series `f` with constant coefficient `p`: for instance
`ℤ⟦X⟧ ⧸ (X + p) ≃ ℤ_p⟦X⟧ ⧸ (X + p) ≃ ℤ_p`, although `ℤ` itself is not `p`-adically complete.

The two hypotheses on `O ⧸ (ϖ) → O' ⧸ (φ ϖ)` are stated on elements: injectivity is
`∀ a, φ ϖ ∣ φ a → ϖ ∣ a`, and surjectivity is `∀ b, ∃ a, φ ϖ ∣ b - φ a`. The regularity of `φ ϖ`
cannot be dropped: for `ℤ ⧸ p ^ 2 → ℤ ⧸ p` and `f = X + p` the two quotients are `ℤ ⧸ p ^ 2` and
`ℤ ⧸ p`.

## Main results

* `PowerSeries.exists_eq_map_add_map_mul`: every power series over `O'` is congruent modulo `φ f`
  to one with coefficients in the image of `O`.
* `PowerSeries.dvd_of_map_dvd_map`: if `φ f` divides `φ g`, then `f` divides `g`.
* `PowerSeries.dvd_of_forall_map_dvd_map`: the same for a family of homomorphisms `φ i`, which
  together detect divisibility by `ϖ`.
* `PowerSeries.quotientSpanSingletonMapEquiv`: the isomorphism `O⟦X⟧ ⧸ (f) ≃+* O'⟦X⟧ ⧸ (φ f)`.
* `PowerSeries.awayQuotientSpanSingletonMapEquiv`: the isomorphism `S ⧸ (f) ≃+* S' ⧸ (φ f)`, for
  `S` and `S'` obtained from `O⟦X⟧` and `O'⟦X⟧` by inverting `X`.
-/

public section

namespace PowerSeries

variable {O O' : Type*} [CommRing O] [CommRing O'] {φ : O →+* O'} {f : O⟦X⟧} {ϖ : O}

/-- If `f` has constant coefficient `ϖ` and `O → O' ⧸ (φ ϖ)` is surjective, then every power series
over `O'` is congruent modulo `φ f` to the image of a power series over `O`. -/
theorem exists_eq_map_add_map_mul (hf : constantCoeff f = ϖ) (hsurj : ∀ b, ∃ a, φ ϖ ∣ b - φ a)
    (F : O'⟦X⟧) : ∃ (g : O⟦X⟧) (q : O'⟦X⟧), F = map φ g + map φ f * q := by
  have step (F : O'⟦X⟧) :
      ∃ (a : O) (c : O') (G : O'⟦X⟧), F = C (φ a) + map φ f * C c + X * G := by
    obtain ⟨a, c, h⟩ := hsurj (constantCoeff F)
    obtain ⟨G, hG⟩ := X_dvd_iff.2 (show constantCoeff (F - C (φ a) - map φ f * C c) = 0 by
      rw [map_sub, map_sub, map_mul, constantCoeff_C, constantCoeff_C, constantCoeff_map, hf, h,
        sub_self])
    exact ⟨a, c, G, by linear_combination hG⟩
  choose a c G hG using step
  -- The coefficients of `g` are read off by iterating the step.
  let g (F : O'⟦X⟧) : O⟦X⟧ := mk fun i ↦ a (G^[i] F)
  have hg (F : O'⟦X⟧) : g F = X * g (G F) + C (a F) := by
    simpa [g, Function.iterate_succ_apply] using eq_X_mul_shift_add_const (g F)
  obtain ⟨q, hq⟩ := dvd_of_forall_eq_mul_add_mul (u := map φ f) (b := X) (by simp)
    (val := fun F ↦ F - map φ (g F)) (c := fun F ↦ C (c F)) (next := G) (fun F ↦ by
      have h := congrArg (map φ) (hg F)
      rw [map_add, map_mul, map_X, map_C] at h
      linear_combination hG F - h) F
  exact ⟨g F, q, by linear_combination hq⟩

/-- Let `f` have constant coefficient `ϖ`, with `φ ϖ` not a zero divisor and
`O ⧸ (ϖ) → O' ⧸ (φ ϖ)` injective. If `φ f` divides `φ g` in `O'⟦X⟧`, then `f` divides `g` in
`O⟦X⟧`. The homomorphism `φ` itself need not be injective. -/
theorem dvd_of_map_dvd_map (hf : constantCoeff f = ϖ) (hreg : φ ϖ ∈ nonZeroDivisors O')
    (hinj : ∀ a, φ ϖ ∣ φ a → ϖ ∣ a) {g : O⟦X⟧} (h : map φ f ∣ map φ g) : f ∣ g := by
  have step (g : {g : O⟦X⟧ // map φ f ∣ map φ g}) :
      ∃ (c : O) (g' : {g : O⟦X⟧ // map φ f ∣ map φ g}), g.val = f * C c + X * g'.val := by
    obtain ⟨g, q, hq⟩ := g
    have h₀ := congrArg constantCoeff hq
    simp only [map_mul, constantCoeff_map, hf] at h₀
    obtain ⟨c, hc⟩ := hinj _ (Dvd.intro _ h₀.symm)
    -- Cancelling `φ ϖ`, the constant coefficient of `q` is `φ c`.
    have hqc : constantCoeff q = φ c := by
      rw [← mul_cancel_left_mem_nonZeroDivisors hreg, ← h₀, hc, map_mul]
    obtain ⟨g', hg'⟩ := X_dvd_iff.2 (show constantCoeff (g - f * C c) = 0 by simp [hf, hc])
    obtain ⟨q', hq'⟩ := X_dvd_iff.2 (show constantCoeff (q - C (φ c)) = 0 by simp [hqc])
    refine ⟨c, ⟨g', q', X_mul_cancel ?_⟩, by linear_combination hg'⟩
    have h := congrArg (map φ) hg'
    rw [map_sub, map_mul, map_mul, map_X, map_C] at h
    linear_combination hq + map φ f * hq' - h
  choose c next hnext using step
  exact dvd_of_forall_eq_mul_add_mul (by simp) hnext ⟨g, h⟩

/-- **Descent of divisibility along a family.** Let `f` have constant coefficient `ϖ`, and let
`φ i : O →+* B i` send `ϖ` to non-zero-divisors and detect divisibility by `ϖ` together. If
`φ i f` divides `φ i g` in `(B i)⟦X⟧` for every `i`, then `f` divides `g` in `O⟦X⟧`. This is
`PowerSeries.dvd_of_map_dvd_map` for the product homomorphism `O →+* ∏ i, B i`. -/
theorem dvd_of_forall_map_dvd_map {ι : Type*} {B : ι → Type*} [∀ i, CommRing (B i)]
    {φ : ∀ i, O →+* B i} (hf : constantCoeff f = ϖ) (hreg : ∀ i, φ i ϖ ∈ nonZeroDivisors (B i))
    (hinj : ∀ a, (∀ i, φ i ϖ ∣ φ i a) → ϖ ∣ a) {g : O⟦X⟧}
    (h : ∀ i, map (φ i) f ∣ map (φ i) g) : f ∣ g := by
  choose u hu using h
  refine dvd_of_map_dvd_map (φ := RingHom.pi φ) hf
    (mem_nonZeroDivisors_iff_right.2 fun x hx ↦ funext fun i ↦
      mem_nonZeroDivisors_iff_right.1 (hreg i) (x i) (congrFun hx i))
    (fun a ha ↦ hinj a fun i ↦ by simpa using _root_.map_dvd (Pi.evalRingHom B i) ha)
    ⟨mk fun n i ↦ coeff n (u i), ext fun n ↦ funext fun i ↦ ?_⟩
  simp only [coeff_map, RingHom.pi_apply, coeff_mul, Finset.sum_apply, Pi.mul_apply, coeff_mk]
  rw [← coeff_map, hu i, coeff_mul]
  simp only [coeff_map]

variable (φ f) in
/-- Applying `φ` to the coefficients, as a homomorphism `O⟦X⟧ ⧸ (f) →+* O'⟦X⟧ ⧸ (φ f)`. -/
private noncomputable def quotientSpanSingletonMap :
    O⟦X⟧ ⧸ Ideal.span {f} →+* O'⟦X⟧ ⧸ Ideal.span {map φ f} :=
  Ideal.quotientMap _ (map φ) (Ideal.span_singleton_le_comap_span_singleton_iff.2 dvd_rfl)

private theorem bijective_quotientSpanSingletonMap (hf : constantCoeff f = ϖ)
    (hreg : φ ϖ ∈ nonZeroDivisors O') (hinj : ∀ a, φ ϖ ∣ φ a → ϖ ∣ a)
    (hsurj : ∀ b, ∃ a, φ ϖ ∣ b - φ a) :
    Function.Bijective (quotientSpanSingletonMap φ f) := by
  refine ⟨Ideal.quotientMap_injective' fun g hg ↦ ?_, fun b ↦ ?_⟩
  · rw [Ideal.mem_comap, Ideal.mem_span_singleton] at hg
    exact Ideal.mem_span_singleton.2 (dvd_of_map_dvd_map hf hreg hinj hg)
  · obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨g, q, rfl⟩ := exists_eq_map_add_map_mul hf hsurj F
    refine ⟨Ideal.Quotient.mk _ g, ?_⟩
    rw [quotientSpanSingletonMap, Ideal.quotientMap_mk, Ideal.Quotient.eq]
    exact Ideal.mem_span_singleton.2 ⟨-q, by ring⟩

variable (φ f) in
/-- **Change of coefficients in `O⟦X⟧ ⧸ (f)`.** If `f` has constant coefficient `ϖ`, `φ ϖ` is not a
zero divisor and `φ : O →+* O'` induces a bijection `O ⧸ (ϖ) → O' ⧸ (φ ϖ)`, then applying `φ` to
the coefficients is an isomorphism `O⟦X⟧ ⧸ (f) ≃+* O'⟦X⟧ ⧸ (φ f)`. -/
noncomputable def quotientSpanSingletonMapEquiv (hf : constantCoeff f = ϖ)
    (hreg : φ ϖ ∈ nonZeroDivisors O') (hinj : ∀ a, φ ϖ ∣ φ a → ϖ ∣ a)
    (hsurj : ∀ b, ∃ a, φ ϖ ∣ b - φ a) :
    O⟦X⟧ ⧸ Ideal.span {f} ≃+* O'⟦X⟧ ⧸ Ideal.span {map φ f} :=
  .ofBijective _ (bijective_quotientSpanSingletonMap hf hreg hinj hsurj)

/-- `quotientSpanSingletonMapEquiv` applies `φ` to the coefficients of a representative. -/
@[simp]
theorem quotientSpanSingletonMapEquiv_mk (hf : constantCoeff f = ϖ)
    (hreg : φ ϖ ∈ nonZeroDivisors O') (hinj : ∀ a, φ ϖ ∣ φ a → ϖ ∣ a)
    (hsurj : ∀ b, ∃ a, φ ϖ ∣ b - φ a) (g : O⟦X⟧) :
    quotientSpanSingletonMapEquiv φ f hf hreg hinj hsurj (Ideal.Quotient.mk _ g) =
      Ideal.Quotient.mk _ (map φ g) := by
  rw [quotientSpanSingletonMapEquiv, RingEquiv.ofBijective_apply, quotientSpanSingletonMap,
    Ideal.quotientMap_mk]

section Localization

variable {S S' : Type*} [CommRing S] [Algebra O⟦X⟧ S] [IsLocalization.Away (X : O⟦X⟧) S]
  [CommRing S'] [Algebra O'⟦X⟧ S'] [IsLocalization.Away (X : O'⟦X⟧) S']

variable (φ f S S') in
/-- **Change of coefficients in `O⟦X⟧ ⧸ (f)` after inverting `X`.** Under the hypotheses of
`PowerSeries.quotientSpanSingletonMapEquiv`, let `S` and `S'` be localizations of `O⟦X⟧` and
`O'⟦X⟧` away from `X`, such as the Laurent series rings. Then `S ⧸ (f) ≃+* S' ⧸ (φ f)`. -/
noncomputable def awayQuotientSpanSingletonMapEquiv (hf : constantCoeff f = ϖ)
    (hreg : φ ϖ ∈ nonZeroDivisors O') (hinj : ∀ a, φ ϖ ∣ φ a → ϖ ∣ a)
    (hsurj : ∀ b, ∃ a, φ ϖ ∣ b - φ a) :
    S ⧸ Ideal.span {algebraMap O⟦X⟧ S f} ≃+* S' ⧸ Ideal.span {algebraMap O'⟦X⟧ S' (map φ f)} :=
  ((Ideal.quotEquivOfEq (by rw [Ideal.map_span, Set.image_singleton])).trans
    (IsLocalization.ringEquivOfRingEquiv (M := .powers (Ideal.Quotient.mk (Ideal.span {f}) X))
      (T := .powers (Ideal.Quotient.mk (Ideal.span {map φ f}) X))
      (S ⧸ (Ideal.span {f}).map (algebraMap O⟦X⟧ S))
      (S' ⧸ (Ideal.span {map φ f}).map (algebraMap O'⟦X⟧ S'))
      (quotientSpanSingletonMapEquiv φ f hf hreg hinj hsurj) (by simp))).trans
  (Ideal.quotEquivOfEq (by rw [Ideal.map_span, Set.image_singleton]))

/-- `awayQuotientSpanSingletonMapEquiv` applies `φ` to the coefficients of a power series. -/
@[simp]
theorem awayQuotientSpanSingletonMapEquiv_algebraMap (hf : constantCoeff f = ϖ)
    (hreg : φ ϖ ∈ nonZeroDivisors O') (hinj : ∀ a, φ ϖ ∣ φ a → ϖ ∣ a)
    (hsurj : ∀ b, ∃ a, φ ϖ ∣ b - φ a) (g : O⟦X⟧) :
    awayQuotientSpanSingletonMapEquiv φ f S S' hf hreg hinj hsurj
      (algebraMap O⟦X⟧ _ g) = algebraMap O'⟦X⟧ _ (map φ g) := by
  have h := IsLocalization.ringEquivOfRingEquiv_eq
    (M := .powers (Ideal.Quotient.mk (Ideal.span {f}) X))
    (T := .powers (Ideal.Quotient.mk (Ideal.span {map φ f}) X))
    (S := S ⧸ (Ideal.span {f}).map (algebraMap O⟦X⟧ S))
    (Q := S' ⧸ (Ideal.span {map φ f}).map (algebraMap O'⟦X⟧ S'))
    (j := quotientSpanSingletonMapEquiv φ f hf hreg hinj hsurj) (by simp)
    (Ideal.Quotient.mk _ g)
  simp only [quotientSpanSingletonMapEquiv_mk,
    Ideal.Quotient.algebraMap_quotient_map_quotient] at h
  rw [← Ideal.Quotient.mk_algebraMap, ← Ideal.Quotient.mk_algebraMap]
  simp only [awayQuotientSpanSingletonMapEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, h]

end Localization

end PowerSeries
