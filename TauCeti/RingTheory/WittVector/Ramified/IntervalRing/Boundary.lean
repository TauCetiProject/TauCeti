/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Map

import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Glue
import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Injective

/-!
# The boundary of the fundamental annulus

Let `B_[r,s]` be the interval ring of an `O`-algebra `A` with `π = 0` and a power-multiplicative
ring seminorm `f` (`TauCeti.RamifiedWittVector.IntervalRing`), that is, the ring of functions on the
relative period annulus with exponents in `[r, s]`. The Frobenius multiplies exponents by the
cardinality `q` of the residue field of `O`, so the closed annulus with exponents in `[r, q r]` is a
fundamental domain, whose two boundary circles are glued by the Frobenius. This gives two maps
`B_[r,q r] → B_[r,r]`: the restriction `ρ` to the inner circle, and the composite `φ` of the
restriction to the outer circle and the Frobenius. A Frobenius-invariant function on the whole
period domain is a function `x` on the fundamental annulus with `φ x = ρ x`.

This file proves the estimates for `ρ` and `φ` that are used to compute the cohomology of bundles
which are glued from the fundamental annulus: the two maps determine the norm, every function on
the boundary circle is a sum `φ a + ρ b` with control of `ρ a` and `φ b`, and the three circles
theorem holds across the Frobenius. They follow from the corresponding results for general annuli in
`TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Map`,
`TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Glue` and
`TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Injective`. The algebra `A` need not be
perfect.

## Main definitions

* `TauCeti.RamifiedWittVector.boundaryRestrict`, `TauCeti.RamifiedWittVector.boundaryFrobenius`: the
  maps `ρ` and `φ`.

## Main results

* `TauCeti.RamifiedWittVector.norm_eq_max_norm_boundaryRestrict_norm_boundaryFrobenius`: the norm of
  `B_[r,q r]` in terms of `ρ` and `φ`.
* `TauCeti.RamifiedWittVector.exists_boundaryFrobenius_add_boundaryRestrict_eq_norm_le`: the
  splitting of a function on the boundary circle.
* `TauCeti.RamifiedWittVector.norm_boundaryFrobenius_le_rpow_mul_rpow`: the three circles theorem
  across the Frobenius.
* `TauCeti.RamifiedWittVector.intervalRingMap_boundaryRestrict`,
  `TauCeti.RamifiedWittVector.intervalRingMap_boundaryFrobenius`: the two maps commute with changes
  of the coefficient algebra.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Lemma 5.2.9, for the splitting by the size of the coordinates.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing UniformSpace

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type*}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c r : ℝ}
  (hpow : IsPowMul f) (hπ : algebraMap O A π = 0) (hc : c ∈ Set.Ioo 0 1) (hr : 0 < r)

local notation "q" => Nat.card (ResidueField O)
local notation "W" => RamifiedWittVector π

/-- The bounded ramified Witt vectors. -/
local notation "Wᵇ" => boundedSubalgebra (π := π) (f := f)
  (hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
  (hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ) hπ

/-- The functions on the circle with exponent `r`. -/
local notation "B₀" => IntervalRing hpow hπ hc hr hr

/-- The functions on the fundamental annulus with exponents in `[r, q r]`. -/
local notation "B₁" => IntervalRing hpow hπ hc hr
  (mul_pos (Iff.mpr Nat.cast_pos Nat.card_pos) hr : 0 < (q : ℝ) * r)

/-- The exponents of the fundamental annulus are in order. -/
local notation "r≤qr" =>
  (le_mul_of_one_le_left (le_of_lt hr) (Iff.mpr Nat.one_le_cast Nat.card_pos) : r ≤ (q : ℝ) * r)

/-! ### The two boundary maps -/

/-- Restriction of functions on the fundamental annulus with exponents in `[r, q r]` to the boundary
circle with exponent `r`. -/
noncomputable def boundaryRestrict : B₁ →ₐ[O] B₀ :=
  (intervalRingRestrict hpow hπ hc hr _ le_rfl le_rfl r≤qr).restrictScalars O

/-- Restriction of functions on the fundamental annulus with exponents in `[r, q r]` to the boundary
circle with exponent `q r`, followed by the Frobenius to the circle with exponent `r`. -/
noncomputable def boundaryFrobenius : B₁ →ₐ[O] B₀ :=
  (intervalRingFrobenius hpow hπ hc hr hr).comp
    ((intervalRingRestrict hpow hπ hc hr _ r≤qr le_rfl le_rfl).restrictScalars O)

variable {hpow hπ hc hr}

theorem boundaryRestrict_apply (x : B₁) : boundaryRestrict hpow hπ hc hr x =
    intervalRingRestrict hpow hπ hc hr _ le_rfl le_rfl r≤qr x :=
  (rfl)

theorem boundaryFrobenius_apply (x : B₁) : boundaryFrobenius hpow hπ hc hr x =
    intervalRingFrobenius hpow hπ hc hr hr
      (intervalRingRestrict hpow hπ hc hr _ r≤qr le_rfl le_rfl x) :=
  (rfl)

/-- On bounded vectors, `boundaryRestrict` is the inclusion. -/
@[simp]
theorem boundaryRestrict_algebraMap (x : Wᵇ) :
    boundaryRestrict hpow hπ hc hr (algebraMap Wᵇ B₁ x) = algebraMap Wᵇ B₀ x := by
  simp [boundaryRestrict_apply]

/-- On bounded vectors, `boundaryFrobenius` is the Frobenius of ramified Witt vectors. -/
@[simp]
theorem boundaryFrobenius_algebraMap (x : Wᵇ) :
    boundaryFrobenius hpow hπ hc hr (algebraMap Wᵇ B₁ x) =
      algebraMap Wᵇ B₀ (boundedFrobenius _ _ hπ x) := by
  simp [boundaryFrobenius_apply]

theorem norm_boundaryRestrict_le (x : B₁) : ‖boundaryRestrict hpow hπ hc hr x‖ ≤ ‖x‖ :=
  norm_intervalRingRestrict_le ..

theorem norm_boundaryFrobenius_le (x : B₁) : ‖boundaryFrobenius hpow hπ hc hr x‖ ≤ ‖x‖ := by
  rw [boundaryFrobenius_apply, norm_intervalRingFrobenius]
  exact norm_intervalRingRestrict_le ..

@[fun_prop]
theorem continuous_boundaryRestrict : Continuous (boundaryRestrict hpow hπ hc hr) :=
  continuous_intervalRingRestrict ..

@[fun_prop]
theorem continuous_boundaryFrobenius : Continuous (boundaryFrobenius hpow hπ hc hr) :=
  (continuous_intervalRingFrobenius.comp (continuous_intervalRingRestrict r≤qr le_rfl le_rfl)).congr
    fun x ↦ (boundaryFrobenius_apply x).symm

/-- The norm of a function on the fundamental annulus is the maximum of the norms of its two images
on the boundary circle. -/
theorem norm_eq_max_norm_boundaryRestrict_norm_boundaryFrobenius (x : B₁) :
    ‖x‖ = max ‖boundaryRestrict hpow hπ hc hr x‖ ‖boundaryFrobenius hpow hπ hc hr x‖ := by
  simpa only [boundaryRestrict_apply, boundaryFrobenius_apply, norm_intervalRingFrobenius] using
    norm_eq_max_norm_intervalRingRestrict le_rfl r≤qr r≤qr le_rfl x

/-! ### Splitting functions on the boundary circle -/

/-- **Splitting a function on the boundary circle.** Every function `y` on the circle with exponent
`r` is the sum `φ a + ρ b` of the images of two functions on the fundamental annulus, where the
threshold `δ > 0` controls the sizes of `ρ a` and `φ b`: for large `δ`, the function `ρ a` is small,
and for small `δ`, the function `φ b` is small. -/
theorem exists_boundaryFrobenius_add_boundaryRestrict_eq_norm_le {δ : ℝ} (hδ : 0 < δ) (y : B₀) :
    ∃ a b : B₁, boundaryFrobenius hpow hπ hc hr a + boundaryRestrict hpow hπ hc hr b = y ∧
      ‖boundaryRestrict hpow hπ hc hr a‖ ≤ δ ^ (r / q - r) * ‖y‖ ∧
      ‖boundaryFrobenius hpow hπ hc hr b‖ ≤ δ ^ (q * r - r) * ‖y‖ ∧
      ‖a‖ ≤ max (δ ^ (r / q - r)) 1 * ‖y‖ ∧ ‖b‖ ≤ max 1 (δ ^ (q * r - r)) * ‖y‖ := by
  -- Split `y` for the annuli with exponents in `[r / q, r]` and `[r, q r]`. The Frobenius
  -- identifies the first one with the fundamental annulus.
  have hq₁ : (1 : ℝ) ≤ q := Nat.one_le_cast.2 Nat.card_pos
  have hq : (0 : ℝ) < q := one_pos.trans_le hq₁
  obtain ⟨r, rfl⟩ : ∃ r₀, r = q * r₀ := ⟨r / q, (mul_div_cancel₀ r hq.ne').symm⟩
  have hr₀ : 0 < r := pos_of_mul_pos_right hr hq.le
  obtain ⟨u, z, h, hu, hz, hu', hz'⟩ := exists_intervalRingRestrict_sub_eq_norm_le_rpow
    (hr := hr₀) (le_mul_of_one_le_left hr₀.le hq₁) le_rfl (le_mul_of_one_le_left hr.le hq₁) hδ y
  obtain ⟨a, rfl⟩ := (intervalRingFrobeniusEquiv hpow hπ hc hr₀ hr).surjective u
  simp only [intervalRingFrobeniusEquiv_apply, intervalRingRestrict_intervalRingFrobenius,
    norm_intervalRingFrobenius] at h hu hu'
  rw [mul_div_cancel_left₀ _ hq.ne']
  refine ⟨a, -z, ?_, ?_, ?_, hu', by rwa [norm_neg]⟩
  · rwa [map_neg, ← sub_eq_add_neg]
  · rwa [boundaryRestrict_apply]
  · rwa [map_neg, norm_neg, boundaryFrobenius_apply, norm_intervalRingFrobenius]

/-! ### Three circles across the Frobenius -/

/-- **The three circles theorem across the Frobenius.** If `φ x = ρ z` for functions `x` and `z` on
the fundamental annulus, then the norm of this function on the boundary circle is at most the
geometric mean of the norms of `ρ x` and `φ z`, with weights `q / (q + 1)` and `1 / (q + 1)`. These
are the weights for which `q r` is the mean of `r` and `q² r`. -/
theorem norm_boundaryFrobenius_le_rpow_mul_rpow {x z : B₁}
    (h : boundaryFrobenius hpow hπ hc hr x = boundaryRestrict hpow hπ hc hr z) :
    ‖boundaryFrobenius hpow hπ hc hr x‖ ≤
      ‖boundaryRestrict hpow hπ hc hr x‖ ^ (q / (q + 1) : ℝ) *
        ‖boundaryFrobenius hpow hπ hc hr z‖ ^ (1 / (q + 1) : ℝ) := by
  have h₀ : 0 < q * r := mul_pos (Nat.cast_pos.2 Nat.card_pos) hr
  have h₂ := r≤qr
  have h₃ : q * r ≤ q * (q * r) := by gcongr
  -- `Frobenius⁻¹ z` is a function on the annulus with exponents in `[q r, q² r]`. It glues with `x`
  -- to a function on the annulus with exponents in `[r, q² r]`.
  obtain ⟨z, rfl⟩ := (intervalRingFrobeniusEquiv hpow hπ hc hr h₀).surjective z
  simp only [boundaryFrobenius_apply, boundaryRestrict_apply, intervalRingFrobeniusEquiv_apply,
    intervalRingRestrict_intervalRingFrobenius, norm_intervalRingFrobenius] at h ⊢
  obtain ⟨X, ⟨rfl, rfl⟩, -⟩ := existsUnique_intervalRingRestrict_eq (hr := hr) h₂ le_rfl h₃
    ((intervalRingFrobeniusEquiv hpow hπ hc hr hr).injective
      (by simpa only [intervalRingFrobeniusEquiv_apply] using h))
  simp only [intervalRingRestrict_intervalRingRestrict]
  exact norm_intervalRingRestrict_le_rpow_mul_rpow _ _ _ _ _ _ (by positivity) (by positivity)
    (by field_simp) (by field_simp; ring) X

/-! ### Functoriality in the coefficient algebra -/

section Map

variable {A' : Type*} [CommRing A'] [Algebra O A'] {F' : Type*} [FunLike F' A' ℝ]
  [RingSeminormClass F' A' ℝ] {f' : F'} {hpow' : IsPowMul f'} {hπ' : algebraMap O A' π = 0}
  {g : A →ₐ[O] A'} (hg : ∀ a, f' (g a) ≤ f a)

/-- Restriction to the boundary circle commutes with changes of the coefficient algebra. -/
theorem intervalRingMap_boundaryRestrict (x : B₁) :
    intervalRingMap hpow hπ hc hr hr hpow' hπ' g hg (boundaryRestrict hpow hπ hc hr x) =
      boundaryRestrict hpow' hπ' hc hr (intervalRingMap hpow hπ hc hr _ hpow' hπ' g hg x) := by
  simp only [boundaryRestrict_apply, intervalRingMap_intervalRingRestrict]

/-- The Frobenius to the boundary circle commutes with changes of the coefficient algebra. -/
theorem intervalRingMap_boundaryFrobenius (x : B₁) :
    intervalRingMap hpow hπ hc hr hr hpow' hπ' g hg (boundaryFrobenius hpow hπ hc hr x) =
      boundaryFrobenius hpow' hπ' hc hr (intervalRingMap hpow hπ hc hr _ hpow' hπ' g hg x) := by
  simp only [boundaryFrobenius_apply, intervalRingMap_intervalRingRestrict,
    intervalRingMap_intervalRingFrobenius]

end Map

end TauCeti.RamifiedWittVector
