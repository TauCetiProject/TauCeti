/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.TeichmullerMonomial
public import TauCeti.SetTheory.Cardinal.NatCard

import TauCeti.Algebra.Order.GroupWithZero.Pow
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Glue
import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Injective
import TauCeti.Topology.MetricSpace.Ultra.Completion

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
theorem holds across the Frobenius. These estimates follow from the corresponding results for
general annuli in `TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Map`,
`TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Glue` and
`TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Injective`, and for them the algebra `A` need
not be perfect.

There is also a second splitting of functions on the boundary circle, which is used to extend
Frobenius matrices to the punctured disc. If the `q`-th power map of `A` is surjective, then for
every integer `e`, a function of norm less than one on the boundary circle is `π w + ρ v - πᵉ φ v`
up to an arbitrarily small error, where `w` is a bounded Witt vector. Let `G` be the matrix over the
boundary circle of the Frobenius of a module over the fundamental annulus, and let `Δ` be a diagonal
matrix of powers of `π` such that `G Δ` is close to the identity. A change of basis close to the
identity changes the entries of `G Δ`, to first order, by such terms `ρ v - πᵉ φ v`. What remains
are the terms `π w`, and these extend to the punctured disc. This splitting relies on the density of
the finite sums of monomials `πⁱ [a]`
(`TauCeti.RingTheory.WittVector.Ramified.IntervalRing.TeichmullerMonomial`).

## Main definitions

* `TauCeti.RamifiedWittVector.boundaryRestrict`, `TauCeti.RamifiedWittVector.boundaryFrobenius`: the
  maps `ρ` and `φ`.

## Main results

* `TauCeti.RamifiedWittVector.norm_eq_max_norm_boundaryRestrict_norm_boundaryFrobenius`: the norm of
  `B_[r,q r]` in terms of `ρ` and `φ`.
* `TauCeti.RamifiedWittVector.exists_boundaryFrobenius_add_boundaryRestrict_eq_norm_le`: the
  splitting of a function on the boundary circle.
* `TauCeti.RamifiedWittVector.exists_forall_boundaryFrobenius_add_boundaryRestrict_eq_norm_le`: the
  same splitting with a choice of the threshold for which `ρ a` and `φ b` are small on the scales
  `w ^ (-n)` and `w ^ n`, for `0 < w < 1`.
* `TauCeti.RamifiedWittVector.exists_norm_sub_algebraMap_add_boundaryRestrict_sub_lt`: up to a
  small error, a function of norm less than one on the boundary circle is the sum of `π` times a
  bounded vector and of `ρ v - πᵉ φ v`, if the `q`-th power map of `A` is surjective.
* `TauCeti.RamifiedWittVector.norm_boundaryFrobenius_le_rpow_mul_rpow`: the three circles theorem
  across the Frobenius.
* `TauCeti.RamifiedWittVector.intervalRingMap_boundaryRestrict`,
  `TauCeti.RamifiedWittVector.intervalRingMap_boundaryFrobenius`: the two maps commute with changes
  of the coefficient algebra.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Lemma 5.2.9, for the splitting by the size of the coordinates, and the proof of Lemma 7.1.2, for
  the splitting by the exponent of `π`.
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
  (le_natCard_mul (le_of_lt hr) : r ≤ (q : ℝ) * r)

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

/-- On a monomial, `boundaryRestrict` is the monomial on the circle. -/
@[simp]
theorem boundaryRestrict_teichmullerMonomial (i : ℤ) (a : A) :
    boundaryRestrict hpow hπ hc hr (teichmullerMonomial hpow hπ hc _ _ i a) =
      teichmullerMonomial hpow hπ hc hr hr i a := by
  simp [boundaryRestrict_apply]

/-- The map `boundaryFrobenius` sends `πⁱ [a]` to `πⁱ [a ^ q]`. -/
@[simp]
theorem boundaryFrobenius_teichmullerMonomial (i : ℤ) (a : A) :
    boundaryFrobenius hpow hπ hc hr (teichmullerMonomial hpow hπ hc _ _ i a) =
      teichmullerMonomial hpow hπ hc hr hr i (a ^ q) := by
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

variable (hpow hπ hc hr) in
/-- **Splitting a function on the boundary circle at the scales `w ^ n`.** For `0 < w < 1` there is
`θ < 1` such that for every `n`, every function `y` on the circle is a sum `φ a + ρ b`, where
`w ^ n * ‖ρ a‖` is at most `θ ^ n * ‖y‖` and `‖φ b‖` is at most `(θ * w) ^ n * ‖y‖`, and where
`w ^ n * ‖a‖` and `‖b‖` are at most `‖y‖`. So for large `n`, both `ρ a` and `φ b` are small on the
scales `w ^ (-n)` and `w ^ n`. -/
theorem exists_forall_boundaryFrobenius_add_boundaryRestrict_eq_norm_le {w : ℝ} (hw : 0 < w)
    (hw1 : w < 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ (n : ℕ) (y : B₀), ∃ a b : B₁,
      boundaryFrobenius hpow hπ hc hr a + boundaryRestrict hpow hπ hc hr b = y ∧
      w ^ n * ‖boundaryRestrict hpow hπ hc hr a‖ ≤ θ ^ n * ‖y‖ ∧
      ‖boundaryFrobenius hpow hπ hc hr b‖ ≤ (θ * w) ^ n * ‖y‖ ∧
      w ^ n * ‖a‖ ≤ ‖y‖ ∧ ‖b‖ ≤ ‖y‖ := by
  have hq : (1 : ℝ) < q := Nat.one_lt_cast.2 Finite.one_lt_card
  have : (0 : ℝ) < q := one_pos.trans hq
  -- Choose the threshold `δ` such that both error terms are smaller than the scale `w` allows.
  obtain ⟨δ, hδ, h₂, h₁⟩ := Real.exists_rpow_lt_and_lt_rpow hw hw1 (a := r - r / q)
    (b := q * r - r) (sub_pos.2 (lt_mul_of_one_lt_left hr hq)) (by
      have : r - r / q = (q * r - r) / q := by field_simp
      rw [this]
      exact div_lt_self (sub_pos.2 (lt_mul_of_one_lt_left hr hq)) hq)
  have h₁' : w * δ ^ (r / q - r) < 1 := by
    rwa [← neg_sub r, Real.rpow_neg hδ.le, ← div_eq_mul_inv, div_lt_one (by positivity)]
  obtain ⟨θ, hθ, hθ1⟩ := exists_between (max_lt h₁' ((div_lt_one hw).2 h₂))
  have hθ0 : 0 < θ := (by positivity : 0 < w * δ ^ (r / q - r)).trans (max_lt_iff.1 hθ).1
  refine ⟨θ, hθ0, hθ1, fun n y ↦ ?_⟩
  replace h₁ : w ^ n * (δ ^ n) ^ (r / q - r) ≤ θ ^ n := by
    rw [← Real.rpow_pow_comm hδ.le, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (max_lt_iff.1 hθ).1.le n
  replace h₂ : (δ ^ n) ^ (q * r - r) ≤ (θ * w) ^ n := by
    rw [← Real.rpow_pow_comm hδ.le]
    exact pow_le_pow_left₀ (by positivity) ((div_lt_iff₀ hw).1 (max_lt_iff.1 hθ).2).le n
  obtain ⟨a, b, h, ha, hb, ha', hb'⟩ :=
    exists_boundaryFrobenius_add_boundaryRestrict_eq_norm_le (pow_pos hδ n) y
  refine ⟨a, b, h, ?_, hb.trans (by gcongr), ?_, hb'.trans (mul_le_of_le_one_left (norm_nonneg y)
    (max_le le_rfl (h₂.trans (pow_le_one₀ (by positivity)
      ((mul_le_of_le_one_right hθ0.le hw1.le).trans hθ1.le)))))⟩
  · exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans (by rw [← mul_assoc]; gcongr)
  · refine (mul_le_mul_of_nonneg_left ha' (by positivity)).trans ?_
    rw [← mul_assoc, mul_max_of_nonneg _ _ (by positivity), mul_one]
    exact mul_le_of_le_one_left (norm_nonneg y)
      (max_le (h₁.trans (pow_le_one₀ hθ0.le hθ1.le)) (pow_le_one₀ hw.le hw1.le))

/-- The splitting `exists_norm_sub_algebraMap_add_boundaryRestrict_sub_lt` for a monomial `πⁱ [a]`
with `i ≤ 0` and `a = b ^ q`. If `πᵉ φ (πⁱ [a])` is small, then take `v = πⁱ [a]`. Otherwise
`e < 0`, and one can take `v = -πⁱ⁻ᵉ [b]`, so that `πᵉ φ v = -πⁱ [a]` and `ρ v` is small. -/
private theorem exists_norm_teichmullerMonomial_sub_le {κ : ℝ} (hκ : κ < 1)
    (hcκ : c ≤ κ ^ (q + 1)) (e : ℤ) {i : ℤ} (hi : i ≤ 0) {b : A}
    (ha : ‖teichmullerMonomial hpow hπ hc hr hr i (b ^ q)‖ ≤ κ) :
    ∃ v : B₁,
      ‖boundaryRestrict hpow hπ hc hr v‖ ≤ ‖teichmullerMonomial hpow hπ hc hr hr i (b ^ q)‖ ∧
      ‖boundaryFrobenius hpow hπ hc hr v‖ ≤ ‖teichmullerMonomial hpow hπ hc hr hr i (b ^ q)‖ ∧
      ‖((intervalRingUniformizer hpow hπ hc hr hr ^ e : B₀ˣ) : B₀) *
        boundaryFrobenius hpow hπ hc hr v‖ ≤ ‖teichmullerMonomial hpow hπ hc hr hr i (b ^ q)‖ ∧
      ‖teichmullerMonomial hpow hπ hc hr hr i (b ^ q) - (boundaryRestrict hpow hπ hc hr v -
        ((intervalRingUniformizer hpow hπ hc hr hr ^ e : B₀ˣ) : B₀) *
          boundaryFrobenius hpow hπ hc hr v)‖ ≤
        κ * ‖teichmullerMonomial hpow hπ hc hr hr i (b ^ q)‖ := by
  have hq : 1 < q := Finite.one_lt_card
  have hc0 := hc.1
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans ha
  have hnorm (j : ℤ) (x : A) : ‖teichmullerMonomial hpow hπ hc hr hr j x‖ = c ^ j * f x ^ r := by
    rw [norm_teichmullerMonomial, max_self]
  have hpowq (x : A) : f (x ^ q) ^ r = (f x ^ r) ^ q := by
    rw [hpow _ Nat.card_pos, Real.rpow_pow_comm (apply_nonneg f _)]
  have hf0 (x : A) : 0 ≤ f x ^ r := Real.rpow_nonneg (apply_nonneg f x) r
  set N := ‖teichmullerMonomial hpow hπ hc hr hr i (b ^ q)‖
  have hNeq : N = c ^ i * f (b ^ q) ^ r := hnorm ..
  have hpκ : f (b ^ q) ^ r ≤ κ :=
    (le_mul_of_one_le_left (hf0 _) (one_le_zpow_of_nonpos₀ hc0 hc.2.le hi)).trans (hNeq ▸ ha)
  have hκN : κ * N ≤ N := mul_le_of_le_one_left (norm_nonneg _) hκ.le
  by_cases h : c ^ e * (f (b ^ q) ^ r) ^ (q - 1) ≤ κ
  · refine ⟨teichmullerMonomial hpow hπ hc _ _ i (b ^ q), ?_⟩
    have hφ : ‖((intervalRingUniformizer hpow hπ hc hr hr ^ e : B₀ˣ) : B₀) *
        teichmullerMonomial hpow hπ hc hr hr i ((b ^ q) ^ q)‖ ≤ κ * N := by
      rw [norm_intervalRingUniformizer_zpow_mul, hnorm, hpowq (b ^ q), hNeq,
        ← pow_sub_one_mul (by omega : q ≠ 0)]
      calc _ = c ^ e * (f (b ^ q) ^ r) ^ (q - 1) * (c ^ i * f (b ^ q) ^ r) := by ring
        _ ≤ _ := by gcongr
    simp only [boundaryRestrict_teichmullerMonomial, boundaryFrobenius_teichmullerMonomial,
      sub_sub_cancel]
    refine ⟨le_rfl, ?_, hφ.trans hκN, hφ⟩
    rw [hnorm, hpowq (b ^ q), hNeq]
    gcongr
    exact pow_le_of_le_one (hf0 _) (hpκ.trans hκ.le) (by omega)
  · have he : e < 0 := by
      by_contra! he
      refine h ((mul_le_of_le_one_left (by positivity) (zpow_le_one₀ hc0 hc.2.le he)).trans ?_)
      exact (pow_le_of_le_one (hf0 _) (hpκ.trans hκ.le) (by omega)).trans hpκ
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, e = -m := ⟨e.natAbs, by omega⟩
    have hρ : ‖teichmullerMonomial hpow hπ hc hr hr (i + m) b‖ ≤ κ * N := by
      have h' : κ * c ^ m ≤ (f b ^ r) ^ (q * (q - 1)) := by
        rw [pow_mul, ← hpowq, ← le_inv_mul_iff₀' (pow_pos hc0 m)]
        simpa using (not_le.1 h).le
      calc _ = c ^ i * (c ^ m * f b ^ r) := by simp [hnorm, zpow_add₀ hc0.ne', mul_assoc]
        _ ≤ c ^ i * (κ * (f b ^ r) ^ q) := mul_le_mul_of_nonneg_left
            (pow_mul_le_mul_pow_of_mul_pow_le hc0.le hc.2.le hκ0 (hf0 b) (by omega) (by omega)
              hcκ h') (zpow_nonneg hc0.le i)
        _ = κ * N := by rw [hNeq, hpowq, mul_left_comm]
    refine ⟨-teichmullerMonomial hpow hπ hc _ _ (i + m) b, ?_⟩
    simp only [map_neg, boundaryRestrict_teichmullerMonomial, norm_neg, mul_neg,
      boundaryFrobenius_teichmullerMonomial, intervalRingUniformizer_zpow_mul_teichmullerMonomial,
      neg_add_cancel_comm_assoc, sub_neg_eq_add, sub_add_cancel_right]
    refine ⟨hρ.trans hκN, ?_, le_rfl, ?_⟩
    · rw [hnorm, hNeq, zpow_add₀ hc0.ne', zpow_natCast]
      gcongr
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hc0.le hc.2.le)
    · simpa using hρ

/-- One step of the approximation for `exists_norm_sub_algebraMap_add_boundaryRestrict_sub_lt`: the
error can be made smaller than `y` by a factor `κ < 1` with `c ≤ κ ^ (q + 1)`, if `‖y‖ ≤ κ`. -/
private theorem exists_norm_sub_algebraMap_add_boundaryRestrict_sub_le
    (hA : Function.Surjective fun a : A ↦ a ^ q) {κ : ℝ} (hκ : κ < 1) (hcκ : c ≤ κ ^ (q + 1))
    (e : ℤ) {y : B₀} (hy : ‖y‖ ≤ κ) :
    ∃ (w : Wᵇ) (v : B₁), ‖algebraMap O B₀ π * algebraMap Wᵇ B₀ w‖ ≤ ‖y‖ ∧
      ‖boundaryRestrict hpow hπ hc hr v‖ ≤ ‖y‖ ∧ ‖boundaryFrobenius hpow hπ hc hr v‖ ≤ ‖y‖ ∧
      ‖((intervalRingUniformizer hpow hπ hc hr hr ^ e : B₀ˣ) : B₀) *
        boundaryFrobenius hpow hπ hc hr v‖ ≤ ‖y‖ ∧
      ‖y - (algebraMap O B₀ π * algebraMap Wᵇ B₀ w + (boundaryRestrict hpow hπ hc hr v -
        ((intervalRingUniformizer hpow hπ hc hr hr ^ e : B₀ˣ) : B₀) *
          boundaryFrobenius hpow hπ hc hr v))‖ ≤ κ * ‖y‖ := by
  rcases eq_or_ne y 0 with rfl | hy0
  · exact ⟨0, 0, by simp⟩
  have hN := norm_pos_iff.2 hy0
  have hκ0 : 0 < κ := hN.trans_le hy
  obtain ⟨S, d, -, hd⟩ := exists_norm_sub_sum_teichmullerMonomial_lt hA y (mul_pos hκ0 hN)
  obtain ⟨d, rfl⟩ := hA.comp_left d
  simp only [Function.comp_apply] at hd
  -- All terms of the approximation are at most as large as `y`.
  have hterm {i : ℤ} (hi : i ∈ S) : ‖teichmullerMonomial hpow hπ hc hr hr i (d i ^ q)‖ ≤ ‖y‖ :=
    (norm_teichmullerMonomial_le_norm_sum (fun i ↦ d i ^ q) hi).trans
      (IsUltrametricDist.norm_eq_of_norm_sub_lt_left
        (hd.trans (mul_lt_of_lt_one_left hN hκ))).ge
  -- The terms with positive exponent of `π` give `w`, and the others give `v`.
  obtain ⟨w, hw⟩ : ∃ w : Wᵇ, algebraMap O B₀ π * algebraMap Wᵇ B₀ w =
      ∑ i ∈ S with 0 < i, teichmullerMonomial hpow hπ hc hr hr i (d i ^ q) := by
    refine ⟨∑ i ∈ S with 0 < i, (boundedVerschiebung _ _ hπ ^ (i - 1).toNat)
      (boundedTeichmuller _ _ hπ ((d i ^ q) ^ q ^ (i - 1).toNat)), ?_⟩
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have := (Finset.mem_filter.1 hi).2
    rw [← teichmullerMonomial_natCast, algebraMap_self_mul_teichmullerMonomial]
    congr 1
    omega
  have hsplit (i : ℤ) (hi : i ∈ S.filter fun i ↦ ¬0 < i) :=
    exists_norm_teichmullerMonomial_sub_le hκ hcκ e (not_lt.1 (Finset.mem_filter.1 hi).2)
      ((hterm (Finset.mem_filter.1 hi).1).trans hy)
  choose! v hρ hφ hφ' herr using hsplit
  have hsum {g : ℤ → B₀} {C : ℝ} (hC : 0 ≤ C)
      (h : ∀ i ∈ S.filter fun i ↦ ¬0 < i, ‖g i‖ ≤ C) : ‖∑ i ∈ S with ¬0 < i, g i‖ ≤ C :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC h
  have hle (i : ℤ) (hi : i ∈ S.filter fun i ↦ ¬0 < i) := hterm (Finset.mem_filter.1 hi).1
  refine ⟨w, ∑ i ∈ S with ¬0 < i, v i, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hw]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hN.le
      fun i hi ↦ hterm (Finset.mem_filter.1 hi).1
  · rw [map_sum]
    exact hsum hN.le fun i hi ↦ (hρ i hi).trans (hle i hi)
  · rw [map_sum]
    exact hsum hN.le fun i hi ↦ (hφ i hi).trans (hle i hi)
  · rw [map_sum, Finset.mul_sum]
    exact hsum hN.le fun i hi ↦ (hφ' i hi).trans (hle i hi)
  · refine IsUltrametricDist.norm_le_of_norm_sub_le hd.le ?_
    -- The remaining difference is the sum of the errors for the terms with `i ≤ 0`.
    refine le_of_eq_of_le (congrArg norm ?_) (hsum (by positivity) fun i hi ↦
      (herr i hi).trans (by gcongr; exact hle i hi))
    rw [hw, ← Finset.sum_filter_add_sum_filter_not S (0 < ·)]
    simp only [map_sum, Finset.mul_sum, Finset.sum_sub_distrib]
    abel

/-- **Splitting off the integral part of a function on the boundary circle.** Let the `q`-th power
map of `A` be surjective, and let `e` be an integer. Up to an arbitrarily small error, every
function `y` on the circle with exponent `r` and with `‖y‖ < 1` is the sum of `π w`, for a bounded
vector `w`, and of `ρ v - πᵉ φ v`, for a function `v` on the fundamental annulus. The terms `π w`,
`ρ v`, `φ v` and `πᵉ φ v` are at most as large as `y`. -/
theorem exists_norm_sub_algebraMap_add_boundaryRestrict_sub_lt
    (hA : Function.Surjective fun a : A ↦ a ^ q) (e : ℤ) {y : B₀} (hy : ‖y‖ < 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (w : Wᵇ) (v : B₁), ‖algebraMap O B₀ π * algebraMap Wᵇ B₀ w‖ ≤ ‖y‖ ∧
      ‖boundaryRestrict hpow hπ hc hr v‖ ≤ ‖y‖ ∧ ‖boundaryFrobenius hpow hπ hc hr v‖ ≤ ‖y‖ ∧
      ‖((intervalRingUniformizer hpow hπ hc hr hr ^ e : B₀ˣ) : B₀) *
        boundaryFrobenius hpow hπ hc hr v‖ ≤ ‖y‖ ∧
      ‖y - (algebraMap O B₀ π * algebraMap Wᵇ B₀ w + (boundaryRestrict hpow hπ hc hr v -
        ((intervalRingUniformizer hpow hπ hc hr hr ^ e : B₀ˣ) : B₀) *
          boundaryFrobenius hpow hπ hc hr v))‖ < ε := by
  obtain ⟨κ, ⟨hyκ, hκ⟩, hcκ⟩ : ∃ κ, κ ∈ Set.Ico ‖y‖ 1 ∧ c ≤ κ ^ (q + 1) := by
    refine (Filter.Eventually.and (Ico_mem_nhdsLT hy) (eventually_nhdsWithin_of_eventually_nhds
      (((continuous_pow (q + 1)).tendsto 1).eventually_const_le ?_))).exists
    simpa using hc.2
  have hκ0 : 0 ≤ κ := (norm_nonneg y).trans hyκ
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hκ
  -- Split the error `n` times.
  suffices h : ∀ n : ℕ, ∃ (w : Wᵇ) (v : B₁), ‖algebraMap O B₀ π * algebraMap Wᵇ B₀ w‖ ≤ ‖y‖ ∧
      ‖boundaryRestrict hpow hπ hc hr v‖ ≤ ‖y‖ ∧ ‖boundaryFrobenius hpow hπ hc hr v‖ ≤ ‖y‖ ∧
      ‖((intervalRingUniformizer hpow hπ hc hr hr ^ e : B₀ˣ) : B₀) *
        boundaryFrobenius hpow hπ hc hr v‖ ≤ ‖y‖ ∧
      ‖y - (algebraMap O B₀ π * algebraMap Wᵇ B₀ w + (boundaryRestrict hpow hπ hc hr v -
        ((intervalRingUniformizer hpow hπ hc hr hr ^ e : B₀ˣ) : B₀) *
          boundaryFrobenius hpow hπ hc hr v))‖ ≤ κ ^ n * ‖y‖ by
    obtain ⟨w, v, h₁, h₂, h₃, h₄, h₅⟩ := h n
    exact ⟨w, v, h₁, h₂, h₃, h₄,
      (h₅.trans (mul_le_of_le_one_right (by positivity) hy.le)).trans_lt hn⟩
  intro n
  induction n with
  | zero => exact ⟨0, 0, by simp⟩
  | succ n ih =>
    obtain ⟨w, v, h₁, h₂, h₃, h₄, h₅⟩ := ih
    have hle := h₅.trans (mul_le_of_le_one_left (norm_nonneg y) (pow_le_one₀ hκ0 hκ.le))
    obtain ⟨w', v', h₁', h₂', h₃', h₄', h₅'⟩ :=
      exists_norm_sub_algebraMap_add_boundaryRestrict_sub_le hA hκ hcκ e (hle.trans hyκ)
    have hadd {x x' : B₀} (hx : ‖x‖ ≤ ‖y‖) (hx' : ‖x'‖ ≤ ‖y‖) : ‖x + x'‖ ≤ ‖y‖ :=
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hx')
    refine ⟨w + w', v + v', ?_⟩
    simp only [map_add, mul_add]
    refine ⟨hadd h₁ (h₁'.trans hle), hadd h₂ (h₂'.trans hle), hadd h₃ (h₃'.trans hle),
      hadd h₄ (h₄'.trans hle), ?_⟩
    rw [pow_succ', mul_assoc]
    refine le_trans (le_of_eq (congrArg _ ?_)) (h₅'.trans (by gcongr))
    ring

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
