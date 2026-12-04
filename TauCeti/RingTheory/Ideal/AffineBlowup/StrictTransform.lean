/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.AffineBlowup.Basic
public import TauCeti.RingTheory.Ideal.AssociatedGraded

/-!
# Strict transforms of principal ideals on affine blowup charts

If the associated graded ring of the center ideal `I` has no zero divisors, the chart of an
order-one nonzerodivisor `a` has prime exceptional parameter. An equation of exact order `m`
therefore defines a total transform given by that parameter to the power `m` times the
strict-transform equation. The latter generates the kernel of restriction to the complement
of the exceptional locus in the total transform.

This adapts `QPainleve/RingTheory/Ideal/AffineBlowup/StrictTransform.lean` from
[QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0).
-/

public section

namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  {I : Ideal R} {a : R} [IsLocalization.Away a S]

local notation "B" => I.affineBlowup a S
local notation "e" => algebraMap R B a

private theorem pow_dvd_iff_of_affineBlowup_fraction [NoZeroDivisors I.AssociatedGraded]
    (ha : a ∈ I) (ha₂ : a ∉ I ^ 2) (haReg : IsLeftRegular a)
    {m n : ℕ} {z : B} {x : R} (hx : e ^ n * z = algebraMap R B x) :
    e ^ m ∣ z ↔ x ∈ I ^ (n + m) := by
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨k, y, hy, hw⟩ := (mem_affineBlowup_iff ha).mp w.property
    have hw' : e ^ k * w = algebraMap R B y := Subtype.ext hw
    have heq : a ^ k * x = a ^ (n + m) * y :=
      algebraMap_affineBlowup_injective (I := I) (S := S) haReg (by
        rw [map_mul, map_pow, ← hx, map_mul, map_pow, pow_add, ← hw']
        ring)
    have hmem : a ^ k * x ∈ I ^ (k + (n + m)) := by
      rw [heq, Nat.add_comm k, pow_add]
      exact mul_mem_mul (pow_mem_pow ha _) hy
    -- Cancelling an order-one factor lowers the order bound by one.
    have cancel {b : R} {r : ℕ} (h : a * b ∈ I ^ (r + 1)) : b ∈ I ^ r := by
      induction r with
      | zero => simp
      | succ r ih =>
        have hb : b ∈ I ^ r := ih ((Ideal.pow_le_pow_right (I := I) (Nat.le_succ (r + 1))) h)
        by_contra hb'
        have ha₁ : a ∈ I ^ 1 := by simpa only [pow_one] using ha
        apply AssociatedGraded.mul_notMem_pow_succ ha₁ ha₂ hb hb'
        simpa only [Nat.add_comm 1 r] using h
    clear heq hy hw hw'
    induction k with
    | zero => simpa using hmem
    | succ k ih =>
      rw [pow_succ', mul_assoc, Nat.succ_add] at hmem
      exact ih (cancel hmem)
  · intro h
    let u := (IsLocalization.Away.algebraMap_isUnit (S := S) a).unit
    let v : S := (↑u⁻¹ : S) ^ (n + m) * algebraMap R S x
    have hv : algebraMap R S a ^ (n + m) * v = algebraMap R S x := by
      simp [v, u, ← mul_assoc, ← mul_pow]
    let w : B := ⟨v, (mem_affineBlowup_iff ha).mpr ⟨n + m, x, h, hv⟩⟩
    refine ⟨w, (isRegular_algebraMap_affineBlowup.pow n).left ?_⟩
    -- Cancel the first `n` exceptional factors in the chart ring.
    change e ^ n * z = e ^ n * (e ^ m * w)
    rw [hx, ← mul_assoc, ← pow_add]
    exact Subtype.ext hv.symm

/-- On the blowup chart of an order-one nonzerodivisor, the exceptional parameter is prime
when the associated graded ring of the center has no zero divisors. -/
theorem prime_algebraMap_affineBlowup [NoZeroDivisors I.AssociatedGraded]
    (ha : a ∈ I) (ha₂ : a ∉ I ^ 2) (haReg : IsLeftRegular a) : Prime e := by
  refine ⟨?_, ?_, ?_⟩
  · have ha₀ : a ≠ 0 := fun h ↦ ha₂ (h ▸ zero_mem _)
    exact (map_ne_zero_iff _ (algebraMap_affineBlowup_injective haReg)).mpr ha₀
  · intro hu
    have h := (pow_dvd_iff_of_affineBlowup_fraction (S := S) ha ha₂ haReg
      (m := 1) (n := 0) (z := 1) (x := 1) (by simp)).mp (by simpa using (hu.dvd : e ∣ 1))
    have htop : I = ⊤ := eq_top_of_isUnit_mem I (by simpa using h) isUnit_one
    exact ha₂ (by simp [htop, pow_two])
  intro z w hzw
  obtain ⟨n, x, hx, hzx⟩ := (mem_affineBlowup_iff ha).mp z.property
  obtain ⟨m, y, hy, hwy⟩ := (mem_affineBlowup_iff ha).mp w.property
  have hz : e ^ n * z = algebraMap R B x := Subtype.ext hzx
  have hw : e ^ m * w = algebraMap R B y := Subtype.ext hwy
  have hmul : e ^ (n + m) * (z * w) = algebraMap R B (x * y) := by
    rw [map_mul, ← hz, ← hw, pow_add]
    ring
  have hdvd {v : B} {b : R} {k : ℕ} (h : e ^ k * v = algebraMap R B b) :
      e ∣ v ↔ b ∈ I ^ (k + 1) := by
    simpa only [pow_one] using pow_dvd_iff_of_affineBlowup_fraction ha ha₂ haReg (m := 1) h
  rw [hdvd hz, hdvd hw]
  by_contra! h
  exact AssociatedGraded.mul_notMem_pow_succ hx h.1 hy h.2 ((hdvd hmul).mp hzw)

/-- An equation of exact order `m` factors as `e ^ m * g` on the blowup chart, where
`e` is the exceptional parameter and `g` generates the kernel of restriction to the
complement of `e = 0` in the total transform. -/
theorem exists_ker_away_quotient_eq_span_affineBlowup [NoZeroDivisors I.AssociatedGraded]
    (ha : a ∈ I) (ha₂ : a ∉ I ^ 2) (haReg : IsLeftRegular a)
    {m : ℕ} {f : R} (hf : f ∈ I ^ m) (hf' : f ∉ I ^ (m + 1)) :
    ∃ g : B, algebraMap R B f = e ^ m * g ∧
      let q := Ideal.Quotient.mk (span {algebraMap R B f})
      RingHom.ker ((algebraMap _ (Localization.Away (q e))).comp q) = span {g} := by
  have hdvd : e ^ m ∣ algebraMap R B f := by
    simpa using (pow_dvd_iff_of_affineBlowup_fraction (S := S) ha ha₂ haReg
      (m := m) (n := 0) (by simp : e ^ 0 * algebraMap R B f = algebraMap R B f)).mpr
        (by simpa only [Nat.zero_add] using hf)
  obtain ⟨g, hg⟩ := hdvd
  have hg' : ¬e ∣ g := by
    simpa using mt (pow_dvd_iff_of_affineBlowup_fraction ha ha₂ haReg
      (m := 1) hg.symm).mp hf'
  have hp := prime_algebraMap_affineBlowup (S := S) ha ha₂ haReg
  have hcancel {n : ℕ} {x : B} (h : g ∣ e ^ n * x) : g ∣ x := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      obtain ⟨y, hy⟩ := h
      rw [pow_succ', mul_assoc] at hy
      obtain ⟨w, rfl⟩ := (hp.dvd_mul.mp (hy ▸ dvd_mul_right e _)).resolve_left hg'
      have hcancel : e * (e ^ n * x) = e * (g * w) := by rw [hy, mul_left_comm]
      exact ih ⟨w, isRegular_algebraMap_affineBlowup.left hcancel⟩
  refine ⟨g, hg, ?_⟩
  let q := Ideal.Quotient.mk (span {algebraMap R B f})
  ext x
  simp only [RingHom.mem_ker, RingHom.comp_apply, mem_span_singleton]
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers (q e))]
  constructor
  · rintro ⟨⟨_, n, rfl⟩, hn⟩
    -- The denominator multiplies the class of `x` to zero in the total transform.
    change q e ^ n * q x = 0 at hn
    rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton, hg] at hn
    exact hcancel (dvd_trans (dvd_mul_left g _) hn)
  · rintro ⟨y, rfl⟩
    refine ⟨⟨_, m, rfl⟩, ?_⟩
    -- Multiplying by the exceptional power puts the representative in the total transform ideal.
    change q e ^ m * q (g * y) = 0
    rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton, hg, ← mul_assoc]
    exact dvd_mul_right _ _

/-- On a blowup chart of an order-one nonzerodivisor, the total-transform ideal of an equation
of order `m` is the product of the strict-transform ideal and the `m`th exceptional power. -/
theorem map_span_singleton_eq_pow_mul_ker_away_quotient_affineBlowup
    [NoZeroDivisors I.AssociatedGraded]
    (ha : a ∈ I) (ha₂ : a ∉ I ^ 2) (haReg : IsLeftRegular a)
    {m : ℕ} {f : R} (hf : f ∈ I ^ m) (hf' : f ∉ I ^ (m + 1)) :
    let q := Ideal.Quotient.mk (span {algebraMap R B f})
    (span {f}).map (algebraMap R B) = (I.map (algebraMap R B)) ^ m *
      RingHom.ker ((algebraMap _ (Localization.Away (q e))).comp q) := by
  obtain ⟨g, hg, hker⟩ := exists_ker_away_quotient_eq_span_affineBlowup (S := S)
    ha ha₂ haReg hf hf'
  simp only [map_span, Set.image_singleton]
  conv_lhs => rw [hg]
  rw [hker, map_algebraMap_affineBlowup ha, span_singleton_pow,
    span_singleton_mul_span_singleton]

end Ideal
