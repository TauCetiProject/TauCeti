/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.GaussNorm.PowMul
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Bounded ramified Witt vectors

Let `f` be a nonarchimedean ring seminorm on an algebra `A` over a local ring `O` with finite
residue field of cardinality `q` and maximal ideal `(π)`, and suppose that `π = 0` in `A`. A
ramified Witt vector `x` over `A` is *bounded* if there is `M` with `f(xₙ) ≤ M ^ (qⁿ)` for all `n`.
If `A` is perfect, `f` is power-multiplicative and `x = ∑ₙ πⁿ [aₙ]`, this says that the digits `aₙ`
are bounded.

Bounded vectors form an `O`-subalgebra, and all their Gauss norms `|x|_ρ = supₙ cⁿ f(xₙ) ^ (ρ / qⁿ)`
for `0 < c ≤ 1` and `ρ > 0` are finite.

Suppose that `A⁺ ⊆ A` is a subalgebra with `{f < 1} ⊆ A⁺ ⊆ {f ≤ 1}` and that `ϖ ∈ A⁺` is a unit
of `A` with `f(ϖ) < 1`; for instance, `(A, A⁺)` is a perfectoid Tate pair with pseudouniformizer
`ϖ`. Then the bounded vectors are the localization `W(A⁺)[1 / [ϖ]]`
(`TauCeti.RamifiedWittVector.isLocalizationAway_boundedSubalgebra`). In particular this
localization depends neither on `A⁺` nor on `ϖ`.

## Main definitions

* `TauCeti.RamifiedWittVector.boundedSubalgebra`: the bounded ramified Witt vectors.
* `TauCeti.RamifiedWittVector.boundedTeichmuller`: the Teichmüller representatives, as a
  multiplicative map to the bounded vectors.
* `TauCeti.RamifiedWittVector.boundedSeminormIcc`: the maximum of the Gauss norms for the endpoints
  of `[r, s]`, as a ring seminorm on the bounded vectors.
* `TauCeti.RamifiedWittVector.mapBounded`: the map from the ramified Witt vectors over a subalgebra
  of `{f ≤ 1}` to the bounded vectors.

## Main results

* `TauCeti.RamifiedWittVector.mem_boundedSubalgebra_iff`: boundedness in terms of coordinates.
* `TauCeti.RamifiedWittVector.isPowMul_boundedSeminormIcc`: the maximum of two Gauss norms is
  power-multiplicative on bounded vectors.
* `TauCeti.RamifiedWittVector.isLocalizationAway_boundedSubalgebra`: the bounded vectors are
  `W(A⁺)[1 / [ϖ]]`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), Chapter 1, for the ring of bounded vectors over a perfect field.
* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  §5.1.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type*}

local notation "q" => Nat.card (ResidueField O)
local notation "W" => RamifiedWittVector π

/-! ### Comparison with the terms for `c = 1` and `ρ = 1` -/

section Terms

variable {f : A → ℝ} {c ρ : ℝ} {x : RamifiedWittVector π A}

/-- The terms of a Gauss norm in terms of those for `c = 1` and `ρ = 1`. -/
theorem gaussTerm_eq_rpow_mul_pow (hf : ∀ a, 0 ≤ f a) (c ρ : ℝ) (x : W A) (n : ℕ) :
    gaussTerm f c ρ x n = gaussTerm f 1 1 x n ^ ρ * c ^ n := by
  rw [gaussTerm_def, gaussTerm_def, one_pow, mul_one, ← Real.rpow_mul (hf _), one_div_mul_eq_div]

/-- The terms of the Gauss norms of a bounded vector decay geometrically. -/
theorem HasGaussNorm.gaussTerm_le_rpow_mul_pow (h : HasGaussNorm f 1 1 x) (hf : ∀ a, 0 ≤ f a)
    (hc : 0 ≤ c) (hρ : 0 ≤ ρ) (n : ℕ) :
    gaussTerm f c ρ x n ≤ gaussNorm f 1 1 x ^ ρ * c ^ n := by
  rw [gaussTerm_eq_rpow_mul_pow hf]
  have := gaussTerm_nonneg hf zero_le_one x (ρ := 1) n
  gcongr
  exact h.gaussTerm_le n

end Terms

variable [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]

/-! ### The subalgebra of bounded vectors -/

section Subalgebra

variable {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c ρ r s : ℝ}
  {x : RamifiedWittVector π A} (hf : IsNonarchimedean f) (hO : ∀ a : O, f (algebraMap O A a) ≤ 1)
  (hπ : algebraMap O A π = 0)

/-- The `O`-subalgebra of *bounded* ramified Witt vectors: those `x` for which there is `M` with
`f(xₙ) ≤ M ^ (qⁿ)` for all `n` (`mem_boundedSubalgebra_iff`). It is the subalgebra of vectors of
finite Gauss norm for the value `1` of `π` and the exponent `1`. -/
def boundedSubalgebra : Subalgebra O (W A) :=
  gaussSubalgebra (f := f) hf hO hπ one_pos le_rfl one_pos

/-- Boundedness is finiteness of the Gauss norm for the value `1` of `π` and the exponent `1`. -/
theorem mem_boundedSubalgebra :
    x ∈ boundedSubalgebra (f := f) hf hO hπ ↔ HasGaussNorm f 1 1 x :=
  mem_gaussSubalgebra ..

/-- Boundedness in terms of coordinates. If `A` is perfect, `f` is power-multiplicative and
`x = ∑ₙ πⁿ [aₙ]`, so that `xₙ = aₙ ^ (qⁿ)`, the condition is that `f(aₙ) ≤ M` for all `n`. -/
theorem mem_boundedSubalgebra_iff :
    x ∈ boundedSubalgebra (f := f) hf hO hπ ↔ ∃ M, ∀ n, f (x.coeff n) ≤ M ^ q ^ n := by
  rw [mem_boundedSubalgebra, hasGaussNorm_iff]
  refine exists_congr fun M ↦ ?_
  by_cases hM : 0 ≤ M
  · simp [gaussTerm_le_iff one_pos one_pos hM]
  · refine iff_of_false (fun h ↦ hM ?_) fun h ↦ hM ?_
    · exact (gaussTerm_nonneg (apply_nonneg f) zero_le_one x 0).trans (h 0)
    · simpa using (apply_nonneg f _).trans (h 0)

/-- Bounded vectors have finite Gauss norms for all values of `π` and all exponents. -/
theorem hasGaussNorm_of_mem_boundedSubalgebra (h : x ∈ boundedSubalgebra (f := f) hf hO hπ)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hρ : 0 ≤ ρ) : HasGaussNorm f c ρ x := by
  rw [mem_boundedSubalgebra] at h
  exact .of_forall_le fun n ↦ (h.gaussTerm_le_rpow_mul_pow (apply_nonneg f) hc hρ n).trans <|
    mul_le_of_le_one_right (Real.rpow_nonneg (gaussNorm_nonneg (apply_nonneg f) x) ρ)
      (pow_le_one₀ hc hc1)

/-- Bounded vectors have finite Gauss norms for the endpoints of every interval `[r, s]`. -/
theorem boundedSubalgebra_le_gaussSubalgebraIcc (hc : 0 < c) (hc1 : c ≤ 1) (hr : 0 < r)
    (hs : 0 < s) : boundedSubalgebra (π := π) (f := f) hf hO hπ ≤
      gaussSubalgebraIcc hf hO hπ hc hc1 hr hs := fun _ hx ↦
  (mem_gaussSubalgebraIcc ..).2
    ⟨hasGaussNorm_of_mem_boundedSubalgebra hf hO hπ hx hc.le hc1 hr.le,
      hasGaussNorm_of_mem_boundedSubalgebra hf hO hπ hx hc.le hc1 hs.le⟩

/-- For power-multiplicative `f`, a vector is bounded if and only if its Frobenius is. -/
theorem frobenius_mem_boundedSubalgebra_iff (hpow : IsPowMul f) :
    frobenius x ∈ boundedSubalgebra (f := f) hf hO hπ ↔
      x ∈ boundedSubalgebra (f := f) hf hO hπ := by
  rw [mem_boundedSubalgebra, hasGaussNorm_frobenius_iff hpow hπ]
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 Nat.card_pos
  refine ⟨fun h ↦ (mem_boundedSubalgebra ..).2 <|
    .of_forall_le (M := gaussNorm f 1 (q * 1) x ^ (q : ℝ)⁻¹) fun n ↦ ?_,
    fun h ↦ hasGaussNorm_of_mem_boundedSubalgebra hf hO hπ h zero_le_one le_rfl (by positivity)⟩
  rw [Real.le_rpow_inv_iff_of_pos (gaussTerm_nonneg (apply_nonneg f) zero_le_one x n)
    (gaussNorm_nonneg (apply_nonneg f) x) hq]
  simpa [gaussTerm_eq_rpow_mul_pow (apply_nonneg f) 1 (q : ℝ)] using h.gaussTerm_le n

/-- The Teichmüller representatives, as a multiplicative map to the bounded vectors. -/
noncomputable def boundedTeichmuller : A →* boundedSubalgebra (π := π) (f := f) hf hO hπ :=
  (teichmuller (π := π)).codRestrict (boundedSubalgebra (f := f) hf hO hπ) fun a ↦
    (mem_boundedSubalgebra ..).2 (hasGaussNorm_teichmuller one_pos a)

@[simp]
theorem coe_boundedTeichmuller (a : A) :
    (boundedTeichmuller (π := π) (f := f) hf hO hπ a : W A) = teichmuller a :=
  (rfl)

/-- The maximum of the Gauss norms for the exponents `r` and `s`, as a ring seminorm on the bounded
ramified Witt vectors. For `r ≤ s` it is the largest of the Gauss norms for exponents in `[r, s]`
(`isGreatest_gaussSeminormIcc`). -/
noncomputable def boundedSeminormIcc (hc : 0 < c) (hc1 : c ≤ 1) (hr : 0 < r) (hs : 0 < s) :
    RingSeminorm (boundedSubalgebra (π := π) (f := f) hf hO hπ) :=
  (gaussSeminormIcc hf hO hπ hc hc1 hr hs).comp
    (Subalgebra.inclusion (boundedSubalgebra_le_gaussSubalgebraIcc hf hO hπ hc hc1 hr hs))

@[simp]
theorem boundedSeminormIcc_apply (hc : 0 < c) (hc1 : c ≤ 1) (hr : 0 < r) (hs : 0 < s)
    (x : boundedSubalgebra (π := π) (f := f) hf hO hπ) :
    boundedSeminormIcc hf hO hπ hc hc1 hr hs x =
      max (gaussNorm f c r (x : W A)) (gaussNorm f c s (x : W A)) := by
  simp [boundedSeminormIcc]

theorem isNonarchimedean_boundedSeminormIcc (hc : 0 < c) (hc1 : c ≤ 1) (hr : 0 < r) (hs : 0 < s) :
    IsNonarchimedean (boundedSeminormIcc (π := π) hf hO hπ hc hc1 hr hs) := fun x y ↦ by
  simpa [boundedSeminormIcc] using isNonarchimedean_gaussSeminormIcc hf hO hπ hc hc1 hr hs
    (Subalgebra.inclusion (boundedSubalgebra_le_gaussSubalgebraIcc hf hO hπ hc hc1 hr hs) x)
    (Subalgebra.inclusion (boundedSubalgebra_le_gaussSubalgebraIcc hf hO hπ hc hc1 hr hs) y)

/-- If `f` is a norm, so is the maximum of two Gauss norms on bounded vectors. -/
theorem boundedSeminormIcc_eq_zero_iff (hc : 0 < c) (hc1 : c ≤ 1) (hr : 0 < r) (hs : 0 < s)
    (hdef : ∀ a, f a = 0 → a = 0) (x : boundedSubalgebra (π := π) (f := f) hf hO hπ) :
    boundedSeminormIcc hf hO hπ hc hc1 hr hs x = 0 ↔ x = 0 := by
  rw [boundedSeminormIcc, RingSeminorm.comp_apply, gaussSeminormIcc_eq_zero_iff _ _ _ _ _ _ _ hdef,
    map_eq_zero_iff _ (Subalgebra.inclusion_injective _)]

/-- For power-multiplicative `f`, multiplication by `π` multiplies the seminorm for `[r, s]`
by `c`. -/
theorem boundedSeminormIcc_algebraMap_self_mul (hpow : IsPowMul f) (hc : 0 < c) (hc1 : c ≤ 1)
    (hr : 0 < r) (hs : 0 < s) (x : boundedSubalgebra (π := π) (f := f) hf hO hπ) :
    boundedSeminormIcc hf hO hπ hc hc1 hr hs (algebraMap O _ π * x) =
      c * boundedSeminormIcc hf hO hπ hc hc1 hr hs x := by
  simp [gaussNorm_algebraMap_self_mul hpow hπ hc.le, hr, hs, mul_max_of_nonneg _ _ hc.le]

/-- **The seminorm for `[r, s]` is power-multiplicative on bounded vectors** if `f` is
power-multiplicative. -/
theorem isPowMul_boundedSeminormIcc {f : RingSeminorm A} (hpow : IsPowMul f) (hc : 0 < c)
    (hc1 : c ≤ 1) (hr : 0 < r) (hs : 0 < s) :
    IsPowMul (boundedSeminormIcc (π := π) (isNonarchimedean_of_isPowMul (π := π) hpow hπ)
      (apply_algebraMap_le_one_of_isPowMul (π := π) hpow hπ) hπ hc hc1 hr hs) := fun x n hn ↦ by
  simpa [boundedSeminormIcc] using isPowMul_gaussSeminormIcc hpow hπ hc hc1 hr hs
    (Subalgebra.inclusion (boundedSubalgebra_le_gaussSubalgebraIcc _ _ hπ hc hc1 hr hs) x) hn

end Subalgebra

/-! ### Bounded vectors as a localization -/

section Localization

variable {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F}
  (hf : IsNonarchimedean f) (hO : ∀ a : O, f (algebraMap O A a) ≤ 1) (hπ : algebraMap O A π = 0)
  {B : Subalgebra O A} (hB : ∀ a ∈ B, f a ≤ 1)

/-- For a subalgebra `B ⊆ A` on which `f ≤ 1`, for instance the ring of integral elements of a
perfectoid Tate pair, ramified Witt vectors over `B` are bounded as ramified Witt vectors
over `A`. -/
noncomputable def mapBounded : W B →ₐ[O] boundedSubalgebra (π := π) (f := f) hf hO hπ :=
  (map B.val).codRestrict _ fun _ ↦ (mem_boundedSubalgebra ..).2 <|
    (hasGaussNorm_map_iff _).2 <| hasGaussNorm_of_forall_le_one (fun _ ↦ apply_nonneg f _)
      (fun b : B ↦ hB b b.property) zero_le_one le_rfl zero_le_one _

@[simp]
theorem coe_mapBounded (x : W B) :
    (mapBounded (π := π) (f := f) hf hO hπ hB x : W A) = map B.val x :=
  (rfl)

theorem mapBounded_injective :
    Function.Injective (mapBounded (π := π) (f := f) hf hO hπ hB) := fun x y h ↦ by
  ext n
  simpa using congrArg (fun z : boundedSubalgebra (f := f) hf hO hπ ↦ (z : W A).coeff n) h

@[simp]
theorem mapBounded_teichmuller (b : B) :
    mapBounded (π := π) (f := f) hf hO hπ hB (teichmuller b) =
      boundedTeichmuller hf hO hπ (b : A) :=
  Subtype.ext (by simp)

/-- **The bounded ramified Witt vectors over `A` are `W(A⁺)[1 / [ϖ]]`**, for a subalgebra `A⁺` of
`A` with `{f < 1} ⊆ A⁺ ⊆ {f ≤ 1}` and an element `ϖ ∈ A⁺` which is a unit of `A` with `f(ϖ) < 1`,
for instance the ring of integral elements and a pseudouniformizer of a perfectoid Tate pair. -/
theorem isLocalizationAway_boundedSubalgebra (hB' : ∀ a, f a < 1 → a ∈ B) {ϖ : B}
    (hϖ : IsUnit (ϖ : A)) (hϖ1 : f (ϖ : A) < 1) :
    letI := (mapBounded (π := π) (f := f) hf hO hπ hB).toRingHom.toAlgebra
    IsLocalization.Away (teichmuller ϖ : W B) (boundedSubalgebra (π := π) (f := f) hf hO hπ) := by
  let := (mapBounded (π := π) (f := f) hf hO hπ hB).toRingHom.toAlgebra
  have hmap (x : W B) : algebraMap (W B) (boundedSubalgebra (π := π) (f := f) hf hO hπ) x =
      mapBounded hf hO hπ hB x := by
    rw [RingHom.algebraMap_toAlgebra]
    simp
  refine IsLocalization.Away.mk _ ?_ (fun x ↦ ?_) fun x y h ↦
    ⟨0, by rw [mapBounded_injective hf hO hπ hB h]⟩
  · rw [hmap, mapBounded_teichmuller]
    exact hϖ.map _
  · obtain ⟨M, hM⟩ := (mem_boundedSubalgebra_iff ..).1 x.property
    have h1 : f 1 ≤ 1 := by simpa using hO 1
    have hM0 : 0 ≤ M := by simpa using (apply_nonneg f _).trans (hM 0)
    -- choose `k` with `f(ϖ) ^ k M < 1`; then all coordinates of `[ϖ] ^ k x` lie in `A⁺`
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (by positivity : 0 < M + 1)) hϖ1
    have hlt : f (ϖ : A) ^ k * M < 1 := by
      rw [← one_div, lt_div_iff₀ (by positivity)] at hk
      exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans_lt hk
    have hcoeff (n : ℕ) : f (((ϖ : A) ^ k) ^ q ^ n * (x : W A).coeff n) < 1 := by
      calc _ ≤ (f (ϖ : A) ^ k) ^ q ^ n * M ^ q ^ n := by
            grw [map_mul_le_mul, map_pow_le_pow' h1, map_pow_le_pow' h1, hM n]
        _ < 1 := by
            rw [← mul_pow]
            exact pow_lt_one₀ (by positivity) hlt (pow_ne_zero n Nat.card_pos.ne')
    refine ⟨k, mk fun n ↦ ⟨_, hB' _ (hcoeff n)⟩, Subtype.ext ?_⟩
    ext n
    simp [hmap, ← map_pow, mul_comm (x : W A), coeff_teichmuller_mul]

end Localization

end TauCeti.RamifiedWittVector
