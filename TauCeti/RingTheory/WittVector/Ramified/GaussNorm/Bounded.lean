/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.GaussNorm.PowMul
public import Mathlib.RingTheory.Localization.Away.Basic

import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.RingTheory.Localization.Defs

/-!
# Bounded ramified Witt vectors

Let `f` be a nonarchimedean ring seminorm on an algebra `A` over a local ring `O` with finite
residue field of cardinality `q` and maximal ideal `(π)`, and suppose that `π = 0` in `A`. A
ramified Witt vector `x` over `A` is *bounded* if there is `M` with `f(xₙ) ≤ M ^ (qⁿ)` for all `n`.
If `A` is perfect, `f` is power-multiplicative and `x = ∑ₙ πⁿ [aₙ]`, this says that the digits `aₙ`
are bounded.

Bounded vectors form an `O`-subalgebra, and all their Gauss norms `|x|_ρ = supₙ cⁿ f(xₙ) ^ (ρ / qⁿ)`
for `0 < c ≤ 1` and `ρ > 0` are finite.

Suppose that `A⁺ ⊆ A` is a subalgebra with `{f < δ} ⊆ A⁺ ⊆ {f ≤ 1}` for some `δ > 0`, and that
`ϖ ∈ A⁺` is a unit of `A` with `f(ϖ) < 1`; for instance, `(A, A⁺)` is a perfectoid Tate pair with
pseudouniformizer `ϖ`. Then the bounded vectors are the localization `W(A⁺)[1 / [ϖ]]`
(`TauCeti.RamifiedWittVector.isLocalizationAway_boundedSubalgebra`). In particular this
localization depends neither on `A⁺` nor on `ϖ`.

## Main definitions

* `TauCeti.RamifiedWittVector.boundedSubalgebra`: the bounded ramified Witt vectors.
* `TauCeti.RamifiedWittVector.boundedTeichmuller`: the Teichmüller representatives, as a
  multiplicative map to the bounded vectors.
* `TauCeti.RamifiedWittVector.boundedSeminormIcc`: the maximum of the Gauss norms for the endpoints
  of `[r, s]`, as a ring seminorm on the bounded vectors.
* `TauCeti.RamifiedWittVector.mapBounded`: the map from the ramified Witt vectors over an algebra
  `R` whose image in `A` lies in `{f ≤ 1}` to the bounded vectors.
* `TauCeti.RamifiedWittVector.boundedFrobenius`, `TauCeti.RamifiedWittVector.boundedVerschiebung`:
  the Frobenius and the Verschiebung on bounded vectors.
* `TauCeti.RamifiedWittVector.boundedMap`: functoriality in the coefficient algebra.

## Main results

* `TauCeti.RamifiedWittVector.mem_boundedSubalgebra_iff_exists`: boundedness in terms of
  coordinates.
* `TauCeti.RamifiedWittVector.isPowMul_boundedSeminormIcc`: the maximum of two Gauss norms is
  power-multiplicative on bounded vectors.
* `TauCeti.RamifiedWittVector.exists_add_eq_forall_gaussNorm_le`: every bounded vector is the sum of
  one that is controlled at smaller exponents and one that is controlled at larger exponents, for
  every threshold `δ > 0` between the coordinates of the two parts.
* `TauCeti.RamifiedWittVector.exists_sum_boundedVerschiebung_pow_add_eq`: every bounded vector is a
  finite sum of terms `V ^ i [x_i]` and of a bounded vector of small Gauss norms.
* `TauCeti.RamifiedWittVector.HasGaussNorm.exists_forall_gaussNorm_sub_lt`: a vector with finite
  Gauss norm for the exponent `σ` is approximated by bounded vectors for all exponents `ρ` with
  `0 < ρ ≤ s` at once, if `s < σ`.
* `TauCeti.RamifiedWittVector.boundedFrobenius_bijective`: the Frobenius is bijective if `A` is
  perfect and `f` is power-multiplicative.
* `TauCeti.RamifiedWittVector.boundedFrobenius_boundedVerschiebung`: `F (V x) = π x`. So the image
  of the Frobenius contains all multiples of `π`, for every `A`.
* `TauCeti.RamifiedWittVector.exists_boundedTeichmuller_pow_mul_eq_mapBounded`: multiplication by a
  power of `[ϖ]` makes a bounded vector integral if `f(ϖ) < 1`.
* `TauCeti.RamifiedWittVector.exists_boundedTeichmuller_pow_mul_boundedVerschiebung_pow_eq`: for
  `A = R[1/ϖ]`, some product `[ϖ] ^ k V ^ n [a]` is `V ^ n [b]` with `b ∈ R`, without a hypothesis
  on `f(ϖ)`.
* `TauCeti.RamifiedWittVector.isLocalizationAway_boundedSubalgebra`: the bounded vectors are
  `W(A⁺)[1 / [ϖ]]`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), Chapter 1, for the ring of bounded vectors over a perfect field.
* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  §5.1, and Lemma 5.2.9 for the splitting by the size of the coordinates.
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

/-- The `n`-th term of the Gauss norm of a bounded vector for the exponent `ρ` is at most
`|x| ^ ρ cⁿ`, where `|x|` is the Gauss norm for `c = 1` and `ρ = 1`. In particular, the terms decay
geometrically if `c < 1`. -/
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
`f(xₙ) ≤ M ^ (qⁿ)` for all `n` (`mem_boundedSubalgebra_iff_exists`). It is the subalgebra of
vectors of finite Gauss norm for the value `1` of `π` and the exponent `1`. -/
def boundedSubalgebra : Subalgebra O (W A) :=
  gaussSubalgebra (f := f) hf hO hπ one_pos le_rfl one_pos

/-- Boundedness is finiteness of the Gauss norm for the value `1` of `π` and the exponent `1`. -/
theorem mem_boundedSubalgebra :
    x ∈ boundedSubalgebra (f := f) hf hO hπ ↔ HasGaussNorm f 1 1 x :=
  mem_gaussSubalgebra ..

/-- Boundedness in terms of coordinates. If `A` is perfect, `f` is power-multiplicative and
`x = ∑ₙ πⁿ [aₙ]`, so that `xₙ = aₙ ^ (qⁿ)`, the condition is that `f(aₙ) ≤ M` for all `n`. -/
theorem mem_boundedSubalgebra_iff_exists :
    x ∈ boundedSubalgebra (f := f) hf hO hπ ↔ ∃ M, ∀ n, f (x.coeff n) ≤ M ^ q ^ n := by
  rw [mem_boundedSubalgebra, hasGaussNorm_iff]
  refine exists_congr fun M ↦ ?_
  by_cases hM : 0 ≤ M
  · simp [gaussTerm_le_iff one_pos one_pos hM]
  · refine iff_of_false (fun h ↦ hM ?_) fun h ↦ hM ?_
    · exact (gaussTerm_nonneg (apply_nonneg f) zero_le_one x 0).trans (h 0)
    · simpa using (apply_nonneg f _).trans (h 0)

/-- Bounded vectors have finite Gauss norms for all values `0 ≤ c ≤ 1` of `π` and all exponents
`ρ ≥ 0`. -/
theorem hasGaussNorm_of_mem_boundedSubalgebra (h : x ∈ boundedSubalgebra (f := f) hf hO hπ)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hρ : 0 ≤ ρ) : HasGaussNorm f c ρ x := by
  rw [mem_boundedSubalgebra] at h
  exact .of_forall_le fun n ↦ (h.gaussTerm_le_rpow_mul_pow (apply_nonneg f) hc hρ n).trans <|
    mul_le_of_le_one_right (Real.rpow_nonneg (gaussNorm_nonneg (apply_nonneg f) x) ρ)
      (pow_le_one₀ hc hc1)

/-- Bounded vectors have a finite Gauss norm for every exponent `ρ > 0`. -/
theorem boundedSubalgebra_le_gaussSubalgebra (hc : 0 < c) (hc1 : c ≤ 1) (hρ : 0 < ρ) :
    boundedSubalgebra (π := π) (f := f) hf hO hπ ≤ gaussSubalgebra hf hO hπ hc hc1 hρ :=
  fun _ hx ↦ (mem_gaussSubalgebra ..).2 <|
    hasGaussNorm_of_mem_boundedSubalgebra hf hO hπ hx hc.le hc1 hρ.le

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
theorem isPowMul_boundedSeminormIcc (hpow : IsPowMul f) (hc : 0 < c) (hc1 : c ≤ 1)
    (hr : 0 < r) (hs : 0 < s) :
    IsPowMul (boundedSeminormIcc (π := π)
      (hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
      (hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
      hπ hc hc1 hr hs) := fun x n hn ↦ by
  simpa [boundedSeminormIcc] using isPowMul_gaussSeminormIcc hpow hπ hc hc1 hr hs
    (Subalgebra.inclusion (boundedSubalgebra_le_gaussSubalgebraIcc _ _ hπ hc hc1 hr hs) x) hn

/-- **Splitting a bounded vector into parts for smaller and larger exponents.** Let `δ > 0`. Every
bounded `x` is a sum `u + v` of bounded vectors with `|u|_ρ ≤ δ ^ (ρ - σ) |x|_σ` and
`|v|_σ ≤ δ ^ (σ - ρ) |x|_ρ` for all exponents `0 < ρ ≤ σ`. -/
theorem exists_add_eq_forall_gaussNorm_le {δ : ℝ} (hδ : 0 < δ)
    (x : boundedSubalgebra (π := π) (f := f) hf hO hπ) :
    ∃ u v : boundedSubalgebra (π := π) (f := f) hf hO hπ, u + v = x ∧
      ∀ {c ρ σ : ℝ}, 0 ≤ c → c ≤ 1 → 0 < ρ → ρ ≤ σ →
        gaussNorm f c ρ (u : W A) ≤ δ ^ (ρ - σ) * gaussNorm f c σ (x : W A) ∧
          gaussNorm f c σ (v : W A) ≤ δ ^ (σ - ρ) * gaussNorm f c ρ (x : W A) := by
  obtain ⟨u, v, huv, h⟩ :=
    exists_add_eq_forall_gaussTerm_le (apply_nonneg f) (map_zero f) hδ (x : W A)
  have hx := (mem_boundedSubalgebra ..).1 x.property
  have h1 := h zero_le_one one_pos le_rfl
  simp only [sub_self, Real.rpow_zero, one_mul] at h1
  have hu := HasGaussNorm.of_forall_le fun n ↦ (h1 n).1.trans (hx.gaussTerm_le n)
  have hv := HasGaussNorm.of_forall_le fun n ↦ (h1 n).2.trans (hx.gaussTerm_le n)
  refine ⟨⟨u, (mem_boundedSubalgebra ..).2 hu⟩, ⟨v, (mem_boundedSubalgebra ..).2 hv⟩,
    Subtype.ext huv, fun {c ρ σ} hc hc1 hρ hρσ ↦ ?_⟩
  have hx' {τ : ℝ} (hτ : 0 < τ) :=
    (hasGaussNorm_of_mem_boundedSubalgebra hf hO hπ x.property hc hc1 hτ.le).gaussTerm_le
  constructor <;> refine gaussNorm_le fun n ↦ ?_
  · refine (h hc hρ hρσ n).1.trans ?_
    gcongr
    exact hx' (hρ.trans_le hρσ) n
  · refine (h hc hρ hρσ n).2.trans ?_
    gcongr
    exact hx' hρ n

/-! ### Frobenius and Verschiebung on bounded vectors -/

/-- The Frobenius of ramified Witt vectors preserves bounded vectors. -/
noncomputable def boundedFrobenius :
    boundedSubalgebra (π := π) (f := f) hf hO hπ →ₐ[O]
      boundedSubalgebra (π := π) (f := f) hf hO hπ :=
  (frobenius.comp (Subalgebra.val _)).codRestrict _ fun x ↦ (mem_boundedSubalgebra ..).2 <|
    (hasGaussNorm_of_mem_boundedSubalgebra hf hO hπ x.property zero_le_one le_rfl
      (by positivity)).frobenius hπ zero_le_one zero_le_one

@[simp]
theorem coe_boundedFrobenius (x : boundedSubalgebra (π := π) (f := f) hf hO hπ) :
    (boundedFrobenius hf hO hπ x : W A) = frobenius (x : W A) :=
  (rfl)

/-- The Frobenius of a Teichmüller representative is `F [a] = [a ^ q]`. -/
@[simp]
theorem boundedFrobenius_boundedTeichmuller (a : A) :
    boundedFrobenius (π := π) (f := f) hf hO hπ (boundedTeichmuller hf hO hπ a) =
      boundedTeichmuller hf hO hπ (a ^ q) :=
  Subtype.ext (by simp)

/-- The Verschiebung of ramified Witt vectors preserves bounded vectors. -/
noncomputable def boundedVerschiebung :
    boundedSubalgebra (π := π) (f := f) hf hO hπ →ₗ[O]
      boundedSubalgebra (π := π) (f := f) hf hO hπ where
  toFun x := ⟨verschiebung x, (mem_boundedSubalgebra ..).2 <| .verschiebung zero_le_one <|
    hasGaussNorm_of_mem_boundedSubalgebra hf hO hπ x.property zero_le_one le_rfl (by positivity)⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' a x := Subtype.ext (by simp)

@[simp]
theorem coe_boundedVerschiebung (x : boundedSubalgebra (π := π) (f := f) hf hO hπ) :
    (boundedVerschiebung hf hO hπ x : W A) = verschiebung (x : W A) :=
  (rfl)

/-- The iterated Verschiebung on bounded vectors is that on ramified Witt vectors. -/
@[simp]
theorem coe_boundedVerschiebung_pow (n : ℕ)
    (x : boundedSubalgebra (π := π) (f := f) hf hO hπ) :
    ((boundedVerschiebung hf hO hπ ^ n) x : W A) = (verschiebung ^ n) (x : W A) := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ', ih]

/-- The projection formula for Teichmüller representatives, on bounded vectors. -/
theorem boundedTeichmuller_mul_boundedVerschiebung_pow (a : A) (n : ℕ)
    (x : boundedSubalgebra (π := π) (f := f) hf hO hπ) :
    boundedTeichmuller hf hO hπ a * (boundedVerschiebung hf hO hπ ^ n) x =
      (boundedVerschiebung hf hO hπ ^ n) (boundedTeichmuller hf hO hπ (a ^ q ^ n) * x) :=
  Subtype.ext (by simp [teichmuller_mul_verschiebung_pow])

/-- A factor `a ^ (qⁿ k)` comes out of `V ^ n [a ^ (qⁿ k) b]` as `[a] ^ k`, on bounded vectors. -/
theorem boundedVerschiebung_pow_boundedTeichmuller_pow_mul (n k : ℕ) (a b : A) :
    (boundedVerschiebung hf hO hπ ^ n) (boundedTeichmuller hf hO hπ (a ^ (q ^ n * k) * b)) =
      boundedTeichmuller hf hO hπ a ^ k *
        (boundedVerschiebung hf hO hπ ^ n) (boundedTeichmuller hf hO hπ b) := by
  rw [← map_pow, boundedTeichmuller_mul_boundedVerschiebung_pow, ← map_mul, ← pow_mul,
    mul_comm k]

/-- The powers of `V ^ n x` are `(V ^ n x) ^ (k + 1) = π ^ (n k) V ^ n (x ^ (k + 1))`, on bounded
vectors. -/
theorem boundedVerschiebung_pow_pow_succ (n k : ℕ)
    (x : boundedSubalgebra (π := π) (f := f) hf hO hπ) :
    ((boundedVerschiebung hf hO hπ ^ n) x) ^ (k + 1) =
      algebraMap O _ π ^ (n * k) * (boundedVerschiebung hf hO hπ ^ n) (x ^ (k + 1)) :=
  Subtype.ext (by simp [verschiebung_pow_pow_succ])

/-- **The expansion of a bounded vector with remainder.** A bounded vector `x` is the sum of the
`V ^ i [x_i]` for `i < n` and of a bounded vector `y`, which is small for large `n`: its Gauss norms
are at most `c ^ n` times those of `x` for the value `1` of `π`. -/
theorem exists_sum_boundedVerschiebung_pow_add_eq
    (x : boundedSubalgebra (π := π) (f := f) hf hO hπ) (n : ℕ) :
    ∃ y : boundedSubalgebra (π := π) (f := f) hf hO hπ,
      ∑ i ∈ Finset.range n, (boundedVerschiebung hf hO hπ ^ i)
        (boundedTeichmuller hf hO hπ ((x : W A).coeff i)) + y = x ∧
      ∀ {c ρ : ℝ}, 0 ≤ c → c ≤ 1 → 0 < ρ →
        gaussNorm f c ρ (y : W A) ≤ c ^ n * gaussNorm f 1 ρ (x : W A) := by
  refine ⟨x - ∑ i ∈ Finset.range n, (boundedVerschiebung hf hO hπ ^ i)
    (boundedTeichmuller hf hO hπ ((x : W A).coeff i)), add_sub_cancel _ _,
    fun {c ρ} hc hc1 hρ ↦ gaussNorm_le fun i ↦ ?_⟩
  have hx := (hasGaussNorm_of_mem_boundedSubalgebra hf hO hπ x.property zero_le_one le_rfl
    hρ.le).gaussTerm_le
  have hy := gaussTerm_sub_sum_verschiebung_pow_teichmuller (f := f) (c := c) hρ.ne' (x : W A) n i
  simp only [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum,
    coe_boundedVerschiebung_pow, coe_boundedTeichmuller, hy]
  split_ifs with hi
  · exact mul_nonneg (pow_nonneg hc n) (gaussNorm_nonneg (apply_nonneg f) _)
  · have h := hx i
    rw [gaussTerm_def, one_pow, mul_one] at h
    rw [gaussTerm_def]
    exact (mul_le_mul h (pow_le_pow_of_le_one hc hc1 (not_lt.1 hi)) (pow_nonneg hc _)
      (gaussNorm_nonneg (apply_nonneg f) _)).trans_eq (mul_comm _ _)

/-- **Bounded vectors are dense below a finite exponent.** If `|x|_σ` is finite and `s < σ`, there
are bounded vectors `w` such that `|x - w|_ρ` is as small as desired for all exponents
`ρ ∈ (0, s]` at once. -/
theorem HasGaussNorm.exists_forall_gaussNorm_sub_lt {x : W A} {s σ : ℝ} (hx : HasGaussNorm f c σ x)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hsσ : s < σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : boundedSubalgebra (π := π) (f := f) hf hO hπ, ∀ ρ : ℝ, 0 < ρ → ρ ≤ s →
      gaussNorm f c ρ (x - (w : W A)) < ε := by
  rcases lt_or_ge s 0 with hs | hs
  · exact ⟨0, fun ρ hρ hρs ↦ ((hρ.trans_le hρs).trans hs).false.elim⟩
  have hσ := hs.trans_lt hsσ
  rcases hc1.eq_or_lt with rfl | hc1
  · -- For `c = 1`, the vector `x` itself is bounded.
    refine ⟨⟨x, (mem_boundedSubalgebra_iff_exists ..).2 ⟨gaussNorm f 1 σ x ^ σ⁻¹, fun n ↦ ?_⟩⟩,
      fun ρ hρ _ ↦ by simpa [gaussNorm_zero hρ] using hε⟩
    simpa using (gaussTerm_le_iff one_pos hσ (gaussNorm_nonneg (apply_nonneg f) x) x n).1
      (hx.gaussTerm_le n)
  set M := max (gaussNorm f c σ x) 1
  have hM : 1 ≤ M := le_max_right _ _
  have hd : c ^ (1 - s / σ) < 1 := Real.rpow_lt_one hc hc1 (sub_pos.2 ((div_lt_one hσ).2 hsσ))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos (div_pos hε (zero_lt_one.trans_le hM))) hd
  refine ⟨∑ i ∈ Finset.range n, (boundedVerschiebung hf hO hπ ^ i)
    (boundedTeichmuller hf hO hπ (x.coeff i)), fun ρ hρ hρs ↦
      (gaussNorm_le fun k ↦ ?_).trans_lt (half_lt_self hε)⟩
  simp only [AddSubmonoidClass.coe_finsetSum, coe_boundedVerschiebung_pow, coe_boundedTeichmuller]
  rw [gaussTerm_sub_sum_verschiebung_pow_teichmuller hρ.ne']
  split_ifs with hk
  · exact (half_pos hε).le
  have ht : ρ / σ ∈ Set.Icc 0 1 := ⟨by positivity, (div_le_one hσ).2 (hρs.trans hsσ.le)⟩
  calc gaussTerm f c ρ x k
      = gaussTerm f c (ρ / σ * σ) x k := by rw [div_mul_cancel₀ _ hσ.ne']
    _ ≤ gaussNorm f c σ x ^ (ρ / σ) * (c ^ (1 - ρ / σ)) ^ k :=
        hx.gaussTerm_le_rpow_mul_rpow_pow (apply_nonneg f) hc hσ.le ht k
    _ ≤ M * (c ^ (1 - s / σ)) ^ n := by
        gcongr ?_ * ?_
        · exact (Real.rpow_le_rpow (gaussNorm_nonneg (apply_nonneg f) x) (le_max_left _ _)
            ht.1).trans (Real.rpow_le_self_of_one_le hM ht.2)
        · have h1 : c ^ (1 - ρ / σ) ≤ c ^ (1 - s / σ) :=
            Real.rpow_le_rpow_of_exponent_ge' hc hc1.le
              (sub_nonneg.2 ((div_le_one hσ).2 hsσ.le)) (by gcongr)
          exact (pow_le_pow_left₀ (Real.rpow_nonneg hc _) h1 k).trans
            (pow_le_pow_of_le_one (Real.rpow_nonneg hc _) hd.le (not_lt.1 hk))
    _ ≤ M * (ε / M / 2) := by gcongr
    _ = ε / 2 := by field_simp

/-- The Frobenius after the Verschiebung is multiplication by `π`. So the Frobenius is surjective on
bounded vectors after inverting `π`. -/
@[simp]
theorem boundedFrobenius_boundedVerschiebung
    (x : boundedSubalgebra (π := π) (f := f) hf hO hπ) :
    boundedFrobenius hf hO hπ (boundedVerschiebung hf hO hπ x) = algebraMap O _ π * x :=
  Subtype.ext (by simp)

/-- The Verschiebung after the Frobenius is multiplication by `π`. -/
@[simp]
theorem boundedVerschiebung_boundedFrobenius
    (x : boundedSubalgebra (π := π) (f := f) hf hO hπ) :
    boundedVerschiebung hf hO hπ (boundedFrobenius hf hO hπ x) = algebraMap O _ π * x :=
  Subtype.ext (by simp [verschiebung_frobenius hπ])

/-- If `A` is perfect and `f` is power-multiplicative, the Frobenius is bijective on bounded
vectors. -/
theorem boundedFrobenius_bijective [PerfectRing A q] (hpow : IsPowMul f) :
    Function.Bijective (boundedFrobenius (π := π) (f := f) hf hO hπ) := by
  convert ((Equiv.ofBijective _ (frobenius_bijective hπ)).bijOn fun _ ↦
    frobenius_mem_boundedSubalgebra_iff hf hO hπ hpow).bijective using 1
  exact funext fun x ↦ Subtype.ext <| by
    rw [coe_boundedFrobenius, Set.MapsTo.val_restrict_apply, Equiv.ofBijective_apply]

end Subalgebra

/-! ### Functoriality in the coefficient algebra -/

section Map

variable {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F}
  (hf : IsNonarchimedean f) (hO : ∀ a : O, f (algebraMap O A a) ≤ 1) (hπ : algebraMap O A π = 0)
  {A' : Type*} [CommRing A'] [Algebra O A'] {F' : Type*} [FunLike F' A' ℝ]
  [RingSeminormClass F' A' ℝ] {f' : F'} (hf' : IsNonarchimedean f')
  (hO' : ∀ a : O, f' (algebraMap O A' a) ≤ 1) (hπ' : algebraMap O A' π = 0)
  (g : A →ₐ[O] A') (hg : ∀ a, f' (g a) ≤ f a)

/-- A contractive map `A → A'` of coefficient algebras induces a map of bounded vectors. -/
noncomputable def boundedMap : boundedSubalgebra (π := π) (f := f) hf hO hπ →ₐ[O]
    boundedSubalgebra (π := π) (f := f') hf' hO' hπ' :=
  ((map g).comp (Subalgebra.val _)).codRestrict _ fun x ↦ (mem_boundedSubalgebra ..).2 <|
    (hasGaussNorm_map_iff _).2 <| ((mem_boundedSubalgebra ..).1 x.property).of_le
      (fun _ ↦ apply_nonneg f' _) hg zero_le_one zero_le_one

@[simp]
theorem coe_boundedMap (x : boundedSubalgebra (π := π) (f := f) hf hO hπ) :
    (boundedMap hf hO hπ hf' hO' hπ' g hg x : W A') = map g (x : W A) :=
  (rfl)

@[simp]
theorem boundedMap_boundedTeichmuller (a : A) :
    boundedMap (π := π) hf hO hπ hf' hO' hπ' g hg (boundedTeichmuller hf hO hπ a) =
      boundedTeichmuller hf' hO' hπ' (g a) :=
  Subtype.ext (by simp)

@[simp]
theorem boundedMap_id (x : boundedSubalgebra (π := π) (f := f) hf hO hπ) :
    boundedMap hf hO hπ hf hO hπ (.id O A)
      (fun a ↦ (congrArg f (AlgHom.id_apply a)).le) x = x :=
  Subtype.ext (by simp)

@[simp]
theorem boundedMap_boundedMap {A'' : Type*} [CommRing A''] [Algebra O A''] {F'' : Type*}
    [FunLike F'' A'' ℝ] [RingSeminormClass F'' A'' ℝ] {f'' : F''} (hf'' : IsNonarchimedean f'')
    (hO'' : ∀ a : O, f'' (algebraMap O A'' a) ≤ 1) (hπ'' : algebraMap O A'' π = 0)
    (g' : A' →ₐ[O] A'') (hg' : ∀ a, f'' (g' a) ≤ f' a)
    (x : boundedSubalgebra (π := π) (f := f) hf hO hπ) :
    boundedMap hf' hO' hπ' hf'' hO'' hπ'' g' hg' (boundedMap hf hO hπ hf' hO' hπ' g hg x) =
      boundedMap hf hO hπ hf'' hO'' hπ'' (g'.comp g)
        (fun a ↦ (congrArg f'' (AlgHom.comp_apply g' g a)).trans_le ((hg' _).trans (hg a))) x :=
  Subtype.ext (by ext n; simp)

/-- The map induced by a map of coefficient algebras commutes with the Frobenius. -/
@[simp]
theorem boundedMap_boundedFrobenius (x : boundedSubalgebra (π := π) (f := f) hf hO hπ) :
    boundedMap hf hO hπ hf' hO' hπ' g hg (boundedFrobenius hf hO hπ x) =
      boundedFrobenius hf' hO' hπ' (boundedMap hf hO hπ hf' hO' hπ' g hg x) :=
  Subtype.ext (by simp [map_frobenius])

/-- The map induced by a map of coefficient algebras commutes with the Verschiebung. -/
@[simp]
theorem boundedMap_boundedVerschiebung (x : boundedSubalgebra (π := π) (f := f) hf hO hπ) :
    boundedMap hf hO hπ hf' hO' hπ' g hg (boundedVerschiebung hf hO hπ x) =
      boundedVerschiebung hf' hO' hπ' (boundedMap hf hO hπ hf' hO' hπ' g hg x) :=
  Subtype.ext (by simp)

end Map

/-! ### Bounded vectors as a localization -/

section Localization

section Tower

variable (S R A : Type*) [CommSemiring S] [CommSemiring R] [Semiring A] [Algebra S R] [Algebra S A]
  [Algebra R A] [IsScalarTower S R A]

variable {S R A} in
/-- The hypothesis of `boundedSubalgebra` that `f ≤ 1` on the image of `S` in `A` holds if `f ≤ 1`
on the image of an `S`-algebra `R` over which `A` is an algebra. -/
theorem apply_algebraMap_le_one_of_isScalarTower {f : A → ℝ} (hR : ∀ a, f (algebraMap R A a) ≤ 1)
    (a : S) : f (algebraMap S A a) ≤ 1 := by
  rw [IsScalarTower.algebraMap_apply S R A]
  exact hR _

/-- The hypothesis of `boundedSubalgebra` that `x = 0` in `A`, for `x ∈ S`, holds if `x = 0` in an
`S`-algebra `R` over which `A` is an algebra. -/
theorem algebraMap_eq_zero_of_isScalarTower {x : S} (h : algebraMap S R x = 0) :
    algebraMap S A x = 0 := by
  rw [IsScalarTower.algebraMap_apply S R A, h, map_zero]

end Tower

variable {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F}
  (hf : IsNonarchimedean f) (hO : ∀ a : O, f (algebraMap O A a) ≤ 1) (hπ : algebraMap O A π = 0)
  {R : Type*} [CommRing R] [Algebra O R] [Algebra R A] [IsScalarTower O R A]
  (hR : ∀ a, f (algebraMap R A a) ≤ 1)

/-- The bounded ramified Witt vectors. Here `f ≤ 1` on the image of `O` because this holds on the
image of `R`. -/
local notation "Wᵇ" => boundedSubalgebra (π := π) (f := f) hf
  (apply_algebraMap_le_one_of_isScalarTower hR) hπ

/-- For an `O`-algebra `R` over which `A` is an algebra, such that `f ≤ 1` on the image of `R`,
ramified Witt vectors over `R` are bounded as ramified Witt vectors over `A`. For instance, `R` can
be the ring of integral elements of a perfectoid Tate pair. -/
noncomputable def mapBounded : W R →ₐ[O] Wᵇ :=
  (map (IsScalarTower.toAlgHom O R A)).codRestrict _ fun _ ↦ (mem_boundedSubalgebra ..).2 <|
    (hasGaussNorm_map_iff _).2 <| hasGaussNorm_of_forall_le_one (fun _ ↦ apply_nonneg f _)
      hR zero_le_one le_rfl zero_le_one _

@[simp]
theorem coe_mapBounded (x : W R) :
    (mapBounded (π := π) (f := f) hf hπ hR x : W A) = map (IsScalarTower.toAlgHom O R A) x :=
  (rfl)

theorem mapBounded_injective (hinj : Function.Injective (algebraMap R A)) :
    Function.Injective (mapBounded (π := π) (f := f) hf hπ hR) := fun x y h ↦ by
  ext n
  apply hinj
  simpa using congrArg (fun z : Wᵇ ↦ (z : W A).coeff n) h

@[simp]
theorem mapBounded_teichmuller (a : R) :
    mapBounded (π := π) (f := f) hf hπ hR (teichmuller a) =
      boundedTeichmuller hf _ hπ (algebraMap R A a) :=
  Subtype.ext (by simp)

/-- The map from `W_π(R)` to the bounded vectors commutes with the Frobenius. -/
@[simp]
theorem mapBounded_frobenius (x : W R) :
    mapBounded (π := π) (f := f) hf hπ hR (frobenius x) =
      boundedFrobenius hf _ hπ (mapBounded hf hπ hR x) :=
  Subtype.ext (by simp [map_frobenius])

/-- The map from `W_π(R)` to the bounded vectors commutes with the Verschiebung. -/
@[simp]
theorem mapBounded_verschiebung (x : W R) :
    mapBounded (π := π) (f := f) hf hπ hR (verschiebung x) =
      boundedVerschiebung hf _ hπ (mapBounded hf hπ hR x) :=
  Subtype.ext (by simp)

/-- The map from `W_π(R)` to the bounded vectors commutes with the powers of the Verschiebung. -/
@[simp]
theorem mapBounded_verschiebung_pow (n : ℕ) (x : W R) :
    mapBounded (π := π) (f := f) hf hπ hR ((verschiebung ^ n) x) =
      (boundedVerschiebung hf _ hπ ^ n) (mapBounded hf hπ hR x) :=
  Subtype.ext (by simp [map_verschiebung_pow])

/-- **The maps from ramified Witt vectors to bounded vectors are natural** in `R → A`, along a
contractive map `g : A → A'` and a map `g₀ : R → R'` compatible with `g`. -/
theorem boundedMap_mapBounded {A' : Type*} [CommRing A'] [Algebra O A'] {F' : Type*}
    [FunLike F' A' ℝ] [RingSeminormClass F' A' ℝ] {f' : F'} (hf' : IsNonarchimedean f')
    (g : A →ₐ[O] A') (hg : ∀ a, f' (g a) ≤ f a)
    {R' : Type*} [CommRing R'] [Algebra O R'] [Algebra R' A'] [IsScalarTower O R' A']
    (hR' : ∀ a, f' (algebraMap R' A' a) ≤ 1) (g₀ : R →ₐ[O] R')
    (h : ∀ a, algebraMap R' A' (g₀ a) = g (algebraMap R A a)) (x : W R) :
    boundedMap hf _ hπ hf' _ (by rw [← g.commutes, hπ, map_zero]) g hg
        (mapBounded hf hπ hR x) =
      mapBounded hf' _ hR' (map g₀ x) := by
  ext n
  simp [h]

omit hR in
/-- The maps `mapBounded` for different `R` are compatible: for a homomorphism `g : R → R'` of
`O`-algebras over `A`, the map from `W_π(R')` restricts along `g` to the map from `W_π(R)`. -/
theorem mapBounded_map {R' : Type*} [CommRing R'] [Algebra O R'] [Algebra R' A]
    [IsScalarTower O R' A] (hR' : ∀ a, f (algebraMap R' A a) ≤ 1) (g : R →ₐ[O] R')
    (h : ∀ a, algebraMap R' A (g a) = algebraMap R A a) (x : W R) :
    mapBounded (π := π) hf hπ hR' (map g x) =
      mapBounded hf hπ (fun a ↦ h a ▸ hR' (g a)) x := by
  rw [← boundedMap_mapBounded hf hπ (fun a ↦ h a ▸ hR' (g a)) hf (.id O A)
    (fun a ↦ (congrArg f (AlgHom.id_apply a)).le) hR' g h, boundedMap_id]

/-- **Small elements clear denominators.** Suppose that the image of `R` in `A` lies between
`{f < δ}` and `{f ≤ 1}`, for some `δ > 0`. If `f(ϖ) < 1`, then every bounded ramified Witt vector
over `A` becomes the image of a ramified Witt vector over `R` after multiplication by a power of
`[ϖ]`. -/
theorem exists_boundedTeichmuller_pow_mul_eq_mapBounded
    {δ : ℝ} (hδ : 0 < δ) (hR' : ∀ a, f a < δ → a ∈ (algebraMap R A).range) {ϖ : A}
    (hϖ : f ϖ < 1) (x : Wᵇ) :
    ∃ (k : ℕ) (w : W R),
      boundedTeichmuller hf _ hπ ϖ ^ k * x = mapBounded hf hπ hR w := by
  obtain ⟨M, hM⟩ := (mem_boundedSubalgebra_iff_exists ..).1 x.property
  have h1 : f 1 ≤ 1 := by simpa using hR 1
  have hM0 : 0 ≤ M := by simpa using (apply_nonneg f _).trans (hM 0)
  -- choose `k` with `M f(ϖ) ^ k < min 1 δ`; then all coordinates of `[ϖ] ^ k x` come from `R`
  obtain ⟨k, hk⟩ := exists_mul_pow_lt M hϖ (lt_min one_pos hδ)
  have hcoeff (n : ℕ) : f ((ϖ ^ k) ^ q ^ n * (x : W A).coeff n) < δ := by
    calc _ ≤ (f ϖ ^ k) ^ q ^ n * M ^ q ^ n := by
          grw [map_mul_le_mul, map_pow_le_pow' h1, map_pow_le_pow' h1, hM n]
      _ ≤ M * f ϖ ^ k := by
          rw [← mul_pow, mul_comm]
          exact pow_le_of_le_one (by positivity) (hk.trans_le (min_le_left _ _)).le
            (pow_ne_zero n Nat.card_pos.ne')
      _ < δ := hk.trans_le (min_le_right _ _)
  choose w hw using fun n ↦ hR' _ (hcoeff n)
  refine ⟨k, mk w, Subtype.ext ?_⟩
  ext n
  simp [← map_pow, coeff_teichmuller_mul, hw]

/-- **The bounded ramified Witt vectors over `A` are `W(R)[1 / [ϖ]]`**, if the image of `R` in `A`
lies between `{f < δ}` and `{f ≤ 1}` for some `δ > 0`, one power of `ϖ` kills the kernel of `R → A`,
and `ϖ ∈ R` is a unit of `A` with `f(ϖ) < 1`. For instance, `R ⊆ A` can be the ring of integral
elements and `ϖ` a pseudouniformizer of a perfectoid Tate pair. -/
theorem isLocalizationAway_boundedSubalgebra {ϖ : R}
    (hker : ∃ n : ℕ, ∀ x y, algebraMap R A x = algebraMap R A y → ϖ ^ n * x = ϖ ^ n * y)
    {δ : ℝ} (hδ : 0 < δ) (hR' : ∀ a, f a < δ → a ∈ (algebraMap R A).range)
    (hϖ : IsUnit (algebraMap R A ϖ)) (hϖ1 : f (algebraMap R A ϖ) < 1) :
    letI := (mapBounded (π := π) (f := f) hf hπ hR).toRingHom.toAlgebra
    IsLocalization.Away (teichmuller ϖ : W R) Wᵇ := by
  let := (mapBounded (π := π) (f := f) hf hπ hR).toRingHom.toAlgebra
  have hmap (x : W R) : algebraMap (W R) Wᵇ x = mapBounded hf hπ hR x := by
    rw [RingHom.algebraMap_toAlgebra]
    simp
  obtain ⟨n, hn⟩ := hker
  refine IsLocalization.Away.mk _ ?_ (fun x ↦ ?_) fun x y h ↦ ⟨n, ?_⟩
  · rw [hmap, mapBounded_teichmuller]
    exact hϖ.map _
  · obtain ⟨k, w, hw⟩ := exists_boundedTeichmuller_pow_mul_eq_mapBounded hf hπ hR hδ hR' hϖ1 x
    exact ⟨k, w, by rw [hmap, hmap, mapBounded_teichmuller, mul_comm, hw]⟩
  · -- the `i`-th coordinates agree after multiplication by `ϖ ^ (n q ^ i)`, a multiple of `ϖ ^ n`
    ext i
    have hi : algebraMap R A (x.coeff i) = algebraMap R A (y.coeff i) := by
      simpa [hmap] using congrArg
        (fun z : Wᵇ ↦ (z : W A).coeff i) h
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.2 (pow_pos (Nat.card_pos (α := ResidueField O)) i)
    rw [← map_pow, coeff_teichmuller_mul, coeff_teichmuller_mul, hm, pow_succ, mul_assoc,
      mul_assoc, hn _ _ hi]

omit [Algebra O R] [IsScalarTower O R A] in
/-- **Powers of `[ϖ]` clear the denominators of `V ^ n [a]`**, for `a ∈ A = R[1/ϖ]`: some product
`[ϖ] ^ k V ^ n [a]` is `V ^ n [b]` with `b ∈ R`. -/
theorem exists_boundedTeichmuller_pow_mul_boundedVerschiebung_pow_eq (ϖ : R)
    [IsLocalization.Away ϖ A] (n : ℕ) (a : A) :
    ∃ (k : ℕ) (b : R), boundedTeichmuller hf hO hπ (algebraMap R A ϖ) ^ k *
        (boundedVerschiebung hf hO hπ ^ n) (boundedTeichmuller (π := π) (f := f) hf hO hπ a) =
      (boundedVerschiebung hf hO hπ ^ n) (boundedTeichmuller hf hO hπ (algebraMap R A b)) := by
  -- `A` is also the localization of `R` away from `ϖ ^ (q ^ n)`
  have : IsLocalization.Away (ϖ ^ q ^ n) A := by
    simpa [IsLocalization.Away, Submonoid.map_powers] using
      (Submonoid.powers ϖ).isLocalization_map_powMonoidHom A (pow_ne_zero n Nat.card_pos.ne')
  obtain ⟨k, b, hb⟩ := IsLocalization.Away.surj (ϖ ^ q ^ n) a
  refine ⟨k, b, ?_⟩
  rw [← boundedVerschiebung_pow_boundedTeichmuller_pow_mul, ← hb, map_pow, ← pow_mul, mul_comm a]

end Localization

end TauCeti.RamifiedWittVector
