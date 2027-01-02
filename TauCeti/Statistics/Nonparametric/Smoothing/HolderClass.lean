/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Statistics.Nonparametric.Smoothing.KernelOrder
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Topology.MetricSpace.Holder

/-!
# Hölder classes of functions and of densities

For `β > 0` and `L ≥ 0`, let `ℓ = ⌈β⌉ - 1` be the largest integer strictly smaller than `β`. The
**Hölder class** `Σ(β, L)` (Tsybakov, Definition 1.2) consists of the functions `f : ℝ → ℝ` with
`ℓ` continuous derivatives whose `ℓ`-th derivative is Hölder continuous with exponent `β - ℓ` and
constant `L`. The **Hölder density class** `𝒫(β, L)` is its subset of probability densities.

A function of the class differs from its Taylor polynomial of degree `ℓ` at `x` by at most
`L |y - x|^β / ℓ!`. A kernel `K` of order `ℓ` integrates that polynomial to `f x`, so that the
average `∫ f(x - h u) K(u) du` differs from `f x` by at most `(L / ℓ!) ∫ |u|^β |K u| du |h|^β`.
With a bounded kernel of order `ℓ` and `h = 1` this bounds all densities of `𝒫(β, L)` by one
constant.

For `β ≤ 0` the definition gives `ℓ = 0` and the exponent `0`: the class then consists of the
continuous functions with oscillation at most `L`, for every such `β`.

## Main definitions

* `TauCeti.holderClass β L`: the Hölder class `Σ(β, L)`.
* `TauCeti.holderDensityClass β L`: the Hölder density class `𝒫(β, L)`.

## Main results

* `TauCeti.mem_holderClass_iff`, `TauCeti.continuous_of_mem_holderClass`,
  `TauCeti.holderClass_of_nonpos`: the defining property, continuity, and that the class for
  `β ≤ 0` does not depend on `β`.
* `TauCeti.mem_holderClass_iff_of_le_one`, `TauCeti.mem_holderClass_one_iff`: for `0 < β ≤ 1` the
  class consists of the functions that are `β`-Hölder with constant `L`, for `β = 1` of the
  `L`-Lipschitz functions.
* `TauCeti.holderClass_mono`, `TauCeti.const_mem_holderClass`, `TauCeti.add_mem_holderClass`,
  `TauCeti.const_mul_mem_holderClass`, `TauCeti.comp_add_const_mem_holderClass`: monotonicity in
  `L`, constants, sums, multiples and translates.
* `TauCeti.abs_sub_sum_iteratedDeriv_le_of_mem_holderClass`: the bound for the Taylor remainder.
* `TauCeti.IsKernelOfOrder.integrable_comp_sub_mul_mul`,
  `TauCeti.IsKernelOfOrder.abs_integral_comp_sub_mul_mul_sub_le`: the average of a function of the
  class against a kernel of order `ℓ` exists, and is close to the value of the function.
* `TauCeti.mem_holderDensityClass_iff`, `TauCeti.integrable_of_mem_holderDensityClass`,
  `TauCeti.holderDensityClass_mono`, `TauCeti.comp_add_const_mem_holderDensityClass`: the defining
  property, integrability, monotonicity in `L`, and translates.
* `TauCeti.exists_forall_le_of_mem_holderDensityClass`: the densities of `𝒫(β, L)` are bounded by
  a common constant.

## References

* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2009, Definition 1.2
  (p. 5), the class `𝒫(β, L)` (p. 6), Proposition 1.2 (p. 6) and (1.9) (p. 9).

For `0 < β ≤ 1`, the density class and its uniform bound are also in B. Braams, `lean-CKSD`
(<https://github.com/bjbraams/lean-CKSD>), file `CKSD/Nonparametric/Density/HolderMinimax.lean`;
the proofs here, for every `β`, are different.
-/

public section

open MeasureTheory Polynomial
open scoped NNReal Nat

namespace TauCeti

variable {β : ℝ} {L L' : ℝ≥0} {f g : ℝ → ℝ}

/-- The **Hölder class** `Σ(β, L)` (Tsybakov, Definition 1.2): with `ℓ = ⌈β⌉ - 1`, the functions
with `ℓ` continuous derivatives whose `ℓ`-th derivative is `(β - ℓ)`-Hölder with constant `L`.
For `β ≤ 0` this is the class of continuous functions with oscillation at most `L`. -/
def holderClass (β : ℝ) (L : ℝ≥0) : Set (ℝ → ℝ) :=
  {f | ContDiff ℝ (⌈β⌉₊ - 1 : ℕ) f ∧
    HolderWith L (β - (⌈β⌉₊ - 1 : ℕ)).toNNReal (iteratedDeriv (⌈β⌉₊ - 1) f)}

/-- Membership in the Hölder class, unfolded. -/
theorem mem_holderClass_iff : f ∈ holderClass β L ↔ ContDiff ℝ (⌈β⌉₊ - 1 : ℕ) f ∧
    HolderWith L (β - (⌈β⌉₊ - 1 : ℕ)).toNNReal (iteratedDeriv (⌈β⌉₊ - 1) f) :=
  Iff.rfl

/-- The functions of a Hölder class are continuous. -/
theorem continuous_of_mem_holderClass (hf : f ∈ holderClass β L) : Continuous f :=
  (mem_holderClass_iff.1 hf).1.continuous

/-- For `β ≤ 0` the Hölder class does not depend on `β`. -/
theorem holderClass_of_nonpos (hβ : β ≤ 0) (L : ℝ≥0) : holderClass β L = holderClass 0 L := by
  ext f
  simp [mem_holderClass_iff, Nat.ceil_eq_zero.2 hβ, Real.toNNReal_of_nonpos hβ]

/-- For `0 < β ≤ 1` the Hölder class consists of the `β`-Hölder functions with constant `L`. -/
theorem mem_holderClass_iff_of_le_one (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    f ∈ holderClass β L ↔ HolderWith L β.toNNReal f := by
  have hceil : ⌈β⌉₊ = 1 := (Nat.ceil_eq_iff one_ne_zero).2 (by simpa using ⟨hβ0, hβ1⟩)
  simp only [mem_holderClass_iff, hceil, tsub_self, CharP.cast_eq_zero, contDiff_zero, sub_zero,
    iteratedDeriv_zero, and_iff_right_iff_imp]
  exact fun h ↦ h.continuous (Real.toNNReal_pos.2 hβ0)

/-- For `β = 1` the Hölder class consists of the `L`-Lipschitz functions. -/
@[simp]
theorem mem_holderClass_one_iff : f ∈ holderClass 1 L ↔ LipschitzWith L f := by
  rw [mem_holderClass_iff_of_le_one one_pos le_rfl, Real.toNNReal_one, holderWith_one]

/-- The Hölder class grows with the constant. -/
theorem holderClass_mono (h : L ≤ L') : holderClass β L ⊆ holderClass β L' := fun _ hf ↦
  mem_holderClass_iff.2 ⟨(mem_holderClass_iff.1 hf).1, (mem_holderClass_iff.1 hf).2.mono h⟩

/-- Constant functions belong to every Hölder class. -/
theorem const_mem_holderClass (c : ℝ) : (fun _ ↦ c) ∈ holderClass β L :=
  mem_holderClass_iff.2 ⟨contDiff_const, by
    have h : iteratedDeriv (⌈β⌉₊ - 1) (fun _ : ℝ ↦ c) = fun _ ↦ if ⌈β⌉₊ - 1 = 0 then c else 0 :=
      funext fun _ ↦ iteratedDeriv_const
    rw [h]
    exact HolderWith.const⟩

/-- The constants of Hölder classes add up under addition of functions. -/
theorem add_mem_holderClass (hf : f ∈ holderClass β L) (hg : g ∈ holderClass β L') :
    f + g ∈ holderClass β (L + L') := by
  rw [mem_holderClass_iff] at hf hg ⊢
  refine ⟨hf.1.add hg.1, ?_⟩
  have h : iteratedDeriv (⌈β⌉₊ - 1) (f + g) =
      iteratedDeriv (⌈β⌉₊ - 1) f + iteratedDeriv (⌈β⌉₊ - 1) g :=
    funext fun _ ↦ iteratedDeriv_add hf.1.contDiffAt hg.1.contDiffAt
  rw [h]
  exact hf.2.add hg.2

/-- Multiplication by `c` multiplies the constant of a Hölder class by `|c|`. -/
theorem const_mul_mem_holderClass (c : ℝ) (hf : f ∈ holderClass β L) :
    (fun x ↦ c * f x) ∈ holderClass β (L * ‖c‖₊) := by
  rw [mem_holderClass_iff] at hf ⊢
  refine ⟨contDiff_const.mul hf.1, ?_⟩
  have h : iteratedDeriv (⌈β⌉₊ - 1) (fun x ↦ c * f x) = c • iteratedDeriv (⌈β⌉₊ - 1) f :=
    funext fun _ ↦ iteratedDeriv_const_mul_field c f
  rw [h]
  exact hf.2.smul c

/-- Hölder classes are invariant under translations. -/
theorem comp_add_const_mem_holderClass (hf : f ∈ holderClass β L) (a : ℝ) :
    (fun x ↦ f (x + a)) ∈ holderClass β L := by
  rw [mem_holderClass_iff] at hf ⊢
  refine ⟨hf.1.comp (contDiff_id.add contDiff_const), ?_⟩
  rw [iteratedDeriv_comp_add_const]
  exact hf.2.comp_lipschitzWith_one (isometry_add_right a).lipschitzWith

/-- **The Taylor remainder in a Hölder class.** For `β ≥ 0`, a function of the class `Σ(β, L)`
differs from its Taylor polynomial of degree `ℓ = ⌈β⌉ - 1` at `x` by at most `L |y|^β / ℓ!` at
`x + y`. -/
theorem abs_sub_sum_iteratedDeriv_le_of_mem_holderClass (hβ : 0 ≤ β) (hf : f ∈ holderClass β L)
    (x y : ℝ) :
    |f (x + y) - ∑ k ∈ Finset.range (⌈β⌉₊ - 1 + 1), (k ! : ℝ)⁻¹ * iteratedDeriv k f x * y ^ k| ≤
      L / (⌈β⌉₊ - 1)! * |y| ^ β := by
  obtain ⟨hf1, hf2⟩ := mem_holderClass_iff.1 hf
  have hH : HolderWith L (β - (⌈β⌉₊ - 1 : ℕ)).toNNReal (iteratedFDeriv ℝ (⌈β⌉₊ - 1) f) := by
    rwa [iteratedFDeriv_eq_equiv_comp, (LinearIsometryEquiv.isometry _).holderWith_comp_iff]
  have hle : ((⌈β⌉₊ - 1 : ℕ) : ℝ) ≤ β := by
    rcases Nat.eq_zero_or_pos ⌈β⌉₊ with h | h
    · simpa [h] using hβ
    · rw [Nat.cast_pred h]
      linarith [Nat.ceil_lt_add_one hβ]
  have h := norm_map_add_sub_sum_iteratedFDeriv_le_of_holderWith hf1 hH x y
  rw [Real.coe_toNNReal _ (sub_nonneg.2 hle), add_sub_cancel] at h
  simp only [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Real.norm_eq_abs] at h
  convert h using 2
  · exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by ring)
  · ring

/-- The Taylor expansion of `h ↦ f (x - h u)` as a polynomial in `u`: a polynomial of degree at
most `⌈β⌉ - 1` with value `f x` at `0` and remainder at most `L |h|^β |u|^β / (⌈β⌉ - 1)!`. -/
private theorem exists_polynomial_abs_sub_le (hβ : 0 ≤ β) (hf : f ∈ holderClass β L) (x h : ℝ) :
    ∃ q : ℝ[X], q.natDegree ≤ ⌈β⌉₊ - 1 ∧ q.eval 0 = f x ∧
      ∀ u, |f (x - h * u) - q.eval u| ≤ L / (⌈β⌉₊ - 1)! * |h| ^ β * |u| ^ β := by
  refine ⟨∑ k ∈ Finset.range (⌈β⌉₊ - 1 + 1),
      C ((k ! : ℝ)⁻¹ * iteratedDeriv k f x * (-h) ^ k) * X ^ k,
    natDegree_sum_le_of_forall_le _ _ fun k hk ↦ (natDegree_C_mul_X_pow_le _ k).trans
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), ?_, fun u ↦ ?_⟩
  · simp [eval_finsetSum, Finset.sum_range_succ', zero_pow]
  · have hT := abs_sub_sum_iteratedDeriv_le_of_mem_holderClass hβ hf x (-h * u)
    rw [neg_mul, ← sub_eq_add_neg, abs_neg, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
      ← mul_assoc] at hT
    convert hT using 3
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, neg_mul_eq_neg_mul, mul_pow,
      mul_assoc]

namespace IsKernelOfOrder

variable {K : ℝ → ℝ}

/-- The remainder `f (x - h u) - q u` of a function of a Hölder class, times a kernel, is bounded
by an integrable function. -/
private theorem integrable_sub_mul (hK : IsKernelOfOrder K (⌈β⌉₊ - 1))
    (hKβ : Integrable fun u ↦ |u| ^ β * |K u|) (hf : f ∈ holderClass β L) {x h C : ℝ} {q : ℝ[X]}
    (hq : ∀ u, |f (x - h * u) - q.eval u| ≤ C * |u| ^ β) :
    Integrable fun u ↦ (f (x - h * u) - q.eval u) * K u := by
  have hfc := continuous_of_mem_holderClass hf
  refine (hKβ.const_mul C).mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
    hK.integrable.aestronglyMeasurable) (.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
  gcongr
  exact hq u

/-- For a function `f` of a Hölder class `Σ(β, L)` and a kernel `K` of order `⌈β⌉ - 1` with
`∫ |u|^β |K u| du < ∞`, the average `∫ f(x - h u) K(u) du` has an integrable integrand. -/
theorem integrable_comp_sub_mul_mul (hK : IsKernelOfOrder K (⌈β⌉₊ - 1))
    (hKβ : Integrable fun u ↦ |u| ^ β * |K u|) (hf : f ∈ holderClass β L) (x h : ℝ) :
    Integrable fun u ↦ f (x - h * u) * K u := by
  wlog hβ : 0 ≤ β generalizing β
  · -- For `β < 0` the class is the one for `β = 0`, and `K` is integrable.
    exact this (hK.mono (by simp)) (by simpa using hK.integrable.abs)
      (holderClass_of_nonpos (not_le.1 hβ).le L ▸ hf) le_rfl
  obtain ⟨q, hqd, -, hq⟩ := exists_polynomial_abs_sub_le hβ hf x h
  refine ((hK.integrable_sub_mul hKβ hf hq).add (hK.integrable_eval_mul q hqd)).congr
    (.of_forall fun u ↦ ?_)
  simp only [Pi.add_apply]
  ring

/-- **The bias of a kernel of order `ℓ`** (Tsybakov, Proposition 1.2). For `β ≥ 0`, let `K` be a
kernel of order `ℓ = ⌈β⌉ - 1` with `∫ |u|^β |K u| du < ∞`. For every `f` in the Hölder class
`Σ(β, L)` the average `∫ f(x - h u) K(u) du` differs from `f x` by at most
`(L / ℓ!) ∫ |u|^β |K u| du |h|^β`. -/
theorem abs_integral_comp_sub_mul_mul_sub_le (hK : IsKernelOfOrder K (⌈β⌉₊ - 1)) (hβ : 0 ≤ β)
    (hKβ : Integrable fun u ↦ |u| ^ β * |K u|) (hf : f ∈ holderClass β L) (x h : ℝ) :
    |(∫ u, f (x - h * u) * K u) - f x| ≤
      L / (⌈β⌉₊ - 1)! * (∫ u, |u| ^ β * |K u|) * |h| ^ β := by
  obtain ⟨q, hqd, hq0, hq⟩ := exists_polynomial_abs_sub_le hβ hf x h
  have hsub : (∫ u, f (x - h * u) * K u) - f x =
      ∫ u, (f (x - h * u) - q.eval u) * K u := by
    rw [← hq0, ← hK.integral_eval_mul q hqd, ← integral_sub
      (hK.integrable_comp_sub_mul_mul hKβ hf x h) (hK.integrable_eval_mul q hqd)]
    simp only [sub_mul]
  rw [hsub, mul_right_comm, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono
    (hK.integrable_sub_mul hKβ hf hq).abs (hKβ.const_mul _) fun u ↦ ?_)
  simp only [abs_mul]
  rw [← mul_assoc]
  gcongr
  exact hq u

end IsKernelOfOrder

/-- The **Hölder density class** `𝒫(β, L)` (Tsybakov, p. 6): the nonnegative functions of the
Hölder class `Σ(β, L)` with integral `1`. -/
def holderDensityClass (β : ℝ) (L : ℝ≥0) : Set (ℝ → ℝ) :=
  {p | p ∈ holderClass β L ∧ (∀ x, 0 ≤ p x) ∧ ∫ x, p x = 1}

variable {p : ℝ → ℝ}

/-- Membership in the Hölder density class, unfolded. -/
theorem mem_holderDensityClass_iff :
    p ∈ holderDensityClass β L ↔ p ∈ holderClass β L ∧ (∀ x, 0 ≤ p x) ∧ ∫ x, p x = 1 :=
  Iff.rfl

/-- The Hölder density class grows with the constant. -/
theorem holderDensityClass_mono (h : L ≤ L') :
    holderDensityClass β L ⊆ holderDensityClass β L' := fun _ hp ↦
  mem_holderDensityClass_iff.2 ((mem_holderDensityClass_iff.1 hp).imp_left (holderClass_mono h ·))

/-- The Hölder density class is invariant under translations. -/
theorem comp_add_const_mem_holderDensityClass (hp : p ∈ holderDensityClass β L) (a : ℝ) :
    (fun x ↦ p (x + a)) ∈ holderDensityClass β L := by
  rw [mem_holderDensityClass_iff] at hp ⊢
  exact ⟨comp_add_const_mem_holderClass hp.1 a, fun x ↦ hp.2.1 _,
    (integral_add_right_eq_self p a).trans hp.2.2⟩

/-- The functions of a Hölder density class are integrable. -/
theorem integrable_of_mem_holderDensityClass (hp : p ∈ holderDensityClass β L) : Integrable p :=
  integrable_of_integral_eq_one (mem_holderDensityClass_iff.1 hp).2.2

/-- **The densities of a Hölder class are uniformly bounded** (Tsybakov, (1.9)): there is a
constant, depending on `β` and `L` only, that bounds every `p` in `𝒫(β, L)` at every point. -/
theorem exists_forall_le_of_mem_holderDensityClass (β : ℝ) (L : ℝ≥0) :
    ∃ M : ℝ, ∀ p ∈ holderDensityClass β L, ∀ x, p x ≤ M := by
  wlog hβ : 0 ≤ β generalizing β
  · simpa only [holderDensityClass, holderClass_of_nonpos (not_le.1 hβ).le L] using this 0 le_rfl
  -- Average `p` against the Legendre kernel, which is bounded and has compact support.
  have hK := isKernelOfOrder_legendreKernel (⌈β⌉₊ - 1)
  obtain ⟨B, hB⟩ := exists_abs_legendreKernel_le (⌈β⌉₊ - 1)
  set K := legendreKernel (⌈β⌉₊ - 1)
  have hKβ : Integrable fun u ↦ |u| ^ β * |K u| :=
    (integrable_mul_legendreKernel (⌈β⌉₊ - 1) (f := fun u ↦ |u| ^ β)
      (Continuous.integrableOn_Icc (continuous_abs.rpow_const fun _ ↦ .inr hβ))).abs.congr
      (.of_forall fun u ↦ by
        simp only [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) β), K])
  refine ⟨B + L / (⌈β⌉₊ - 1)! * (∫ u, |u| ^ β * |K u|), fun p hp x ↦ ?_⟩
  obtain ⟨hpH, hp0, hp1⟩ := mem_holderDensityClass_iff.1 hp
  have hbias := (abs_le.1 (hK.abs_integral_comp_sub_mul_mul_sub_le hβ hKβ hpH x 1)).1
  have hmean : ∫ u, p (x - 1 * u) * K u ≤ B := by
    have hpi : Integrable fun u ↦ p (x - 1 * u) := by
      simpa only [one_mul] using (integrable_of_mem_holderDensityClass hp).comp_sub_left x
    calc ∫ u, p (x - 1 * u) * K u ≤ ∫ u, p (x - 1 * u) * B :=
          integral_mono (hK.integrable_comp_sub_mul_mul hKβ hpH x 1) (hpi.mul_const B)
            fun u ↦ mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB u)) (hp0 _)
      _ = B := by
          rw [integral_mul_const]
          simp only [one_mul, integral_sub_left_eq_self p volume x, hp1]
  rw [abs_one, Real.one_rpow, mul_one] at hbias
  linarith

end TauCeti
