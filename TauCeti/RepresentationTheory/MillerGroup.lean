/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import TauCeti.RingTheory.Polynomial.Laguerre.Basic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.SpecialFunctions.Laguerre.GeneratingFunction

/-!
# Miller's group `G(0, 1)` and the Laguerre addition theorem

Miller's complex group `G(0, 1)` has coordinates `(a, b, c, τ)` and the product
`(a, b, c, τ) (a', b', c', τ') = (a + a' + e^τ c b', b + e^τ b', c + e^{-τ} c', τ + τ')`
(Miller, *Lie Theory and Special Functions*, §4-2 (4.17)–(4.18), pp. 85–86). It acts on functions
`f : ℂ → ℂ` by `B(g) f (z) = e^{μ(bz + a) - ωτ} f(e^τ z + e^τ c)` ((4.19), p. 86). On the
monomials `zᵏ` the matrix elements `B_{lk}(g)` are finite sums ((4.24), p. 87) with the Laguerre
form `e^{μa + (k-ω)τ} c^{k-l} L_l^{(k-l)}(-μbc)` for `c ≠ 0` ((4.26)), and the representation law
gives their addition theorem `∑_j B_{lj}(g) B_{jk}(h) = B_{lk}(gh)` ((4.23), (4.28), p. 88).

## Main definitions and results

* `TauCeti.MillerGroup`: the group `G(0, 1)`, with its `Group` instance.
* `TauCeti.MillerGroup.millerAction μ ω g f`: Miller's operator `B(g)` on `f`.
* `TauCeti.MillerGroup.millerMatrixElement μ ω l k g`: the matrix element `B_{lk}(g)`.
* `TauCeti.MillerGroup.millerAction_mul`: the representation law `B(gh) = B(g) B(h)`.
* `TauCeti.MillerGroup.hasSum_millerAction_monomial`: `B(g) zᵏ = ∑_l B_{lk}(g) zˡ`.
* `TauCeti.MillerGroup.millerMatrixElement_eq_laguerre`: the Laguerre form, for `c ≠ 0`.
* `TauCeti.MillerGroup.hasSum_millerMatrixElement_mul`: the addition theorem.

The Laguerre generating function `e^{-xz} (1 + z)^m = ∑ₙ L_n^{(m-n)}(x) zⁿ` ((4.27)) is
`Polynomial.hasSum_laguerre_generating`.

The group law and the proofs are adapted from lean-SFVK
(<https://github.com/bjbraams/lean-SFVK>): `SFVK/AffineHeisenberg/Basic.lean` (the group) and
`SFVK/AffineHeisenberg/Miller.lean` (`millerAction_mul`, `hasSum_millerAction_monomial`,
`millerMatrixElement_eq_laguerre`, `hasSum_millerMatrixElement_mul`).
-/

public section

open Complex
open scoped Nat

namespace TauCeti

/-- Miller's complex group `G(0, 1)` with coordinates `(a, b, c, τ)`. -/
@[ext]
structure MillerGroup where
  /-- The central coordinate. -/
  a : ℂ
  /-- The raising coordinate. -/
  b : ℂ
  /-- The lowering coordinate. -/
  c : ℂ
  /-- The diagonal coordinate. -/
  τ : ℂ

namespace MillerGroup

noncomputable instance : Mul MillerGroup :=
  ⟨fun g h ↦ ⟨g.a + h.a + exp g.τ * g.c * h.b, g.b + exp g.τ * h.b, g.c + exp (-g.τ) * h.c,
    g.τ + h.τ⟩⟩

instance : One MillerGroup := ⟨⟨0, 0, 0, 0⟩⟩

noncomputable instance : Inv MillerGroup :=
  ⟨fun g ↦ ⟨g.c * g.b - g.a, -(exp (-g.τ) * g.b), -(exp g.τ * g.c), -g.τ⟩⟩

/-- The central coordinate of a product in `MillerGroup`. -/
@[simp] theorem mul_a (g h : MillerGroup) : (g * h).a = g.a + h.a + exp g.τ * g.c * h.b := rfl
/-- The raising coordinate of a product in `MillerGroup`. -/
@[simp] theorem mul_b (g h : MillerGroup) : (g * h).b = g.b + exp g.τ * h.b := rfl
/-- The lowering coordinate of a product in `MillerGroup`. -/
@[simp] theorem mul_c (g h : MillerGroup) : (g * h).c = g.c + exp (-g.τ) * h.c := rfl
/-- The diagonal coordinate of a product in `MillerGroup`. -/
@[simp] theorem mul_τ (g h : MillerGroup) : (g * h).τ = g.τ + h.τ := rfl
/-- The central coordinate of the identity in `MillerGroup`. -/
@[simp] theorem one_a : (1 : MillerGroup).a = 0 := rfl
/-- The raising coordinate of the identity in `MillerGroup`. -/
@[simp] theorem one_b : (1 : MillerGroup).b = 0 := rfl
/-- The lowering coordinate of the identity in `MillerGroup`. -/
@[simp] theorem one_c : (1 : MillerGroup).c = 0 := rfl
/-- The diagonal coordinate of the identity in `MillerGroup`. -/
@[simp] theorem one_τ : (1 : MillerGroup).τ = 0 := rfl
/-- The central coordinate of the inverse in `MillerGroup`. -/
@[simp] theorem inv_a (g : MillerGroup) : g⁻¹.a = g.c * g.b - g.a := rfl
/-- The raising coordinate of the inverse in `MillerGroup`. -/
@[simp] theorem inv_b (g : MillerGroup) : g⁻¹.b = -(exp (-g.τ) * g.b) := rfl
/-- The lowering coordinate of the inverse in `MillerGroup`. -/
@[simp] theorem inv_c (g : MillerGroup) : g⁻¹.c = -(exp g.τ * g.c) := rfl
/-- The diagonal coordinate of the inverse in `MillerGroup`. -/
@[simp] theorem inv_τ (g : MillerGroup) : g⁻¹.τ = -g.τ := rfl

noncomputable instance : Group MillerGroup where
  mul_assoc g h k := by
    have h1 : exp g.τ * exp (-g.τ) = 1 := by rw [← exp_add]; simp
    ext
    · simp only [mul_a, mul_b, mul_c, mul_τ, exp_add]
      linear_combination (exp h.τ * h.c * k.b) * h1
    · simp only [mul_b, mul_τ, exp_add]; ring
    · simp only [mul_c, mul_τ, neg_add, exp_add]; ring
    · simp only [mul_τ]; ring
  one_mul g := by ext <;> simp
  mul_one g := by ext <;> simp
  inv_mul_cancel g := by
    have h0 : exp (-g.τ) * exp g.τ = 1 := by rw [← exp_add]; simp
    ext
    · simp only [mul_a, inv_a, inv_c, inv_τ, one_a]
      linear_combination (-(g.c * g.b)) * h0
    · simp only [mul_b, inv_b, inv_τ, one_b]; ring
    · simp only [mul_c, inv_c, inv_τ, neg_neg, one_c]; ring
    · simp

/-- Miller's operators `B(g) f (z) = e^{μ(bz + a) - ωτ} f(e^τ z + e^τ c)` (Miller (4.19)). -/
noncomputable def millerAction (μ ω : ℂ) (g : MillerGroup) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  exp (μ * (g.b * z + g.a) - ω * g.τ) * f (exp g.τ * z + exp g.τ * g.c)

/-- The defining formula of `millerAction`. -/
theorem millerAction_def (μ ω : ℂ) (g : MillerGroup) (f : ℂ → ℂ) (z : ℂ) :
    millerAction μ ω g f z =
      exp (μ * (g.b * z + g.a) - ω * g.τ) * f (exp g.τ * z + exp g.τ * g.c) := by
  rw [millerAction]

/-- Miller's matrix element `B_{lk}(g)` as the finite sum (4.24):
`e^{μa + (k-ω)τ} ∑_{s ≤ min(k, l)} C(k, s) c^{k-s} (μb)^{l-s} / (l - s)!`. -/
noncomputable def millerMatrixElement (μ ω : ℂ) (l k : ℕ) (g : MillerGroup) : ℂ :=
  exp (μ * g.a + (k - ω) * g.τ) *
    ∑ s ∈ Finset.range (min k l + 1),
      (k.choose s : ℂ) * g.c ^ (k - s) * (μ * g.b) ^ (l - s) / (l - s).factorial

/-- The defining finite sum of `millerMatrixElement`. -/
theorem millerMatrixElement_def (μ ω : ℂ) (l k : ℕ) (g : MillerGroup) :
    millerMatrixElement μ ω l k g =
      exp (μ * g.a + (k - ω) * g.τ) *
        ∑ s ∈ Finset.range (min k l + 1),
          (k.choose s : ℂ) * g.c ^ (k - s) * (μ * g.b) ^ (l - s) / (l - s).factorial := by
  rw [millerMatrixElement]

/-- **Representation law** (Miller (4.20)): `B(gh) = B(g) B(h)` on all functions. -/
theorem millerAction_mul (μ ω : ℂ) (g h : MillerGroup) (f : ℂ → ℂ) :
    millerAction μ ω (g * h) f = millerAction μ ω g (millerAction μ ω h f) := by
  funext z
  have h1 : exp g.τ * exp (-g.τ) = 1 := by rw [← exp_add]; simp
  simp only [millerAction_def, mul_a, mul_b, mul_c, mul_τ]
  rw [← mul_assoc, ← exp_add]
  congr 1
  · congr 1
    ring
  · congr 1
    rw [exp_add]
    linear_combination (exp h.τ * h.c) * h1

/-- **Matrix elements** (Miller (4.21)–(4.22)): `B(g) zᵏ = ∑_l B_{lk}(g) zˡ` for all `z ∈ ℂ`. -/
theorem hasSum_millerAction_monomial (μ ω : ℂ) (g : MillerGroup) (k : ℕ) (z : ℂ) :
    HasSum (fun l ↦ millerMatrixElement μ ω l k g * z ^ l)
      (millerAction μ ω g (fun z ↦ z ^ k) z) := by
  have h := (hasSum_exp_mul_mul_add_pow k g.c (μ * g.b) z).mul_left
    (exp (μ * g.a + (k - ω) * g.τ))
  have he : exp (μ * (g.b * z + g.a) - ω * g.τ) * (exp g.τ * z + exp g.τ * g.c) ^ k =
      exp (μ * g.a + (k - ω) * g.τ) * (exp ((μ * g.b) * z) * (z + g.c) ^ k) := by
    rw [← mul_add, mul_pow, ← exp_natCast_mul, ← mul_assoc, ← exp_add, ← mul_assoc, ← exp_add]
    congr 2
    ring
  rw [millerAction_def, he]
  convert h using 1
  funext l
  rw [millerMatrixElement_def]
  ring

/-- **Laguerre form** (Miller (4.26)): for `c ≠ 0`,
`B_{lk}(g) = e^{μa + (k-ω)τ} c^{k-l} L_l^{(k-l)}(-μbc)`. -/
theorem millerMatrixElement_eq_laguerre (μ ω : ℂ) (g : MillerGroup) (hc : g.c ≠ 0) (l k : ℕ) :
    millerMatrixElement μ ω l k g =
      exp (μ * g.a + (k - ω) * g.τ) * g.c ^ ((k : ℤ) - l) *
        (Polynomial.laguerre ((k : ℂ) - l) l).eval (-(μ * g.b * g.c)) := by
  rw [millerMatrixElement_def, Polynomial.eval_laguerre_natCast_sub, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hmin := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpow : g.c ^ ((k : ℤ) - l) * g.c ^ (l - j) = g.c ^ (k - j) := by
    rw [← zpow_natCast, ← zpow_add₀ hc, ← zpow_natCast]
    congr 1
    have := min_le_left k l
    have := min_le_right k l
    omega
  simp only [neg_neg, mul_pow]
  calc
    _ = (k.choose j : ℂ) * (g.c ^ ((k : ℤ) - l) * g.c ^ (l - j)) *
      (μ ^ (l - j) * g.b ^ (l - j)) / (l - j).factorial := by rw [hpow]
    _ = _ := by ring

/-- The coefficient majorant obtained by replacing both variables by their norms. -/
private noncomputable def millerCoefficientMajorant (j l : ℕ) (c b : ℝ) : ℝ :=
  ∑ s ∈ Finset.range (min j l + 1), (j.choose s : ℝ) * c ^ (j - s) * b ^ (l - s) /
    (l - s).factorial

/-- The majorant has an exponential generating sum at every radius. -/
private theorem hasSum_millerCoefficientMajorant (j : ℕ) (c b R : ℝ) :
    HasSum (fun l ↦ millerCoefficientMajorant j l c b * R ^ l)
      (Real.exp (b * R) * (R + c) ^ j) := by
  have h := (hasSum_exp_mul_mul_add_pow j (c : ℂ) (b : ℂ) (R : ℂ)).map reCLM reCLM.continuous
  convert h using 1
  · funext l
    have he : ((millerCoefficientMajorant j l c b * R ^ l : ℝ) : ℂ) =
        (∑ s ∈ Finset.range (min j l + 1), (j.choose s : ℂ) * (c : ℂ) ^ (j - s) *
          (b : ℂ) ^ (l - s) / (l - s).factorial) * (R : ℂ) ^ l := by
      push_cast [millerCoefficientMajorant]
      rfl
    simpa only [ofReal_re, reCLM_apply, Function.comp_apply] using congrArg re he
  · have he : ((Real.exp (b * R) * (R + c) ^ j : ℝ) : ℂ) =
        exp ((b : ℂ) * R) * ((R : ℂ) + c) ^ j := by push_cast; rfl
    simpa only [ofReal_re, reCLM_apply] using congrArg re he

/-- The exponential and finite polynomial factors give a bound on each matrix element. -/
private theorem norm_millerMatrixElement_le_majorant (μ ω : ℂ) (g : MillerGroup) (l j : ℕ) :
    ‖millerMatrixElement μ ω l j g‖ ≤
      Real.exp (μ * g.a - ω * g.τ).re * Real.exp (j * g.τ.re) *
        millerCoefficientMajorant j l ‖g.c‖ ‖μ * g.b‖ := by
  rw [millerMatrixElement_def, norm_mul, norm_exp,
    show μ * g.a + (j - ω) * g.τ = μ * g.a - ω * g.τ + j * g.τ by ring,
    add_re, mul_re, natCast_re, natCast_im, zero_mul, sub_zero, Real.exp_add]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) (by positivity)
  simp only [millerCoefficientMajorant, norm_mul, norm_div, norm_natCast, norm_pow]

/-- The coefficients of the composed double series are absolutely summable at every radius. -/
private theorem summable_norm_millerMatrixElement_comp (μ ω : ℂ) (g h : MillerGroup) (k : ℕ)
    (z : ℂ) :
    Summable (fun p : ℕ × ℕ ↦
      ‖millerMatrixElement μ ω p.1 k h * millerMatrixElement μ ω p.2 p.1 g * z ^ p.2‖) := by
  let R := ‖z‖
  let C := Real.exp (μ * g.a - ω * g.τ).re
  let H (j : ℕ) := ‖millerMatrixElement μ ω j k h‖
  let M (p : ℕ × ℕ) := (H p.1 * (C * Real.exp (p.1 * g.τ.re))) *
    (millerCoefficientMajorant p.1 p.2 ‖g.c‖ ‖μ * g.b‖ * R ^ p.2)
  have hSplit (j : ℕ) : HasSum (fun l ↦ M (j, l))
      (H j * (C * Real.exp (j * g.τ.re)) * (Real.exp (‖μ * g.b‖ * R) * (R + ‖g.c‖) ^ j)) :=
    (hasSum_millerCoefficientMajorant j ‖g.c‖ ‖μ * g.b‖ R).mul_left _
  have hM : Summable M := by
    rw [summable_prod_of_nonneg]
    · refine ⟨fun j ↦ (hSplit j).summable, ?_⟩
      simp_rw [(hSplit _).tsum_eq]
      let T := Real.exp g.τ.re * (R + ‖g.c‖)
      have hS := (hasSum_millerAction_monomial μ ω h k (T : ℂ)).summable.norm
      have ht : 0 ≤ T := by positivity
      have hv : Summable (fun j ↦ H j * T ^ j) := by
        simpa only [H, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_nonneg ht] using hS
      refine (hv.mul_left (C * Real.exp (‖μ * g.b‖ * R))).congr fun j ↦ ?_
      simp only [T]
      rw [mul_pow, ← Real.exp_natCast_mul]
      ring
    · intro p
      exact mul_nonneg (mul_nonneg (norm_nonneg _) (by positivity))
        (mul_nonneg (Finset.sum_nonneg fun s _ ↦ by positivity) (by positivity))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hM
  simp only [norm_mul, norm_pow, M, H, R]
  have hle := norm_millerMatrixElement_le_majorant μ ω g p.2 p.1
  calc
    _ ≤ H p.1 * (C * Real.exp (p.1 * g.τ.re) *
        millerCoefficientMajorant p.1 p.2 ‖g.c‖ ‖μ * g.b‖) * ‖z‖ ^ p.2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (norm_nonneg _)) (by positivity)
    _ = _ := by simp only [H]; rw [norm_mul μ g.b]; ring

/-- An everywhere convergent power series determines its coefficients. -/
private theorem coeff_unique_of_hasSum {a b : ℕ → ℂ} {f : ℂ → ℂ}
    (ha : ∀ z : ℂ, HasSum (fun n ↦ a n * z ^ n) (f z))
    (hb : ∀ z : ℂ, HasSum (fun n ↦ b n * z ^ n) (f z)) : a = b := by
  have series {c : ℕ → ℂ} (hc : ∀ z : ℂ, HasSum (fun n ↦ c n * z ^ n) (f z)) :
      HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    refine ⟨1, ?_, by norm_num, ?_⟩
    · refine (FormalMultilinearSeries.ofScalars ℂ c).le_radius_of_summable_norm ?_
      simpa only [FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one] using
        (hc 1).summable.norm
    · intro z _
      simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hc z
  exact FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    ((series ha).eq_formalMultilinearSeries (series hb))

/-- **Addition theorem** (Miller (4.23), (4.28)): `∑_j B_{lj}(g) B_{jk}(h) = B_{lk}(gh)`. -/
theorem hasSum_millerMatrixElement_mul (μ ω : ℂ) (g h : MillerGroup) (l k : ℕ) :
    HasSum (fun j ↦ millerMatrixElement μ ω l j g * millerMatrixElement μ ω j k h)
      (millerMatrixElement μ ω l k (g * h)) := by
  let A : ℕ → ℕ → ℂ := fun l j ↦ millerMatrixElement μ ω j k h * millerMatrixElement μ ω l j g
  have hA (l : ℕ) : Summable (A l) := by
    have h := (summable_norm_millerMatrixElement_comp μ ω g h k 1).of_norm
    have hp : Function.Injective fun j : ℕ ↦ (j, l) := fun _ _ e ↦ congrArg Prod.fst e
    convert h.comp_injective hp using 1
    funext j
    simp only [A, Function.comp_def, one_pow, mul_one]
  have hC (z : ℂ) : HasSum (fun l ↦ (∑' j, A l j) * z ^ l)
      (millerAction μ ω (g * h) (fun z ↦ z ^ k) z) := by
    let D : ℕ × ℕ → ℂ := fun p ↦ A p.2 p.1 * z ^ p.2
    have hD : Summable D := (summable_norm_millerMatrixElement_comp μ ω g h k z).of_norm
    have hRow (j : ℕ) : HasSum (fun l ↦ D (j, l))
        (millerMatrixElement μ ω j k h * millerAction μ ω g (fun z ↦ z ^ j) z) := by
      simpa only [D, A, mul_assoc] using
        (hasSum_millerAction_monomial μ ω g j z).mul_left (millerMatrixElement μ ω j k h)
    have hComp : HasSum
        (fun j ↦ millerMatrixElement μ ω j k h * millerAction μ ω g (fun z ↦ z ^ j) z)
        (millerAction μ ω (g * h) (fun z ↦ z ^ k) z) := by
      have hs := (hasSum_millerAction_monomial μ ω h k (exp g.τ * z + exp g.τ * g.c)).mul_left
        (exp (μ * (g.b * z + g.a) - ω * g.τ))
      rw [millerAction_mul]
      simpa only [millerAction_def, mul_left_comm] using hs
    have hTot : HasSum D (millerAction μ ω (g * h) (fun z ↦ z ^ k) z) :=
      ((hD.hasSum.prod_fiberwise hRow).unique hComp) ▸ hD.hasSum
    exact ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hTot).prod_fiberwise fun l ↦
      (hA l).hasSum.mul_right _
  have hs := (hA l).hasSum
  rw [show (∑' j, A l j) = millerMatrixElement μ ω l k (g * h) from
    congrFun (coeff_unique_of_hasSum hC (hasSum_millerAction_monomial μ ω (g * h) k)) l] at hs
  simpa only [A, mul_comm] using hs

end MillerGroup

end TauCeti
