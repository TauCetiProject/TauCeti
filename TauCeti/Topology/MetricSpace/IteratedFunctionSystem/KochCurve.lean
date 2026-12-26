/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Topology.MetricSpace.BoxCountingDimension

import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Values
import TauCeti.Analysis.SpecialFunctions.Pow.MoranEquation
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Hutchinson
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.HausdorffDimension

/-!
# The dimensions of the von Koch curve

Let `ω = exp (π i / 3)`. The von Koch curve is the nonempty compact set `K ⊆ ℂ` equal to the union
of its images under the four maps `z ↦ z / 3`, `z ↦ (1 + ω z) / 3`,
`z ↦ (1 + ω + (conj ω) z) / 3` and `z ↦ (2 + z) / 3`. They send the segment `[0, 1]` onto the four
segments of the usual generator, from `0` to `1/3`, to the apex `1/2 + i √3 / 6`, to `2/3` and to
`1`. This file proves that `K` exists and is unique, and that its Hausdorff dimension and both of
its box-counting dimensions equal `log 4 / log 3`.

## Main statements

* `TauCeti.existsUnique_kochCurve`: there is exactly one nonempty compact set `K ⊆ ℂ` equal to the
  union of its images under the four maps.
* `TauCeti.dimH_kochCurve`, `TauCeti.lowerBoxDim_kochCurve`, `TauCeti.upperBoxDim_kochCurve`: the
  three dimensions of such a set are `log 4 / log 3`.

## Implementation notes

The four maps are `z ↦ (a i + b i * z) / 3` with `b i ∈ {1, ω, conj ω}` of modulus one, so they
form a similarity system with every ratio `1/3`, and `s = log 4 / log 3` solves its Moran equation
`4 · 3 ^ (-s) = 1`. The system satisfies the open set condition with the open triangle `T` with
vertices `0`, `1` and `1/2 + i √3 / 6`, the set of `z` with `0 < √3 · im z < min (re z) (1 - re z)`:
each map sends `T` into `T`, and the real parts of the four images of `T` lie in the disjoint
intervals `(0, 1/3)`, `(1/3, 1/2)`, `(1/2, 2/3)` and `(2/3, 1)`. The theorem of Moran and Hutchinson
(`TauCeti.IFS.IsAttractor.dimH_eq_of_openSetCondition`) then gives the dimensions. Existence and
uniqueness of `K` is Hutchinson's theorem (`TauCeti.IFS.existsUnique_isAttractor`).

## References

* H. von Koch, *Sur une courbe continue sans tangente, obtenue par une construction géométrique
  élémentaire*, Ark. Mat. Astron. Fys. 1 (1904), 681–702.
* J. E. Hutchinson, *Fractals and self similarity*, Indiana Univ. Math. J. 30 (1981), 713–747,
  5.3(1).
* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, Theorem 2.2.2.
-/

public section

open Complex Set
open scoped ComplexConjugate Real

namespace TauCeti

/-- The translation parts `0`, `1`, `1 + ω`, `2` of the four maps of the von Koch curve, with
`ω = 1/2 + i √3 / 2` written in Cartesian form. -/
private noncomputable def kochShift : Fin 4 → ℂ :=
  ![0, 1, 3 / 2 + √3 / 2 * I, 2]

/-- The rotation parts `1`, `ω`, `conj ω`, `1` of the four maps of the von Koch curve. -/
private noncomputable def kochRot : Fin 4 → ℂ :=
  ![1, 1 / 2 + √3 / 2 * I, 1 / 2 - √3 / 2 * I, 1]

private theorem norm_kochRot (i : Fin 4) : ‖kochRot i‖ = 1 := by
  fin_cases i
  · simp [kochRot]
  · simp only [kochRot, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [← exp_pi_mul_I_div_three, norm_exp]
    simp
  · simp only [kochRot, Fin.reduceFinMk, Matrix.cons_val]
    rw [← exp_neg_pi_mul_I_div_three, norm_exp]
    simp
  · simp [kochRot]

/-- Each map `z ↦ (a i + b i * z) / 3` multiplies distances by `1/3`, since `‖b i‖ = 1`. -/
private theorem dist_kochMap (i : Fin 4) (x y : ℂ) :
    dist ((kochShift i + kochRot i * x) / 3) ((kochShift i + kochRot i * y) / 3) =
      3⁻¹ * dist x y := by
  rw [dist_eq_norm, ← sub_div, add_sub_add_left_eq_sub, ← mul_sub, norm_div, norm_mul,
    norm_kochRot, RCLike.norm_ofNat, one_mul, dist_eq_norm, div_eq_inv_mul]

/-- The similarity system of the von Koch curve on `ℂ`: the maps `z ↦ (a i + b i * z) / 3`, with
every ratio `1/3`. -/
private noncomputable def kochIFS : IFS (Fin 4) ℂ where
  toFun i z := (kochShift i + kochRot i * z) / 3
  ratio _ := 3⁻¹
  ratio_pos _ := by norm_num
  ratio_lt_one _ := by norm_num
  lipschitz i := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_kochMap]
    simp

private theorem kochIFS_apply (i : Fin 4) (z : ℂ) :
    kochIFS i z = (kochShift i + kochRot i * z) / 3 :=
  rfl

private theorem kochIFS_ratio (i : Fin 4) : kochIFS.ratio i = 3⁻¹ :=
  rfl

private theorem kochIFS_isSimilarity : kochIFS.IsSimilarity where
  dist_image i x y := by
    rw [kochIFS_apply, kochIFS_apply, dist_kochMap, kochIFS_ratio]
    simp

/-- The open triangle with vertices `0`, `1` and `1/2 + i √3 / 6`. -/
private def kochTriangle : Set ℂ :=
  {z | 0 < z.im ∧ √3 * z.im < z.re ∧ √3 * z.im < 1 - z.re}

private theorem kochIFS_re (i : Fin 4) (z : ℂ) :
    (kochIFS i z).re = ((kochShift i).re + (kochRot i).re * z.re - (kochRot i).im * z.im) / 3 := by
  simp [kochIFS_apply, add_sub_assoc]

private theorem kochIFS_im (i : Fin 4) (z : ℂ) :
    (kochIFS i z).im = ((kochShift i).im + (kochRot i).re * z.im + (kochRot i).im * z.re) / 3 := by
  simp [kochIFS_apply, add_assoc]

private theorem mapsTo_kochIFS_kochTriangle (i : Fin 4) :
    MapsTo (kochIFS i) kochTriangle kochTriangle := by
  have hs : 0 < √3 := by positivity
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rintro z ⟨h₀, h₁, h₂⟩
  -- Multiplying the defining inequalities of the triangle by `√3`.
  have P₀ := mul_pos hs h₀
  have P₁ := mul_lt_mul_of_pos_left h₁ hs
  have P₂ := mul_lt_mul_of_pos_left h₂ hs
  rw [← mul_assoc, h3] at P₁ P₂
  simp only [kochTriangle, mem_ofPred_eq, kochIFS_re, kochIFS_im]
  -- In each case the goal is linear in `re z`, `im z`, `√3 * re z` and `√3 * im z` once
  -- `√3 ^ 2 = 3` is used.
  refine ⟨?_, ?_, ?_⟩ <;> fin_cases i <;> simp [kochShift, kochRot] <;> ring_nf <;>
    (try simp only [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]) <;> linarith

/-- The lower ends `0`, `1/3`, `1/2`, `2/3` of the intervals containing the real parts of the four
images of `kochTriangle`. -/
private noncomputable def kochLo : Fin 4 → ℝ :=
  ![0, 1 / 3, 1 / 2, 2 / 3]

/-- The upper ends `1/3`, `1/2`, `2/3`, `1` of the intervals containing the real parts of the four
images of `kochTriangle`. -/
private noncomputable def kochHi : Fin 4 → ℝ :=
  ![1 / 3, 1 / 2, 2 / 3, 1]

private theorem re_kochIFS_mem_Ioo (i : Fin 4) {z : ℂ} (hz : z ∈ kochTriangle) :
    (kochIFS i z).re ∈ Ioo (kochLo i) (kochHi i) := by
  have hs : 0 < √3 := by positivity
  obtain ⟨h₀, h₁, h₂⟩ := hz
  have P₀ := mul_pos hs h₀
  rw [kochIFS_re, mem_Ioo]
  constructor <;> fin_cases i <;> simp [kochShift, kochRot, kochLo, kochHi] <;> linarith

private theorem kochHi_le_kochLo {i j : Fin 4} (hij : i < j) : kochHi i ≤ kochLo j := by
  fin_cases i <;> fin_cases j <;> simp [kochLo, kochHi] at hij ⊢ <;> norm_num

/-- The von Koch system satisfies the open set condition with the open triangle with vertices `0`,
`1` and `1/2 + i √3 / 6`. -/
private theorem openSetCondition_kochIFS : kochIFS.OpenSetCondition := by
  refine IFS.openSetCondition_iff.2 ⟨kochTriangle, ?_, ⟨1 / 2 + 1 / 10 * I, ?_⟩,
    mapsTo_kochIFS_kochTriangle, fun i j hij ↦ ?_⟩
  · have hc : Continuous fun z : ℂ ↦ √3 * z.im := continuous_const.mul continuous_im
    simp only [kochTriangle, ofPred_and]
    exact (isOpen_lt continuous_const continuous_im).inter
      ((isOpen_lt hc continuous_re).inter (isOpen_lt hc (continuous_const.sub continuous_re)))
  · have : √3 < 5 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    simp only [kochTriangle, mem_ofPred_eq]
    norm_num
    linarith
  · -- The real parts of the two images lie in disjoint intervals.
    have key : ∀ {i j : Fin 4}, i < j → Disjoint (kochIFS i '' kochTriangle)
        (kochIFS j '' kochTriangle) := fun {i j} hij ↦ by
      rw [disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      have h₁ := (re_kochIFS_mem_Ioo i hx).2
      have h₂ := (re_kochIFS_mem_Ioo j hy).1
      rw [hxy] at h₂
      linarith [kochHi_le_kochLo hij]
    rcases lt_or_gt_of_ne hij with h | h
    exacts [key h, (key h).symm]

/-- The exponent `log 4 / log 3` solves the Moran equation `4 · 3 ^ (-s) = 1` of the von Koch
system. -/
private theorem sum_kochIFS_ratio_rpow : ∑ i, kochIFS.ratio i ^ (Real.log 4 / Real.log 3) = 1 := by
  rw [NNReal.sum_rpow_eq_one_iff_of_forall_eq (r := kochIFS.ratio) (c := 3⁻¹) (by norm_num)
    (by norm_num) kochIFS_ratio]
  simp

/-- The union of the images of a set under the four maps of the von Koch system, written with
`ω = exp (π i / 3)`. -/
private theorem iUnion_kochIFS_image (A : Set ℂ) :
    ⋃ i, kochIFS i '' A = (fun z ↦ z / 3) '' A ∪ (fun z ↦ (1 + cexp (π * I / 3) * z) / 3) '' A ∪
      (fun z ↦ (1 + cexp (π * I / 3) + conj (cexp (π * I / 3)) * z) / 3) '' A ∪
      (fun z ↦ (2 + z) / 3) '' A := by
  have e : ∀ f : Fin 4 → Set ℂ, ⋃ i, f i = f 0 ∪ f 1 ∪ f 2 ∪ f 3 := fun f ↦ by
    ext
    simp [Fin.exists_fin_succ, or_assoc]
  rw [e]
  refine congrArg₂ (α := Set ℂ) (β := Set ℂ) (· ∪ ·) (congrArg₂ (α := Set ℂ) (β := Set ℂ) (· ∪ ·)
    (congrArg₂ (α := Set ℂ) (β := Set ℂ) (· ∪ ·) ?_ ?_) ?_) ?_ <;>
    refine image_congr fun z _ ↦ ?_ <;>
    simp only [kochIFS_apply, kochShift, kochRot, exp_pi_mul_I_div_three, Matrix.cons_val,
      map_add, map_div₀, map_mul, map_one, map_ofNat, conj_ofReal, conj_I] <;> ring

/-- A nonempty compact set equal to the union of its images under the four maps of the von Koch
curve is an attractor of the von Koch system. -/
private theorem isAttractor_kochIFS {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    (hinv : (fun z ↦ z / 3) '' K ∪ (fun z ↦ (1 + cexp (π * I / 3) * z) / 3) '' K ∪
      (fun z ↦ (1 + cexp (π * I / 3) + conj (cexp (π * I / 3)) * z) / 3) '' K ∪
      (fun z ↦ (2 + z) / 3) '' K = K) :
    kochIFS.IsAttractor K :=
  ⟨hK, hne, (iUnion_kochIFS_image K).trans hinv⟩

/-- **The von Koch curve exists and is unique.** With `ω = exp (π i / 3)`, there is exactly one
nonempty compact set `K ⊆ ℂ` equal to the union of its images under the four maps `z ↦ z / 3`,
`z ↦ (1 + ω z) / 3`, `z ↦ (1 + ω + (conj ω) z) / 3` and `z ↦ (2 + z) / 3`. -/
theorem existsUnique_kochCurve :
    ∃! K : Set ℂ, IsCompact K ∧ K.Nonempty ∧
      (fun z ↦ z / 3) '' K ∪ (fun z ↦ (1 + cexp (π * I / 3) * z) / 3) '' K ∪
        (fun z ↦ (1 + cexp (π * I / 3) + conj (cexp (π * I / 3)) * z) / 3) '' K ∪
        (fun z ↦ (2 + z) / 3) '' K = K := by
  simpa only [IFS.isAttractor_iff, iUnion_kochIFS_image] using kochIFS.existsUnique_isAttractor

/-- **The Hausdorff dimension of the von Koch curve.** With `ω = exp (π i / 3)`, a nonempty compact
set `K ⊆ ℂ` equal to the union of its images under the four maps `z ↦ z / 3`, `z ↦ (1 + ω z) / 3`,
`z ↦ (1 + ω + (conj ω) z) / 3` and `z ↦ (2 + z) / 3` has Hausdorff dimension `log 4 / log 3`. -/
theorem dimH_kochCurve {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    (hinv : (fun z ↦ z / 3) '' K ∪ (fun z ↦ (1 + cexp (π * I / 3) * z) / 3) '' K ∪
      (fun z ↦ (1 + cexp (π * I / 3) + conj (cexp (π * I / 3)) * z) / 3) '' K ∪
      (fun z ↦ (2 + z) / 3) '' K = K) :
    dimH K = ENNReal.ofReal (Real.log 4 / Real.log 3) :=
  (isAttractor_kochIFS hK hne hinv).dimH_eq_of_openSetCondition kochIFS_isSimilarity
    openSetCondition_kochIFS sum_kochIFS_ratio_rpow

/-- **The upper box-counting dimension of the von Koch curve.** With `ω = exp (π i / 3)`, a
nonempty compact set `K ⊆ ℂ` equal to the union of its images under the four maps `z ↦ z / 3`,
`z ↦ (1 + ω z) / 3`, `z ↦ (1 + ω + (conj ω) z) / 3` and `z ↦ (2 + z) / 3` has upper box-counting
dimension `log 4 / log 3`. -/
theorem upperBoxDim_kochCurve {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    (hinv : (fun z ↦ z / 3) '' K ∪ (fun z ↦ (1 + cexp (π * I / 3) * z) / 3) '' K ∪
      (fun z ↦ (1 + cexp (π * I / 3) + conj (cexp (π * I / 3)) * z) / 3) '' K ∪
      (fun z ↦ (2 + z) / 3) '' K = K) :
    upperBoxDim K = ENNReal.ofReal (Real.log 4 / Real.log 3) :=
  (isAttractor_kochIFS hK hne hinv).upperBoxDim_eq_of_openSetCondition kochIFS_isSimilarity
    openSetCondition_kochIFS sum_kochIFS_ratio_rpow

/-- **The lower box-counting dimension of the von Koch curve.** With `ω = exp (π i / 3)`, a
nonempty compact set `K ⊆ ℂ` equal to the union of its images under the four maps `z ↦ z / 3`,
`z ↦ (1 + ω z) / 3`, `z ↦ (1 + ω + (conj ω) z) / 3` and `z ↦ (2 + z) / 3` has lower box-counting
dimension `log 4 / log 3`. -/
theorem lowerBoxDim_kochCurve {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    (hinv : (fun z ↦ z / 3) '' K ∪ (fun z ↦ (1 + cexp (π * I / 3) * z) / 3) '' K ∪
      (fun z ↦ (1 + cexp (π * I / 3) + conj (cexp (π * I / 3)) * z) / 3) '' K ∪
      (fun z ↦ (2 + z) / 3) '' K = K) :
    lowerBoxDim K = ENNReal.ofReal (Real.log 4 / Real.log 3) :=
  (isAttractor_kochIFS hK hne hinv).lowerBoxDim_eq_of_openSetCondition kochIFS_isSimilarity
    openSetCondition_kochIFS sum_kochIFS_ratio_rpow

end TauCeti
