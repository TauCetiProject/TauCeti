/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Topology.MetricSpace.BoxCountingDimension

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.HausdorffDimension

/-!
# The dimensions of sets with restricted digits

Let `m ≥ 2`, `n ≥ 0`, and let `D` be a set of digit vectors in `{0, …, m - 1}ⁿ`. A nonempty compact
set `K ⊆ ℝⁿ` with `K = ⋃_{d ∈ D} m⁻¹ • (K + d)` is the set of points of the unit cube whose base-`m`
expansions can be chosen with every digit vector in `D`. This file proves that its Hausdorff
dimension and both of its box-counting dimensions equal `log (#D) / log m`, and deduces the
dimensions `log 8 / log 3` of the Sierpiński carpet and `log 20 / log 3` of the Menger sponge.

## Main statements

* `TauCeti.dimH_digitRestricted`, `TauCeti.lowerBoxDim_digitRestricted`,
  `TauCeti.upperBoxDim_digitRestricted`: the three dimensions of `K` are `log (#D) / log m`, for the
  supremum norm of `Fin n → ℝ`.
* `TauCeti.dimH_digitRestricted_euclideanSpace`: the same Hausdorff dimension for the Euclidean
  norm, that is, for a set `K ⊆ EuclideanSpace ℝ (Fin n)` with the same invariance.
* `TauCeti.dimH_sierpinskiCarpet`: the case `n = 2`, `m = 3`, with `D` every digit vector except
  `(1, 1)`, has dimension `log 8 / log 3`.
* `TauCeti.dimH_mengerSponge`: the case `n = 3`, `m = 3`, with `D` the digit vectors having at most
  one coordinate equal to `1`, has dimension `log 20 / log 3`.

## Implementation notes

The set `K` is the attractor of the system of maps `x ↦ m⁻¹ • (x + d)`, `d ∈ D`, which are
similarities of ratio `m⁻¹` for the supremum norm. They satisfy the open set condition with the open
unit cube: the map of `d` sends it onto the open cube with lower corner `m⁻¹ • d` and side `m⁻¹`,
and two such cubes for different digit vectors are disjoint. The exponent `s = log (#D) / log m`
solves the Moran equation `#D · (m⁻¹) ^ s = 1`, so the theorem of Moran and Hutchinson
(`TauCeti.IFS.IsAttractor.dimH_eq_of_openSetCondition`) gives the dimensions. The set `D` is
nonempty, since otherwise the invariance equation would force `K` to be empty. The Euclidean form
follows by transporting `K` along the linear equivalence `EuclideanSpace.equiv`, which preserves the
Hausdorff dimension.

## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, Example 1.3.4.
* J. E. Hutchinson, *Fractals and self similarity*, Indiana Univ. Math. J. 30 (1981), 713–747,
  5.3(1).
-/

public section

open Metric Set
open scoped NNReal ENNReal

namespace TauCeti

variable {n m : ℕ}

/-- The map `x ↦ m⁻¹ • (x + v)` multiplies distances by `m⁻¹`. -/
private theorem dist_inv_natCast_smul_add (v x y : Fin n → ℝ) :
    dist ((m : ℝ)⁻¹ • (x + v)) ((m : ℝ)⁻¹ • (y + v)) = (m : ℝ)⁻¹ * dist x y := by
  rw [dist_smul₀, dist_add_right, norm_inv, Real.norm_natCast]

/-- The similarity system of the digit vectors `D` in base `m` on `Fin n → ℝ`: the map of the
digit vector `d` is `x ↦ m⁻¹ • (x + d)`, and every ratio is `m⁻¹`. -/
private noncomputable def digitIFS (hm : 2 ≤ m) (D : Finset (Fin n → Fin m)) :
    IFS D (Fin n → ℝ) where
  toFun d x := (m : ℝ)⁻¹ • (x + fun j ↦ ((d.val j : ℕ) : ℝ))
  ratio _ := (m : ℝ≥0)⁻¹
  ratio_pos _ := inv_pos.2 (by exact_mod_cast (show 0 < m by omega))
  ratio_lt_one _ := inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < m by omega))
  lipschitz _ := LipschitzWith.of_dist_le_mul fun x y ↦
    (dist_inv_natCast_smul_add _ x y).trans_le (le_of_eq (by simp))

private theorem digitIFS_apply (hm : 2 ≤ m) (D : Finset (Fin n → Fin m)) (d : D) :
    digitIFS hm D d = fun x ↦ (m : ℝ)⁻¹ • (x + fun j ↦ ((d.val j : ℕ) : ℝ)) :=
  rfl

private theorem digitIFS_ratio (hm : 2 ≤ m) (D : Finset (Fin n → Fin m)) (d : D) :
    (digitIFS hm D).ratio d = (m : ℝ≥0)⁻¹ :=
  rfl

private theorem digitIFS_isSimilarity (hm : 2 ≤ m) (D : Finset (Fin n → Fin m)) :
    (digitIFS hm D).IsSimilarity where
  dist_image d x y := by
    rw [digitIFS_apply, dist_inv_natCast_smul_add, digitIFS_ratio]
    simp

/-- A nonempty compact set satisfying the digit invariance equation is an attractor of
`digitIFS`. -/
private theorem isAttractor_digitIFS (hm : 2 ≤ m) {D : Finset (Fin n → Fin m)}
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hne : K.Nonempty)
    (hinv : ⋃ d ∈ D, (fun x : Fin n → ℝ ↦ (m : ℝ)⁻¹ • (x + fun j ↦ ((d j : ℕ) : ℝ))) '' K = K) :
    (digitIFS hm D).IsAttractor K :=
  ⟨hK, hne, by rw [iUnion_subtype]; exact hinv⟩

/-- The digit set of a nonempty set satisfying the digit invariance equation is nonempty. -/
private theorem card_pos_of_digitRestricted {D : Finset (Fin n → Fin m)} {K : Set (Fin n → ℝ)}
    (hne : K.Nonempty)
    (hinv : ⋃ d ∈ D, (fun x : Fin n → ℝ ↦ (m : ℝ)⁻¹ • (x + fun j ↦ ((d j : ℕ) : ℝ))) '' K = K) :
    0 < D.card := by
  rw [Finset.card_pos, ← Finset.ne_empty_iff_nonempty]
  rintro rfl
  simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty] at hinv
  exact hne.ne_empty hinv.symm

/-- The exponent `log (#D) / log m` solves the Moran equation of `digitIFS`. -/
private theorem sum_digitIFS_ratio_rpow (hm : 2 ≤ m) {D : Finset (Fin n → Fin m)}
    (hD : 0 < D.card) :
    ∑ d, (digitIFS hm D).ratio d ^ (Real.log D.card / Real.log m) = 1 := by
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlog : Real.log m ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one hm₀ (by exact_mod_cast (show m ≠ 1 by omega))
  have hpow : (m : ℝ) ^ (Real.log D.card / Real.log m) = D.card := by
    rw [Real.rpow_def_of_pos hm₀, mul_div_cancel₀ _ hlog, Real.exp_log (by exact_mod_cast hD)]
  ext
  simp only [digitIFS_ratio, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
    NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_rpow, NNReal.coe_inv, NNReal.coe_one,
    Real.inv_rpow hm₀.le, hpow]
  exact mul_inv_cancel₀ (by exact_mod_cast hD.ne')

/-- `digitIFS` satisfies the open set condition with the open unit cube. -/
private theorem openSetCondition_digitIFS (hm : 2 ≤ m) (D : Finset (Fin n → Fin m)) :
    (digitIFS hm D).OpenSetCondition := by
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  refine IFS.openSetCondition_iff.2 ⟨univ.pi fun _ ↦ Ioo 0 1,
    isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo, ⟨fun _ ↦ 1 / 2, by simp [mem_pi]; norm_num⟩,
    fun d x hx ↦ ?_, fun d d' hdd' ↦ ?_⟩
  · simp only [mem_pi, mem_univ, mem_Ioo, true_implies, digitIFS_apply, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul] at hx ⊢
    intro j
    have hd : ((d.val j : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast (d.val j).isLt
    have := hx j
    refine ⟨mul_pos (inv_pos.2 hm₀) (by linarith [Nat.cast_nonneg (α := ℝ) (d.val j : ℕ)]), ?_⟩
    rw [inv_mul_lt_iff₀ hm₀]
    linarith
  · rw [Function.onFun, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    refine hdd' (Subtype.ext (funext fun j ↦ Fin.ext ?_))
    simp only [mem_pi, mem_univ, mem_Ioo, true_implies] at hx hy
    have hj := congrFun hxy j
    simp only [digitIFS_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hj
    rw [mul_right_inj' (inv_ne_zero hm₀.ne')] at hj
    -- Two digits whose difference lies in `(-1, 1)` are equal.
    have h₁ : (d.val j : ℕ) < d'.val j + 1 := by
      exact_mod_cast (show ((d.val j : ℕ) : ℝ) < (d'.val j : ℕ) + 1 by linarith [hx j, hy j])
    have h₂ : (d'.val j : ℕ) < d.val j + 1 := by
      exact_mod_cast (show ((d'.val j : ℕ) : ℝ) < (d.val j : ℕ) + 1 by linarith [hx j, hy j])
    omega

/-- **The Hausdorff dimension of a set with restricted digits.** Let `m ≥ 2` and let `D` be a set
of base-`m` digit vectors of length `n`. A nonempty compact set `K ⊆ Fin n → ℝ` equal to the union
of its images under the maps `x ↦ m⁻¹ • (x + d)`, `d ∈ D`, has Hausdorff dimension
`log (#D) / log m` (Bishop and Peres, Example 1.3.4). -/
theorem dimH_digitRestricted (hm : 2 ≤ m) (D : Finset (Fin n → Fin m))
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hne : K.Nonempty)
    (hinv : ⋃ d ∈ D, (fun x : Fin n → ℝ ↦ (m : ℝ)⁻¹ • (x + fun j ↦ ((d j : ℕ) : ℝ))) '' K = K) :
    dimH K = ENNReal.ofReal (Real.log D.card / Real.log m) :=
  (isAttractor_digitIFS hm hK hne hinv).dimH_eq_of_openSetCondition (digitIFS_isSimilarity hm D)
    (openSetCondition_digitIFS hm D)
    (sum_digitIFS_ratio_rpow hm (card_pos_of_digitRestricted hne hinv))

/-- **The upper box-counting dimension of a set with restricted digits.** Let `m ≥ 2` and let `D`
be a set of base-`m` digit vectors of length `n`. A nonempty compact set `K ⊆ Fin n → ℝ` equal to
the union of its images under the maps `x ↦ m⁻¹ • (x + d)`, `d ∈ D`, has upper box-counting
dimension `log (#D) / log m`. -/
theorem upperBoxDim_digitRestricted (hm : 2 ≤ m) (D : Finset (Fin n → Fin m))
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hne : K.Nonempty)
    (hinv : ⋃ d ∈ D, (fun x : Fin n → ℝ ↦ (m : ℝ)⁻¹ • (x + fun j ↦ ((d j : ℕ) : ℝ))) '' K = K) :
    upperBoxDim K = ENNReal.ofReal (Real.log D.card / Real.log m) :=
  (isAttractor_digitIFS hm hK hne hinv).upperBoxDim_eq_of_openSetCondition
    (digitIFS_isSimilarity hm D) (openSetCondition_digitIFS hm D)
    (sum_digitIFS_ratio_rpow hm (card_pos_of_digitRestricted hne hinv))

/-- **The lower box-counting dimension of a set with restricted digits.** Let `m ≥ 2` and let `D`
be a set of base-`m` digit vectors of length `n`. A nonempty compact set `K ⊆ Fin n → ℝ` equal to
the union of its images under the maps `x ↦ m⁻¹ • (x + d)`, `d ∈ D`, has lower box-counting
dimension `log (#D) / log m`. -/
theorem lowerBoxDim_digitRestricted (hm : 2 ≤ m) (D : Finset (Fin n → Fin m))
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hne : K.Nonempty)
    (hinv : ⋃ d ∈ D, (fun x : Fin n → ℝ ↦ (m : ℝ)⁻¹ • (x + fun j ↦ ((d j : ℕ) : ℝ))) '' K = K) :
    lowerBoxDim K = ENNReal.ofReal (Real.log D.card / Real.log m) :=
  (isAttractor_digitIFS hm hK hne hinv).lowerBoxDim_eq_of_openSetCondition
    (digitIFS_isSimilarity hm D) (openSetCondition_digitIFS hm D)
    (sum_digitIFS_ratio_rpow hm (card_pos_of_digitRestricted hne hinv))

/-- **The Hausdorff dimension of a set with restricted digits, for the Euclidean norm.** Let
`m ≥ 2` and let `D` be a set of base-`m` digit vectors of length `n`. A nonempty compact set
`K ⊆ EuclideanSpace ℝ (Fin n)` equal to the union of its images under the maps
`x ↦ m⁻¹ • (x + d)`, `d ∈ D`, has Hausdorff dimension `log (#D) / log m`. -/
theorem dimH_digitRestricted_euclideanSpace (hm : 2 ≤ m) (D : Finset (Fin n → Fin m))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hne : K.Nonempty)
    (hinv : ⋃ d ∈ D, (fun x : EuclideanSpace ℝ (Fin n) ↦
      (m : ℝ)⁻¹ • (x + WithLp.toLp 2 fun j ↦ ((d j : ℕ) : ℝ))) '' K = K) :
    dimH K = ENNReal.ofReal (Real.log D.card / Real.log m) := by
  set e := EuclideanSpace.equiv (Fin n) ℝ
  rw [← e.dimH_image]
  refine dimH_digitRestricted hm D (hK.image e.continuous) (hne.image e) ?_
  conv_rhs => rw [← hinv]
  simp_rw [image_iUnion₂, image_image]
  exact iUnion₂_congr fun d _ ↦ image_congr fun x _ ↦ by simp [e, PiLp.coe_continuousLinearEquiv]

/-- **The Hausdorff dimension of the Sierpiński carpet.** A nonempty compact set
`K ⊆ Fin 2 → ℝ` equal to the union of its images under the eight maps `x ↦ 3⁻¹ • (x + d)`, for the
digit vectors `d ∈ {0, 1, 2}²` other than `(1, 1)`, has Hausdorff dimension `log 8 / log 3`. -/
theorem dimH_sierpinskiCarpet {K : Set (Fin 2 → ℝ)} (hK : IsCompact K) (hne : K.Nonempty)
    (hinv : ⋃ d ∈ ({![1, 1]}ᶜ : Finset (Fin 2 → Fin 3)),
      (fun x : Fin 2 → ℝ ↦ (3 : ℝ)⁻¹ • (x + fun j ↦ ((d j : ℕ) : ℝ))) '' K = K) :
    dimH K = ENNReal.ofReal (Real.log 8 / Real.log 3) := by
  have hcard : ({![1, 1]}ᶜ : Finset (Fin 2 → Fin 3)).card = 8 := by decide
  have h := dimH_digitRestricted (m := 3) (by norm_num) _ hK hne (by simpa only [Nat.cast_ofNat])
  rwa [hcard, Nat.cast_ofNat, Nat.cast_ofNat] at h

/-- **The Hausdorff dimension of the Menger sponge.** A nonempty compact set `K ⊆ Fin 3 → ℝ` equal
to the union of its images under the twenty maps `x ↦ 3⁻¹ • (x + d)`, for the digit vectors
`d ∈ {0, 1, 2}³` with at most one coordinate equal to `1`, has Hausdorff dimension
`log 20 / log 3`. -/
theorem dimH_mengerSponge {K : Set (Fin 3 → ℝ)} (hK : IsCompact K) (hne : K.Nonempty)
    (hinv : ⋃ d ∈ ({d | (Finset.univ.filter fun j ↦ d j = 1).card ≤ 1} :
        Finset (Fin 3 → Fin 3)),
      (fun x : Fin 3 → ℝ ↦ (3 : ℝ)⁻¹ • (x + fun j ↦ ((d j : ℕ) : ℝ))) '' K = K) :
    dimH K = ENNReal.ofReal (Real.log 20 / Real.log 3) := by
  have hcard : ({d | (Finset.univ.filter fun j ↦ d j = 1).card ≤ 1} :
      Finset (Fin 3 → Fin 3)).card = 20 := by decide
  have h := dimH_digitRestricted (m := 3) (by norm_num) _ hK hne (by simpa only [Nat.cast_ofNat])
  rwa [hcard, Nat.cast_ofNat, Nat.cast_ofNat] at h

end TauCeti
