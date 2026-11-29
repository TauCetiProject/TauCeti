/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Principal.MilnorJoin.Contractible
public import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Algebra.BigOperators.Field
import TauCeti.Topology.Homotopy.HomotopyGroup.Basic

/-!
# Tail truncation and homotopy groups of the strong-coordinate Milnor join

Following Milnor (*Construction of universal bundles, II*, §3) and tom Dieck (*Algebraic Topology*,
§14.4.3), we give the explicit tail truncation of a map into `TauCeti.MilnorTotalSpace G`.
For a map with compact image, `exists_one_half_lt_partialWeightSum_of_isCompact_range`
gives a uniform cutoff `N` with `1 / 2 < partialWeightSum G N (f x)` for all `x`.
`tailTruncationHomotopy` deforms the map to `tailTruncationMap` by scaling the tail weights
to zero and renormalizing. Its coordinate formulas are `weight_tailTruncationHomotopy` and
`label_tailTruncationHomotopy`.

`TauCeti.instSubsingletonHomotopyGroupMilnorTotalSpace` gives trivial homotopy groups at any
base point, using `HomotopyGroup.subsingleton_of_contractibleSpace` in finite dimensions and
`HomotopyGroup.subsingleton_of_infinite` for infinite index types.

## References

* J. Milnor, *Construction of universal bundles, II*, Ann. of Math. (2) 63 (1956), 430–436, §3.
* T. tom Dieck, *Algebraic Topology*, EMS Textbooks in Mathematics, 2008, §14.4.3.
-/

public section

noncomputable section

open HomotopyGroup Metric Set Topology unitInterval
open scoped Topology.Homotopy

universe u v

namespace TauCeti

namespace MilnorTotalSpace

/-! ### Partial weight sums and compact tail bounds -/

section PartialWeightSum

variable (G : Type u) [TopologicalSpace G]

/-- Continuous partial sum `S_N(p) = ∑_{i < N} t_i(p)` of the first `N` barycentric weights. -/
def partialWeightSum (N : ℕ) : C(MilnorTotalSpace G, ℝ) where
  toFun p := ∑ i ∈ Finset.range N, weight i p
  continuous_toFun := by fun_prop

variable {G}

@[simp] theorem partialWeightSum_apply (N : ℕ) (p : MilnorTotalSpace G) :
    partialWeightSum G N p = ∑ i ∈ Finset.range N, weight i p := (rfl)
theorem partialWeightSum_zero (p : MilnorTotalSpace G) : partialWeightSum G 0 p = 0 := by simp

theorem partialWeightSum_nonneg (N : ℕ) (p : MilnorTotalSpace G) :
    0 ≤ partialWeightSum G N p := by
  rw [partialWeightSum_apply]; exact Finset.sum_nonneg fun i _ ↦ weight_nonneg i p

theorem partialWeightSum_mono {M N : ℕ} (hMN : M ≤ N) (p : MilnorTotalSpace G) :
    partialWeightSum G M p ≤ partialWeightSum G N p := by
  simp_rw [partialWeightSum_apply]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN) fun i _ _ ↦ weight_nonneg i p

theorem partialWeightSum_le_one (N : ℕ) (p : MilnorTotalSpace G) :
    partialWeightSum G N p ≤ 1 :=
  sum_le_hasSum (Finset.range N) (fun i _ ↦ weight_nonneg i p) (hasSum_weight p)

theorem exists_partialWeightSum_eq_one (p : MilnorTotalSpace G) :
    ∃ N, partialWeightSum G N p = 1 :=
  let ⟨N, hN⟩ := exists_forall_le_weight_eq_zero p
  ⟨N, sum_weight_of_support_subset fun _ hi ↦
    hN _ (not_lt.mp (Finset.mem_range.not.mp hi))⟩

/-- Every point of `MilnorTotalSpace G` has some cutoff `N` with
`1 / 2 < partialWeightSum G N p`. -/
theorem exists_one_half_lt_partialWeightSum (p : MilnorTotalSpace G) :
    ∃ N, 1 / 2 < partialWeightSum G N p := by
  obtain ⟨N, hN⟩ := exists_partialWeightSum_eq_one p; exact ⟨N, by linarith⟩

/-- **Compact tail bound:** a single cutoff `N` satisfies `1 / 2 < S_N(f x)` for all `x : X`. -/
theorem exists_one_half_lt_partialWeightSum_of_isCompact_range {X : Type v} [TopologicalSpace X]
    {f : C(X, MilnorTotalSpace G)} (hf : IsCompact (Set.range f)) :
    ∃ N, ∀ x, 1 / 2 < partialWeightSum G N (f x) := by
  obtain ⟨N, hN⟩ := hf.elim_directed_cover
    (fun N ↦ {p : MilnorTotalSpace G | 1 / 2 < partialWeightSum G N p})
    (fun N ↦ isOpen_lt continuous_const (partialWeightSum G N).continuous)
    (fun p _ ↦ Set.mem_iUnion.mpr (exists_one_half_lt_partialWeightSum p))
    (directed_of_isDirected_le fun _ _ h _ hp ↦ lt_of_lt_of_le hp (partialWeightSum_mono h _))
  exact ⟨N, fun x ↦ hN (Set.mem_range_self x)⟩

end PartialWeightSum

/-! ### Tail-truncation homotopy and fresh-vertex cone homotopy -/

section Homotopies

variable {G : Type u} [TopologicalSpace G] {X : Type v} [TopologicalSpace X]

private def tailDenom (N : ℕ) (f : C(X, MilnorTotalSpace G)) (z : I × X) : ℝ :=
  partialWeightSum G N (f z.2) + (1 - (z.1 : ℝ)) * (1 - partialWeightSum G N (f z.2))

private theorem tailDenom_pos {N : ℕ} {f : C(X, MilnorTotalSpace G)}
    (hf : ∀ x, 0 < partialWeightSum G N (f x)) (z : I × X) : 0 < tailDenom N f z :=
  add_pos_of_pos_of_nonneg (hf z.2)
    (mul_nonneg (sub_nonneg.mpr z.1.property.2)
      (sub_nonneg.mpr (partialWeightSum_le_one N (f z.2))))

private def tailWeight (N : ℕ) (f : C(X, MilnorTotalSpace G)) (z : I × X) (i : ℕ) : ℝ :=
  (if i < N then weight i (f z.2) else (1 - (z.1 : ℝ)) * weight i (f z.2)) / tailDenom N f z

private theorem tailWeight_nonneg {N : ℕ} {f : C(X, MilnorTotalSpace G)}
    (hf : ∀ x, 0 < partialWeightSum G N (f x)) (z : I × X) (i : ℕ) :
    0 ≤ tailWeight N f z i := by
  refine div_nonneg ?_ (tailDenom_pos hf z).le; split_ifs
  exacts [weight_nonneg i (f z.2),
    mul_nonneg (sub_nonneg.mpr z.1.property.2) (weight_nonneg i (f z.2))]

private theorem weight_pos_of_tailWeight_pos {N : ℕ} {f : C(X, MilnorTotalSpace G)}
    {z : I × X} {i : ℕ} (hz : 0 < tailWeight N f z i) : 0 < weight i (f z.2) := by
  by_contra hle; simp [tailWeight, le_antisymm (not_lt.mp hle) (weight_nonneg i (f z.2))] at hz

private theorem sum_tailWeight {N : ℕ} {f : C(X, MilnorTotalSpace G)}
    (hf : ∀ x, 0 < partialWeightSum G N (f x)) (z : I × X) :
    ∑ i ∈ (finite_support_weight (f z.2)).toFinset ∪ Finset.range N, tailWeight N f z i = 1 := by
  let S := (finite_support_weight (f z.2)).toFinset ∪ Finset.range N
  have hsum_one : ∑ i ∈ S, weight i (f z.2) = 1 := sum_weight_of_support_subset fun i hi ↦
    weight_eq_zero_of_notMem fun hm ↦ hi (Finset.mem_union_left _ hm)
  have hfilter : S.filter (· < N) = Finset.range N := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    exact fun hi ↦ Finset.mem_union_right _ (Finset.mem_range.mpr hi)
  have hsplit := Finset.sum_filter_add_sum_filter_not S (· < N) (fun i ↦ weight i (f z.2))
  rw [hfilter, ← partialWeightSum_apply, hsum_one] at hsplit
  have hnum :
      ∑ i ∈ S, (if i < N then weight i (f z.2) else (1 - (z.1 : ℝ)) * weight i (f z.2)) =
        tailDenom N f z := by
    rw [Finset.sum_ite, hfilter, ← partialWeightSum_apply, ← Finset.mul_sum]
    have htail : ∑ i ∈ S.filter (fun j ↦ ¬ j < N), weight i (f z.2) =
        1 - partialWeightSum G N (f z.2) := by linarith
    rw [htail, tailDenom]
  simp_rw [tailWeight, ← Finset.sum_div]
  rw [hnum, div_self (tailDenom_pos hf z).ne']

private def tailTruncationPt (N : ℕ) (f : C(X, MilnorTotalSpace G))
    (hf : ∀ x, 0 < partialWeightSum G N (f x)) (z : I × X) : MilnorTotalSpace G :=
  ofFinsetCoord ((finite_support_weight (f z.2)).toFinset ∪ Finset.range N)
    (tailWeight N f z) (fun i ↦ label i (f z.2))
    (fun i _ ↦ tailWeight_nonneg hf z i) (sum_tailWeight hf z)

private theorem weight_tailTruncationPt (N : ℕ) (f : C(X, MilnorTotalSpace G))
    (hf : ∀ x, 0 < partialWeightSum G N (f x)) (z : I × X) (i : ℕ) :
    weight i (tailTruncationPt N f hf z) = tailWeight N f z i := by
  unfold tailTruncationPt; rw [weight_ofFinsetCoord]
  split_ifs with hi
  · rfl
  · simp [tailWeight, weight_eq_zero_of_notMem fun hm ↦ hi (Finset.mem_union_left _ hm)]

private theorem label_tailTruncationPt (N : ℕ) (f : C(X, MilnorTotalSpace G))
    (hf : ∀ x, 0 < partialWeightSum G N (f x)) {z : I × X} {i : ℕ}
    (hz : 0 < tailWeight N f z i) : label i (tailTruncationPt N f hf z) = label i (f z.2) :=
  label_ofFinsetCoord _ _ _ _ _ (Finset.mem_union_left _
    ((finite_support_weight (f z.2)).mem_toFinset.mpr (weight_pos_of_tailWeight_pos hz).ne')) hz

private def tailTruncationHomotopyFun (N : ℕ) (f : C(X, MilnorTotalSpace G))
    (hf : ∀ x, 0 < partialWeightSum G N (f x)) : C(I × X, MilnorTotalSpace G) where
  toFun := tailTruncationPt N f hf
  continuous_toFun := by
    have hden : Continuous (tailDenom N f) := by unfold tailDenom; fun_prop
    refine continuous_iff.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · simp_rw [weight_tailTruncationPt]; unfold tailWeight
      by_cases hi : i < N <;> simp only [hi, ↓reduceIte]
      · exact ((continuous_weight i).comp (f.continuous.comp continuous_snd)).div
          hden fun z ↦ (tailDenom_pos hf z).ne'
      · exact (((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
          ((continuous_weight i).comp (f.continuous.comp continuous_snd)))).div
          hden fun z ↦ (tailDenom_pos hf z).ne'
    · simp_rw [weight_tailTruncationPt]
      exact ((continuousOn_label i).comp (f.continuous.comp continuous_snd).continuousOn
        fun _ hz ↦ mem_coordSet_iff.mpr (weight_pos_of_tailWeight_pos hz)).congr fun _ hz ↦
        label_tailTruncationPt N f hf hz

private theorem tailTruncationHomotopyFun_apply (N : ℕ) (f : C(X, MilnorTotalSpace G))
    (hf : ∀ x, 0 < partialWeightSum G N (f x)) (z : I × X) :
    tailTruncationHomotopyFun N f hf z = tailTruncationPt N f hf z := rfl

/-- Truncated map (`s = 1`): renormalizes weights `< N` by `S_N(f x)` and zeros weights `≥ N`. -/
def tailTruncationMap (N : ℕ) (f : C(X, MilnorTotalSpace G))
    (hf : ∀ x, 0 < partialWeightSum G N (f x)) : C(X, MilnorTotalSpace G) :=
  (tailTruncationHomotopyFun N f hf).comp ⟨fun x ↦ (1, x), by fun_prop⟩

private theorem tailTruncationMap_apply (N : ℕ) (f : C(X, MilnorTotalSpace G))
    (hf : ∀ x, 0 < partialWeightSum G N (f x)) (x : X) :
    tailTruncationMap N f hf x = tailTruncationPt N f hf (1, x) := rfl

@[simp] theorem weight_tailTruncationMap (N : ℕ) (f : C(X, MilnorTotalSpace G))
    (hf : ∀ x, 0 < partialWeightSum G N (f x)) (i : ℕ) (x : X) :
    weight i (tailTruncationMap N f hf x) =
      if i < N then weight i (f x) / partialWeightSum G N (f x) else 0 := by
  rw [tailTruncationMap_apply, weight_tailTruncationPt]
  by_cases hi : i < N <;> simp [hi, tailWeight, tailDenom]

theorem weight_tailTruncationMap_eq_zero_of_le (N : ℕ) (f : C(X, MilnorTotalSpace G))
    (hf : ∀ x, 0 < partialWeightSum G N (f x)) {i : ℕ} (hi : N ≤ i) (x : X) :
    weight i (tailTruncationMap N f hf x) = 0 := by
  rw [weight_tailTruncationMap, ite_eq_right (not_lt.mpr hi)]

@[simp] theorem label_tailTruncationMap (N : ℕ) (f : C(X, MilnorTotalSpace G))
    (hf : ∀ x, 0 < partialWeightSum G N (f x)) {i : ℕ} {x : X} (hi : i < N)
    (hx : f x ∈ coordSet G i) : label i (tailTruncationMap N f hf x) = label i (f x) :=
  label_tailTruncationPt N f hf (z := (1, x)) (by
    simp only [tailWeight, hi, ↓reduceIte]
    exact div_pos (mem_coordSet_iff.mp hx) (tailDenom_pos hf (1, x)))

/-- **Renormalized tail-truncation homotopy** from `f` to `tailTruncationMap N f hf`. -/
def tailTruncationHomotopy (N : ℕ) (f : C(X, MilnorTotalSpace G))
    (hf : ∀ x, 0 < partialWeightSum G N (f x)) : f.Homotopy (tailTruncationMap N f hf) where
  toContinuousMap := tailTruncationHomotopyFun N f hf
  map_zero_left x := by
    rw [ContinuousMap.toFun_eq_coe, tailTruncationHomotopyFun_apply]
    exact ext_coord
      (fun i ↦ by rw [weight_tailTruncationPt]; simp [tailWeight, tailDenom])
      (fun i hi ↦ label_tailTruncationPt N f hf
        (by simpa [weight_tailTruncationPt] using mem_coordSet_iff.mp hi))
  map_one_left _ := rfl

/-- The `i`-th barycentric weight along `tailTruncationHomotopy N f hf` at `(s, x)`. -/
@[simp] theorem weight_tailTruncationHomotopy (N : ℕ) (f : C(X, MilnorTotalSpace G))
    (hf : ∀ x, 0 < partialWeightSum G N (f x)) (s : I) (x : X) (i : ℕ) :
    weight i (tailTruncationHomotopy N f hf (s, x)) =
      (if i < N then weight i (f x) else (1 - (s : ℝ)) * weight i (f x)) /
        (partialWeightSum G N (f x) + (1 - (s : ℝ)) * (1 - partialWeightSum G N (f x))) :=
  weight_tailTruncationPt N f hf (s, x) i

/-- Along `tailTruncationHomotopy N f hf`, every positive-weight coordinate retains the original
vertex label `label i (f x)`. -/
@[simp] theorem label_tailTruncationHomotopy (N : ℕ) (f : C(X, MilnorTotalSpace G))
    (hf : ∀ x, 0 < partialWeightSum G N (f x)) {s : I} {x : X} {i : ℕ}
    (h : tailTruncationHomotopy N f hf (s, x) ∈ coordSet G i) :
    label i (tailTruncationHomotopy N f hf (s, x)) = label i (f x) :=
  label_tailTruncationPt N f hf
    (weight_tailTruncationPt N f hf (s, x) i ▸ mem_coordSet_iff.mp h)

end Homotopies

end MilnorTotalSpace

end TauCeti

namespace TauCeti

/-- All homotopy groups of `MilnorTotalSpace G`, including `π₀`, are trivial at any base point. -/
instance instSubsingletonHomotopyGroupMilnorTotalSpace
    {G : Type u} [TopologicalSpace G] (N : Type*) (x : MilnorTotalSpace G) :
    Subsingleton (HomotopyGroup N (MilnorTotalSpace G) x) := by
  classical
  by_cases hfin : Finite N
  · have : Nonempty G := MilnorTotalSpace.nonempty_of_milnorTotalSpace x
    exact HomotopyGroup.subsingleton_of_contractibleSpace
  · have : Infinite N := not_finite_iff_infinite.mp hfin
    exact HomotopyGroup.subsingleton_of_infinite

end TauCeti
