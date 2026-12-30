/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CWComplex.Classical.Skeleton.Basic
public import TauCeti.Topology.CWComplex.Classical.Sphere.Basic
public import TauCeti.Topology.CWComplex.Comparison

/-!
# The CW structure on the sphere as a space

The CW structure `TauCeti.sphereCWComplex` lives on the unit sphere `Sⁿ` as a subset of
`EuclideanSpace ℝ ι`. The sphere is also a space in its own right, the subtype
`sphere (0 : EuclideanSpace ℝ ι) 1`, on which its manifold structure lives. This file gives the
whole of that space the CW structure `TauCeti.cwComplexUniv` of the CW complex `Sⁿ`
(`TauCeti.sphereSpaceCWComplex`). It keeps the two cells: for `1 ≤ k ≤ n`, `skeletonLT k`, the
`(k - 1)`-skeleton, is the pole (`TauCeti.skeletonLT_sphereSpaceCWComplex`), so every cell off the
pole has dimension at least `n` (`TauCeti.le_of_spherePolePoint_notMem_openCell`), and the
`n`-skeleton is everything (`TauCeti.skeletonLT_sphereSpaceCWComplex_eq_univ`); in every dimension
the pole lies in the `0`-skeleton (`TauCeti.spherePolePoint_mem_skeletonLT_one`).

## Main definitions

* `TauCeti.sphereSpaceCWComplex h`: the CW structure on the sphere as a space, with one `0`-cell
  at the pole and one `n`-cell (`TauCeti.nat_card_cell_sphereSpaceCWComplex`); it is finite
  (`TauCeti.finite_sphereSpaceCWComplex`) with no cells of dimension greater than `n`
  (`TauCeti.isEmpty_cell_sphereSpaceCWComplex`).
-/

public section

noncomputable section

open Metric Set Topology Topology.RelCWComplex

universe u

namespace TauCeti

variable {ι : Type u} [Fintype ι] {n : ℕ} (h : Fintype.card ι = n + 1)

/-- **The CW structure on the sphere as a space**: the CW structure `TauCeti.cwComplexUniv` on the
whole subtype `sphere (0 : EuclideanSpace ℝ ι) 1` given by the CW structure
`TauCeti.sphereCWComplex` on the subset `Sⁿ` of `EuclideanSpace ℝ ι`. It has one `0`-cell, at the
pole `TauCeti.spherePolePoint h`, and one `n`-cell. -/
@[instance_reducible]
def sphereSpaceCWComplex : CWComplex (univ : Set (sphere (0 : EuclideanSpace ℝ ι) 1)) :=
  letI := sphereCWComplex h
  cwComplexUniv (sphere (0 : EuclideanSpace ℝ ι) 1)

/-- The CW structure on the sphere as a space is finite. -/
theorem finite_sphereSpaceCWComplex :
    letI := sphereSpaceCWComplex h
    RelCWComplex.Finite (univ : Set (sphere (0 : EuclideanSpace ℝ ι) 1)) :=
  letI := sphereCWComplex h
  haveI := finite_sphereCWComplex h
  finite_cwComplexUniv _

/-- The CW structure on the sphere as a space has no cells of dimension greater than `n`. -/
theorem isEmpty_cell_sphereSpaceCWComplex {m : ℕ} (hm : n + 1 ≤ m) :
    letI := sphereSpaceCWComplex h
    IsEmpty (cell (univ : Set (sphere (0 : EuclideanSpace ℝ ι) 1)) m) :=
  letI := sphereCWComplex h
  (cwComplexUnivCellEquiv _ m).isEmpty_congr.2 (isEmpty_cell_sphereCWComplex h hm)

/-- The CW structure on the sphere as a space has one cell in dimension `0` and one in dimension
`n` (two `0`-cells when `n = 0`). -/
theorem nat_card_cell_sphereSpaceCWComplex (m : ℕ) :
    letI := sphereSpaceCWComplex h
    Nat.card (cell (univ : Set (sphere (0 : EuclideanSpace ℝ ι) 1)) m) =
      (if m = 0 then 1 else 0) + if m = n then 1 else 0 :=
  letI := sphereCWComplex h
  (Nat.card_congr (cwComplexUnivCellEquiv _ m)).trans (nat_card_cell_sphereCWComplex h m)

/-- For `1 ≤ k ≤ n`, `skeletonLT k` of the CW structure on the sphere as a space, the
`(k - 1)`-skeleton, is the pole. -/
theorem skeletonLT_sphereSpaceCWComplex {k : ℕ∞} (hk : 1 ≤ k) (hkn : k ≤ n) :
    letI := sphereSpaceCWComplex h
    (skeletonLT (univ : Set (sphere (0 : EuclideanSpace ℝ ι) 1)) k :
      Set (sphere (0 : EuclideanSpace ℝ ι) 1)) = {spherePolePoint h} := by
  let _ := sphereCWComplex h
  lift k to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top n) hkn
  refine Subtype.val_injective.image_injective ?_
  rw [image_cwComplexUniv_skeletonLT, skeletonLT_sphereCWComplex h hk hkn, image_singleton,
    coe_spherePolePoint]

/-- In the CW structure on the sphere as a space, every cell whose open cell misses the pole has
dimension at least `n`. -/
theorem le_of_spherePolePoint_notMem_openCell {m : ℕ} :
    letI := sphereSpaceCWComplex h
    ∀ {e : cell (univ : Set (sphere (0 : EuclideanSpace ℝ ι) 1)) m},
      spherePolePoint h ∉ openCell m e → n ≤ m := by
  let _ := sphereSpaceCWComplex h
  intro e he
  -- An open cell of dimension `m < n` lies in the `m`-skeleton, which is the pole.
  by_contra! hm
  have hsub := openCell_subset_skeletonLT (C := (univ : Set (sphere (0 : EuclideanSpace ℝ ι) 1)))
    m e
  rw [skeletonLT_sphereSpaceCWComplex h (by simp) (by exact_mod_cast hm)] at hsub
  obtain ⟨x, hx⟩ := openCell_nonempty m e
  exact he (mem_singleton_iff.1 (hsub hx) ▸ hx)

/-- The `n`-skeleton of the CW structure on the sphere as a space, `skeletonLT (n + 1)`, is
everything: there are no cells of dimension greater than `n`. -/
theorem skeletonLT_sphereSpaceCWComplex_eq_univ :
    letI := sphereSpaceCWComplex h
    (skeletonLT (univ : Set (sphere (0 : EuclideanSpace ℝ ι) 1)) ((n + 1 : ℕ) : ℕ∞) :
      Set (sphere (0 : EuclideanSpace ℝ ι) 1)) = univ :=
  letI := sphereSpaceCWComplex h
  skeletonLT_eq_complex_of_isEmpty_cell _ (n + 1) fun _ hm ↦
    isEmpty_cell_sphereSpaceCWComplex h hm

/-- The pole lies in the `0`-skeleton, `skeletonLT 1`, of the CW structure on the sphere as a
space. -/
theorem spherePolePoint_mem_skeletonLT_one :
    letI := sphereSpaceCWComplex h
    spherePolePoint h ∈ (skeletonLT (univ : Set (sphere (0 : EuclideanSpace ℝ ι) 1))
      ((1 : ℕ) : ℕ∞) : Set (sphere (0 : EuclideanSpace ℝ ι) 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [skeletonLT_sphereSpaceCWComplex_eq_univ h]
    exact mem_univ _
  · rw [skeletonLT_sphereSpaceCWComplex h (by simp) (by exact_mod_cast hn)]
    exact mem_singleton _

end TauCeti
