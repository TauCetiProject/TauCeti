/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CWComplex.Classical.Map
public import TauCeti.Topology.CWComplex.Classical.Sphere.Basic

/-!
# Cellular self-maps of a sphere

The CW structure `TauCeti.sphereCWComplex h` on the unit sphere `Sⁿ` has one `0`-cell, the pole,
and one `n`-cell. Its skeleta `skeletonLT m` are therefore empty for `m = 0`, the pole for
`1 ≤ m ≤ n` (`TauCeti.skeletonLT_sphereCWComplex`), and all of `Sⁿ` for `n < m`
(`TauCeti.skeletonLT_sphereCWComplex_eq_sphere`). So for `n ≠ 0` a continuous self-map of `Sⁿ` is
cellular exactly when it fixes the pole (`TauCeti.isCellular_sphereCWComplex_iff`). The effect of
a cellular map on singular homology can be computed on cellular chains, so this condition lets a
self-map of `Sⁿ` be followed through cellular computations on complexes built from `Sⁿ`, such as
the complexes `Sⁿ ∪_f Dᵏ⁺¹` of `TauCeti.sphereMappingCone`.

## Main results

* `TauCeti.skeletonLT_sphereCWComplex_eq_sphere`: for `n < m`, `skeletonLT m` is all of `Sⁿ`.
* `TauCeti.isCellular_sphereCWComplex_iff`: for `n ≠ 0`, a self-map of `Sⁿ` is cellular if and
  only if it fixes the pole.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Chapter 0, Example 0.3, and Section 4.1 (cellular maps).
-/

public section

noncomputable section

open Metric Set Topology Topology.RelCWComplex

universe u

namespace TauCeti

variable {ι : Type u} [Fintype ι] {n : ℕ} (h : Fintype.card ι = n + 1)

/-- For `n < m`, `skeletonLT m` of the CW structure on `Sⁿ`, the union of the cells of dimension
less than `m`, is all of `Sⁿ`: there is no cell of dimension greater than `n`. -/
theorem skeletonLT_sphereCWComplex_eq_sphere {m : ℕ} (hm : n < m) :
    letI := sphereCWComplex h
    (skeletonLT (sphere (0 : EuclideanSpace ℝ ι) 1) (m : ℕ∞) : Set (EuclideanSpace ℝ ι)) =
      sphere (0 : EuclideanSpace ℝ ι) 1 :=
  letI := sphereCWComplex h
  skeletonLT_eq_complex_of_isEmpty_cell _ m fun _ hl ↦ isEmpty_cell_sphereCWComplex h (by omega)

/-- **A self-map of `Sⁿ` is cellular exactly when it fixes the pole**, for `n ≠ 0`: the skeleta
`skeletonLT m` of `TauCeti.sphereCWComplex h` are the pole for `1 ≤ m ≤ n` and all of `Sⁿ` for
`n < m`. -/
theorem isCellular_sphereCWComplex_iff (hn : n ≠ 0)
    {g : C(sphere (0 : EuclideanSpace ℝ ι) 1, sphere (0 : EuclideanSpace ℝ ι) 1)} :
    letI := sphereCWComplex h
    IsCellular (sphere (0 : EuclideanSpace ℝ ι) 1) (sphere (0 : EuclideanSpace ℝ ι) 1)
        (TopCat.ofHom g) ↔
      g (spherePolePoint h) = spherePolePoint h := by
  let _ := sphereCWComplex h
  -- For `1 ≤ m ≤ n`, a point lies in `skeletonLT m` exactly when it is the pole.
  have hpole {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (y : sphere (0 : EuclideanSpace ℝ ι) 1) :
      (y : EuclideanSpace ℝ ι) ∈ skeletonLT (sphere (0 : EuclideanSpace ℝ ι) 1) (m : ℕ∞) ↔
        y = spherePolePoint h := by
    rw [← SetLike.mem_coe, skeletonLT_sphereCWComplex h (by exact_mod_cast hm)
      (by exact_mod_cast hmn), mem_singleton_iff, ← coe_spherePolePoint h, Subtype.val_inj]
  constructor
  · intro hg
    exact (hpole le_rfl (by omega) _).1 (hg 1 ((hpole le_rfl (by omega) _).2 rfl))
  · intro hg m y hy
    rw [mem_ofPred_eq] at hy ⊢
    rw [TopCat.ofHom_apply]
    rcases Nat.lt_or_ge n m with hm | hm
    · rw [← SetLike.mem_coe, skeletonLT_sphereCWComplex_eq_sphere h hm]
      exact (g y).property
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · rw [← SetLike.mem_coe, Nat.cast_zero, CWComplex.skeletonLT_zero_eq_empty] at hy
      exact hy.elim
    · rw [hpole hm0 hm] at hy ⊢
      rw [hy, hg]

end TauCeti
