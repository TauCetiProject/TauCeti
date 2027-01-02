/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
import TauCeti.Topology.TietzeExtension

/-!
# Space-filling paths

A path can pass through every point of a space of large dimension. This file proves that a compact
metrizable space with the Tietze extension property is the range of a path between any two of its
points (`TauCeti.exists_surjective_path`). By Mathlib's instances and theorems this applies to the
square `unitInterval × unitInterval`, to the Hilbert cube `ℕ → unitInterval`, and to the closed
balls of a finite-dimensional normed space.

The construction is Lebesgue's: by the Hausdorff–Alexandroff theorem the space is a continuous image
of the Cantor set, and the map from the Cantor set extends over the gaps by the extension property.

Such a path is far from injective in general: in a normed space of dimension at least two, the range
of an injective path has empty interior (`TauCeti.IsArcBetween.interior_eq_empty`).

## References

* S. Willard, *General Topology*, Addison-Wesley, 1970, §30 (continuous images of the Cantor set)
  and §31 (continuous images of the interval).

## Attribution

The construction follows `Counterexamples/PeanoCurve.lean` in Mathlib, by Vasilii Nesterov, which
proves that the square is a continuous image of the interval (`exists_peano_curve`): it composes
the same surjection from the Cantor set with `cantorSetHomeomorphNatToBool` and extends the result
to the line. Here the extension also has prescribed values at two points outside the Cantor set,
which become the ends of the path, and the square is replaced by any compact metrizable space with
the Tietze extension property.
-/

public section

open Function Set TopologicalSpace

namespace TauCeti

universe v

/-- **Space-filling paths.** Let `Y` be a compact metrizable space with the Tietze extension
property, such as a cube of finite or countable dimension. Any two points of `Y`, distinct or not,
are joined by a path that passes through every point of `Y`. -/
theorem exists_surjective_path {Y : Type v} [TopologicalSpace Y] [CompactSpace Y]
    [MetrizableSpace Y] [TietzeExtension.{0, v} Y] (x y : Y) :
    ∃ γ : Path x y, Surjective γ := by
  let := metrizableSpaceMetric Y
  have : Nonempty Y := ⟨x⟩
  obtain ⟨f, hf, hfs⟩ := exists_nat_bool_continuous_surjective_of_compact Y
  -- Extend `f` from the Cantor set in `[0, 1]` to the line, with values `x` at `-1` and `y` at `2`.
  have hC (c : cantorSet) : (0 : ℝ) ≤ c ∧ (c : ℝ) ≤ 1 := cantorSet_subset_unitInterval c.property
  obtain ⟨g, hg, hx, hy⟩ := ContinuousMap.exists_extension_eqOn_const
    isClosed_cantorSet.isClosedEmbedding_subtypeVal
    ⟨f ∘ cantorSetHomeomorphNatToBool, hf.comp cantorSetHomeomorphNatToBool.continuous⟩
    (s := {-1}) (t := {2}) (a := x) (b := y) isClosed_singleton isClosed_singleton (by norm_num)
    (fun c (hc : (c : ℝ) = -1) ↦ by linarith [hC c])
    (fun c (hc : (c : ℝ) = 2) ↦ by linarith [hC c])
  -- Run through the extension on `[-1, 2]`, which contains the Cantor set.
  refine ⟨((Path.segment (-1 : ℝ) 2).map g.continuous).cast (hx rfl).symm (hy rfl).symm,
    fun z ↦ ?_⟩
  obtain ⟨c, rfl⟩ := (hfs.comp cantorSetHomeomorphNatToBool.surjective) z
  obtain ⟨t, ht⟩ : (c : ℝ) ∈ range (Path.segment (-1 : ℝ) 2) := by
    rw [Path.range_segment]
    exact Icc_subset_segment ⟨by linarith [hC c], by linarith [hC c]⟩
  refine ⟨t, ?_⟩
  rw [Path.cast_coe, Path.map_coe, comp_apply, ht]
  exact congrFun hg c

end TauCeti
