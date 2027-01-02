/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Order.Interval.Set.Infinite

/-!
# Uniform local finiteness

A pseudometric space is uniformly locally finite if the cardinalities of its closed balls
of each fixed radius have a common finite bound. We use extended cardinalities, so infinite
balls cannot satisfy the bound. This property descends along injective maps with uniform
control of ball images, including injective Lipschitz maps.
Finite products preserve uniform local finiteness for the supremum metric.
For groups with a left-invariant distance it suffices to check finiteness of the balls at the
identity. In particular the integers are uniformly locally finite, whereas the reals are not.

## References

* J. Špakula and R. Willett, *On rigidity of Roe algebras*, Adv. Math. 249 (2013), Definition 1.2.
-/

public section

open Set

namespace Metric

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Uniform local finiteness means that the closed balls of each fixed radius have uniformly
bounded finite cardinality. Negative radii give empty balls. -/
def IsUniformlyLocallyFinite (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ r : ℝ, ∃ n : ℕ, ∀ x : X, (closedBall x r).encard ≤ n

/-- The characteristic uniform cardinality bound for a uniformly locally finite space. -/
theorem isUniformlyLocallyFinite_iff : IsUniformlyLocallyFinite X ↔
    ∀ r : ℝ, ∃ n : ℕ, ∀ x : X, (closedBall x r).encard ≤ n := by
  rw [IsUniformlyLocallyFinite]

/-- Each closed ball in a uniformly locally finite space is finite. -/
theorem IsUniformlyLocallyFinite.finite_closedBall (h : IsUniformlyLocallyFinite X)
    (x : X) (r : ℝ) : (closedBall x r).Finite := by
  obtain ⟨n, hn⟩ := isUniformlyLocallyFinite_iff.mp h r
  exact finite_of_encard_le_coe (hn x)

/-- Every bounded subset of a uniformly locally finite space is finite. -/
theorem IsUniformlyLocallyFinite.finite_of_isBounded (h : IsUniformlyLocallyFinite X)
    {s : Set X} (hs : Bornology.IsBounded s) : s.Finite := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, _⟩
  · exact finite_empty
  obtain ⟨r, hr⟩ := hs.subset_closedBall x
  exact (h.finite_closedBall x r).subset hr

/-- An injective map with uniform control of ball images transfers uniform local finiteness
from its target to its source. -/
theorem IsUniformlyLocallyFinite.of_injective_mapsTo_closedBall (h : IsUniformlyLocallyFinite Y)
    {f : X → Y} (hinj : Function.Injective f)
    (hf : ∀ r : ℝ, ∃ s : ℝ, ∀ x, MapsTo f (closedBall x r) (closedBall (f x) s)) :
    IsUniformlyLocallyFinite X := by
  rw [isUniformlyLocallyFinite_iff]
  intro r
  obtain ⟨s, hs⟩ := hf r
  obtain ⟨n, hn⟩ := isUniformlyLocallyFinite_iff.mp h s
  exact ⟨n, fun x => (encard_le_encard_of_injOn (hs x) hinj.injOn).trans (hn (f x))⟩

/-- An injective Lipschitz map into a uniformly locally finite space transfers uniform
local finiteness to its source. -/
theorem IsUniformlyLocallyFinite.of_injective_lipschitzWith (h : IsUniformlyLocallyFinite Y)
    {f : X → Y} {K : NNReal} (hinj : Function.Injective f) (hf : LipschitzWith K f) :
    IsUniformlyLocallyFinite X :=
  h.of_injective_mapsTo_closedBall hinj fun r => ⟨K * r, fun x => hf.mapsTo_closedBall x r⟩

/-- A finite product of uniformly locally finite spaces is uniformly locally finite
for the supremum metric. -/
theorem IsUniformlyLocallyFinite.pi {ι : Type*} [Fintype ι] {Z : ι → Type*}
    [∀ i, PseudoMetricSpace (Z i)] (h : ∀ i, IsUniformlyLocallyFinite (Z i)) :
    IsUniformlyLocallyFinite (∀ i, Z i) := by
  refine isUniformlyLocallyFinite_iff.mpr fun r => ?_
  choose n hn using fun i => isUniformlyLocallyFinite_iff.mp (h i) r
  refine ⟨∏ i, n i, fun x => ?_⟩
  have hsub : closedBall x r ⊆ Set.pi Set.univ (fun i => closedBall (x i) r) :=
    fun y hy i _ => mem_closedBall.mpr ((dist_le_pi_dist y x i).trans (mem_closedBall.mp hy))
  refine (Set.encard_le_encard hsub).trans ?_
  rw [Set.encard_pi_eq_prod_encard, Nat.cast_prod]
  exact Finset.prod_le_prod fun i _ => hn i (x i)

/-- Every finite pseudometric space is uniformly locally finite. -/
theorem isUniformlyLocallyFinite_of_finite [Finite X] : IsUniformlyLocallyFinite X := by
  rw [isUniformlyLocallyFinite_iff]
  obtain ⟨n, hn⟩ := (finite_univ (α := X)).exists_encard_eq_coe
  exact fun _ => ⟨n, fun _ => hn ▸ encard_le_encard (subset_univ _)⟩

/-- In a space with constant distance `d` between distinct points, closed balls admit a
uniform finite cardinality bound precisely below `d`, unless the space itself is finite.
This includes negative radii and the degenerate pseudometric with `d = 0`. -/
theorem _root_.Pairwise.exists_uniform_encard_closedBall_le_iff_of_dist_eq {d : ℝ}
    (hd : Pairwise fun x y : X => dist x y = d) (r : ℝ) :
    (∃ n : ℕ, ∀ x : X, (closedBall x r).encard ≤ n) ↔ r < d ∨ Finite X := by
  constructor
  · rintro ⟨n, hn⟩
    refine or_iff_not_imp_left.mpr fun hr => ?_
    rcases isEmpty_or_nonempty X with _ | ⟨⟨x⟩⟩
    · infer_instance
    apply Finite.of_finite_univ
    apply ((finite_of_encard_le_coe (hn x)).insert x).subset
    intro y _
    exact mem_insert_iff.mpr (or_iff_not_imp_left.mpr fun hy =>
      mem_closedBall.mpr ((hd hy).le.trans (le_of_not_gt hr)))
  · rintro (hr | h)
    · refine ⟨1, fun x => ?_⟩
      have hs : closedBall x r ⊆ {x} := by
        intro y hy
        exact mem_singleton_iff.mpr (by
          by_contra h
          exact hr.not_ge ((hd h).ge.trans (mem_closedBall.mp hy)))
      simpa using encard_le_encard hs
    · exact isUniformlyLocallyFinite_of_finite r

/-- A bounded pseudometric space is uniformly locally finite exactly when it is finite.
In particular, an infinite set with distance one off the diagonal fails uniform local
finiteness despite having singleton closed balls at every radius in `[0, 1)`. -/
theorem isUniformlyLocallyFinite_iff_finite [BoundedSpace X] :
    IsUniformlyLocallyFinite X ↔ Finite X :=
  ⟨fun h => Finite.of_finite_univ (h.finite_of_isBounded (Bornology.isBounded_univ.mpr
    inferInstance)), fun _ => isUniformlyLocallyFinite_of_finite⟩

/-- For a group with left-invariant distance, uniform local finiteness is equivalent to
finiteness of every ball at the identity. -/
@[to_additive
/-- For an additive group with translation-invariant distance, uniform local finiteness is
equivalent to finiteness of every ball at zero. -/]
theorem isUniformlyLocallyFinite_iff_finite_closedBall_one {G : Type*} [Group G]
    [PseudoMetricSpace G] [IsIsometricSMul G G] :
    IsUniformlyLocallyFinite G ↔ ∀ r : ℝ, (closedBall (1 : G) r).Finite := by
  refine ⟨fun h r => h.finite_closedBall 1 r, fun h => isUniformlyLocallyFinite_iff.mpr ?_⟩
  intro r
  obtain ⟨n, hn⟩ := (h r).exists_encard_eq_coe
  refine ⟨n, fun x => ?_⟩
  rw [← hn]
  apply encard_le_encard_of_injOn (f := fun y => x⁻¹ * y) _ (mul_right_injective _).injOn
  simpa only [inv_mul_cancel] using (isometry_mul_left x⁻¹).mapsTo_closedBall x r

/-- The integers with their usual metric are uniformly locally finite. -/
theorem isUniformlyLocallyFinite_int : IsUniformlyLocallyFinite ℤ := by
  apply isUniformlyLocallyFinite_iff_finite_closedBall_zero.mpr
  intro r
  rw [Int.closedBall_eq_Icc]
  exact finite_Icc _ _

/-- The real line is not uniformly locally finite, since a nondegenerate interval is infinite. -/
theorem not_isUniformlyLocallyFinite_real : ¬ IsUniformlyLocallyFinite ℝ := by
  intro h
  have hf := h.finite_closedBall 0 1
  rw [Real.closedBall_eq_Icc] at hf
  exact (Icc_infinite (by norm_num : (0 : ℝ) - 1 < 0 + 1)) hf

end Metric
