/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Cover
public import Mathlib.Topology.MetricSpace.Holder
import TauCeti.Basic.Rel.Separated

/-!
# Covers and maximal separated nets

This file proves two forms of the existence of maximal separated nets, together with two basic
properties of `Metric.IsCover`. The first net theorem,
`exists_isSeparated_isCover`, says that every subset `s` of a pseudo-emetric space admits an
`ε`-separated subset `N ⊆ s` which is also an `ε`-cover of `s`, in Mathlib's `IsSeparated` and
`IsCover` convention. The second, `exists_separated_forall_exists_dist_lt`, has the complementary
convention: non-strict separation (`r ≤ dist a b`) and strict covering (`dist x z < r`). For
`r > 0`, every subset `s` of a pseudometric space contains a subset `N ⊆ s` whose distinct points
are at distance at least `r` and such that every point of `s` is at distance less than `r` from
`N`. This second form, the Hytönen–Kairema convention, is the one used to construct
dyadic systems on spaces of homogeneous type (Christ 1990, Theorem 11; Hytönen–Kairema 2012,
Theorem 2.2).

## Main results

* `TauCeti.Metric.exists_isSeparated_isCover`: every subset `s` of a pseudo-emetric space has a
  subset `N ⊆ s` that is both `ε`-separated and an `ε`-cover of `s`.
* `TauCeti.Metric.exists_separated_forall_exists_dist_lt`: for `r > 0`, every subset `s` of a
  pseudometric space has a subset `N ⊆ s` whose distinct points are at distance at least `r` and
  such that every point of `s` is at distance less than `r` from `N`.
* `Metric.IsCover.closure_of_finite`: a finite `ε`-cover of `s` is an `ε`-cover of `closure s`.
* `HolderOnWith.isCover_image`: a Hölder map on `A` sends an internal `ε`-cover of `A` to a
  `(C * ε ^ r)`-cover of `f '' A`.
* `HolderWith.isCover_image`: a global Hölder map sends any `ε`-cover of `A` to a
  `(C * ε ^ r)`-cover of `f '' A`.

## References

* M. Christ, *A `T(b)` theorem with remarks on analytic capacity and the Cauchy integral*,
  Colloq. Math. 60/61 (1990), 601–628, Theorem 11.
* T. Hytönen and A. Kairema, *Systems of dyadic cubes in a doubling metric space*,
  Colloq. Math. 126 (2012), 1–33, Theorem 2.2.
-/

public section

open scoped NNReal

namespace TauCeti.Metric

variable {X : Type*} [PseudoEMetricSpace X]

/-- Every subset `s` of a pseudo-emetric space contains an `ε`-separated subset `N ⊆ s` that is
also an `ε`-cover of `s`. -/
theorem exists_isSeparated_isCover (ε : ℝ≥0) (s : Set X) :
    ∃ N ⊆ s, Metric.IsSeparated ε N ∧ Metric.IsCover ε s N := by
  obtain ⟨N, -, hmax⟩ :=
    (SetRel.IsSeparated.empty (R := {(x, y) : X × X | edist x y ≤ ε})).exists_le_maximal
      (Set.empty_subset s)
  have hmax' : Maximal (fun N ↦ N ⊆ s ∧ Metric.IsSeparated ε N) N := by
    simpa only [Metric.isSeparated_iff_setRelIsSeparated] using hmax
  exact ⟨N, hmax'.prop.1, hmax'.prop.2, Metric.IsCover.of_maximal_isSeparated hmax'⟩

omit [PseudoEMetricSpace X] in
/-- For `r > 0`, every subset `s` of a pseudometric space contains an `r`-separated subset
`N ⊆ s` (pairwise distances `≥ r`) such that every point of `s` lies at distance `< r` from some
point of `N`. Here the separation is not strict and the covering is strict, the other way round than
in `exists_isSeparated_isCover`. -/
theorem exists_separated_forall_exists_dist_lt [PseudoMetricSpace X] {r : ℝ}
    (hr : 0 < r) (s : Set X) :
    ∃ N ⊆ s, (N.Pairwise fun a b ↦ r ≤ dist a b) ∧ ∀ x ∈ s, ∃ z ∈ N, dist x z < r := by
  let U : SetRel X X := {p | dist p.1 p.2 < r}
  have hU (x y : X) : (x, y) ∈ U ↔ dist x y < r := Iff.rfl
  have : U.IsRefl := ⟨fun x ↦ (hU x x).2 (by rwa [dist_self])⟩
  have : U.IsSymm := ⟨fun x y h ↦ (hU y x).2 (by rw [dist_comm]; exact (hU x y).1 h)⟩
  obtain ⟨N, -, hN⟩ :=
    (SetRel.IsSeparated.empty (R := U)).exists_le_maximal (Set.empty_subset s)
  have hsep : N.Pairwise fun a b ↦ (a, b) ∉ U := hN.prop.2
  refine ⟨N, hN.prop.1, fun a ha b hb hab ↦ ?_, fun x hx ↦ ?_⟩
  · exact not_lt.1 fun h ↦ hsep ha hb hab ((hU a b).2 h)
  · obtain ⟨z, hz, hzx⟩ := SetRel.IsCover.of_maximal_isSeparated hN hx
    exact ⟨z, hz, (hU x z).1 hzx⟩

end TauCeti.Metric

namespace Metric

open Set
open scoped ENNReal NNReal

/-- A finite `ε`-cover of `s` is also an `ε`-cover of `closure s`. -/
theorem IsCover.closure_of_finite {X : Type*} [PseudoEMetricSpace X] {ε : ℝ≥0} {s N : Set X}
    (hsN : IsCover ε s N) (hN : N.Finite) : IsCover ε (closure s) N := by
  rw [isCover_iff_subset_iUnion_closedEBall] at hsN ⊢
  exact closure_minimal hsN (hN.isClosed_biUnion fun _ _ ↦ isClosed_closedEBall)

/-- A Hölder map on `A` sends an internal `ε`-cover of `A` to a `(C * ε ^ r)`-cover of
`f '' A`. -/
theorem _root_.HolderOnWith.isCover_image {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {C r : ℝ≥0} {f : X → Y} {A N : Set X} (hf : HolderOnWith C r f A)
    (hNA : N ⊆ A) {ε : ℝ≥0} (hN : IsCover ε A N) :
    IsCover (C * ε ^ (r : ℝ)) (f '' A) (f '' N) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨x₀, hx₀, hxx₀⟩ := hN hx
  refine ⟨f x₀, ⟨x₀, hx₀, rfl⟩, ?_⟩
  rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ r.coe_nonneg]
  exact hf.edist_le_of_le hx (hNA hx₀) hxx₀

/-- A Hölder map sends an `ε`-cover of `A` to a `(C * ε ^ r)`-cover of `f '' A`. -/
theorem _root_.HolderWith.isCover_image {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {C r : ℝ≥0} {f : X → Y} {A N : Set X} (hf : HolderWith C r f)
    {ε : ℝ≥0} (hN : IsCover ε A N) :
    IsCover (C * ε ^ (r : ℝ)) (f '' A) (f '' N) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨x₀, hx₀, hxx₀⟩ := hN hx
  refine ⟨f x₀, ⟨x₀, hx₀, rfl⟩, ?_⟩
  rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ r.coe_nonneg]
  exact (hf x x₀).trans (by gcongr; exact hxx₀)

end Metric
