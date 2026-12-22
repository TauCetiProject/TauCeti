/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.MetricSeparated
public import Mathlib.Topology.Bases

/-!
# Separable separated sets are countable

A set `s` in a pseudo-extended-metric space is `ε`-separated (`Metric.IsSeparated ε s`) if any two
of its distinct points are at extended distance greater than `ε`. For `ε ≠ 0` such a set is
countable as soon as it is separable (`Metric.IsSeparated.countable_of_isSeparable`): each of its
points has a point of a fixed countable dense set within `ε / 2`, and two points of `s` sharing
that point are within `ε` of each other, hence equal.

Without separability this fails: in `ℓ^∞(ℕ)` the indicator functions of the subsets of `ℕ` form an
uncountable `1 / 2`-separated set. This is why a function with uncountably many values that are
pairwise far apart cannot be strongly measurable.
-/

public section

open Set TopologicalSpace
open scoped ENNReal

namespace Metric

variable {X : Type*} [PseudoEMetricSpace X] {ε : ℝ≥0∞} {s : Set X}

/-- **A separable `ε`-separated set is countable**, for `ε ≠ 0`. -/
theorem IsSeparated.countable_of_isSeparable (hs : IsSeparated ε s) (hε : ε ≠ 0)
    (hsep : IsSeparable s) : s.Countable := by
  obtain ⟨c, hc, hsc⟩ := hsep
  have hε2 : ε / 2 ≠ 0 := ENNReal.div_ne_zero.2 ⟨hε, ENNReal.ofNat_ne_top⟩
  have hnear (x : s) : ∃ y ∈ c, edist (x : X) y < ε / 2 :=
    EMetric.mem_closure_iff.1 (hsc x.property) _ (pos_iff_ne_zero.2 hε2)
  choose y hyc hy using hnear
  have : Countable c := hc.to_subtype
  have hinj : Function.Injective fun x : s ↦ (⟨y x, hyc x⟩ : c) := by
    intro x x' hxx'
    have hyy : y x = y x' := congrArg Subtype.val hxx'
    by_contra hne
    have hlt : edist (x : X) x' < ε :=
      calc edist (x : X) x' ≤ edist (x : X) (y x) + edist (y x') (x' : X) := by
            rw [hyy]; exact edist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by
            rw [edist_comm (y x')]; exact ENNReal.add_lt_add (hy x) (hy x')
        _ = ε := ENNReal.add_halves ε
    exact (hs x.property x'.property fun h ↦ hne (Subtype.ext h)).not_gt hlt
  have : Countable s := hinj.countable
  exact s.countable_coe_iff.1 this

end Metric
