/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Continuity of limits which stabilise

A map which near every point agrees with one member of a family of continuous maps is continuous.
For a sequence of maps it suffices that the index from which on it agrees is bounded by a real
function which is locally bounded above.

## Main results

* `TauCeti.continuous_of_forall_exists_eventuallyEq`: continuity of a map locally equal to members
  of a continuous family.
* `TauCeti.continuous_of_forall_le_eq`: continuity of a stabilising limit.

## References

* J. M. Kister, *Microbundles are fibre bundles*, Ann. of Math. 80 (1964), 190–199.
* Ported from `Novikov/Microbundle/Kister.lean` of
  <https://github.com/FireflySentinel/novikov-conjecture> at commit `e7d14b0`, by Alex Gu.
-/

public section

open Filter Topology

namespace TauCeti

/-- A map which near every point agrees with some member of a family of continuous maps is
continuous. -/
theorem continuous_of_forall_exists_eventuallyEq {ι X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {F : ι → X → Y} {f : X → Y} (hF : ∀ i, Continuous (F i))
    (h : ∀ x, ∃ i, f =ᶠ[𝓝 x] F i) : Continuous f :=
  continuous_iff_continuousAt.2 fun x =>
    let ⟨i, hi⟩ := h x
    (hF i).continuousAt.congr hi.symm

/-- Suppose `F n` is continuous for every `n`, `b` is bounded above near every point, and
`f x = F n x` whenever `b x ≤ n`. Then `f` is continuous. -/
theorem continuous_of_forall_le_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F : ℕ → X → Y} {f : X → Y} (hF : ∀ n, Continuous (F n)) {b : X → ℝ}
    (hb : ∀ x, (𝓝 x).IsBoundedUnder (· ≤ ·) b) (h : ∀ (n : ℕ) x, b x ≤ n → f x = F n x) :
    Continuous f := by
  refine continuous_of_forall_exists_eventuallyEq hF fun x => ?_
  obtain ⟨M, hM⟩ := hb x
  obtain ⟨n, hn⟩ := exists_nat_ge M
  refine ⟨n, ?_⟩
  filter_upwards [eventually_map.mp hM] with y hy
  exact h n y (hy.trans hn)

end TauCeti
