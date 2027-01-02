/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Order.OrderClosed

/-!
# Gluing continuous families of functions on the lower rays

Let `T` be a linearly ordered semiring with a floor function and a locally compact, order-closed
topology, for instance `[0, ∞)`; the operations need not be continuous or compatible with the order.
Let `V N`, `N : ℕ`, be continuous families of continuous functions on the lower rays `(-∞, N]` of
`T`, which are the intervals `[0, N]` for `T = [0, ∞)`. If any two of them agree wherever both are
defined, then they glue to a function that is jointly continuous in the parameter and in the point
of `T`. Local compactness of `T` is needed for the joint continuity, through the continuity of the
evaluation of a continuous function at a point.

## Main declarations

* `ContinuousMap.continuous_uncurry_of_eq_on_Iic`: joint continuity of the glued function.
-/

public section

open Set

namespace ContinuousMap

/-- **Gluing consistent families along lower rays.** Let `T` be a linearly ordered semiring with a
floor function and a locally compact, order-closed topology. Let `V N` be a continuous family of
continuous functions on `Iic (N : T)` for every `N : ℕ`, such that `V N a t = V K a t` whenever
`t ≤ N` and `t ≤ K`. Then the common value at `(a, t)`, read off from the horizon `⌈t⌉₊`, is jointly
continuous; this needs the local compactness of `T`. -/
theorem continuous_uncurry_of_eq_on_Iic {A T E : Type*} [TopologicalSpace A] [TopologicalSpace E]
    [Semiring T] [LinearOrder T] [FloorSemiring T] [TopologicalSpace T]
    [OrderClosedTopology T] [LocallyCompactSpace T] {V : ∀ N : ℕ, A → C(Iic (N : T), E)}
    (hV : ∀ N, Continuous (V N))
    (hcons : ∀ (N K : ℕ) (a : A) (t : T) (hN : t ≤ N) (hK : t ≤ K),
      V N a ⟨t, hN⟩ = V K a ⟨t, hK⟩) :
    Continuous fun x : A × T ↦ V ⌈x.2⌉₊ x.1 ⟨x.2, Nat.le_ceil x.2⟩ := by
  refine continuous_iff_continuousAt.2 fun ⟨a, t⟩ ↦ ?_
  obtain ⟨N, hN⟩ : ∃ N : ℕ, t < N :=
    ⟨⌊t⌋₊ + 1, by exact_mod_cast Nat.lt_floor_add_one t⟩
  have : LocallyCompactSpace (Iic (N : T)) := isClosed_Iic.locallyCompactSpace
  have hcont : Continuous fun x : A × T ↦ V N x.1 ⟨min x.2 N, min_le_right _ _⟩ :=
    ((hV N).comp continuous_fst).eval
      (Continuous.subtype_mk (continuous_snd.min continuous_const) _)
  refine hcont.continuousAt.congr ?_
  filter_upwards [(isOpen_Iio.preimage continuous_snd).mem_nhds hN] with x hx
  have hx' : x.2 ≤ N := (mem_Iio.1 (mem_preimage.1 hx)).le
  rw [hcons _ N x.1 x.2 (Nat.le_ceil _) hx']
  exact congrArg _ (Subtype.ext (min_eq_left hx'))

end ContinuousMap
