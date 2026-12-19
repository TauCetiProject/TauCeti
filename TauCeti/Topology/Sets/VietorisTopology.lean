/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Sets.VietorisTopology

/-!
# Translates of nonempty compact sets hitting a closed set

For a continuous action, the pairs `(g, K)` whose translated compact set `g • K` hits a
closed set form a closed set in the product with the Vietoris topology. This supplies the
topological input for measurable hitting events in germ-grain models.

## Main definitions

* `TopologicalSpace.NonemptyCompacts.shift`: the shift map `(x, K) ↦ K + x`.

## Main results

* `TopologicalSpace.NonemptyCompacts.coe_shift`,
  `TopologicalSpace.NonemptyCompacts.coe_shift_eq_vadd`,
  `TopologicalSpace.NonemptyCompacts.mem_shift`: the carrier of `shift (x, K)` is `K + x`, and a
  point `y` lies in it exactly when `y - x ∈ K`.
* `TauCeti.isClosed_setOf_smul_inter_nonempty` and its additive form
  `TauCeti.isClosed_setOf_vadd_inter_nonempty`: for a continuous action and a closed set `F`, the
  set of pairs `(g, K)` with `g • K` hitting `F` is closed.

The hitting-set statements are adapted from B. Braams, `lean-MSSS`,
`MSSS/StochasticGeometry/RandomClosedSets.lean` (<https://github.com/bjbraams/lean-MSSS>),
where the grains are closed sets with the Fell topology.
-/

public section

open Set TopologicalSpace
open scoped Pointwise

namespace TopologicalSpace.NonemptyCompacts

section Shift

variable {E : Type*} [TopologicalSpace E]

/-- The shift map `(x, K) ↦ K + x` on pairs of a point and a nonempty compact set. -/
def shift [Add E] [ContinuousAdd E] (p : E × NonemptyCompacts E) : NonemptyCompacts E :=
  p.2.map (· + p.1) (continuous_add_const p.1)

/-- The defining formula of `NonemptyCompacts.shift`. -/
theorem shift_def [Add E] [ContinuousAdd E] (p : E × NonemptyCompacts E) :
    shift p = p.2.map (· + p.1) (continuous_add_const p.1) :=
  (rfl)

/-- The carrier of `shift (x, K)` is the image of `K` under `y ↦ y + x`. -/
@[simp]
theorem coe_shift [Add E] [ContinuousAdd E] (p : E × NonemptyCompacts E) :
    (shift p : Set E) = (· + p.1) '' (p.2 : Set E) := by
  rw [shift_def, coe_map]

/-- In a commutative additive structure, the carrier of `shift (x, K)` is the translate
`x +ᵥ K`. -/
theorem coe_shift_eq_vadd [AddCommMagma E] [ContinuousAdd E] (x : E) (K : NonemptyCompacts E) :
    (shift (x, K) : Set E) = x +ᵥ (K : Set E) := by
  simp only [coe_shift, ← image_vadd, vadd_eq_add, add_comm x]

/-- A point lies in `shift (x, K)` exactly when its difference with `x` lies in `K`. -/
@[simp]
theorem mem_shift [AddGroup E] [ContinuousAdd E] {x y : E} {K : NonemptyCompacts E} :
    y ∈ shift (x, K) ↔ y - x ∈ K := by
  simp [← SetLike.mem_coe, sub_eq_add_neg]

end Shift

end TopologicalSpace.NonemptyCompacts

namespace TauCeti

variable {M α : Type*} [TopologicalSpace M] [TopologicalSpace α]

/-- For a continuous action of `M` on `α` and a closed set `F` of `α`, the pairs `(g, K)` of an
element of `M` and a nonempty compact set of `α` for which `g • K` hits `F` form a closed set. -/
@[to_additive /-- For a continuous additive action of `M` on `α` and a closed set `F` of `α`, the
pairs `(g, K)` of an element of `M` and a nonempty compact set of `α` for which the translate
`g +ᵥ K` hits `F` form a closed set. -/]
theorem isClosed_setOf_smul_inter_nonempty [SMul M α] [ContinuousSMul M α] {F : Set α}
    (hF : IsClosed F) :
    IsClosed {p : M × NonemptyCompacts α | ((p.1 • (p.2 : Set α)) ∩ F).Nonempty} := by
  have hc : Continuous fun p : M × NonemptyCompacts α ↦
      p.2.map (fun a ↦ p.1 • a) (continuous_const_smul p.1) :=
    Continuous.nonemptyCompacts_map' (f := Prod.snd) (g := fun p a ↦ p.1 • a) continuous_snd
      (by fun_prop)
  -- The set is the preimage of the compact sets hitting `F` under `(g, K) ↦ g • K`,
  -- since the carrier of `K.map (g • ·)` is by definition the image `g • K`.
  exact (NonemptyCompacts.isClosed_inter_nonempty_of_isClosed hF).preimage hc

end TauCeti
