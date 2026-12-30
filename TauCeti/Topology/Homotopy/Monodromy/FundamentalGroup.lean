/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Equiv.Opposite
public import Mathlib.Topology.Homotopy.Lifting

/-!
# The fundamental group of the base of a simply connected quotient covering

Let `p : E → X` be a quotient covering map for an action of a group `G` on a simply connected space
`E` (`IsQuotientCoveringMap`), and let `e` be a point of the fibre over `x`. Mathlib's
`IsQuotientCoveringMap.fundamentalGroupEquiv` identifies `π₁(X, x)` with the opposite group `Gᵐᵒᵖ`:
a loop whose lift from `e` ends at `g • e` goes to `op g`. Composing with inversion gives an
isomorphism with `G` itself, `IsQuotientCoveringMap.fundamentalGroupMulEquiv`, which sends the class
of this loop to `g⁻¹`.

## Main declarations

* `IsQuotientCoveringMap.fundamentalGroupMulEquiv`: the isomorphism `π₁(X, x) ≃* G`.
* `IsQuotientCoveringMap.fundamentalGroupMulEquiv_apply_eq_iff`: its values in terms of the
  monodromy of `p`.
* `IsQuotientCoveringMap.fundamentalGroupMulEquiv_apply_of_lift`: the class of a loop whose lift
  from `e` ends at `g • e` goes to `g⁻¹`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Proposition 1.40.
* The isomorphism with `Gᵐᵒᵖ` is Junyan Xu's, in `Mathlib/Topology/Homotopy/Lifting.lean`.
-/

public section

namespace IsQuotientCoveringMap

variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
  {p : E → X} [SimplyConnectedSpace E] {x : X}

/-- **The fundamental group of the base of a simply connected quotient covering is the group.** The
isomorphism depends on a point `e` of the fibre over the base point. It sends the class of a loop
whose lift from `e` ends at `g • e` to `g⁻¹`
(`IsQuotientCoveringMap.fundamentalGroupMulEquiv_apply_of_lift`); the map to `g` itself reverses
products. -/
noncomputable def fundamentalGroupMulEquiv (hp : IsQuotientCoveringMap p G) (e : p ⁻¹' {x}) :
    FundamentalGroup X x ≃* G :=
  (hp.fundamentalGroupEquiv e).trans (MulEquiv.inv' G).symm

/-- The isomorphism `fundamentalGroupMulEquiv` at `e` sends `γ` to `g` exactly when the monodromy of
`γ` carries `e` to `g⁻¹ • e`. -/
theorem fundamentalGroupMulEquiv_apply_eq_iff (hp : IsQuotientCoveringMap p G) {e : p ⁻¹' {x}}
    {γ : FundamentalGroup X x} {g : G} :
    hp.fundamentalGroupMulEquiv e γ = g ↔
      (hp.isCoveringMap.monodromy γ.asHom e : E) = g⁻¹ • (e : E) := by
  rw [fundamentalGroupMulEquiv, MulEquiv.trans_apply, MulEquiv.symm_apply_eq, MulEquiv.inv'_apply]
  -- `fundamentalGroupEquiv` is `MulEquiv.ofBijective` of `fundamentalGroupToMulOpposite`.
  exact hp.fundamentalGroupToMulOpposite_apply_eq_iff.trans eq_comm

/-- The isomorphism `fundamentalGroupMulEquiv` at `e` sends the class of a loop `γ` to `g⁻¹`, if the
lift `c` of `γ` which starts at `e` ends at `g • e`. -/
theorem fundamentalGroupMulEquiv_apply_of_lift (hp : IsQuotientCoveringMap p G) {e : p ⁻¹' {x}}
    {γ : Path x x} {c : C(unitInterval, E)} (hc : p ∘ c = γ) (h0 : c 0 = e) {g : G}
    (h1 : c 1 = g • (e : E)) :
    hp.fundamentalGroupMulEquiv e (.of (.mk γ)) = g⁻¹ :=
  hp.fundamentalGroupMulEquiv_apply_eq_iff.2 <| by
    simp [hp.isCoveringMap.monodromy_eq_apply_one hc h0, h1]

end IsQuotientCoveringMap
