/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Lifting

import TauCeti.Topology.Homotopy.Monodromy.Functoriality

/-!
# Covers with trivial monodromy

Two kinds of covering map have trivial monodromy representation at a point `x`.

* A cover whose fibre over `x` has at most one point, whether it is empty or a single point: the
  permutation group of such a fibre is trivial.
* The trivial cover `X × F → X` by the first projection. Each `x ↦ (x, i)` is a continuous
  section, so the lift of a path `γ` starting at `(x, i)` is `t ↦ (γ t, i)`: monodromy keeps the
  second coordinate and only moves the base point. The projection is a covering map when `F` is
  discrete (`TauCeti.isCoveringMap_fst`).

Every covering map is locally of the second kind, by definition, so these are the base cases
against which the monodromy of a general cover is compared.

## Main results

* `IsCoveringMap.monodromyPerm_eq_one_of_subsingleton`: a fibre with at most one point has trivial
  monodromy.
* `IsCoveringMap.coe_monodromy_fst`: monodromy of the trivial cover keeps the second coordinate.
* `IsCoveringMap.monodromyPerm_fst_eq_one`: the trivial cover has trivial monodromy
  representation.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §1.3.
-/

public section

namespace IsCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

/-- **Edge case: a fibre with at most one point has trivial monodromy.** This covers both an empty
fibre and a fibre with a single point. -/
@[simp] theorem monodromyPerm_eq_one_of_subsingleton {p : E → X} (hp : IsCoveringMap p) (x : X)
    [Subsingleton (p ⁻¹' {x})] : hp.monodromyPerm x = 1 :=
  MonoidHom.ext fun _ ↦ Subsingleton.elim _ _

variable {F : Type*} [TopologicalSpace F]

/-- **Monodromy of the trivial cover.** For the first projection `X × F → X`, transporting a point
`(x, i)` of the fibre over `x` along a path class from `x` to `y` gives `(y, i)`. -/
@[simp] theorem coe_monodromy_fst (hp : IsCoveringMap (Prod.fst : X × F → X)) {x y : X}
    (a : Path.Homotopic.Quotient x y) (e : (Prod.fst : X × F → X) ⁻¹' {x}) :
    (hp.monodromy a e : X × F) = (y, (e : X × F).2) := by
  obtain ⟨⟨x₀, i⟩, rfl : x₀ = x⟩ := e
  -- `x' ↦ (x', i)` is a continuous section of the projection through `(x, i)`.
  exact congrArg Subtype.val
    (hp.monodromy_section (s := fun x' ↦ (x', i)) (by fun_prop) (fun _ ↦ rfl) a)

/-- **The trivial cover has trivial monodromy representation.** -/
@[simp] theorem monodromyPerm_fst_eq_one (hp : IsCoveringMap (Prod.fst : X × F → X)) (x : X) :
    hp.monodromyPerm x = 1 := by
  refine MonoidHom.ext fun γ ↦ Equiv.ext fun e ↦ Subtype.ext ?_
  rw [coe_monodromyPerm, hp.coe_monodromy_fst, MonoidHom.one_apply, Equiv.Perm.coe_one, id_eq]
  exact Prod.ext e.property.symm rfl

end IsCoveringMap
