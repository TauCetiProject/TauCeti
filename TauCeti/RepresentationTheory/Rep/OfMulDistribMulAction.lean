/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Basic
import TauCeti.RepresentationTheory.Invariants

/-!
# Additive representations from multiplicative distributive actions

Given a multiplicative distributive action of a monoid `G` on a commutative group `M`, Mathlib's
`Rep.ofMulDistribMulAction G M` views `Additive M` as a `ℤ`-linear representation of `G`. This file
supplies negation and fixed-point kernel lemmas for `Rep.ofMulDistribMulAction`:

* `Rep.ofMulDistribMulAction_ρ_eq_neg_of_smul_eq_inv`: an element acting by inversion on `M` acts
  by negation on `Rep.ofMulDistribMulAction G M`;
* `Rep.mem_ker_applyAsHom_sub_of_smul_eq_self`: fixed points of `g : G` in `M` lie in the kernel
  of `ρ(g) - 𝟙`.
-/

public section

open CategoryTheory

namespace Rep

section NormAndAction

variable {G M : Type*}

/-- If `g : G` acts on `M` by inversion, then `g` acts by negation on the additive representation
`Rep.ofMulDistribMulAction G M`. -/
theorem ofMulDistribMulAction_ρ_eq_neg_of_smul_eq_inv [Monoid G] [CommGroup M]
    [MulDistribMulAction G M] {g : G} (hinv : ∀ m : M, g • m = m⁻¹)
    (x : Rep.ofMulDistribMulAction G M) :
    (Rep.ofMulDistribMulAction G M).ρ g x = -x := by
  -- `Rep.toAdditive` is `AddEquiv.refl _`, so `Rep.ofMulDistribMulAction_ρ_apply_apply` applies
  -- at `Rep.toAdditive x` and `Rep.toAdditive_apply` bridges `Additive M` back to `Rep`.
  have h := Rep.ofMulDistribMulAction_ρ_apply_apply g (Rep.toAdditive (M := G) (G := M) x)
  rw [hinv, ofMul_inv, ofMul_toMul, ← map_neg, Rep.toAdditive_apply, Rep.toAdditive_apply] at h
  exact h

/-- An element `a : M` fixed by `g : G` defines an element in the kernel of `ρ(g) - 𝟙` on
`Rep.ofMulDistribMulAction G M`. -/
theorem mem_ker_applyAsHom_sub_of_smul_eq_self [CommMonoid G] [CommGroup M]
    [MulDistribMulAction G M] {g : G} {a : M} (ha : g • a = a) :
    (Rep.toAdditive (M := G) (G := M)).symm (Additive.ofMul a) ∈ LinearMap.ker
      (Rep.applyAsHom (Rep.ofMulDistribMulAction G M) g - 𝟙 _).hom.toLinearMap := by
  rw [LinearMap.mem_ker, Rep.applyAsHom_sub_id_apply, sub_eq_zero]
  -- `Rep.toAdditive` is `AddEquiv.refl _`, so `Rep.ofMulDistribMulAction_ρ_apply_apply` applies at
  -- `Additive.ofMul a` once we rewrite `(Rep.toAdditive).symm (Additive.ofMul a)`.
  have hsymm : (Rep.toAdditive (M := G) (G := M)).symm (Additive.ofMul a) = Additive.ofMul a :=
    (Rep.toAdditive_apply _).symm.trans ((Rep.toAdditive (M := G) (G := M)).apply_symm_apply _)
  rw [hsymm, Rep.ofMulDistribMulAction_ρ_apply_apply, toMul_ofMul, ha]

end NormAndAction

end Rep
