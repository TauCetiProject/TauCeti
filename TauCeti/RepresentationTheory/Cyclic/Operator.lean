/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RepresentationTheory.Basic
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.GroupTheory.GroupAction.Hom

/-!
# The representation of a finite cyclic group given by one operator

Let `g` generate a finite group `G`, and let `T` be an endomorphism of a module `V` with
`T ^ orderOf g = 1`. This file defines the representation of `G` on `V` in which `g` acts by `T`.
If `G` also acts on scalars `E` of `V`, and `T` is semilinear for the action of `g` on `E`, then
every element of `G` acts semilinearly.

`AddEquiv.cyclicRepresentation` treats the standard group `Multiplicative (ZMod m)` and an additive
automorphism. Here the group and its generator are given, for example a Galois group with a
Frobenius element.

## Main declarations

* `Representation.ofForallMemZpowers`: the representation in which the generator `g` acts by `T`.
* `Representation.ofForallMemZpowers_apply_gen_pow`: the power `g ^ n` acts by `T^[n]`.
* `Representation.ofForallMemZpowers_apply_smul`: the action is semilinear if `T` is.
-/

public section

namespace Representation

variable {k G V : Type*} [Semiring k] [Group G] [Finite G] [AddCommMonoid V] [Module k V]
  {g : G} (hg : ∀ x, x ∈ Subgroup.zpowers g) {T : Module.End k V} (hT : T ^ orderOf g = 1)

/-- If `g` generates the finite group `G` and `T ^ orderOf g = 1`, the representation of `G` in
which `g` acts by `T`. -/
noncomputable def ofForallMemZpowers : Representation k G V :=
  (Units.coeHom _).comp <| monoidHomOfForallMemZpowers hg <|
    orderOf_dvd_of_pow_eq_one (Units.pow_ofPowEqOne hT (orderOf_pos g).ne')

/-- The generator `g` acts by `T`. -/
@[simp]
theorem ofForallMemZpowers_apply_gen : ofForallMemZpowers hg hT g = T := by
  rw [ofForallMemZpowers, MonoidHom.comp_apply, monoidHomOfForallMemZpowers_apply_gen,
    Units.coeHom_apply, Units.val_ofPowEqOne]

/-- The power `g ^ n` acts by the `n`-th iterate of `T`. -/
theorem ofForallMemZpowers_apply_gen_pow (n : ℕ) (v : V) :
    ofForallMemZpowers hg hT (g ^ n) v = T^[n] v := by
  rw [map_pow, ofForallMemZpowers_apply_gen, pow_apply_eq_iterate]

/-- If `T` is semilinear for the action of the generator `g` on `E`, every element `x` of `G` acts
semilinearly for its own action on `E`. -/
theorem ofForallMemZpowers_apply_smul {E : Type*} [MulAction G E] [SMul E V]
    (hS : ∀ (a : E) (v : V), T (a • v) = (g • a) • T v) (x : G) (a : E) (v : V) :
    ofForallMemZpowers hg hT x (a • v) = (x • a) • ofForallMemZpowers hg hT x v := by
  obtain ⟨n, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.1 (mem_powers_iff_mem_zpowers.2 (hg x))
  rw [ofForallMemZpowers_apply_gen_pow, ofForallMemZpowers_apply_gen_pow, ← smul_iterate_apply]
  exact TauCeti.iterate_smul_of_equivariant hS a v n

end Representation
