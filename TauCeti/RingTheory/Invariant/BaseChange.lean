/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Invariant.Defs
public import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.RepresentationTheory.BaseChange
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Invariants under flat base change

Let a finitely generated group act by algebra automorphisms on `B/R`. If every fixed element
comes from `R`, then after flat base change to `S` every fixed element of `S ⊗[R] B` comes
from `S`. This gives the fixed-ring condition for base change of Galois groups.

We use `Algebra.TensorProduct.rightMulSemiringAction` on the second factor and
`Representation.mem_range_lTensor_subtype_iff_fixed_baseChange_of_fg`
for the underlying linear representation.
-/

public section

open TensorProduct

attribute [local instance] Algebra.TensorProduct.rightMulSemiringAction

variable (G R B S : Type*) [Group G] [Monoid.FG G] [CommRing R] [Ring B] [Algebra R B]
  [CommRing S] [Algebra R S] [MulSemiringAction G B]

/-- Flat scalar extension preserves the property that every fixed element is a scalar. -/
theorem TauCeti.Algebra.IsInvariant.baseChange [SMulCommClass G R B] [Module.Flat R S]
    [Algebra.IsInvariant R B G] :
    Algebra.IsInvariant S (S ⊗[R] B) G := by
  let ρ := Representation.ofDistribMulAction R G B
  refine ⟨fun z hz ↦ ?_⟩
  have hbot (b : B) : b ∈ (⊥ : Subalgebra R B).toSubmodule ↔ ∀ g, ρ g b = b := by
    rw [Subalgebra.mem_toSubmodule, Algebra.mem_bot]
    refine ⟨?_, Algebra.IsInvariant.isInvariant b⟩
    rintro ⟨r, rfl⟩ g
    exact smul_algebraMap g r
  have hfix (g : G) : ρ.baseChange S g z = z := by
    have hg := hz g
    rw [Algebra.TensorProduct.rightMulSemiringAction_smul_def,
      AlgHom.coe_tensorProduct_map_id] at hg
    have hρ : ρ g = (MulSemiringAction.toAlgHom R B g).toLinearMap :=
      LinearMap.ext fun b ↦ by simp [ρ]
    rw [Representation.baseChange_apply, hρ]
    exact hg
  have h := (ρ.mem_range_lTensor_subtype_iff_fixed_baseChange_of_fg _ hbot).2 hfix
  apply Algebra.mem_bot.mp
  rw [← Subalgebra.baseChange_bot (R := R), ← Subalgebra.mem_toSubmodule,
    Subalgebra.toSubmodule_baseChange]
  simpa only [Submodule.baseChange, LinearMap.mem_range, LinearMap.baseChange_eq_lTensor] using h
