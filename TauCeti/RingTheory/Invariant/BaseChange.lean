/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Invariant.Defs
public import Mathlib.RingTheory.IsTensorProduct
public import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.RepresentationTheory.BaseChange
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Invariants under flat base change

Let a finitely generated group act by algebra automorphisms on `B/R`. If every fixed element
comes from `R`, then after flat base change to `S` every fixed element of `S ⊗[R] B` comes
from `S`. This gives the fixed-ring condition for base change of Galois groups.
The same holds for every model `C` of the base change of `B` whose action of the group extends that
on `B` (`TauCeti.Algebra.IsInvariant.of_isPushout`). If moreover `R` is a subring of `B`, then `S`
is a subring of `C` (`Algebra.IsPushout.algebraMap_injective_of_flat`), so that `S` is the ring of
invariants of `C`.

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

/-- **Invariants of a flat base change.** Let `C` be the base change of the `R`-algebra `B` along a
flat map `R → S`, with an action of `G` by `S`-algebra automorphisms which extends that on `B`. If
every fixed element of `B` comes from `R`, then every fixed element of `C` comes from `S`. -/
theorem TauCeti.Algebra.IsInvariant.of_isPushout (R B : Type*) {G S C : Type*} [Group G]
    [Monoid.FG G] [CommRing R] [CommRing B] [CommRing S] [CommRing C] [Algebra R B] [Algebra R S]
    [Algebra S C] [Algebra B C] [Algebra R C] [IsScalarTower R S C] [IsScalarTower R B C]
    [Algebra.IsPushout R S B C] [Module.Flat R S] [MulSemiringAction G B] [SMulCommClass G R B]
    [MulSemiringAction G C] [SMulCommClass G S C] [Algebra.IsInvariant R B G]
    (h : ∀ (g : G) (b : B), algebraMap B C (g • b) = g • algebraMap B C b) :
    Algebra.IsInvariant S C G := by
  let e := Algebra.IsPushout.equiv R S B C
  have he (g : G) (z : S ⊗[R] B) : e (g • z) = g • e z := by
    induction z with
    | add x y hx hy => simp [hx, hy]
    | tmul s b =>
      simp [e, Algebra.IsPushout.equiv_tmul, smul_mul', h, smul_algebraMap]
  have := TauCeti.Algebra.IsInvariant.baseChange G R B S
  refine ⟨fun c hc ↦ ?_⟩
  obtain ⟨s, hs⟩ := Algebra.IsInvariant.isInvariant (A := S) (G := G) (e.symm c) fun g ↦
    e.injective (by rw [he, e.apply_symm_apply, hc])
  exact ⟨s, by rw [← e.commutes, hs, e.apply_symm_apply]⟩

/-- An injective ring homomorphism `R → B` stays injective after a flat base change `R → S`. -/
theorem Algebra.IsPushout.algebraMap_injective_of_flat (R B : Type*) {S C : Type*}
    [CommRing R] [CommRing B] [CommRing S] [CommRing C] [Algebra R B] [Algebra R S] [Algebra S C]
    [Algebra B C] [Algebra R C] [IsScalarTower R S C] [IsScalarTower R B C]
    [Algebra.IsPushout R S B C] [Module.Flat R S] (h : Function.Injective (algebraMap R B)) :
    Function.Injective (algebraMap S C) := by
  have key : ⇑(algebraMap S C) = Algebra.IsPushout.equiv R S B C ∘
      (Algebra.TensorProduct.includeLeft : S →ₐ[S] S ⊗[R] B) :=
    funext fun s ↦ by simp [Algebra.IsPushout.equiv_tmul]
  rw [key]
  exact (Algebra.IsPushout.equiv R S B C).injective.comp
    (Algebra.TensorProduct.includeLeft_injective h)
