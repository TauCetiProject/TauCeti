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
import TauCeti.RingTheory.Invariant.Basic
import TauCeti.RingTheory.TensorProduct.Maps
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Invariants under base change

Let a finitely generated group act by algebra automorphisms on `B/R`. If every fixed element
comes from `R`, then after flat base change to `S` every fixed element of `S ⊗[R] B` comes
from `S`. This gives the fixed-ring condition for base change of Galois groups.
The same holds for every model `C` of the base change of `B` with an action of the group by
`S`-algebra automorphisms which extends that on `B` (`TauCeti.Algebra.IsInvariant.of_isPushout`).

For a group whose order is invertible in `S`, no flatness is needed: a fixed element of `S ⊗[R] B`
is a trace, and traces come from `S`. If moreover `R` is a subring of `B`, then `S` is a subring
of `S ⊗[R] B`.

## Main results

* `TauCeti.Algebra.IsInvariant.baseChange`: invariants commute with flat base change.
* `TauCeti.Algebra.IsInvariant.of_isPushout`: the same for any model of the base change.
* `TauCeti.Algebra.IsInvariant.baseChange_of_isUnit_card`: invariants commute with base change to a
  ring in which the order of the group is invertible.
* `TauCeti.Algebra.IsInvariant.faithfulSMul_baseChange_of_isUnit_card`: in the latter case the base
  change of the inclusion of the ring of invariants is injective.

## Implementation notes

We use `Algebra.TensorProduct.rightMulSemiringAction` on the second factor and
`Representation.mem_range_lTensor_subtype_iff_fixed_baseChange_of_fg`
for the underlying linear representation.
-/

public section

open TensorProduct

attribute [local instance] Algebra.TensorProduct.rightMulSemiringAction

section Flat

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
flat map `R → S`, with an action of a finitely generated group `G` by `S`-algebra automorphisms
which extends that on `B`. If every fixed element of `B` comes from `R`, then every fixed element of
`C` comes from `S`. -/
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

end Flat

section Card

variable (G R B S : Type*) [Group G] [CommRing R] [CommRing S] [Algebra R S]

/-- Scalar extension to a ring in which the order of the group is invertible preserves the property
that every fixed element is a scalar. -/
theorem TauCeti.Algebra.IsInvariant.baseChange_of_isUnit_card [Ring B] [Algebra R B]
    [MulSemiringAction G B] [SMulCommClass G R B] [Algebra.IsInvariant R B G]
    (hG : IsUnit (Nat.card G : S)) : Algebra.IsInvariant S (S ⊗[R] B) G := by
  cases subsingleton_or_nontrivial S
  · have := Module.subsingleton S (S ⊗[R] B)
    exact ⟨fun _ _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  have := TauCeti.finite_of_natCast_card_ne_zero hG.ne_zero
  have := Fintype.ofFinite G
  obtain ⟨c, hc⟩ := TauCeti.MulSemiringAction.exists_sum_smul_eq_one_of_isUnit_card
    (B := S ⊗[R] B) hG
  refine TauCeti.Algebra.IsInvariant.of_sum_smul_eq_one hc fun z ↦ ?_
  induction z with
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by simp only [map_add, ha, hb, smul_add, Finset.sum_add_distrib]⟩
  | tmul s b =>
    obtain ⟨r, hr⟩ := Algebra.IsInvariant.isInvariant (A := R) (G := G) (∑ g : G, g • b)
      (smul_sum_smul (G := G) · b)
    exact ⟨r • s, by simp only [Algebra.TensorProduct.rightMulSemiringAction_smul_tmul,
      ← tmul_sum, ← hr, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, Algebra.algebraMap_eq_smul_one r, smul_tmul]⟩

include G in
/-- If `R` is the ring of invariants of a group acting on `B` whose order is invertible in `S`, then
`S` injects into `S ⊗[R] B`: the trace `B → R` maps `1` to the order of the group. -/
theorem TauCeti.Algebra.IsInvariant.faithfulSMul_baseChange_of_isUnit_card [Ring B] [Algebra R B]
    [MulSemiringAction G B] [SMulCommClass G R B] [Algebra.IsInvariant R B G] [FaithfulSMul R B]
    (hG : IsUnit (Nat.card G : S)) : FaithfulSMul S (S ⊗[R] B) := by
  rw [faithfulSMul_iff_algebraMap_injective]
  cases subsingleton_or_nontrivial S
  · exact Function.injective_of_subsingleton _
  have := TauCeti.finite_of_natCast_card_ne_zero hG.ne_zero
  have := Fintype.ofFinite G
  let t := TauCeti.MulSemiringAction.traceCoord (R := R) G (1 : B)
  have ht : t 1 = Nat.card G := FaithfulSMul.algebraMap_injective R B (by
    simp [t, TauCeti.MulSemiringAction.algebraMap_traceCoord])
  have h (s : S) : TensorProduct.rid R S (t.lTensor S (algebraMap S (S ⊗[R] B) s)) =
      Nat.card G * s := by
    simp [ht, Algebra.TensorProduct.algebraMap_apply, Algebra.smul_def]
  exact fun a b hab ↦ hG.mul_left_cancel (by rw [← h, ← h, hab])

end Card
