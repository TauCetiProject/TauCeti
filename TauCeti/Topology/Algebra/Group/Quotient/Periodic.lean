/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Group.Subgroup
public import TauCeti.GroupTheory.Coset.Basic
public import TauCeti.GroupTheory.QuotientGroup.LiftPeriodic

/-!
# Continuous periodic functions read on representatives

A continuous function `g` on a topological group `G` that is invariant under right multiplication
by a subgroup `s` gives a continuous function `q ↦ g q.out` on `G ⧸ s`, where `q.out` is the chosen
representative of `q`: it agrees with `g` on the cosets (`QuotientGroup.apply_out_mk`), and `G ⧸ s`
carries the quotient topology. For the same reason the function `QuotientGroup.liftPeriodic s g hg`
that `g` induces on `G ⧸ s` is continuous.

Likewise a continuous function that is invariant under left multiplication by a subgroup `H` gives a
continuous function `q ↦ f q.out` on the space `H \ G` of right cosets.

A continuous function that is invariant under left multiplication by `K` and under right
multiplication by a normal subgroup `S` is invariant under each normal subgroup in the closure of
`K ⊔ S`.

## Main results

* `QuotientGroup.continuous_apply_out`, `QuotientAddGroup.continuous_apply_out`: continuity of
  `q ↦ g q.out`.
* `QuotientGroup.continuous_liftPeriodic`, `QuotientAddGroup.continuous_liftPeriodic`: continuity
  of the induced function.
* `QuotientGroup.continuous_uncurry_apply_out`, `QuotientAddGroup.continuous_uncurry_apply_out`:
  continuity of `(x, q) ↦ F x q.out` on `X × G ⧸ s` for a continuous family of periodic functions.
* `Subgroup.continuous_apply_out_of_forall_mul_eq`,
  `Subgroup.continuous_uncurry_apply_out_of_forall_mul_eq`, with their additive forms: the analogues
  for left `H`-invariant functions and `H \ G`, where the parameter is the second variable.
* `Subgroup.apply_mul_eq_of_le_topologicalClosure_sup`,
  `AddSubgroup.apply_add_eq_of_le_topologicalClosure_sup`: invariance under the normal subgroups in
  the closure of `K ⊔ S`.
-/

public section

namespace QuotientGroup

variable {G α : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace α] {s : Subgroup G}

/-- A continuous function invariant under right multiplication by `s` is continuous on
representatives of `G ⧸ s`. -/
@[to_additive /-- A continuous `s`-periodic function is continuous on representatives of
`G ⧸ s`. -/]
theorem continuous_apply_out {g : G → α} (hg_cont : Continuous g)
    (hg : ∀ a, ∀ v ∈ s, g (a * v) = g a) :
    Continuous fun q : G ⧸ s ↦ g (Quotient.out q) :=
  (isQuotientMap_mk s).continuous_iff.2 <| by
    simpa only [Function.comp_def, apply_out_mk hg] using hg_cont

/-- The function induced on `G ⧸ s` by a continuous function invariant under right multiplication
by `s` is continuous. -/
@[to_additive /-- The function induced on `G ⧸ s` by a continuous `s`-periodic function is
continuous. -/]
theorem continuous_liftPeriodic {g : G → α} (hg_cont : Continuous g)
    (hg : ∀ a, ∀ v ∈ s, g (a * v) = g a) : Continuous (liftPeriodic s g hg) :=
  (isQuotientMap_mk s).continuous_iff.2 <| by rwa [liftPeriodic_comp_mk]

/-- **Representatives with a parameter.** If `F` is continuous on `X × G` and each `F x` is
invariant under right multiplication by `s`, then `(x, q) ↦ F x q.out` is continuous on
`X × G ⧸ s`. -/
@[to_additive /-- **Representatives with a parameter.** If `F` is continuous on `X × G` and each
`F x` is invariant under addition of elements of `s`, then `(x, q) ↦ F x q.out` is continuous on
`X × G ⧸ s`. -/]
theorem continuous_uncurry_apply_out [SeparatelyContinuousMul G] {X : Type*} [TopologicalSpace X]
    {F : X → G → α} (hF : ∀ x g, ∀ h ∈ s, F x (g * h) = F x g)
    (hc : Continuous (Function.uncurry F)) :
    Continuous fun p : X × G ⧸ s ↦ F p.1 p.2.out := by
  rw [← (IsOpenQuotientMap.id.prodMap isOpenQuotientMap_mk).continuous_comp_iff]
  refine hc.congr fun ⟨x, g⟩ ↦ ?_
  simp only [Function.comp_apply, Prod.map_apply, id_eq, Function.uncurry_apply_pair,
    apply_out_mk (hF x)]

end QuotientGroup

namespace Subgroup

open MulAction

/-- A continuous function on `G × Y` that is left `H`-invariant in the first variable is continuous
as a function on `(H \ G) × Y`. -/
@[to_additive /-- A continuous function on `G × Y` that is left `H`-invariant in the first variable
is continuous as a function on `(H \ G) × Y`. -/]
theorem continuous_uncurry_apply_out_of_forall_mul_eq {G X Y : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [TopologicalSpace X] [TopologicalSpace Y] (H : Subgroup G)
    {f : G → Y → X}
    (hf : ∀ (h : H) (g : G), f (h * g) = f g) (hc : Continuous fun p : G × Y ↦ f p.1 p.2) :
    Continuous fun p : orbitRel.Quotient H G × Y ↦ f p.1.out p.2 := by
  have hq : IsOpenQuotientMap (Quotient.mk (orbitRel H G)) := isOpenQuotientMap_quotientMk
  refine (hq.prodMap (.id (X := Y))).isQuotientMap.continuous_iff.2 (hc.congr fun p ↦ ?_)
  exact (congr_fun (QuotientGroup.apply_out_mk_rightRel (fun h hh ↦ hf ⟨h, hh⟩) p.1) p.2).symm

/-- A continuous left `H`-invariant function on `G` is continuous as a function on `H \ G`. -/
@[to_additive /-- A continuous left `H`-invariant function on `G` is continuous as a function on
`H \ G`. -/]
theorem continuous_apply_out_of_forall_mul_eq {G X : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] (H : Subgroup G) {f : G → X}
    (hf : ∀ (h : H) (g : G), f (h * g) = f g) (hc : Continuous f) :
    Continuous fun q : orbitRel.Quotient H G ↦ f q.out :=
  isQuotientMap_quotient_mk'.continuous_iff.2
    (hc.congr fun g ↦ (QuotientGroup.apply_out_mk_rightRel (fun h hh ↦ hf ⟨h, hh⟩) g).symm)

/-- Let `F` be a continuous function that is invariant under left multiplication by `K` and under
right multiplication by the normal subgroup `S`. Then it is invariant under right multiplication by
each normal subgroup in the closure of `K ⊔ S`. -/
@[to_additive /-- Let `F` be a continuous function that is invariant under left addition of `K` and
under right addition of the normal subgroup `S`. Then it is invariant under right addition of each
normal subgroup in the closure of `K ⊔ S`. -/]
theorem apply_mul_eq_of_le_topologicalClosure_sup {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace X] [T0Space X] {K S N : Subgroup G} [S.Normal]
    [N.Normal] (hN : N ≤ (K ⊔ S).topologicalClosure) {F : G → X} (hF : Continuous F)
    (hK : ∀ k ∈ K, ∀ x, F (k * x) = F x) (hS : ∀ s ∈ S, ∀ x, F (x * s) = F x) {y : G}
    (hy : y ∈ N) (x : G) : F (x * y) = F x := by
  have hKS (z : G) (hz : z ∈ K ⊔ S) (x : G) : F (z * x) = F x := by
    obtain ⟨k, hk, s, hs, rfl⟩ := mem_sup_of_normal_right.1 hz
    rw [mul_assoc, hK k hk]
    simpa [mul_assoc] using hS _ (‹S.Normal›.conj_mem' s hs x) x
  have hN' (z : G) (hz : z ∈ N) (x : G) : F x ⤳ F (z * x) :=
    specializes_iff_mem_closure.2 <| map_mem_closure (f := fun w ↦ F (w * x))
      (hF.comp (continuous_mul_const x)) (hN hz) fun w hw ↦ hKS w hw x
  -- This for an element of `N` and for its inverse gives equality.
  have hz := ‹N.Normal›.conj_mem y hy x
  have h₁ : F (x * y) ⤳ F x := by simpa [mul_assoc] using hN' _ (inv_mem hz) (x * y)
  have h₂ : F x ⤳ F (x * y) := by simpa using hN' _ hz x
  exact (h₁.antisymm h₂).eq

end Subgroup
