/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree

import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.GroupTheory.Index
import TauCeti.GroupTheory.Index.Exact

/-!
# Cocycles with specified trivialisations on a group action

For a `G`-set `X`, consider a continuous function `z : G → M` together with a function
`f : X → M` satisfying `g • f x = f (g • x) + z g`. The function `z` must vanish on a
specified set `I`. The trivialisation `f` is part of the data, not just an existence
condition. If `X` is nonempty, the compatibility law forces `z` to be a cocycle.

The functor in the coefficient group is left exact. For finite counts, the middle term
is therefore counted by the kernel and the image of the coefficient projection, without
assuming that every trivialised cocycle lifts.

## Main definitions and results

* `TauCeti.ContCohomology.trivializedCocycles X I M`: the group `Triv_{X,I}(M)` of pairs `(f, z)`.
* `TauCeti.ContCohomology.HasFewTrivializedCocycles X I M k`: `0 < #Triv_{X,I}(M) ≤ #M ^ k`.
* `TauCeti.ContCohomology.TrivializedCocycles.snd_mem_Z1`: for `X` nonempty, `z` is a cocycle.
* `TauCeti.ContCohomology.TrivializedCocycles.ext_of_fst_eq`: for `X` nonempty, a trivialised
  cocycle is determined by its trivialisation.
* `TauCeti.ContCohomology.TrivializedCocycles.map_exact`,
  `TauCeti.ContCohomology.TrivializedCocycles.natCard_eq_natCard_mul_natCard_range`: left
  exactness in the coefficients, and `#Triv(N) = #Triv(M) · #(image of Triv(N) in Triv(P))` for a
  short exact sequence `0 → M → N → P → 0` of finite modules; with
  `TauCeti.ContCohomology.TrivializedCocycles.natCard_eq_natCard_mul_natCard_of_surjective`,
  `#Triv(N) = #Triv(M) · #Triv(P)` once every trivialised cocycle of `P` lifts.
* `TauCeti.ContCohomology.TrivializedCocycles.hasFewTrivializedCocycles_of_exact`,
  `TauCeti.ContCohomology.TrivializedCocycles.natCard_eq_pow_of_exact`,
  `TauCeti.ContCohomology.TrivializedCocycles.map_surjective_of_natCard_eq_pow`: if `M` and `P`
  have few trivialised cocycles with exponent `k`, so has `N`; if moreover `#Triv(N) = #N ^ k`,
  then `#Triv(M) = #M ^ k`, `#Triv(P) = #P ^ k`, and every trivialised cocycle of `P` lifts.
* `TauCeti.ContCohomology.TrivializedCocycles.exists_mem_of_bijective_orbitRel`: a cocycle that
  vanishes on `I` and is a coboundary on the stabiliser of one point in each orbit extends to a
  trivialised cocycle with prescribed values at those points.

## References

* The formulation follows `New.DiscreteModule.trivializedCocycles`,
  `New.DiscreteModule.trivializedCocycles.card_eq_of_isShortExact` and
  `New.DiscreteModule.trivialisedCocycles.exists_mem_of_orbit_reps` in
  `grh/src/Lib/ClassField/GreenbergWiles/SplitPrimeReciprocity.lean` of
  https://github.com/lsernau/grh-lean at commit `72fead1` (Apache 2.0, Copyright 2026 Anthropic,
  PBC).
-/

public section

namespace TauCeti.ContCohomology

variable {G : Type*} [Monoid G] [TopologicalSpace G]

/-- A trivialised cocycle consists of a function on `X` and a continuous function on `G`
vanishing on `I`, related by the trivialisation law. No cocycle condition is imposed when
`X` is empty. -/
def trivializedCocycles (X : Type*) [MulAction G X] (I : Set G) (M : Type*)
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [DistribMulAction G M] :
    AddSubgroup ((X → M) × (G → M)) where
  carrier := {p | Continuous p.2 ∧ (∀ g ∈ I, p.2 g = 0) ∧
    ∀ g x, g • p.1 x = p.1 (g • x) + p.2 g}
  zero_mem' := ⟨continuous_const, by simp, by simp⟩
  add_mem' := by
    rintro p q ⟨hp, hpI, hpX⟩ ⟨hq, hqI, hqX⟩
    refine ⟨hp.add hq, fun g hg ↦ by simp [hpI g hg, hqI g hg], fun g x ↦ ?_⟩
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add, hpX, hqX]
    abel
  neg_mem' := by
    rintro p ⟨hp, hpI, hpX⟩
    exact ⟨hp.neg, fun g hg ↦ by simp [hpI g hg], fun g x ↦ by simp [hpX, smul_neg, add_comm]⟩

variable {X M N P : Type*} [MulAction G X]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [DistribMulAction G M]
  {I : Set G}

/-- Membership in the group of trivialised cocycles is continuity and vanishing for the
second component, and the trivialisation identity for the two components together. -/
@[simp]
theorem mem_trivializedCocycles_iff {p : (X → M) × (G → M)} :
    p ∈ trivializedCocycles X I M ↔ Continuous p.2 ∧ (∀ g ∈ I, p.2 g = 0) ∧
      ∀ g x, g • p.1 x = p.1 (g • x) + p.2 g := (Iff.rfl)

/-- The trivialised cocycles are finite in number, and their count is at most the `k`-th
power of the coefficient group order. This excludes the infinite case of `Nat.card`. -/
def HasFewTrivializedCocycles (X : Type*) [MulAction G X] (I : Set G) (M : Type*)
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [DistribMulAction G M]
    (k : ℕ) : Prop :=
  Nat.card (trivializedCocycles X I M) ∈ Set.Ioc 0 (Nat.card M ^ k)

/-- A count in the indicated positive interval characterizes having few trivialised cocycles. -/
theorem hasFewTrivializedCocycles_iff {k : ℕ} : HasFewTrivializedCocycles X I M k ↔
    0 < Nat.card (trivializedCocycles X I M) ∧
      Nat.card (trivializedCocycles X I M) ≤ Nat.card M ^ k := (Iff.rfl)

namespace TrivializedCocycles

/-- Two trivialised cocycles with equal components are equal. -/
theorem ext {p q : trivializedCocycles X I M} (h₁ : p.val.1 = q.val.1) (h₂ : p.val.2 = q.val.2) :
    p = q :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- The cocycle component of a trivialised cocycle is continuous. -/
theorem continuous_val_snd (p : trivializedCocycles X I M) : Continuous p.val.2 :=
  p.property.1

/-- The cocycle component of a trivialised cocycle vanishes on `I`. -/
theorem snd_eq_zero (p : trivializedCocycles X I M) {g : G} (hg : g ∈ I) : p.val.2 g = 0 :=
  p.property.2.1 g hg

/-- The trivialisation law `g • f x = f (g • x) + z g` of a trivialised cocycle `(f, z)`. -/
theorem smul_fst (p : trivializedCocycles X I M) (g : G) (x : X) :
    g • p.val.1 x = p.val.1 (g • x) + p.val.2 g :=
  p.property.2.2 g x

/-- For `X` nonempty, a trivialised cocycle is determined by its trivialisation. -/
theorem ext_of_fst_eq [Nonempty X] {p q : trivializedCocycles X I M}
    (h : p.val.1 = q.val.1) : p = q := by
  obtain ⟨y⟩ := ‹Nonempty X›
  refine ext h (funext fun g ↦ add_left_cancel (a := p.val.1 (g • y)) ?_)
  rw [← smul_fst, h, smul_fst]

/-- On a nonempty `G`-set, comparing the trivialisation identities for `g`, `h` and `gh`
gives the cocycle identity for the second component. -/
theorem snd_mem_Z1 [Nonempty X] (p : trivializedCocycles X I M) :
    p.val.2 ∈ Z1 G M := by
  obtain ⟨hc, _, h⟩ := mem_trivializedCocycles_iff.mp p.property
  obtain ⟨x⟩ := ‹Nonempty X›
  refine mem_Z1_iff.mpr ⟨hc, fun g k ↦ ?_⟩
  have he := (h (g * k) x).symm
  rw [mul_smul g k (p.val.1 x), h k x, smul_add, h g (k • x), add_assoc, mul_smul] at he
  simpa only [add_comm ((p.val.2) g)] using add_left_cancel he

variable [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N] [DistribMulAction G N]

/-- Apply an equivariant continuous coefficient homomorphism to both components. -/
def map (u : M →+[G] N) (hu : Continuous u) :
    trivializedCocycles X I M →+ trivializedCocycles X I N where
  toFun p := ⟨(u ∘ p.val.1, u ∘ p.val.2), mem_trivializedCocycles_iff.mpr <| by
    obtain ⟨hc, hI, hX⟩ := mem_trivializedCocycles_iff.mp p.property
    exact ⟨hu.comp hc, fun g hg ↦ by simp [hI g hg],
      fun g x ↦ by simpa only [Function.comp_apply, map_smul, map_add] using congrArg u (hX g x)⟩⟩
  map_zero' := by apply Subtype.ext; ext <;> simp
  map_add' p q := by apply Subtype.ext; ext <;> simp

/-- The coefficient map acts by postcomposition on both components. -/
@[simp] theorem val_map (u : M →+[G] N) (hu : Continuous u) (p : trivializedCocycles X I M) :
    (map u hu p).val = (u ∘ p.val.1, u ∘ p.val.2) := (rfl)

/-- An injective coefficient map is still injective on trivialised cocycles. -/
theorem map_injective (u : M →+[G] N) (hu : Continuous u) (hi : Function.Injective u) :
    Function.Injective (map (X := X) (I := I) u hu) := by
  intro p q h
  have hv := congrArg Subtype.val h
  rw [val_map, val_map] at hv
  exact ext (funext fun x ↦ hi (congrFun (congrArg Prod.fst hv) x))
    (funext fun g ↦ hi (congrFun (congrArg Prod.snd hv) g))

/-- The identity coefficient map induces the identity on trivialised cocycles. -/
@[simp] theorem map_id : map (X := X) (I := I) (DistribMulActionHom.id G : M →+[G] M)
    continuous_id = AddMonoidHom.id _ :=
  AddMonoidHom.ext fun _ ↦ Subtype.ext rfl

variable [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P] [DistribMulAction G P]

/-- Successive changes of coefficients act by the composite coefficient map. -/
@[simp] theorem map_comp (u : M →+[G] N) (v : N →+[G] P) (hu : Continuous u) (hv : Continuous v) :
    map (X := X) (I := I) (v.comp u) (hv.comp hu) = (map v hv).comp (map u hu) :=
  AddMonoidHom.ext fun _ ↦ Subtype.ext rfl

/-- Trivialised cocycles are left exact in the coefficients: if the first map is a
topological embedding, a pair killed by the second map lifts through the first. -/
theorem map_exact {u : M →+[G] N} {v : N →+[G] P} (hu : Topology.IsEmbedding u)
    (hv : Continuous v) (he : Function.Exact u v) :
    Function.Exact (map (X := X) (I := I) u hu.continuous) (map v hv) := by
  intro p
  constructor
  · intro hp
    have hp' := congrArg Subtype.val hp
    rw [val_map] at hp'
    have h₁ (x : X) : v (p.val.1 x) = 0 := congrFun (congrArg Prod.fst hp') x
    have h₂ (g : G) : v (p.val.2 g) = 0 := congrFun (congrArg Prod.snd hp') g
    choose f hf using fun x ↦ (he (p.val.1 x)).mp (h₁ x)
    choose z hz using fun g ↦ (he (p.val.2 g)).mp (h₂ g)
    obtain ⟨hc, hI, hX⟩ := mem_trivializedCocycles_iff.mp p.property
    have hcomp : u ∘ z = p.val.2 := funext hz
    refine ⟨⟨(f, z), mem_trivializedCocycles_iff.mpr ⟨hu.isInducing.continuous_iff.mpr
      (hcomp ▸ hc), fun g hg ↦ hu.injective (by rw [hz, hI g hg, map_zero]), fun g x ↦ ?_⟩⟩, ?_⟩
    · exact hu.injective (by simpa only [map_smul, map_add, hf, hz] using hX g x)
    · exact Subtype.ext ((val_map ..).trans (Prod.ext (funext hf) hcomp))
  · rintro ⟨q, rfl⟩
    exact ext (funext fun _ ↦ (he _).mpr ⟨_, rfl⟩) (funext fun _ ↦ (he _).mpr ⟨_, rfl⟩)

/-- The count in the middle term is the count on the left times the order of the image
in the right term. The right coefficient map need not be surjective. -/
theorem natCard_eq_natCard_mul_natCard_range {u : M →+[G] N} {v : N →+[G] P}
    (hu : Topology.IsEmbedding u) (hv : Continuous v) (he : Function.Exact u v) :
    Nat.card (trivializedCocycles X I N) = Nat.card (trivializedCocycles X I M) *
      Nat.card (map (X := X) (I := I) v hv).range := by
  have h := map_exact (X := X) (I := I) hu hv he
  have hk : (map (X := X) (I := I) v hv).ker = (map u hu.continuous).range :=
    AddSubgroup.ext fun p ↦ h p
  rw [← AddSubgroup.card_ker_mul_card_range (map v hv), hk,
    Nat.card_congr (AddMonoidHom.ofInjective (map_injective u hu.continuous hu.injective)).toEquiv]

/-- Once every trivialised cocycle of the right term lifts, the count in the middle term is the
product of the outer counts. -/
theorem natCard_eq_natCard_mul_natCard_of_surjective {u : M →+[G] N} {v : N →+[G] P}
    (hu : Topology.IsEmbedding u) (hv : Continuous v) (he : Function.Exact u v)
    (h : Function.Surjective (map (X := X) (I := I) v hv)) :
    Nat.card (trivializedCocycles X I N) =
      Nat.card (trivializedCocycles X I M) * Nat.card (trivializedCocycles X I P) := by
  rw [natCard_eq_natCard_mul_natCard_range hu hv he, AddMonoidHom.range_eq_top.mpr h,
    AddSubgroup.card_top]

variable {u : M →+[G] N} {v : N →+[G] P} (hu : Topology.IsEmbedding u) (hv : Continuous v)
  (he : Function.Exact u v) (hs : Function.Surjective v) {k : ℕ}
  (hM : HasFewTrivializedCocycles X I M k) (hP : HasFewTrivializedCocycles X I P k)

omit [TopologicalSpace G] [IsTopologicalAddGroup M] [IsTopologicalAddGroup N] [TopologicalSpace P]
  [IsTopologicalAddGroup P] in
include hu he hs in
/-- The orders of the coefficient groups in a short exact sequence multiply. -/
private theorem natCard_eq_natCard_mul_natCard_coeff : Nat.card N = Nat.card M * Nat.card P :=
  AddMonoidHom.card_eq_card_mul_card_of_exact u.toAddMonoidHom v.toAddMonoidHom hu.injective
    (AddSubgroup.ext fun n ↦ (he n).symm) hs

include hu hv he hs hM hP

/-- In a short exact sequence of coefficients, if the outer terms have few trivialised cocycles
with exponent `k`, so has the middle term. -/
theorem hasFewTrivializedCocycles_of_exact : HasFewTrivializedCocycles X I N k := by
  obtain ⟨hM₀, hM₁⟩ := hasFewTrivializedCocycles_iff.mp hM
  obtain ⟨hP₀, hP₁⟩ := hasFewTrivializedCocycles_iff.mp hP
  have := Nat.finite_of_card_ne_zero hP₀.ne'
  have hcount := natCard_eq_natCard_mul_natCard_range (X := X) (I := I) hu hv he
  have hrange := AddSubgroup.card_le_card_addGroup (map (X := X) (I := I) v hv).range
  refine hasFewTrivializedCocycles_iff.mpr ⟨?_, ?_⟩
  · rw [hcount]
    exact Nat.mul_pos hM₀ Nat.card_pos
  · rw [natCard_eq_natCard_mul_natCard_coeff hu he hs, mul_pow, hcount]
    exact Nat.mul_le_mul hM₁ (hrange.trans hP₁)

/-- The core count: if the middle bound is attained, the left bound and the bound on the image in
the right term are attained. -/
private theorem natCard_range_eq_pow_of_exact
    (hN : Nat.card (trivializedCocycles X I N) = Nat.card N ^ k) :
    Nat.card (trivializedCocycles X I M) = Nat.card M ^ k ∧
      Nat.card (map (X := X) (I := I) v hv).range = Nat.card P ^ k := by
  obtain ⟨hM₀, hM₁⟩ := hasFewTrivializedCocycles_iff.mp hM
  obtain ⟨hP₀, hP₁⟩ := hasFewTrivializedCocycles_iff.mp hP
  have := Nat.finite_of_card_ne_zero hP₀.ne'
  have hbound := (AddSubgroup.card_le_card_addGroup (map (X := X) (I := I) v hv).range).trans hP₁
  have hr₀ : 0 < Nat.card (map (X := X) (I := I) v hv).range := Nat.card_pos
  rw [natCard_eq_natCard_mul_natCard_coeff hu he hs, mul_pow,
    natCard_eq_natCard_mul_natCard_range (X := X) (I := I) hu hv he] at hN
  exact (mul_eq_mul_iff_eq_and_eq_of_pos' hM₁ hbound (hM₀.trans_le hM₁) hr₀).mp hN

/-- In a short exact sequence of coefficients whose outer terms have few trivialised cocycles with
exponent `k`, if the middle bound is attained then both outer bounds are attained. -/
theorem natCard_eq_pow_of_exact (hN : Nat.card (trivializedCocycles X I N) = Nat.card N ^ k) :
    Nat.card (trivializedCocycles X I M) = Nat.card M ^ k ∧
      Nat.card (trivializedCocycles X I P) = Nat.card P ^ k := by
  have hP' := hasFewTrivializedCocycles_iff.mp hP
  have := Nat.finite_of_card_ne_zero hP'.1.ne'
  obtain ⟨hleft, hright⟩ := natCard_range_eq_pow_of_exact hu hv he hs hM hP hN
  refine ⟨hleft, le_antisymm hP'.2 ?_⟩
  rw [← hright]
  exact AddSubgroup.card_le_card_addGroup _

/-- In a short exact sequence of coefficients whose outer terms have few trivialised cocycles with
exponent `k`, if the middle bound is attained then every trivialised cocycle of the right term
lifts to the middle term. -/
theorem map_surjective_of_natCard_eq_pow
    (hN : Nat.card (trivializedCocycles X I N) = Nat.card N ^ k) :
    Function.Surjective (map (X := X) (I := I) v hv) := by
  have := Nat.finite_of_card_ne_zero (hasFewTrivializedCocycles_iff.mp hP).1.ne'
  rw [← AddMonoidHom.range_eq_top]
  exact AddSubgroup.eq_top_of_card_eq _
    ((natCard_range_eq_pow_of_exact hu hv he hs hM hP hN).2.trans
      (natCard_eq_pow_of_exact hu hv he hs hM hP hN).2.symm)

end TrivializedCocycles
end TauCeti.ContCohomology

namespace TauCeti.ContCohomology.TrivializedCocycles

open MulAction

variable {G : Type*} [Group G] [TopologicalSpace G] {X M : Type*} [MulAction G X]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [DistribMulAction G M]
  {I : Set G}

/-- Let the points `x i` represent the `G`-orbits of `X`, and let `z` be a continuous cocycle
vanishing on `I`. If `z g = g • m i - m i` for every `g` in the stabiliser of `x i`, then `z` has
a trivialisation `f` on all of `X` with `f (x i) = m i`. The other values are forced: for
`y = s • x i`, `f y = s • m i - z s`. -/
theorem exists_mem_of_bijective_orbitRel {ι : Sort*} {x : ι → X}
    (hx : Function.Bijective (Quotient.mk (orbitRel G X) ∘ x)) {z : G → M} (hz : z ∈ Z1 G M)
    (hI : ∀ g ∈ I, z g = 0) (m : ι → M)
    (hstab : ∀ i, ∀ g ∈ stabilizer G (x i), z g = g • m i - m i) :
    ∃ f : X → M, (f, z) ∈ trivializedCocycles X I M ∧ ∀ i, f (x i) = m i := by
  obtain ⟨hzc, hz⟩ := mem_Z1_iff.mp hz
  have index_unique (i j : ι) (g : G) (hg : g • x j = x i) : i = j :=
    hx.injective (Quotient.sound ⟨g, hg⟩)
  -- The value `a • m j - z a` depends only on the point `a • x j`.
  have h_well (j : ι) (a b : G) (hab : a • x j = b • x j) :
      a • m j - z a = b • m j - z b := by
    have h_fix : (b⁻¹ * a) • x j = x j := by rw [mul_smul, hab, inv_smul_smul]
    have hza : z a = b • z (b⁻¹ * a) + z b := by rw [← hz, mul_inv_cancel_left]
    rw [hza, hstab j _ h_fix, smul_sub, ← mul_smul, mul_inv_cancel_left]
    abel
  -- Write each point as `y = s y • x (i y)`.
  have exists_rep (y : X) : ∃ i, ∃ g : G, g • x i = y := by
    obtain ⟨i, hi⟩ := hx.surjective ⟦y⟧
    exact ⟨i, Quotient.exact hi.symm⟩
  choose i s hs using exists_rep
  refine ⟨fun y ↦ s y • m (i y) - z (s y),
    mem_trivializedCocycles_iff.mpr ⟨hzc, hI, fun g y ↦ ?_⟩, fun j ↦ ?_⟩
  · have h_point : (g * s y) • x (i y) = g • y := by rw [mul_smul, hs]
    have h_index : i (g • y) = i y := index_unique _ _ ((s (g • y))⁻¹ * (g * s y)) <| by
      rw [mul_smul, h_point, inv_smul_eq_iff, hs]
    have h_value : s (g • y) • m (i y) - z (s (g • y)) = (g * s y) • m (i y) - z (g * s y) :=
      h_well (i y) _ _ (by rw [h_point, ← h_index, hs])
    dsimp only
    rw [h_index, h_value, hz, mul_smul, smul_sub]
    abel
  · have h_index : j = i (x j) := index_unique _ _ (s (x j)) (hs _)
    have h_fix := hs (x j)
    rw [← h_index] at h_fix
    dsimp only
    rw [← h_index, hstab j _ h_fix, sub_sub_cancel]

end TauCeti.ContCohomology.TrivializedCocycles
