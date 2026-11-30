/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import TauCeti.GroupTheory.SpecificGroups.Cyclic.Carry
import Mathlib.Tactic.Abel
import TauCeti.Algebra.GroupAction.TypeTags
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Basic
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.CyclicCarry.Basic

/-!
# Cyclic representatives of unbundled `2`-cocycles

For any `2`-cocycle `f` on a finite cyclic group `G = ⟨g⟩` with values in an additive
(respectively multiplicative) `G`-module, summing `f (x, g)` over `x : G` produces a `G`-invariant
element `a` (`TauCeti.smul_sum_apply_eq_of_isCocycle₂`), and `f` differs from the carry cocycle of
`a` (or `0`/`1` in order one) by a coboundary (`TauCeti.exists_isCoboundary₂_sub_cyclicAddCarry`,
`TauCeti.exists_isMulCoboundary₂_cyclicCarry_div`). Both continuous finite-cyclic cohomology
(`TauCeti.ContCohomology.explicitH2CyclicEquiv`) and cyclic crossed products
(`TauCeti.TwoCocycle.exists_cohomologous_cyclic`) consume this shared unbundled argument.

## Main results

* `TauCeti.isCoboundary₂_of_sum_eq_sum_smul`: a `2`-cocycle whose sum `∑ x, f (x, g)` lies in
  the image of the norm is a `2`-coboundary.
* `TauCeti.exists_isCoboundary₂_sub_cyclicAddCarry`,
  `TauCeti.exists_isMulCoboundary₂_cyclicCarry_div`: every `2`-cocycle on a finite cyclic group
  differs from a carry cocycle of a fixed element by a `2`-coboundary.
-/

public section

namespace TauCeti

section Representative

variable {G M : Type*} [Group G] [Fintype G] [AddCommGroup M]

private noncomputable def cyclicPrimitive [SMul G M] (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (f : G × G → M) (b : M) (x : G) : M :=
  f (1, 1) + ∑ i ∈ Finset.range (cyclicLog g hg x), (g ^ i • b - f (g ^ i, g))

private theorem cyclicPrimitive_mul [DistribMulAction G M] (g : G)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (f : G × G → M) (b : M)
    (hb : ∑ x : G, f (x, g) = ∑ x : G, x • b) (x : G) :
    cyclicPrimitive g hg f b (x * g) = x • b + cyclicPrimitive g hg f b x - f (x, g) := by
  let k := cyclicLog g hg x
  have hk : k < orderOf g := cyclicLog_lt g hg x
  have hx : g ^ k = x := pow_cyclicLog g hg x
  have hxg : x * g = g ^ (k + 1) := by rw [← hx, pow_succ]
  rw [cyclicPrimitive, cyclicPrimitive, hxg, cyclicLog_pow]
  by_cases hnext : k + 1 < orderOf g
  · rw [Nat.mod_eq_of_lt hnext, Finset.sum_range_succ, hx]
    abel
  · have hkn : k + 1 = orderOf g := by omega
    rw [hkn, Nat.mod_self, Finset.sum_range_zero, add_zero]
    have htotal : ∑ i ∈ Finset.range (orderOf g), (g ^ i • b - f (g ^ i, g)) = 0 := by
      rw [Finset.sum_sub_distrib, sum_range_orderOf_eq_sum g hg (fun y ↦ y • b),
        sum_range_orderOf_eq_sum g hg (fun y ↦ f (y, g)), ← hb, sub_self]
    rw [← hkn, Finset.sum_range_succ, hx] at htotal
    calc
      f (1, 1) = 0 + f (1, 1) := (zero_add _).symm
      _ = ((∑ i ∈ Finset.range k, (g ^ i • b - f (g ^ i, g))) + (x • b - f (x, g))) +
          f (1, 1) := congrArg (· + f (1, 1)) htotal.symm
      _ = x • b + (f (1, 1) + ∑ i ∈ Finset.range k, (g ^ i • b - f (g ^ i, g))) - f (x, g) := by
        abel

/-- A `2`-cocycle on a finite cyclic group whose sum `∑ x, f (x, g)` lies in the image of the
group norm is a `2`-coboundary. -/
theorem isCoboundary₂_of_sum_eq_sum_smul [DistribMulAction G M] (g : G)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) {f : G × G → M} (hf : groupCohomology.IsCocycle₂ f)
    {b : M} (hb : ∑ x : G, f (x, g) = ∑ x : G, x • b) :
    groupCohomology.IsCoboundary₂ f := by
  set c := cyclicPrimitive g hg f b
  have hrec : ∀ x : G, c (x * g) = x • b + c x - f (x, g) := cyclicPrimitive_mul g hg f b hb
  have hcg : c g = b := by
    have h := hrec 1
    have hc1 : c 1 = f (1, 1) := by simp [c, cyclicPrimitive]
    rw [one_mul, one_smul, hc1, groupCohomology.map_one_fst_of_isCocycle₂ hf g] at h
    simpa using h
  refine ⟨c, fun x y ↦ ?_⟩
  have hcob : groupCohomology.IsCocycle₂ (fun p : G × G ↦ p.1 • c p.2 - c (p.1 * p.2) + c p.1) :=
    fun p q r ↦ by
      simp only [smul_sub, smul_add, ← mul_smul, mul_assoc]
      abel
  exact congrFun (isCocycle₂_ext_of_forall_mem_zpowers g hg hcob hf fun z ↦ by
    dsimp only
    rw [hcg, hrec z]
    abel) (x, y)

end Representative

section ExistsRepresentative

variable {G M : Type*} [Group G] [Finite G]

/-- **Every `2`-cocycle on a finite cyclic group is cohomologous to a carry cocycle.** -/
theorem exists_isCoboundary₂_sub_cyclicAddCarry [AddCommGroup M] [DistribMulAction G M] {g : G}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) {f : G × G → M} (hf : groupCohomology.IsCocycle₂ f) :
    ∃ a : M, (∀ x : G, x • a = a) ∧
      groupCohomology.IsCoboundary₂ (f - cyclicAddCarry g hg a) := by
  classical
  let _ := Fintype.ofFinite G
  by_cases hn : orderOf g = 1
  · have hg1 : g = 1 := orderOf_eq_one_iff.1 hn
    have htriv : ∀ x : G, x = 1 := fun x ↦ by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg x)
      simp [hg1]
    have hsum : ∑ x : G, f (x, g) = ∑ x : G, x • f (1, 1) := by
      rw [Fintype.sum_eq_single 1 fun x hx ↦ absurd (htriv x) hx,
        Fintype.sum_eq_single 1 (fun x hx ↦ absurd (htriv x) hx), hg1, one_smul]
    refine ⟨0, fun _ ↦ smul_zero _, ?_⟩
    have hzero : cyclicAddCarry g hg (0 : M) = 0 := by ext p; simp [cyclicAddCarry_apply]
    rw [hzero, sub_zero]
    exact isCoboundary₂_of_sum_eq_sum_smul g hg hf hsum
  · have hn' : 1 < orderOf g := by have := orderOf_pos g; omega
    let a : M := ∑ x : G, f (x, g)
    have ha : ∀ x : G, x • a = a := smul_sum_apply_eq_of_isCocycle₂ g hf
    refine ⟨a, ha, isCoboundary₂_of_sum_eq_sum_smul g hg (b := 0) ?_ ?_⟩
    · intro x y z
      have h1 := hf x y z
      have h2 := isCocycle₂_cyclicAddCarry hg ha x y z
      simp only [Pi.sub_apply, smul_sub]
      rw [sub_add_sub_comm, sub_add_sub_comm, h1, h2]
    · simp only [Pi.sub_apply, Finset.sum_sub_distrib, sum_cyclicAddCarry hg hn' a,
        smul_zero, Finset.sum_const_zero, a, sub_self]

/-- **Every multiplicative `2`-cocycle on a finite cyclic group is cohomologous to a cyclic carry
cocycle.** -/
theorem exists_isMulCoboundary₂_cyclicCarry_div [CommGroup M] [MulDistribMulAction G M] {g : G}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) {f : G × G → M} (hf : groupCohomology.IsMulCocycle₂ f) :
    ∃ a : M, g • a = a ∧
      groupCohomology.IsMulCoboundary₂ (fun p ↦ cyclicCarry g hg a p / f p) := by
  let f' : G × G → Additive M := fun p ↦ Additive.ofMul (f p)
  have hf' : groupCohomology.IsCocycle₂ f' := fun x y z ↦
    congrArg Additive.ofMul (hf x y z)
  obtain ⟨a', ha', c, hc⟩ := exists_isCoboundary₂_sub_cyclicAddCarry hg hf'
  refine ⟨Additive.toMul a', congrArg Additive.toMul (ha' g), fun x ↦ Additive.toMul (-c x),
    fun x y ↦ ?_⟩
  have hadd : x • (-c y) - (-c (x * y)) + (-c x) =
      cyclicAddCarry g hg a' (x, y) - f' (x, y) := by
    have h : -(x • c y - c (x * y) + c x) = cyclicAddCarry g hg a' (x, y) - f' (x, y) := by
      rw [hc x y, Pi.sub_apply, neg_sub]
    rw [← h, smul_neg]
    abel
  have hmul := congrArg Additive.toMul hadd
  simpa only [f', cyclicCarry_eq_toMul_cyclicAddCarry, ofMul_toMul, toMul_add, toMul_sub,
    Additive.toMul_smul, toMul_ofMul] using hmul

end ExistsRepresentative

end TauCeti
