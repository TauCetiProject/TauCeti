/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.OpenSubgroup

import Mathlib.Topology.Algebra.UniformConvergence

/-!
# Uniform groups: finite products of convergent families, and complete subgroups

In a commutative uniform group, a finite product of families converging locally uniformly on a
set converges locally uniformly to the product of the limits
(`TendstoLocallyUniformlyOn.finsetProd`, additively `TendstoLocallyUniformlyOn.finsetSum`).
Families converging uniformly on a set, or uniformly, also admit finite products
(`Finset.tendstoUniformlyOn_prod` and `Finset.tendstoUniformly_prod`) and finite sums
(`Finset.tendstoUniformlyOn_sum` and `Finset.tendstoUniformly_sum`).

A subgroup of a complete group which is a neighbourhood of the identity is complete
(`Subgroup.completeSpace_of_mem_nhds_one`, additively `AddSubgroup.completeSpace_of_mem_nhds_zero`).
Conversely, a left-uniform group with a complete neighbourhood of the identity is complete
(`IsLeftUniformGroup.completeSpace_of_isComplete_mem_nhds_one`, additively
`IsLeftUniformAddGroup.completeSpace_of_isComplete_mem_nhds_zero`).
-/

public section

open Filter Topology

variable {α ι κ X : Type*} [UniformSpace α] [CommGroup α] [IsUniformGroup α] [TopologicalSpace X]
  {l : Filter ι} {s : Set X}

/-- A finite product of families converging locally uniformly on `s` converges locally uniformly on
`s` to the product of the limits. -/
@[to_additive /-- A finite sum of families converging locally uniformly on `s` converges locally
uniformly on `s` to the sum of the limits. -/]
theorem TendstoLocallyUniformlyOn.finsetProd {F : κ → ι → X → α} {f : κ → X → α} (t : Finset κ)
    (h : ∀ k ∈ t, TendstoLocallyUniformlyOn (F k) (f k) l s) :
    TendstoLocallyUniformlyOn (fun i x => ∏ k ∈ t, F k i x) (fun x => ∏ k ∈ t, f k x) l s := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using
      (tendsto_const_nhds (x := (1 : α)) (f := l)).tendstoUniformlyOn_const s
        |>.tendstoLocallyUniformlyOn
  | insert a t ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a t)).fun_mul
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

/-- A finite product of families converging uniformly on `s` converges uniformly on `s` to the
product of the limits. -/
@[to_additive /-- A finite sum of families converging uniformly on `s` converges uniformly on `s`
to the sum of the limits. -/]
theorem Finset.tendstoUniformlyOn_prod {X : Type*} {s : Set X} {F : κ → ι → X → α} {f : κ → X → α}
    (t : Finset κ) (h : ∀ k ∈ t, TendstoUniformlyOn (F k) (f k) l s) :
    TendstoUniformlyOn (fun i x ↦ ∏ k ∈ t, F k i x) (fun x ↦ ∏ k ∈ t, f k x) l s := by
  have hbundled k hk : Tendsto (fun i ↦ UniformOnFun.ofFun {s} (F k i)) l
      (nhds (UniformOnFun.ofFun {s} (f k))) :=
    UniformOnFun.tendsto_iff_tendstoUniformlyOn.2 <| Set.forall_mem_singleton.2 (h k hk)
  simpa only [Function.comp_def, ← UniformOnFun.ofFun_prod, UniformOnFun.toFun_ofFun,
    Finset.prod_fn] using UniformOnFun.tendsto_iff_tendstoUniformlyOn.1
      (tendsto_finsetProd t hbundled) s (Set.mem_singleton s)

/-- A finite product of families converging uniformly converges uniformly to the product of the
limits. -/
@[to_additive /-- A finite sum of families converging uniformly converges uniformly to the sum
of the limits. -/]
theorem Finset.tendstoUniformly_prod {X : Type*} {F : κ → ι → X → α} {f : κ → X → α}
    (t : Finset κ) (h : ∀ k ∈ t, TendstoUniformly (F k) (f k) l) :
    TendstoUniformly (fun i x ↦ ∏ k ∈ t, F k i x) (fun x ↦ ∏ k ∈ t, f k x) l :=
  tendstoUniformlyOn_univ.1 <| t.tendstoUniformlyOn_prod fun k hk ↦
    tendstoUniformlyOn_univ.2 (h k hk)

/-- A subgroup of a complete group which is a neighbourhood of the identity is open, hence closed,
and therefore complete. -/
@[to_additive /-- An additive subgroup of a complete additive group which is a neighbourhood of zero
is open, hence closed, and therefore complete. -/]
theorem Subgroup.completeSpace_of_mem_nhds_one {G : Type*} [Group G] [UniformSpace G]
    [SeparatelyContinuousMul G] [CompleteSpace G] (H : Subgroup G) (hH : (H : Set G) ∈ 𝓝 1) :
    CompleteSpace H :=
  (H.isClosed_of_isOpen (H.isOpen_of_mem_nhds hH)).completeSpace_coe

/-- **A left-uniform group with a complete neighbourhood of the identity is complete.** Every
Cauchy filter eventually lies in a left translate `x • s` of the complete neighbourhood `s`, and
left translation is a uniform inducing map. -/
@[to_additive
/-- **A left-uniform additive group with a complete neighbourhood of zero is complete.** Every
Cauchy filter eventually lies in a left translate `x +ᵥ s` of the complete neighbourhood `s`, and
left translation is a uniform inducing map. -/]
theorem IsLeftUniformGroup.completeSpace_of_isComplete_mem_nhds_one {G : Type*} [Group G]
    [UniformSpace G] [IsLeftUniformGroup G] {s : Set G} (hs : IsComplete s)
    (hsn : s ∈ 𝓝 (1 : G)) : CompleteSpace G where
  complete {f} hf := by
    have : f.NeBot := hf.1
    obtain ⟨x, hx⟩ : ∃ x, ∀ᶠ y in f, x⁻¹ * y ∈ s := by
      rw [cauchy_iff_le, uniformity_eq_comap_inv_mul_nhds_one, ← tendsto_iff_comap] at hf
      exact (hf.eventually_mem hsn).curry.exists
    have hind : IsUniformInducing (fun y : G ↦ x * y) := ⟨by
      rw [uniformity_eq_comap_inv_mul_nhds_one, Filter.comap_comap]
      congr 1
      ext ⟨a, b⟩
      simp⟩
    have hxs : IsComplete ((x * ·) '' s) := (isComplete_image_iff hind).mpr hs
    have hxf : (x * ·) '' s ∈ f := by
      filter_upwards [hx] with y hy
      exact ⟨x⁻¹ * y, hy, mul_inv_cancel_left x y⟩
    obtain ⟨l, -, hl⟩ := hxs f hf (Filter.le_principal_iff.mpr hxf)
    exact ⟨l, hl⟩

/-- A left-uniform group is complete if and only if a subgroup that is a neighbourhood of the
identity is complete. -/
@[to_additive /-- A left-uniform additive group is complete if and only if an additive subgroup
that is a neighbourhood of zero is complete. -/]
theorem Subgroup.completeSpace_iff_of_mem_nhds_one {G : Type*} [Group G] [UniformSpace G]
    [IsLeftUniformGroup G] (H : Subgroup G) (hH : (H : Set G) ∈ 𝓝 1) :
    CompleteSpace H ↔ CompleteSpace G :=
  ⟨fun _ ↦ IsLeftUniformGroup.completeSpace_of_isComplete_mem_nhds_one
      (completeSpace_coe_iff_isComplete.mp ‹_›) hH,
    fun _ ↦ H.completeSpace_of_mem_nhds_one hH⟩
