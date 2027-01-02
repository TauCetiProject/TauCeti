/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Instances.Int
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Open subgroups of finite index in a group with a degree

Let `W` be a group with homomorphisms `j : W →* G` to a topological group and `d : W →* ℤ`, and give
`W` the topology induced by `w ↦ (j w, d w)`, with `ℤ` discrete. The Weil group of a local field or
of a function field is of this kind, where `G` is the Galois group. An open subgroup of `W`, for
example the kernel of `d`, need not contain the preimage of a neighbourhood of `1` in `G`. This file
proves that it does if it has finite index, provided that the degree is divisible by any given
integer near `1`.

## Main results

* `Topology.IsInducing.exists_openSubgroup_comap_le`: an open subgroup of finite index contains the
  preimage of an open subgroup of `G`.
-/

public section

open Filter Topology

/-- **Open subgroups of finite index and a degree.** Let `G` be a nonarchimedean group and let the
topology of `W` be induced by homomorphisms `j : W →* G` and `d : W →* ℤ`, with `ℤ` discrete.
Suppose that for every `n ≠ 0` the degree `d w` is divisible by `n` if `j w` is close to `1`. Then
every open subgroup of finite index in `W` contains the preimage of an open subgroup of `G`. -/
theorem Topology.IsInducing.exists_openSubgroup_comap_le {W G : Type*} [Group W]
    [TopologicalSpace W] [Group G] [TopologicalSpace G] [NonarchimedeanGroup G] {j : W →* G}
    {d : W →* Multiplicative ℤ} (h : IsInducing (j.prod d))
    (hd : ∀ n : ℕ, n ≠ 0 → ∃ V ∈ 𝓝 (1 : G), ∀ w, j w ∈ V → (n : ℤ) ∣ (d w).toAdd)
    {U : Subgroup W} (hU : IsOpen (U : Set W)) [U.FiniteIndex] :
    ∃ V : OpenSubgroup G, V.toSubgroup.comap j ≤ U := by
  -- By definition of the topology, `U` contains the `w` of degree `0` with `j w` in some `V₀`.
  obtain ⟨V₀, hV₀⟩ : ∃ V₀ : OpenSubgroup G, ∀ w, j w ∈ V₀ → d w = 1 → w ∈ U := by
    have h1 := hU.mem_nhds (one_mem U)
    rw [h.nhds_eq_comap, map_one, Prod.one_eq_mk, nhds_prod_eq, nhds_discrete (Multiplicative ℤ),
      prod_pure] at h1
    obtain ⟨S, hS, hSU⟩ := h1
    obtain ⟨V₀, hV₀⟩ := NonarchimedeanGroup.is_nonarchimedean _ hS
    exact ⟨V₀, fun w hw hdw ↦ hSU (by simpa [hdw] using hV₀ hw)⟩
  -- The degrees of the preimage of `V₀` are the multiples of the degree of some `w₀`.
  set n := U.normalCore.index
  have hn (w : W) : w ^ n ∈ U := U.normalCore_le (U.normalCore.pow_index_mem w)
  obtain ⟨⟨_, w₀, hw₀, rfl⟩, hgen⟩ :=
    (inferInstance : IsCyclic ((V₀.toSubgroup.comap j).map d)).exists_generator
  have hgen' (w : W) (hw : j w ∈ V₀) : ∃ m : ℤ, d w = d w₀ ^ m := by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hgen ⟨d w, w, hw, rfl⟩)
    exact ⟨m, (congrArg Subtype.val hm).symm⟩
  by_cases h0 : d w₀ = 1
  · exact ⟨V₀, fun w hw ↦ hV₀ w hw <| by
      obtain ⟨m, hm⟩ := hgen' w hw
      rw [hm, h0, one_zpow]⟩
  -- Close to `1` they are multiples of the degree of `w₀ ^ n`, which lies in `U`.
  obtain ⟨V, hV, hVd⟩ := hd ((d w₀).toAdd.natAbs * n)
    (mul_ne_zero (by simpa using h0) Subgroup.FiniteIndex.index_ne_zero)
  obtain ⟨V₁, hV₁⟩ := NonarchimedeanGroup.is_nonarchimedean _ hV
  refine ⟨V₀ ⊓ V₁, fun w hw ↦ ?_⟩
  obtain ⟨m, hm⟩ := hgen' w hw.1
  obtain ⟨t, rfl⟩ : (n : ℤ) ∣ m := by
    have := hVd w (hV₁ hw.2)
    rw [hm, toAdd_zpow, smul_eq_mul, mul_comm m, Nat.cast_mul, Int.natCast_natAbs] at this
    exact (mul_dvd_mul_iff_left (by simpa using h0)).1
      ((mul_dvd_mul_right (self_dvd_abs _) _).trans this)
  have hwV : j w ∈ V₀ := hw.1
  have hw₀V : j w₀ ∈ V₀ := hw₀
  have h1 : w * ((w₀ ^ n) ^ t)⁻¹ ∈ U := hV₀ _
    (by simpa using mul_mem hwV (inv_mem (zpow_mem (pow_mem hw₀V n) t)))
    (by simp [hm, zpow_mul])
  simpa using mul_mem h1 (zpow_mem (hn w₀) t)
