/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Connected.Clopen

/-!
# Closed submonoids and finite covers by translates

A closed submonoid of a connected group equals the whole group if a finite family
of its left translates covers the group and it contains a subgroup of finite index
in the subgroup that supplies the translations.

Each translating element has a positive power in the submonoid. Thus each translate
that contains the identity lies in the submonoid. The other translates form a closed
set that misses the identity. This gives an open neighborhood of the identity in the
submonoid.
-/

public section

open Set Filter Topology

/-- Let `M` be a closed submonoid of a connected group. Suppose `M` contains
a subgroup of finite index in `W`. If finitely many left translates of `M`
by elements of `W` cover the group, then `M` is the whole group. -/
theorem Submonoid.eq_top_of_isClosed_of_finiteIndex_cover {G : Type*} [Group G]
    [TopologicalSpace G] [ContinuousMul G] [ConnectedSpace G]
    {W : Subgroup G} {J : Subgroup W} [J.FiniteIndex]
    {M : Submonoid G} (hc : IsClosed (M : Set G)) (hJ : ∀ a ∈ J, a.val ∈ M)
    {n : ℕ} {r : Fin n → W} (hcov : ∀ b : G, ∃ i, (r i).val⁻¹ * b ∈ M) :
    M = ⊤ := by
  have hleft (a : G) : Continuous (fun b : G ↦ a⁻¹ * b) := continuous_const.mul continuous_id
  have hpow (a : W) (ha : a.val⁻¹ ∈ M) : a.val ∈ M := by
    obtain ⟨n, hn, _, hj⟩ :=
      Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.index_ne_zero (H := J)) a
    cases n with
    | zero => exact (lt_irrefl _ hn).elim
    | succ n =>
      have hp := M.mul_mem (M.pow_mem ha n) (hJ _ hj)
      rw [Subgroup.coe_pow, pow_succ, inv_pow, inv_mul_cancel_left] at hp
      exact hp
  have hnear : ∀ᶠ b in 𝓝 (1 : G), ∀ i, (r i).val⁻¹ * b ∈ M → (r i).val ∈ M := by
    apply eventually_all.mpr
    intro i
    by_cases hi : (r i).val ∈ M
    · exact Eventually.of_forall fun _ _ ↦ hi
    have h₁ : (r i).val⁻¹ * 1 ∈ (M : Set G)ᶜ := by
      rw [mul_one]
      exact fun h ↦ hi (hpow _ h)
    have he : ∀ᶠ b in 𝓝 (1 : G), (r i).val⁻¹ * b ∉ M :=
      ((hleft (r i).val).tendsto 1) (hc.isOpen_compl.mem_nhds h₁)
    exact he.mono fun _ hb h ↦ (hb h).elim
  have h₁ : ∀ᶠ b in 𝓝 (1 : G), b ∈ M := by
    filter_upwards [hnear] with b hb
    obtain ⟨i, hi⟩ := hcov b
    simpa only [mul_inv_cancel_left] using M.mul_mem (hb i hi) hi
  have ho : IsOpen (M : Set G) := by
    refine isOpen_iff_mem_nhds.mpr fun a ha ↦ ?_
    have ht : Tendsto (fun b : G ↦ a⁻¹ * b) (𝓝 a) (𝓝 1) := by
      simpa only [inv_mul_cancel] using (hleft a).tendsto a
    exact (ht.eventually h₁).mono fun b hb ↦ by
      have hprod := M.mul_mem ha hb
      rw [mul_inv_cancel_left] at hprod
      exact hprod
  have he := IsClopen.eq_univ ⟨hc, ho⟩ ⟨1, M.one_mem⟩
  exact SetLike.coe_injective (he.trans Submonoid.coe_top.symm)
