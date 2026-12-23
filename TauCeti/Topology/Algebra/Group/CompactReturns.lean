/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Sequences
import Mathlib.Tactic.Group

/-!
# Compact returns modulo a subgroup

Fix a sequence `g` in a group and translate each term by a conjugate of `p`.
A compact return means that infinitely many translated terms belong to `K * P`
for a compact set `K` and the subgroup `P`.

In a first countable space this is equivalent to convergence along a
subsequence after right multiplication by elements of `P`. The compact
return property passes to continuous homomorphic images. It also passes
to conjugates by powers of an element that normalizes `P`.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Subgroup

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {s : G} {P : Subgroup G} {j : ℕ → ℕ} {g : ℕ → G}

/-- One fixed translate has a compact return modulo the subgroup. -/
def HasCompactReturn (P : Subgroup G) (s : G) (j : ℕ → ℕ) (g : ℕ → G) (p : G) : Prop :=
  ∃ K : Set G, IsCompact K ∧
    ∃ᶠ n in atTop, ∃ q ∈ P, (s ^ j n * p * (s ^ j n)⁻¹) * g n * q ∈ K

theorem not_hasCompactReturn {p : G} :
    ¬ HasCompactReturn P s j g p ↔ ∀ K : Set G, IsCompact K →
      ∀ᶠ n in atTop, ∀ q ∈ P, (s ^ j n * p * (s ^ j n)⁻¹) * g n * q ∉ K := by
  simp only [HasCompactReturn, not_exists, not_and, not_frequently]

theorem HasCompactReturn.map {p : G} (h : HasCompactReturn P s j g p)
    {ρ : G →* H} (hc : Continuous ρ) :
    HasCompactReturn (P.map ρ) (ρ s) j (ρ ∘ g) (ρ p) := by
  obtain ⟨K, hk, hr⟩ := h
  refine ⟨ρ '' K, hk.image hc, hr.mono fun n hn ↦ ?_⟩
  obtain ⟨q, hq, hmem⟩ := hn
  refine ⟨ρ q, Subgroup.mem_map_of_mem ρ hq, _, hmem, ?_⟩
  simp only [map_mul, map_pow, map_inv, Function.comp_apply]

/-- Conjugation by a power of `s` carries the test for the conjugated
translate to the test for `p`. -/
theorem HasCompactReturn.conj [IsTopologicalGroup G] {p : G} {m : ℕ}
    (h : HasCompactReturn P s j g ((s ^ m)⁻¹ * p * s ^ m))
    (hn : s ∈ Subgroup.normalizer (P : Set G)) :
    HasCompactReturn P s j (fun n ↦ s ^ m * g n * (s ^ m)⁻¹) p := by
  obtain ⟨K, hk, hr⟩ := h
  let f (x : G) := s ^ m * x * (s ^ m)⁻¹
  have hf : Continuous f := by unfold f; fun_prop
  refine ⟨f '' K, hk.image hf, hr.mono fun n hn' ↦ ?_⟩
  obtain ⟨q, hq, hmem⟩ := hn'
  refine ⟨_, (Subgroup.mem_normalizer_iff.mp (pow_mem hn m) q).mp hq, _, hmem, ?_⟩
  unfold f
  group

/-- A compact return is equivalent to convergence of a subsequence with
right factors in `P`. -/
theorem hasCompactReturn_iff_exists_subseq [FirstCountableTopology G] {p : G} :
    HasCompactReturn P s j g p ↔
    ∃ (φ : ℕ → ℕ) (q : ℕ → G) (a : G), StrictMono φ ∧ (∀ n, q n ∈ P) ∧
      Tendsto (fun n ↦ (s ^ j (φ n) * p * (s ^ j (φ n))⁻¹) * g (φ n) * q n)
        atTop (𝓝 a) := by
  constructor
  · intro h
    obtain ⟨K, hk, hr⟩ := h
    obtain ⟨u, hu, h⟩ := extraction_of_frequently_atTop hr
    choose v hv hv' using h
    obtain ⟨a, _, r, hr, ht⟩ := hk.tendsto_subseq hv'
    exact ⟨u ∘ r, v ∘ r, a, hu.comp hr, fun n ↦ hv (r n), ht⟩
  · rintro ⟨φ, q, a, hφ, hq, ht⟩
    refine ⟨_, ht.isCompact_insert_range, frequently_atTop.mpr fun n ↦ ?_⟩
    exact ⟨φ n, hφ.id_le n, q n, hq n, Set.mem_insert_of_mem _ (Set.mem_range_self n)⟩

end Subgroup
