/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Sequences

/-!
# Compact returns modulo a subgroup

A sequence has a compact return modulo a subgroup if right multiplication
by elements of the subgroup takes infinitely many terms into a single
compact set. The negation describes escape from all compact sets modulo
the subgroup.

In a first countable space, a compact return gives a convergent subsequence
after right multiplication. Continuous homomorphisms preserve returns.
Conjugation by any element of the normalizer preserves the subgroup.

## References

This criterion isolates the topological part of the escape argument for
measures invariant under unipotent groups in G. A. Margulis and G. M. Tomanov,
*Invariant measures for actions of unipotent groups over local fields on
homogeneous spaces*, Invent. Math. 116 (1994), Proposition 8.3 and
Corollary 8.4, pp. 378–380.
-/

public section

open Set Filter
open scoped Topology

namespace Subgroup

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {P : Subgroup G} {x : ℕ → G}

/-- Infinitely many terms return to a fixed compact set modulo the subgroup. -/
def HasCompactReturn (P : Subgroup G) (x : ℕ → G) : Prop :=
  ∃ K : Set G, IsCompact K ∧ ∃ᶠ n in atTop, ∃ q ∈ P, x n * q ∈ K

/-- A compact return allows a different right factor for each term. -/
theorem hasCompactReturn_iff :
    HasCompactReturn P x ↔
      ∃ K : Set G, IsCompact K ∧ ∃ᶠ n in atTop, ∃ q ∈ P, x n * q ∈ K := Iff.rfl

/-- Without a compact return, the terms eventually leave every compact set
for every choice of right factors in the subgroup. -/
theorem not_hasCompactReturn_iff :
    ¬ HasCompactReturn P x ↔ ∀ K : Set G, IsCompact K →
      ∀ᶠ n in atTop, ∀ q ∈ P, x n * q ∉ K := by
  simp only [hasCompactReturn_iff, not_exists, not_and, not_frequently]

/-- A continuous homomorphism sends a compact return to a compact return
modulo the image subgroup. -/
theorem HasCompactReturn.map (h : HasCompactReturn P x) {ρ : G →* H} (hc : Continuous ρ) :
    HasCompactReturn (P.map ρ) (ρ ∘ x) := by
  obtain ⟨K, hk, hr⟩ := hasCompactReturn_iff.mp h
  refine hasCompactReturn_iff.mpr ⟨ρ '' K, hk.image hc, hr.mono fun n hn ↦ ?_⟩
  obtain ⟨q, hq, hmem⟩ := hn
  exact ⟨ρ q, Subgroup.mem_map_of_mem ρ hq, _, hmem, map_mul ρ _ _⟩

/-- Conjugation of the sequence by a normalizer element preserves compact
returns modulo the same subgroup. -/
theorem HasCompactReturn.conj [SeparatelyContinuousMul G] {c : G}
    (h : HasCompactReturn P x) (hc : c ∈ Subgroup.normalizer (P : Set G)) :
    HasCompactReturn P (fun n ↦ c * x n * c⁻¹) := by
  have ht := h.map (ρ := (MulAut.conj c : G →* G)) (IsTopologicalGroup.continuous_conj c)
  rw [mem_normalizer_iff_map_conj_eq.mp hc] at ht
  simpa only [Function.comp_def, MonoidHom.coe_ofClass, MulAut.conj_apply] using ht

/-- A compact return is equivalent to convergence of a subsequence with
right factors in the subgroup. -/
theorem hasCompactReturn_iff_exists_subseq [FirstCountableTopology G] :
    HasCompactReturn P x ↔
    ∃ (φ : ℕ → ℕ) (q : ℕ → G) (a : G), StrictMono φ ∧ (∀ n, q n ∈ P) ∧
      Tendsto (fun n ↦ x (φ n) * q n) atTop (𝓝 a) := by
  rw [hasCompactReturn_iff]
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
