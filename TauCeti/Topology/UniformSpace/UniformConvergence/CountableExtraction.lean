/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Order.Filter.CountableExtraction

/-!
# Subsequences realizing countably many uniform limits

Countably many uniform limits along a filter `l` on `ℕ` hold along one strictly increasing
sequence when `l ⊓ cofinite` is nontrivial and the target uniformities are countably generated.
This applies in particular to limits constructed along a nonprincipal ultrafilter.
The proof uses the countable membership extraction API, based on Mathlib's
`Filter.subseq_tendsto_of_neBot`.
-/

public section

open Filter Set
open scoped Uniformity

namespace Filter

variable {l : Filter ℕ}

/-- Countably many uniform limits on sets along a filter on `ℕ` whose intersection with cofinite
is nontrivial hold along one strictly increasing sequence, when the uniformities of the targets
are countably generated. -/
theorem exists_strictMono_forall_tendstoUniformlyOn (hl : (l ⊓ cofinite).NeBot)
    {ι : Type*} [Countable ι] {α β : ι → Type*} [∀ m, UniformSpace (β m)]
    [∀ m, (𝓤 (β m)).IsCountablyGenerated] {F : ∀ m, ℕ → α m → β m} {G : ∀ m, α m → β m}
    {s : ∀ m, Set (α m)} (h : ∀ m, TendstoUniformlyOn (F m) (G m) l (s m)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ m, TendstoUniformlyOn (fun j ↦ F m (φ j)) (G m) atTop (s m) := by
  choose B hB using fun m ↦ (𝓤 (β m)).exists_antitone_basis
  obtain ⟨φ, hφ, hmem⟩ := exists_strictMono_forall_eventually_mem hl
    (T := fun p : ι × ℕ ↦ {i | ∀ x ∈ s p.1, (G p.1 x, F p.1 i x) ∈ B p.1 p.2})
    fun p ↦ h p.1 _ ((hB p.1).mem p.2)
  refine ⟨φ, hφ, fun m V hV ↦ ?_⟩
  obtain ⟨k, hk⟩ := (hB m).mem_iff.1 hV
  filter_upwards [hmem (m, k)] with j hj x hx
  exact hk (hj x hx)

end Filter
