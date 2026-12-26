/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Basis

/-!
# The Koszul differential on one exterior basis vector

The coordinate formula only involves the finite set of indices of that vector.
-/

public section

namespace Module.Basis

open TauCeti

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [LinearOrder ι]
  (b : Module.Basis ι R M) (φ : Module.Dual R M)

/-- Only the indices in the exterior product contribute to its differential,
even if the ambient basis has infinitely many indices. -/
theorem koszulDifferential_basis_eq_sum {n : ℕ} (s : Set.powersetCard ι (n + 1)) :
    koszulDifferential φ n (b.exteriorPower (n + 1) s) =
      ∑ i ∈ s.val, φ (b i) • koszulDifferential (b.coord i) n (b.exteriorPower (n + 1) s) := by
  let g := ∑ i ∈ s.val, φ (b i) • b.coord i
  have h (i : ι) (hi : i ∈ s.val) : g (b i) = φ (b i) := by
    simp [g, LinearMap.sum_apply, Module.Basis.coord_apply, Finsupp.single_apply, hi]
  have hd : koszulDifferential φ n (b.exteriorPower (n + 1) s) =
      koszulDifferential g n (b.exteriorPower (n + 1) s) := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, koszulDifferential_ιMulti,
      koszulDifferential_ιMulti]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s
      (Set.powersetCard.ofFinEmbEquiv.symm s j)).mp ⟨j, rfl⟩
    rw [Function.comp_apply, h _ hj]
  rw [hd, ← koszulDifferentialₗ_apply]
  unfold g
  rw [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, LinearMap.smul_apply,
    koszulDifferentialₗ_apply]

end Module.Basis
