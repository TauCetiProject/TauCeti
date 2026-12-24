/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
public import TauCeti.RepresentationTheory.IsPermutation
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Permutation.Basic

/-!
# Continuous `H¹` of permutation modules

Let `G` be a topological group whose open subgroups have finite index, such as a compact group or
any subgroup of a profinite group. Let `M` be a discrete `G`-module that is a permutation module
over a ring `R` without additive torsion, such as `ℤ`. Then the continuous cohomology group
`H¹(G, M)` vanishes. Indeed a continuous `1`-cocycle takes finitely many values
(`groupCohomology.IsCocycle₁.finite_range_of_continuous`), and such a cocycle with values in `R[X]`
is a coboundary (`TauCeti.groupCohomology.exists_ofMulAction_sub_eq_of_finite_range`).

For `M = ℤ[G/U]` with `U` open this is Shapiro's lemma together with the vanishing of the
continuous homomorphisms `U → ℤ`. For a trivial action see
`TauCeti.ContCohomology.subsingleton_H1_of_isAddTorsionFree`.

## Main results

* `TauCeti.ContCohomology.subsingleton_H1_of_isPermutation`: `H¹(G, M) = 0`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I, §6.
-/

public section

namespace TauCeti.ContCohomology

variable {G M : Type*} [Group G] [TopologicalSpace G] [AddCommGroup M] [TopologicalSpace M]
  [DiscreteTopology M] [DistribMulAction G M]

/-- If every open subgroup of `G` has finite index, then the first continuous cohomology of `G`
vanishes on every discrete permutation module over a ring without additive torsion. -/
theorem subsingleton_H1_of_isPermutation [ContinuousSMul G M] (R : Type*) [Ring R]
    [IsAddTorsionFree R] [Module R M] [SMulCommClass G R M]
    (hG : ∀ U : Subgroup G, IsOpen (U : Set G) → U.FiniteIndex)
    (h : (Representation.ofDistribMulAction R G M).IsPermutation) : Subsingleton (H1 G M) := by
  obtain ⟨X, _, ⟨e⟩⟩ := Representation.isPermutation_iff_exists_equiv_ofMulAction.1 h
  refine subsingleton_of_forall_eq 0 fun z ↦ ?_
  obtain ⟨⟨f, hfZ⟩, rfl⟩ : ∃ f : Z1 G M, (f : H1 G M) = z := QuotientAddGroup.mk_surjective z
  obtain ⟨hcont, hf⟩ := mem_Z1_iff.1 hfZ
  rw [H1pi_eq_zero_iff, mem_B1_iff]
  have he (g : G) (v : MonoidAlgebra R X) :
      e (Representation.ofMulAction R G X g v) = g • e v :=
    Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g v
  have hf' (g h : G) : e.symm (f (g * h)) =
      Representation.ofMulAction R G X g (e.symm (f h)) + e.symm (f g) := by
    rw [← e.symm_apply_apply (Representation.ofMulAction R G X g _), he, e.apply_symm_apply,
      ← map_add, hf]
  have hfin : (Set.range fun g ↦ e.symm (f g)).Finite :=
    ((hf.finite_range_of_continuous hG hcont).image e.symm).subset (Set.range_comp e.symm f).le
  obtain ⟨m, hm⟩ := groupCohomology.exists_ofMulAction_sub_eq_of_finite_range hf' hfin
  exact ⟨e m, fun g ↦ by rw [← he, ← map_sub, hm, e.apply_symm_apply]⟩

end TauCeti.ContCohomology
