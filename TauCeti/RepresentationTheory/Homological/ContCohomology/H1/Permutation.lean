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
`H¹(G, M)` vanishes. Indeed the zeros of a continuous `1`-cocycle form an open subgroup `U`, and
the cocycle is constant on the cosets `g U`, so it takes finitely many values. Such a cocycle with
values in `R[X]` is a coboundary
(`TauCeti.groupCohomology.exists_ofMulAction_sub_eq_of_finite_range`).

For `M = ℤ[G/U]` with `U` open this is Shapiro's lemma together with the vanishing of the
continuous homomorphisms `U → ℤ`. For a trivial action see
`TauCeti.ContCohomology.subsingleton_H1_of_isAddTorsionFree`.

## Main results

* `TauCeti.ContCohomology.finite_range_of_mem_Z1`: continuous `1`-cocycles take finitely many
  values.
* `TauCeti.ContCohomology.subsingleton_H1_of_isPermutation`: `H¹(G, M) = 0`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I, §6.
-/

public section

namespace TauCeti.ContCohomology

variable {G M : Type*} [Group G] [TopologicalSpace G] [AddCommGroup M] [TopologicalSpace M]
  [DiscreteTopology M] [DistribMulAction G M]

/-- If every open subgroup of `G` has finite index, then a continuous `1`-cocycle of `G` with values
in a discrete module takes finitely many values. -/
theorem finite_range_of_mem_Z1 (hG : ∀ U : Subgroup G, IsOpen (U : Set G) → U.FiniteIndex)
    {f : G → M} (hf : f ∈ Z1 G M) : (Set.range f).Finite := by
  obtain ⟨hcont, hf⟩ := mem_Z1_iff.1 hf
  let U : Subgroup G :=
    { carrier := f ⁻¹' {0}
      one_mem' := groupCohomology.map_one_of_isCocycle₁ hf
      mul_mem' := fun {g h} hg hh ↦ by simp_all [hf g h]
      inv_mem' := fun {g} (hg : f g = 0) ↦ (smul_eq_zero_iff_eq g).1 <| by
        rw [groupCohomology.map_inv_of_isCocycle₁ hf, hg, neg_zero] }
  have := hG U ((isOpen_discrete {0}).preimage hcont)
  refine (Set.finite_range fun q : G ⧸ U ↦ f q.out).subset ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul U g
  have h₀ : f h = 0 := h.property
  exact ⟨g, by simp [hh, hf g h, h₀]⟩

/-- If every open subgroup of `G` has finite index, then the first continuous cohomology of `G`
vanishes on every discrete permutation module over a ring without additive torsion. -/
theorem subsingleton_H1_of_isPermutation [ContinuousSMul G M] (R : Type*) [Ring R]
    [IsAddTorsionFree R] [Module R M] [SMulCommClass G R M]
    (hG : ∀ U : Subgroup G, IsOpen (U : Set G) → U.FiniteIndex)
    (h : (Representation.ofDistribMulAction R G M).IsPermutation) : Subsingleton (H1 G M) := by
  obtain ⟨X, _, ⟨e⟩⟩ := Representation.isPermutation_iff_exists_equiv_ofMulAction.1 h
  refine subsingleton_of_forall_eq 0 fun z ↦ ?_
  obtain ⟨⟨f, hfZ⟩, rfl⟩ : ∃ f : Z1 G M, (f : H1 G M) = z := QuotientAddGroup.mk_surjective z
  have hf := (mem_Z1_iff.1 hfZ).2
  rw [H1pi_eq_zero_iff, mem_B1_iff]
  have he (g : G) (v : MonoidAlgebra R X) :
      e (Representation.ofMulAction R G X g v) = g • e v :=
    Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g v
  have hf' (g h : G) : e.symm (f (g * h)) =
      Representation.ofMulAction R G X g (e.symm (f h)) + e.symm (f g) := by
    rw [← e.symm_apply_apply (Representation.ofMulAction R G X g _), he, e.apply_symm_apply,
      ← map_add, hf]
  have hfin : (Set.range fun g ↦ e.symm (f g)).Finite :=
    ((finite_range_of_mem_Z1 hG hfZ).image e.symm).subset (Set.range_comp e.symm f).le
  obtain ⟨m, hm⟩ := groupCohomology.exists_ofMulAction_sub_eq_of_finite_range hf' hfin
  exact ⟨e m, fun g ↦ by rw [← he, ← map_sub, hm, e.apply_symm_apply]⟩

end TauCeti.ContCohomology
