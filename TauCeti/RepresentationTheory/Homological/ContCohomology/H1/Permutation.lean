/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.H1.CyclicallyTrivial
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

The proof tests a cocycle on the stabilizers of the points of `X`. The same test shows that, for any
ring `R`, a class in `H¹(G, R[X])` is zero if it vanishes on all cyclic subgroups of `G`.

## Main results

* `TauCeti.ContCohomology.mem_B1_iff_forall_coeff_eq_zero`: the test on stabilizers.
* `TauCeti.ContCohomology.H1Cyc_eq_bot_of_isPermutation`: cyclic subgroups detect `H¹(G, M)`.
* `TauCeti.ContCohomology.subsingleton_H1_of_isPermutation`: `H¹(G, M) = 0`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I, §6.
* B. Poonen, E. Rains, *Random maximal isotropic subspaces and Selmer groups*, J. Amer. Math. Soc.
  **25** (2012), 245–269, Proposition 3.3: the source for the vanishing for permutation modules and
  their direct summands.
-/

public section

namespace TauCeti.ContCohomology

variable {G M : Type*} [Group G] [TopologicalSpace G] [AddCommGroup M] [TopologicalSpace M]
  [DiscreteTopology M] [DistribMulAction G M]

section Criterion

variable {R X : Type*} [Ring R] [Module R M] [SMulCommClass G R M]
  [MulAction G X]

/-- An isomorphism of a permutation module `R[X]` with `M` carries the cocycle rule for `b` to the
cocycle rule in `R[X]`. -/
private theorem symm_apply_mul
    (e : (Representation.ofMulAction R G X).Equiv (Representation.ofDistribMulAction R G M))
    (b : Z1 G M) (g h : G) :
    e.symm ((b : G → M) (g * h)) =
      Representation.ofMulAction R G X g (e.symm ((b : G → M) h)) + e.symm ((b : G → M) g) := by
  rw [(mem_Z1_iff.1 b.property).2, map_add]
  exact congrArg (· + _)
    (Representation.IntertwiningMap.isIntertwining _ _ e.symm.toIntertwiningMap g _)

/-- A continuous `1`-cocycle has finite range, also after an isomorphism with a permutation
module. -/
private theorem finite_range_symm_apply
    (hG : ∀ U : Subgroup G, IsOpen (U : Set G) → U.FiniteIndex)
    (e : (Representation.ofMulAction R G X).Equiv (Representation.ofDistribMulAction R G M))
    (b : Z1 G M) : (Set.range fun g ↦ e.symm ((b : G → M) g)).Finite :=
  have ⟨hcont, hb⟩ := mem_Z1_iff.1 b.property
  ((hb.finite_range_of_continuous hG hcont).image e.symm).subset
    (Set.range_comp e.symm (b : G → M)).le

/-- **A test on stabilizers for permutation modules.** Let every open subgroup of `G` have finite
index, let `M` be a discrete `G`-module and let `e : R[X] ≃ M` be an isomorphism of `G`-modules. A
continuous `1`-cocycle `b` is a coboundary exactly when, for each `s : G` and each point
`x` that `s` fixes, the coefficient of `b s` at `x` is zero. -/
theorem mem_B1_iff_forall_coeff_eq_zero
    (hG : ∀ U : Subgroup G, IsOpen (U : Set G) → U.FiniteIndex)
    (e : (Representation.ofMulAction R G X).Equiv (Representation.ofDistribMulAction R G M))
    (b : Z1 G M) :
    (b : G → M) ∈ B1 G M ↔
      ∀ (x : X) (s : G), s • x = x → (e.symm ((b : G → M) s)).coeff x = 0 := by
  have he (g : G) (m : M) :
      e.symm (g • m) = Representation.ofMulAction R G X g (e.symm m) :=
    Representation.IntertwiningMap.isIntertwining _ _ e.symm.toIntertwiningMap g m
  rw [mem_B1_iff]
  refine ⟨fun ⟨m, hm⟩ x s hs ↦ ?_, fun h ↦ ?_⟩
  · rw [← hm s, map_sub, he, MonoidAlgebra.coeff_sub, sub_apply,
      Representation.coeff_ofMulAction, inv_smul_eq_iff.2 hs.symm, sub_self]
  · obtain ⟨m, hm⟩ := groupCohomology.exists_ofMulAction_sub_eq_of_forall_coeff_eq_zero
      (symm_apply_mul e b) (finite_range_symm_apply hG e b) h
    exact ⟨e m, fun g ↦ EquivLike.injective e.symm <| by rw [map_sub, he, e.symm_apply_apply, hm]⟩

end Criterion

/-- If every open subgroup of `G` has finite index, then the first continuous cohomology of `G`
vanishes on every discrete permutation module over a ring without additive torsion. -/
theorem subsingleton_H1_of_isPermutation [ContinuousSMul G M] (R : Type*) [Ring R]
    [IsAddTorsionFree R] [Module R M] [SMulCommClass G R M]
    (hG : ∀ U : Subgroup G, IsOpen (U : Set G) → U.FiniteIndex)
    (h : (Representation.ofDistribMulAction R G M).IsPermutation) : Subsingleton (H1 G M) := by
  obtain ⟨X, _, ⟨e⟩⟩ := Representation.isPermutation_iff_exists_equiv_ofMulAction.1 h
  refine subsingleton_of_forall_eq 0 fun z ↦ ?_
  induction z using QuotientAddGroup.induction_on with
  | H b =>
    exact H1pi_eq_zero_iff.2 <| (mem_B1_iff_forall_coeff_eq_zero hG e b).2 <|
      groupCohomology.coeff_eq_zero_of_finite_range_of_smul_eq (symm_apply_mul e b)
        (finite_range_symm_apply hG e b)

/-- **Cyclic subgroups detect the first cohomology of a permutation module.** If every open subgroup
of `G` has finite index, a class of `H¹(G, M)` that vanishes on all cyclic subgroups is zero, for a
discrete permutation module `M` over any ring. -/
theorem H1Cyc_eq_bot_of_isPermutation [ContinuousSMul G M] (R : Type*) [Ring R] [Module R M]
    [SMulCommClass G R M] (hG : ∀ U : Subgroup G, IsOpen (U : Set G) → U.FiniteIndex)
    (h : (Representation.ofDistribMulAction R G M).IsPermutation) : H1Cyc G M = ⊥ := by
  obtain ⟨X, _, ⟨e⟩⟩ := Representation.isPermutation_iff_exists_equiv_ofMulAction.1 h
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun x hx ↦ ?_
  induction x using QuotientAddGroup.induction_on with
  | H b =>
    refine H1pi_eq_zero_iff.2 <| (mem_B1_iff_forall_coeff_eq_zero hG e b).2 fun x s hs ↦ ?_
    obtain ⟨m, hm⟩ := (H1pi_mem_H1Cyc_iff b).1 hx s
    have h0 : d0 G M m ∈ Z1 G M := B1_le_Z1 G M (d0_mem_B1 m)
    simpa [hm] using (mem_B1_iff_forall_coeff_eq_zero hG e ⟨_, h0⟩).1 (d0_mem_B1 m) x s hs

end TauCeti.ContCohomology
