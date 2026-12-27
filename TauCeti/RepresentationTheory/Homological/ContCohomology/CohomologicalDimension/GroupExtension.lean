/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive
import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Torsion
import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Acyclic

/-!
# Cohomological dimension of an extension of profinite groups

For a closed normal subgroup `N` of a profinite group `G`, the `p`-cohomological dimensions satisfy
`cd_p G ≤ cd_p N + cd_p (G ⧸ N)`. The bound reduces the cohomological dimension of a group to
those of a normal subgroup and of the quotient by it.

## Main results

* `TauCeti.CohomologicalDimensionLE.of_subgroup_quotient`: the bound for the vanishing predicates.
* `TauCeti.cohomologicalDimensionAt_le_add_quotient`: the inequality in `ℕ∞`.

## References

* J.-P. Serre, *Galois Cohomology*, Chapter I, §3.3, Proposition 15.
-/

public section

open CategoryTheory

namespace TauCeti

open ContCohomology

universe u

variable {p : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] {N : Subgroup G} [N.Normal]

/-- If `cd_p (G ⧸ N) ≤ b`, a discrete `p`-primary torsion `G`-module without cohomology on `N`
above degree `a` has no cohomology on `G` above degree `a + b`. -/
private theorem subsingleton_continuousCohomology_of_lt_add (hN : IsClosed (N : Set G)) {b : ℕ}
    (hQ : CohomologicalDimensionLE.{u} p (G ⧸ N) b) (a : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
      [DistribMulAction G M] [ContinuousSMul G M], IsAddPGroup p M →
      (∀ i : ℕ, a < i → Subsingleton (continuousCohomology i (ofDiscreteModule ℤ N M))) →
      ∀ i : ℕ, a + b < i → Subsingleton (continuousCohomology i (ofDiscreteModule ℤ G M)) := by
  induction a with
  | zero =>
    intro M _ _ _ _ _ hp hM i hi
    have := isIso_infl_of_forall_subsingleton N hN M i fun k hk _ ↦ hM k hk
    have h₁ : Subsingleton (continuousCohomology i
        (ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N M))) :=
      cohomologicalDimensionLE_iff.mp hQ _ (hp.to_addSubgroup _) i (by omega)
    have h₂ : Subsingleton (continuousCohomology i
        (TopRep.quotientToInvariants (ofDiscreteModule ℤ G M) N)) :=
      TauCeti.ContinuousCohomology.subsingleton_continuousCohomology_of_iso
        (asIso (ofDiscreteModuleQuotient G M N)).symm i
    exact @Equiv.subsingleton _ _ (asIso (TauCeti.ContinuousCohomology.infl.{0, u, u} N
      (ofDiscreteModule ℤ G M) i)).symm.toContinuousLinearEquiv.toEquiv h₂
  | succ a ih =>
    intro M _ _ _ _ _ hp hM i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have := ih (CoindQuotient G ⊥ M) (isAddPGroup_coindQuotient G ⊥ M hp) (fun k hk ↦ by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have := hM (m + 1 + 1) (by omega)
      exact subsingleton_continuousCohomology_subgroup_coindQuotient hN m) j (by omega)
    exact (dimensionShiftIso G M j (by omega)).toContinuousLinearEquiv.toEquiv.subsingleton

/-- **Cohomological dimension of an extension, for the vanishing predicates**: for a closed normal
subgroup `N` of a profinite group `G`, if `cd_p N ≤ a` and `cd_p (G ⧸ N) ≤ b`, then
`cd_p G ≤ a + b`. -/
theorem CohomologicalDimensionLE.of_subgroup_quotient {a b : ℕ}
    (h : CohomologicalDimensionLE.{u} p N a)
    (hQ : CohomologicalDimensionLE.{u} p (G ⧸ N) b) (hN : IsClosed (N : Set G)) :
    CohomologicalDimensionLE.{u} p G (a + b) :=
  cohomologicalDimensionLE_iff.mpr fun M _ _ _ _ _ hp ↦
    subsingleton_continuousCohomology_of_lt_add hN hQ a M hp fun i hi ↦
      cohomologicalDimensionLE_iff.mp h M hp i hi

/-- **`cd_p G ≤ cd_p N + cd_p (G ⧸ N)`** for a closed normal subgroup `N` of a profinite
group `G`, as an inequality in `ℕ∞`. -/
theorem cohomologicalDimensionAt_le_add_quotient (hN : IsClosed (N : Set G)) :
    cohomologicalDimensionAt.{u} p G ≤
      cohomologicalDimensionAt.{u} p N + cohomologicalDimensionAt.{u} p (G ⧸ N) := by
  by_cases h₁ : cohomologicalDimensionAt.{u} p N = ⊤
  · simp [h₁]
  by_cases h₂ : cohomologicalDimensionAt.{u} p (G ⧸ N) = ⊤
  · simp [h₂]
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 h₁
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 h₂
  rw [← ha, ← hb, ← Nat.cast_add, cohomologicalDimensionAt_le_iff]
  exact ((cohomologicalDimensionAt_le_iff p N a).1 ha.ge).of_subgroup_quotient
    ((cohomologicalDimensionAt_le_iff p (G ⧸ N) b).1 hb.ge) hN

end TauCeti
