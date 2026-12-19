/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.SubgroupCharSum.Projection
public import TauCeti.RepresentationTheory.Stabilizer
import TauCeti.GroupTheory.Index.Basic

/-!
# Splitting the invariants of nested finite subgroups

Let `H ≤ K` be finite subgroups and suppose the order of `K` is a unit in the coefficient
ring. The difference of their averages projects onto the vectors fixed by `H` whose
`K`-average vanishes. They form a complement to the `K`-invariants inside the
`H`-invariants. This image is also the kernel of the integral operator obtained by
clearing the denominators of the complementary projection.

For the affine group and its point stabilizer this identifies the two descriptions of
the reduced part used by Lawrence and Venkatesh, §7.2.
-/

public section

open TauCeti MonoidAlgebra

namespace Representation

variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]
  (ρ : Representation R G V) {H K : Subgroup G} [Fintype H] [Fintype K]

/-- The subgroup average acts by the averaging map of the restricted representation. -/
theorem asAlgebraHom_groupAlgebraSubgroupAverage (H : Subgroup G) [Fintype H]
    [Invertible (Fintype.card H : R)] :
    ρ.asAlgebraHom (groupAlgebraSubgroupAverage R H) = averageMap (ρ.comp H.subtype) := by
  simp only [groupAlgebraSubgroupAverage_eq_ringInverse_natCard_smul_subgroupCharSum,
    Nat.card_eq_fintype_card, Ring.inverse_invertible, subgroupCharSum_def,
    averageMap, GroupAlgebra.average, map_smul, map_sum, MonoidHom.one_apply, one_smul,
    asAlgebraHom_of, MonoidHom.comp_apply, Subgroup.subtype_apply]

/-- Acting by the average of a finite subgroup projects onto the invariants of the
restricted representation. -/
theorem isProj_groupAlgebraSubgroupAverage (hH : IsUnit (Nat.card H : R)) :
    LinearMap.IsProj (invariants (ρ.comp H.subtype))
      (ρ.asAlgebraHom (groupAlgebraSubgroupAverage R H)) := by
  rw [Nat.card_eq_fintype_card] at hH
  let : Invertible (Fintype.card H : R) := hH.invertible
  rw [ρ.asAlgebraHom_groupAlgebraSubgroupAverage H]
  exact isProj_averageMap _

/-- Subtracting the larger average from the smaller projects onto the `H`-invariants
annihilated by the larger average. Only the smaller order must be a unit here. -/
theorem isProj_groupAlgebraSubgroupAverage_sub (h : H ≤ K) (hH : IsUnit (Nat.card H : R)) :
    LinearMap.IsProj (invariants (ρ.comp H.subtype) ⊓
      LinearMap.ker (ρ.asAlgebraHom (groupAlgebraSubgroupAverage R K)))
      (ρ.asAlgebraHom (groupAlgebraSubgroupAverage R H - groupAlgebraSubgroupAverage R K)) := by
  have p := ρ.isProj_groupAlgebraSubgroupAverage hH
  set e := groupAlgebraSubgroupAverage R H - groupAlgebraSubgroupAverage R K with he
  have hfix : groupAlgebraSubgroupAverage R H * e = e := by
    simp only [he, mul_sub, (isIdempotentElem_groupAlgebraSubgroupAverage R H).eq,
      mul_groupAlgebraSubgroupAverage_of_le R h]
  have hkill : groupAlgebraSubgroupAverage R K * e = 0 := by
    simp only [he, mul_sub, groupAlgebraSubgroupAverage_mul_of_le R h,
      (isIdempotentElem_groupAlgebraSubgroupAverage R K).eq, sub_self]
  constructor
  · intro v
    simp only [Submodule.mem_inf, p.mem_iff_map_id, LinearMap.mem_ker, ← mul_apply_eq_comp,
      ← map_mul, hfix, hkill, map_zero, LinearMap.zero_apply, and_self]
  · intro v hv
    rw [he, map_sub, LinearMap.sub_apply, p.map_id _ hv.1, LinearMap.mem_ker.mp hv.2, sub_zero]

/-- The range of the difference meets the `K`-invariants trivially when the order of `K`
is a unit. -/
theorem disjoint_invariants_range_groupAlgebraSubgroupAverage_sub
    (h : H ≤ K) (hK : IsUnit (Nat.card K : R)) :
    Disjoint (invariants (ρ.comp K.subtype))
      (LinearMap.range (ρ.asAlgebraHom
        (groupAlgebraSubgroupAverage R H - groupAlgebraSubgroupAverage R K))) := by
  rw [(ρ.isProj_groupAlgebraSubgroupAverage_sub h (isUnit_natCard_of_le h hK)).range]
  exact (ρ.isProj_groupAlgebraSubgroupAverage hK).isCompl.disjoint.mono_right inf_le_right

/-- The `K`-invariants and the range of the difference span the `H`-invariants. Only the
order of `H` must be a unit. If the order of `K` is a nonunit, its average vanishes. -/
theorem invariants_sup_range_groupAlgebraSubgroupAverage_sub
    (h : H ≤ K) (hH : IsUnit (Nat.card H : R)) :
    invariants (ρ.comp K.subtype) ⊔ LinearMap.range
      (ρ.asAlgebraHom (groupAlgebraSubgroupAverage R H - groupAlgebraSubgroupAverage R K)) =
        invariants (ρ.comp H.subtype) := by
  have hle := invariants_comp_subtype_antitone (ρ := ρ) h
  by_cases hK : IsUnit (Nat.card K : R)
  · have hc := (ρ.isProj_groupAlgebraSubgroupAverage hK).isCompl
    rw [(ρ.isProj_groupAlgebraSubgroupAverage_sub h hH).range, inf_comm,
      ← sup_inf_assoc_of_le _ hle, hc.sup_eq_top, top_inf_eq]
  · have hz : groupAlgebraSubgroupAverage R K = 0 := by
      rw [groupAlgebraSubgroupAverage_eq_ringInverse_natCard_smul_subgroupCharSum,
        Ring.inverse_non_unit _ hK, zero_smul]
    rw [hz, sub_zero, (ρ.isProj_groupAlgebraSubgroupAverage hH).range, sup_eq_right.mpr hle]

/-- The kernel of the integral operator after extension of coefficients is the image of
the difference of the two averages. -/
theorem ker_integralSubgroupAverageComplement (h : H ≤ K) (hK : IsUnit (Nat.card K : R)) :
    LinearMap.ker (ρ.asAlgebraHom
      (mapRingHom G (Int.castRingHom R) (integralSubgroupAverageComplement H K))) =
    LinearMap.range
      (ρ.asAlgebraHom (groupAlgebraSubgroupAverage R H - groupAlgebraSubgroupAverage R K)) := by
  have hp := (isIdempotentElem_groupAlgebraSubgroupAverage_sub R h).map ρ.asAlgebraHom
  rw [mapRingHom_integralSubgroupAverageComplement h hK, map_nsmul, ← Nat.cast_smul_eq_nsmul R,
    map_sub ρ.asAlgebraHom 1, map_one, LinearMap.IsIdempotentElem.range_eq_ker_one_sub hp]
  ext v
  simp only [LinearMap.mem_ker, LinearMap.smul_apply, hK.smul_eq_zero]

end Representation
