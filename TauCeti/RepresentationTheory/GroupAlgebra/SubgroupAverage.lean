/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.SubgroupCharSum.Projection
public import TauCeti.RepresentationTheory.Stabilizer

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

/-- Acting by the average of a finite subgroup projects onto the invariants of the
restricted representation. -/
theorem isProj_groupAlgebraSubgroupAverage (hH : IsUnit (Nat.card H : R)) :
    LinearMap.IsProj (invariants (ρ.comp H.subtype))
      (ρ.asAlgebraHom (groupAlgebraSubgroupAverage R H)) := by
  rw [Nat.card_eq_fintype_card] at hH
  let : Invertible (Fintype.card H : R) := hH.invertible
  have he : ρ.asAlgebraHom (groupAlgebraSubgroupAverage R H) =
      averageMap (ρ.comp H.subtype) := by
    simp only [groupAlgebraSubgroupAverage_eq_ringInverse_natCard_smul_subgroupCharSum,
      Nat.card_eq_fintype_card, Ring.inverse_invertible, subgroupCharSum_def,
      averageMap, GroupAlgebra.average, map_smul, map_sum, MonoidHom.one_apply, one_smul,
      asAlgebraHom_of, MonoidHom.comp_apply, Subgroup.subtype_apply]
  rw [he]
  exact isProj_averageMap _

/-- Subtracting the larger average from the smaller projects onto the `H`-invariants
annihilated by the larger average. Only the smaller order must be a unit here. -/
theorem isProj_groupAlgebraSubgroupAverage_sub (h : H ≤ K) (hH : IsUnit (Nat.card H : R)) :
    LinearMap.IsProj (invariants (ρ.comp H.subtype) ⊓
      LinearMap.ker (ρ.asAlgebraHom (groupAlgebraSubgroupAverage R K)))
      (ρ.asAlgebraHom (groupAlgebraSubgroupAverage R H - groupAlgebraSubgroupAverage R K)) := by
  have p := ρ.isProj_groupAlgebraSubgroupAverage hH
  constructor
  · intro v
    rw [Submodule.mem_inf, p.mem_iff_map_id, LinearMap.mem_ker,
      ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
      mul_sub, mul_sub, (isIdempotentElem_groupAlgebraSubgroupAverage R H).eq,
      (isIdempotentElem_groupAlgebraSubgroupAverage R K).eq,
      groupAlgebraSubgroupAverage_mul_of_le R h, mul_groupAlgebraSubgroupAverage_of_le R h,
      sub_self, map_zero, LinearMap.zero_apply]
    exact ⟨rfl, rfl⟩
  · intro v hv
    rw [map_sub, LinearMap.sub_apply, p.map_id _ hv.1, LinearMap.mem_ker.mp hv.2, sub_zero]

/-- The range of the difference complements the `K`-invariants in the `H`-invariants. -/
theorem invariants_complement_groupAlgebraSubgroupAverage_sub
    (h : H ≤ K) (hK : IsUnit (Nat.card K : R)) :
    let W := LinearMap.range
      (ρ.asAlgebraHom (groupAlgebraSubgroupAverage R H - groupAlgebraSubgroupAverage R K))
    Disjoint (invariants (ρ.comp K.subtype)) W ∧
      invariants (ρ.comp K.subtype) ⊔ W = invariants (ρ.comp H.subtype) := by
  have hH : IsUnit (Nat.card H : R) :=
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (Subgroup.card_dvd_of_le h)) hK
  dsimp only
  rw [(ρ.isProj_groupAlgebraSubgroupAverage_sub h hH).range]
  have hc := (ρ.isProj_groupAlgebraSubgroupAverage hK).isCompl
  refine ⟨hc.disjoint.mono_right inf_le_right, ?_⟩
  rw [inf_comm, ← sup_inf_assoc_of_le _ (invariants_comp_subtype_antitone (ρ := ρ) h),
    hc.sup_eq_top, top_inf_eq]

/-- The kernel of the integral operator after extension of coefficients is the image of
the difference of the two averages. -/
theorem ker_integralSubgroupAverageComplement (h : H ≤ K) (hK : IsUnit (Nat.card K : R)) :
    LinearMap.ker (ρ.asAlgebraHom
      (mapRingHom G (Int.castRingHom R) (integralSubgroupAverageComplement H K))) =
    LinearMap.range
      (ρ.asAlgebraHom (groupAlgebraSubgroupAverage R H - groupAlgebraSubgroupAverage R K)) := by
  have hH : IsUnit (Nat.card H : R) :=
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (Subgroup.card_dvd_of_le h)) hK
  have p := ρ.isProj_groupAlgebraSubgroupAverage_sub h hH
  rw [mapRingHom_integralSubgroupAverageComplement h hK, map_nsmul, ← Nat.cast_smul_eq_nsmul R,
    map_sub ρ.asAlgebraHom 1, map_one, p.range]
  ext v
  rw [LinearMap.mem_ker, LinearMap.smul_apply, hK.smul_eq_zero, LinearMap.sub_apply,
    one_apply_eq_self, sub_eq_zero, p.mem_iff_map_id, eq_comm]

end Representation
