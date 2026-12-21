/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactSupport.ConvIndicator

/-!
# Test functions obtained by inflation

Convolving a group algebra element supported in a subgroup with the indicator of a reduction
kernel reads off its pushed-forward coefficients on that subgroup and vanishes off it. In
particular, the test function obtained by lifting coefficients of a quotient does not depend on
the choice of lifts.
-/

public section

open MonoidAlgebra TauCeti

namespace MonoidHom

/-- Convolution with the characteristic function of the reduction kernel computes the sum of
coefficients in each fibre of the reduction, extended by zero off the starting subgroup. -/
theorem convIndicator_mapDomain_subtype_apply {G Q R : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group Q] [Semiring R] {K : Subgroup G} (q : K →* Q)
    {U : OpenSubgroup G} (hU : IsCompact (U : Set G))
    (hker : U.toSubgroup = q.ker.map K.subtype) (a : R[K]) (g : G) [Decidable (g ∈ K)] :
    (convIndicator R U hU (mapDomain K.subtype a) : LocallyConstant G R) g =
      if hg : g ∈ K then (mapDomain q a).coeff (q ⟨g, hg⟩) else 0 := by
  classical
  by_cases hg : g ∈ K
  · rw [dite_eq_left hg]
    let y : K := ⟨g, hg⟩
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [mapDomain_add, map_add, Submodule.coe_add, add_apply, coeff_add,
        add_apply, ha, hb]
    | single k c =>
      have hmem : (K.subtype k)⁻¹ * g ∈ U ↔ q k = q y := by
        have hk := SetLike.ext_iff.mp
          (Subgroup.comap_map_eq_self_of_injective K.subtype_injective q.ker) (k⁻¹ * y)
        rw [← OpenSubgroup.mem_toSubgroup, hker]
        simpa only [Subgroup.mem_comap, Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv,
          MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] using hk
      rw [mapDomain_single, mapDomain_single, convIndicator_single_apply, hmem, coeff_single,
        Finsupp.single_apply]
      exact if_congr eq_comm rfl rfl
  · rw [dite_eq_right hg]
    have hUK : U.toSubgroup ≤ K := hker.symm ▸ Subgroup.map_subtype_le q.ker
    exact convIndicator_mapDomain_subtype_apply_of_notMem hUK a hg

end MonoidHom
