/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle
import TauCeti.Topology.Algebra.GroupAction.Effective

/-!
# Descent of continuous `1`-cocycles along a quotient map

For a continuous `1`-cocycle `z` of a topological group `G` with coefficients in `M`, the elements
of `G` that act trivially on `M` and at which `z` vanishes form a normal subgroup
(`TauCeti.ContCohomology.cocycleKer`), closed when `M` is T1 and the action is continuous. It is the
kernel of `g ↦ (z g, g)` into the semidirect product of `M` and the image of `G` in `Aut M`.

Let `r : G →ₜ* H` be a quotient map of topological groups and let `H` act on `M` compatibly,
`r g • m = g • m`. A continuous `1`-cocycle `z` on `G` vanishing on the kernel of `r` descends to a
continuous `1`-cocycle on `H` (`TauCeti.ContCohomology.descendZ1Along`), and pulling it back along
`r` returns the class of `z` (`TauCeti.ContCohomology.explicitMap1_descendZ1Along`). This is the
counterpart of `TauCeti.ContCohomology.descendZ1` for a quotient `H` given by a map rather than as
`G ⧸ N`, with `M` itself as coefficients.

## Main definitions

* `TauCeti.ContCohomology.cocycleKer`: the elements acting trivially at which a cocycle vanishes.
* `TauCeti.ContCohomology.descendZ1Along`: the descent of a cocycle along a quotient map.

## Main results

* `TauCeti.ContCohomology.isClosed_cocycleKer`: `cocycleKer z` is closed.
* `TauCeti.ContCohomology.descendZ1Along_apply`: the descent takes the value `z g` at `r g`.
* `TauCeti.ContCohomology.explicitMap1_descendZ1Along`: pulling the descent back along `r` returns
  the class of `z`.
-/

public section

open Topology

namespace TauCeti.ContCohomology

section CocycleKer

variable {G : Type*} [Group G] [TopologicalSpace G]
  {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M]

/-- The elements of `G` that act trivially on `M` and at which the continuous `1`-cocycle `z`
vanishes: the meet of the action kernel and the zero locus `groupCohomology.zeroLocus` of `z`. -/
def cocycleKer (z : Z1 G M) : Subgroup G :=
  (MulAction.toPermHom G M).ker ⊓ groupCohomology.zeroLocus (mem_Z1_iff.1 z.property).2

/-- Membership in `cocycleKer z`: acting trivially on `M` and being a zero of `z`. -/
@[simp]
theorem mem_cocycleKer {z : Z1 G M} {g : G} :
    g ∈ cocycleKer z ↔ (∀ m : M, g • m = m) ∧ (z : G → M) g = 0 := by
  simp only [cocycleKer, Subgroup.mem_inf, ker_toPermHom_eq_iInf_stabilizer, Subgroup.mem_iInf,
    MulAction.mem_stabilizer_iff, groupCohomology.mem_zeroLocus]

/-- `cocycleKer z` is a normal subgroup of `G`. -/
instance cocycleKer_normal (z : Z1 G M) : (cocycleKer z).Normal where
  conj_mem a ha g := by
    rw [mem_cocycleKer] at ha ⊢
    have hz := (mem_Z1_iff.1 z.property).2
    refine ⟨fun m ↦ by simp [mul_smul, ha.1], ?_⟩
    have hga : (z : G → M) (g * a) = (z : G → M) g := apply_mul_eq_of_mem_Z1 z.property g ha.2
    calc (z : G → M) (g * a * g⁻¹)
        = (g * a) • (z : G → M) g⁻¹ + (z : G → M) (g * a) := hz _ _
      _ = g • (z : G → M) g⁻¹ + (z : G → M) g := by rw [hga, mul_smul, ha.1]
      _ = (z : G → M) (g * g⁻¹) := (hz g g⁻¹).symm
      _ = 0 := by rw [mul_inv_cancel, groupCohomology.map_one_of_isCocycle₁ hz]

/-- `cocycleKer z` is closed when `M` is T1 and `G` acts continuously on `M`. -/
theorem isClosed_cocycleKer [T1Space M] [ContinuousSMul G M] (z : Z1 G M) :
    IsClosed (cocycleKer z : Set G) := by
  rw [cocycleKer, Subgroup.coe_inf, groupCohomology.coe_zeroLocus]
  exact (isClosed_ker_toPermHom G M fun m ↦ continuous_id.smul continuous_const).inter
    (isClosed_singleton.preimage (mem_Z1_iff.1 z.property).1)

end CocycleKer

section Descent

variable {G : Type*} [Group G] [TopologicalSpace G] {H : Type*} [Group H] [TopologicalSpace H]
  {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [DistribMulAction H M]
  {r : G →ₜ* H} (hr : IsQuotientMap r) (hsmul : ∀ (g : G) (m : M), r g • m = g • m)

omit [DistribMulAction H M] in
/-- A continuous `1`-cocycle vanishing on the kernel of `r` is constant on the fibres of `r`. -/
private theorem factorsThrough_of_apply_eq_zero (z : Z1 G M)
    (hz : ∀ g : G, r g = 1 → (z : G → M) g = 0) :
    Function.FactorsThrough (z : G → M) r.toContinuousMap := fun g g' h ↦ by
  rw [ContinuousMonoidHom.coe_toContinuousMap] at h
  have hg : r (g⁻¹ * g') = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
  rw [← apply_mul_eq_of_mem_Z1 z.property g (hz _ hg), mul_inv_cancel_left]

include hr in
omit [IsTopologicalAddGroup M] [DistribMulAction G M] [DistribMulAction H M] in
/-- `r` is a quotient map also as a bundled continuous map, the form `IsQuotientMap.lift` takes. -/
private theorem isQuotientMap_toContinuousMap : IsQuotientMap r.toContinuousMap := by
  rwa [ContinuousMonoidHom.coe_toContinuousMap]

omit [DistribMulAction H M] in
/-- The lift of a continuous `1`-cocycle `z` along `r` takes the value `z g` at `r g`. -/
private theorem lift_toContinuousMap_apply (z : Z1 G M)
    (hz : ∀ g : G, r g = 1 → (z : G → M) g = 0) (g : G) :
    (isQuotientMap_toContinuousMap hr).lift ⟨(z : G → M), (mem_Z1_iff.1 z.property).1⟩
      (factorsThrough_of_apply_eq_zero z hz) (r g) = (z : G → M) g := by
  have h := DFunLike.congr_fun ((isQuotientMap_toContinuousMap hr).lift_comp
    ⟨(z : G → M), (mem_Z1_iff.1 z.property).1⟩ (factorsThrough_of_apply_eq_zero z hz)) g
  rwa [ContinuousMap.comp_apply, ContinuousMonoidHom.coe_toContinuousMap, ContinuousMap.coe_mk]
    at h

/-- The descent along a quotient map `r : G →ₜ* H` of a continuous `1`-cocycle `z` vanishing on
the kernel of `r`, a continuous `1`-cocycle on `H` whose value at `σ` is the value of `z` at any
preimage of `σ`. Its underlying map is the lift `Topology.IsQuotientMap.lift` of `z` along `r`. -/
noncomputable def descendZ1Along (z : Z1 G M) (hz : ∀ g : G, r g = 1 → (z : G → M) g = 0) :
    Z1 H M :=
  ⟨(isQuotientMap_toContinuousMap hr).lift ⟨(z : G → M), (mem_Z1_iff.1 z.property).1⟩
      (factorsThrough_of_apply_eq_zero z hz), by
    refine mem_Z1_iff.2 ⟨ContinuousMap.continuous _, fun σ τ ↦ ?_⟩
    obtain ⟨g, rfl⟩ := hr.surjective σ
    obtain ⟨h, rfl⟩ := hr.surjective τ
    simp only [← map_mul, lift_toContinuousMap_apply hr z hz, hsmul,
      (mem_Z1_iff.1 z.property).2 g h]⟩

/-- The descent takes at `r g` the value the original cocycle takes at `g`. -/
@[simp]
theorem descendZ1Along_apply (z : Z1 G M) (hz : ∀ g : G, r g = 1 → (z : G → M) g = 0) (g : G) :
    (descendZ1Along hr hsmul z hz : H → M) (r g) = (z : G → M) g :=
  lift_toContinuousMap_apply hr z hz g

/-- Pulling the descent of `z` back along `r` returns the class of `z`. -/
theorem explicitMap1_descendZ1Along [ContinuousSMul G M] [ContinuousSMul H M] (z : Z1 G M)
    (hz : ∀ g : G, r g = 1 → (z : G → M) g = 0) :
    explicitMap1 H M G M r (AddMonoidHom.id M) continuous_id hsmul
      (descendZ1Along hr hsmul z hz : H1 H M) = (z : H1 G M) := by
  rw [explicitMap1_mk]
  refine congrArg _ (Subtype.ext (funext fun g ↦ ?_))
  rw [cocyclesMap1_apply, AddMonoidHom.id_apply, descendZ1Along_apply]

end Descent

end TauCeti.ContCohomology
