/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import TauCeti.RepresentationTheory.Homological.ContCohomology.Unramified

/-!
# Descent of continuous `1`-cocycles along a quotient map

Let `r : G →ₜ* H` be a quotient map of topological groups and let `H` act on `M` compatibly,
`r g • m = g • m`. A continuous `1`-cocycle `z` on `G` vanishing on the kernel of `r` descends to a
continuous `1`-cocycle on `H` (`TauCeti.ContCohomology.descendZ1Along`), and pulling it back along
`r` returns the class of `z` (`TauCeti.ContCohomology.explicitMap1_descendZ1Along`). This is the
counterpart of `TauCeti.ContCohomology.descendZ1` for a quotient `H` given by a map rather than as
`G ⧸ N`, with `M` itself as coefficients.

Consequently pulling back along a quotient map `r` is injective in degree one, and its image is
the kernel of restriction to the kernel of `r`: the degree-one inflation–restriction sequence for
a quotient given by a map. For the restriction `G_K → G_{K,S}` from the absolute Galois group of a
number field, this identifies `H¹(G_{K,S}, M)` with the classes of `H¹(G_K, M)` unramified outside
`S` (`TauCeti.RestrictedRamification.range_explicitMap1_restrictionS`).

## Main definitions

* `TauCeti.ContCohomology.descendZ1Along`: the descent of a cocycle along a quotient map.

## Main results

* `TauCeti.ContCohomology.smul_eq_self_of_map_eq_one`: if `G` acts through `r`, the elements `r`
  sends to `1` act trivially.
* `TauCeti.ContCohomology.descendZ1Along_apply`: the descent takes the value `z g` at `r g`.
* `TauCeti.ContCohomology.explicitMap1_descendZ1Along`: pulling the descent back along `r` returns
  the class of `z`.
* `TauCeti.ContCohomology.explicitMap1_injective_of_surjective`: pulling back along a surjection
  is injective on `H¹`.
* `TauCeti.ContCohomology.range_explicitMap1_eq_ker_explicitRes1`: the classes pulled back along
  a quotient map are those restricting to zero on its kernel.
-/

public section

open Topology

namespace TauCeti.ContCohomology

/-- If `G` acts on `M` through `r`, that is `r g • m = g • m`, then every element of `G` that `r`
sends to `1` acts trivially on `M`. -/
theorem smul_eq_self_of_map_eq_one {F G H M : Type*} [Monoid H] [MulAction H M] [SMul G M]
    [FunLike F G H] {r : F} (hsmul : ∀ (g : G) (m : M), r g • m = g • m) {g : G} (hg : r g = 1)
    (m : M) : g • m = m := by
  rw [← hsmul, hg, one_smul]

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
  rw [← apply_mul_eq_of_mem_Z1 z.property g
    (hz _ (MonoidHom.mem_ker.mp ((r : G →* H).eq_iff.mp h.symm))), mul_inv_cancel_left]

omit [DistribMulAction H M] in
/-- The lift of a continuous `1`-cocycle `z` along `r` takes the value `z g` at `r g`. -/
private theorem lift_toContinuousMap_apply (z : Z1 G M)
    (hz : ∀ g : G, r g = 1 → (z : G → M) g = 0) (g : G) :
    -- `⇑r.toContinuousMap` is `⇑r` by `rfl` (`ContinuousMonoidHom.coe_toContinuousMap`).
    (show IsQuotientMap r.toContinuousMap from hr).lift ⟨(z : G → M), (mem_Z1_iff.1 z.property).1⟩
      (factorsThrough_of_apply_eq_zero z hz) (r g) = (z : G → M) g :=
  -- `⇑r.toContinuousMap` is `⇑r` by `rfl` (`ContinuousMonoidHom.coe_toContinuousMap`).
  DFunLike.congr_fun ((show IsQuotientMap r.toContinuousMap from hr).lift_comp
    ⟨(z : G → M), (mem_Z1_iff.1 z.property).1⟩ (factorsThrough_of_apply_eq_zero z hz)) g

/-- The descent along a quotient map `r : G →ₜ* H` of a continuous `1`-cocycle `z` vanishing on
the kernel of `r`, a continuous `1`-cocycle on `H` whose value at `σ` is the value of `z` at any
preimage of `σ`. Its underlying map is the lift `Topology.IsQuotientMap.lift` of `z` along `r`. -/
noncomputable def descendZ1Along (z : Z1 G M) (hz : ∀ g : G, r g = 1 → (z : G → M) g = 0) :
    Z1 H M :=
  -- `⇑r.toContinuousMap` is `⇑r` by `rfl` (`ContinuousMonoidHom.coe_toContinuousMap`).
  ⟨(show IsQuotientMap r.toContinuousMap from hr).lift ⟨(z : G → M), (mem_Z1_iff.1 z.property).1⟩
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

section Inflation

variable {G : Type*} [Monoid G] [TopologicalSpace G] {H : Type*} [Monoid H] [TopologicalSpace H]
  {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [DistribMulAction H M] [ContinuousSMul G M] [ContinuousSMul H M]
  {r : G →ₜ* H} (hsmul : ∀ (g : G) (m : M), r g • m = g • m)

include hsmul in
/-- **Inflation along a surjection is injective in degree one.** If `r : G →ₜ* H` is surjective
and `G` acts on `M` through `r`, pulling back along `r` is injective on `H¹(H, M)`: a cocycle on
`H` whose pullback is the coboundary of `m` is itself the coboundary of `m`. -/
theorem explicitMap1_injective_of_surjective (hr : Function.Surjective r) :
    Function.Injective (explicitMap1 H M G M r (AddMonoidHom.id M) continuous_id hsmul) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    rw [explicitMap1_mk, H1pi_eq_zero_iff, mem_B1_iff] at hx
    obtain ⟨m, hm⟩ := hx
    rw [H1pi_eq_zero_iff, mem_B1_iff]
    refine ⟨m, fun h ↦ ?_⟩
    obtain ⟨g, rfl⟩ := hr h
    rw [hsmul, hm g, cocyclesMap1_apply, AddMonoidHom.id_apply]

end Inflation

section InflationRestriction

variable {G : Type*} [Group G] [TopologicalSpace G] {H : Type*} [Group H] [TopologicalSpace H]
  {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [DistribMulAction H M] [ContinuousSMul G M] [ContinuousSMul H M]
  {r : G →ₜ* H} (hsmul : ∀ (g : G) (m : M), r g • m = g • m)

include hsmul in
/-- **Inflation–restriction along a quotient map in degree one.** If `r : G →ₜ* H` is a quotient
map and `G` acts on `M` through `r`, the classes of `H¹(G, M)` pulled back from `H¹(H, M)` are
exactly those whose restriction to the kernel of `r` vanishes. -/
theorem range_explicitMap1_eq_ker_explicitRes1 (hr : IsQuotientMap r) :
    (explicitMap1 H M G M r (AddMonoidHom.id M) continuous_id hsmul).range =
      (explicitRes1 G M r.toMonoidHom.ker).ker := by
  have hk1 (k : r.toMonoidHom.ker) : r k = 1 := by
    simpa only [ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass] using
      MonoidHom.mem_ker.1 k.property
  -- the kernel of `r` acts trivially, so restriction to it detects vanishing of a cocycle there
  have hker (k : r.toMonoidHom.ker) (m : M) : (k : G) • m = m :=
    smul_eq_self_of_map_eq_one hsmul (hk1 k) m
  ext x
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    rw [AddMonoidHom.mem_ker, r.toMonoidHom.ker.explicitRes1_mk_eq_zero_iff_of_smul_eq_self hker]
    refine ⟨?_, fun hz ↦ ⟨descendZ1Along hr hsmul z fun g hg ↦ hz ⟨g, hg⟩,
      explicitMap1_descendZ1Along hr hsmul z _⟩⟩
    rintro ⟨y, hy⟩ k
    induction y using QuotientAddGroup.induction_on with
    | H w =>
      -- `z` differs from the pullback of `w`, which vanishes on the kernel, by a coboundary,
      -- and coboundaries vanish on the kernel since it acts trivially
      rw [explicitMap1_mk, H1pi_eq_iff, mem_B1_iff] at hy
      obtain ⟨m, hm⟩ := hy
      simpa [hker, cocyclesMap1_apply, hk1 k, map_one_of_mem_Z1 w.property, eq_comm] using hm k

end InflationRestriction

end TauCeti.ContCohomology
