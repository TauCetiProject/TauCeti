/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality

/-!
# Descent of continuous `1`-cocycles along a quotient map

Let `r : G →ₜ* H` be a quotient map of topological groups and let `H` act on `M` compatibly,
`r g • m = g • m`. A continuous `1`-cocycle `z` on `G` vanishing on the kernel of `r` descends to a
continuous `1`-cocycle on `H` (`TauCeti.ContCohomology.descendZ1Along`), and pulling it back along
`r` returns the class of `z` (`TauCeti.ContCohomology.explicitMap1_descendZ1Along`). This is the
counterpart of `TauCeti.ContCohomology.descendZ1` for a quotient `H` given by a map rather than as
`G ⧸ N`, with `M` itself as coefficients.

## Main definitions

* `TauCeti.ContCohomology.descendZ1Along`: the descent of a cocycle along a quotient map.

## Main results

* `TauCeti.ContCohomology.descendZ1Along_apply`: the descent takes the value `z g` at `r g`.
* `TauCeti.ContCohomology.explicitMap1_descendZ1Along`: pulling the descent back along `r` returns
  the class of `z`.
-/

public section

open Topology

namespace TauCeti.ContCohomology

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

end TauCeti.ContCohomology
