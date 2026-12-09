/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle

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
vanishes. -/
def cocycleKer (z : Z1 G M) : Subgroup G where
  carrier := {g | (∀ m : M, g • m = m) ∧ (z : G → M) g = 0}
  mul_mem' {a b} ha hb := ⟨fun m ↦ by rw [mul_smul, hb.1, ha.1],
    (apply_mul_eq_of_mem_Z1 z.property a hb.2).trans ha.2⟩
  one_mem' := ⟨one_smul G, groupCohomology.map_one_of_isCocycle₁ (mem_Z1_iff.1 z.property).2⟩
  inv_mem' {a} ha := ⟨fun m ↦ by rw [inv_smul_eq_iff, ha.1], by
    rw [(mem_Z1_iff.1 z.property).2.apply_inv_eq_neg_of_smul_eq_self (by rw [ha.2, smul_zero]),
      ha.2, neg_zero]⟩

/-- Membership in `cocycleKer z`: acting trivially on `M` and being a zero of `z`. -/
@[simp]
theorem mem_cocycleKer {z : Z1 G M} {g : G} :
    g ∈ cocycleKer z ↔ (∀ m : M, g • m = m) ∧ (z : G → M) g = 0 :=
  Iff.rfl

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
  have h : (cocycleKer z : Set G) =
      (⋂ m : M, (fun g : G ↦ g • m) ⁻¹' {m}) ∩ (z : G → M) ⁻¹' {0} := by
    ext g
    simp
  rw [h]
  exact (isClosed_iInter fun m ↦ isClosed_singleton.preimage (continuous_id.smul continuous_const))
    |>.inter (isClosed_singleton.preimage (mem_Z1_iff.1 z.property).1)

end CocycleKer

section Descent

variable {G : Type*} [Group G] [TopologicalSpace G] {H : Type*} [Group H] [TopologicalSpace H]
  {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [DistribMulAction H M]
  {r : G →ₜ* H} (hr : IsQuotientMap r) (hsmul : ∀ (g : G) (m : M), r g • m = g • m)

omit [DistribMulAction H M] in
/-- A continuous `1`-cocycle vanishing on the kernel of a surjection `r` takes the same value at
`g` and at the chosen preimage of `r g`. -/
private theorem apply_surjInv_eq (hrs : Function.Surjective r) (z : Z1 G M)
    (hz : ∀ g : G, r g = 1 → (z : G → M) g = 0) (g : G) :
    (z : G → M) (Function.surjInv hrs (r g)) = (z : G → M) g := by
  set g' := Function.surjInv hrs (r g)
  have hg : r (g'⁻¹ * g) = 1 := by rw [map_mul, map_inv, Function.surjInv_eq hrs, inv_mul_cancel]
  rw [← apply_mul_eq_of_mem_Z1 z.property g' (hz _ hg), mul_inv_cancel_left]

/-- The descent along a quotient map `r : G →ₜ* H` of a continuous `1`-cocycle `z` vanishing on
the kernel of `r`, a continuous `1`-cocycle on `H` whose value at `σ` is the value of `z` at any
preimage of `σ`. -/
noncomputable def descendZ1Along (z : Z1 G M) (hz : ∀ g : G, r g = 1 → (z : G → M) g = 0) :
    Z1 H M :=
  ⟨fun σ ↦ (z : G → M) (Function.surjInv hr.surjective σ), by
    refine mem_Z1_iff.2 ⟨hr.continuous_iff.2 ?_, fun σ τ ↦ ?_⟩
    · exact (mem_Z1_iff.1 z.property).1.congr fun g ↦ (apply_surjInv_eq hr.surjective z hz g).symm
    · obtain ⟨g, rfl⟩ := hr.surjective σ
      obtain ⟨h, rfl⟩ := hr.surjective τ
      simp only [← map_mul, apply_surjInv_eq hr.surjective z hz, hsmul,
        (mem_Z1_iff.1 z.property).2 g h]⟩

/-- The descent takes at `r g` the value the original cocycle takes at `g`. -/
@[simp]
theorem descendZ1Along_apply (z : Z1 G M) (hz : ∀ g : G, r g = 1 → (z : G → M) g = 0) (g : G) :
    (descendZ1Along hr hsmul z hz : H → M) (r g) = (z : G → M) g :=
  apply_surjInv_eq hr.surjective z hz g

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
