/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation.Restriction

/-!
# Vanishing of restrictions to conjugate subgroups

Let `G` be a topological group, `M` a continuous `G`-module and `x ∈ H¹(G, M)`. For subgroups
`U, V ≤ G` and `g ∈ G` with `g⁻¹ V g ⊆ U`, the restriction of `x` to `V` is the image of its
restriction to `U` under conjugation by `g`
(`TauCeti.ContCohomology.explicitMap1_explicitRes1_of_conj`). Hence if `x` restricts to `0` on `U`,
it restricts to `0` on `V`, and `x` restricts to `0` on `U` exactly when it restricts to `0` on the
conjugate `g U g⁻¹`.

For a Galois group `Gal(Ω/K)` and a place `A` of `Ω` (a valuation subring), the decomposition group
of `g • A` is the conjugate of that of `A`. So whether a class restricts to `0` on the decomposition
group at a place depends only on the `Gal(Ω/K)`-orbit of the place: a local condition `0` at one
place above a finite place `v` of `K` is the same as the condition `0` at every place above `v` in
the same orbit.

## Main definitions

* `TauCeti.ContCohomology.subgroupInverseConj g h`: the continuous homomorphism `V → U`,
  `v ↦ g⁻¹ * v * g`, for `g⁻¹ V g ⊆ U`.

## Main results

* `TauCeti.ContCohomology.explicitRes1_eq_zero_of_forall_conj_mem`: if `g⁻¹ V g ⊆ U` and `x`
  restricts to `0` on `U`, then `x` restricts to `0` on `V`.
* `TauCeti.ContCohomology.explicitRes1_map_conj_eq_zero_iff`: `x` restricts to `0` on `g U g⁻¹`
  exactly when it restricts to `0` on `U`.
* `TauCeti.ContCohomology.explicitRes1_decompositionSubgroup_smul_eq_zero_iff`: `x` restricts to
  `0` on the decomposition group at `g • A` exactly when it does at `A`.

## References

* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I, §5,
  for the conjugation maps.
-/

public section

open scoped Pointwise

namespace TauCeti.ContCohomology

section General

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- **Inverse conjugation into a subgroup.** For subgroups `U, V` and `g` with `g⁻¹ V g ⊆ U`, the
continuous homomorphism `V → U`, `v ↦ g⁻¹ * v * g`. -/
def subgroupInverseConj [SeparatelyContinuousMul G] {U V : Subgroup G} (g : G)
    (h : ∀ v ∈ V, g⁻¹ * v * g ∈ U) : V →ₜ* U where
  toFun v := ⟨g⁻¹ * v * g, h v v.property⟩
  map_one' := Subtype.ext <| by simp
  map_mul' a b := Subtype.ext <| by simp [mul_assoc]
  continuous_toFun := continuous_induced_rng.2 <|
    ((IsTopologicalGroup.continuous_conj (G := G) g⁻¹).comp continuous_subtypeVal).congr
      fun v ↦ by simp

/-- Evaluation of `subgroupInverseConj`. -/
@[simp]
theorem coe_subgroupInverseConj_apply [SeparatelyContinuousMul G] {U V : Subgroup G} (g : G)
    (h : ∀ v ∈ V, g⁻¹ * v * g ∈ U) (v : V) : (subgroupInverseConj g h v : G) = g⁻¹ * v * g :=
  (rfl)

variable [IsTopologicalGroup G] (M : Type*) [AddCommGroup M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [DistribMulAction G M] [ContinuousSMul G M]

/-- **Vanishing passes to conjugate subgroups.** If `g⁻¹ V g ⊆ U` and `x ∈ H¹(G, M)` restricts to
`0` on `U`, then `x` restricts to `0` on `V`. -/
theorem explicitRes1_eq_zero_of_forall_conj_mem {U V : Subgroup G} {g : G}
    (h : ∀ v ∈ V, g⁻¹ * v * g ∈ U) {x : H1 G M} (hx : explicitRes1 G M U x = 0) :
    explicitRes1 G M V x = 0 := by
  rw [← explicitMap1_explicitRes1_of_conj G M U V g (subgroupInverseConj g h) (fun _ ↦ rfl)
    (DistribSMul.toAddMonoidHom M g) (fun _ ↦ rfl) x, hx, map_zero]

/-- **Restriction to a conjugate subgroup.** A class restricts to `0` on `g U g⁻¹` exactly when it
restricts to `0` on `U`. -/
theorem explicitRes1_map_conj_eq_zero_iff (U : Subgroup G) (g : G) {x : H1 G M} :
    explicitRes1 G M (U.map (MulAut.conj g).toMonoidHom) x = 0 ↔ explicitRes1 G M U x = 0 := by
  refine ⟨explicitRes1_eq_zero_of_forall_conj_mem M (g := g⁻¹) fun u hu ↦ ?_,
    explicitRes1_eq_zero_of_forall_conj_mem M (g := g) fun v hv ↦ ?_⟩
  · exact ⟨u, hu, by simp⟩
  · obtain ⟨u, hu, rfl⟩ := hv
    simpa [mul_assoc] using hu

end General

section Decomposition

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (M : Type*) [AddCommGroup M]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [DistribMulAction (Ω ≃ₐ[K] Ω) M]
  [ContinuousSMul (Ω ≃ₐ[K] Ω) M]

/-- **Vanishing at decomposition groups depends only on the orbit of the place.** A class of
`H¹(Gal(Ω/K), M)` restricts to `0` on the decomposition group at `g • A` exactly when it restricts
to `0` on the decomposition group at `A`. -/
theorem explicitRes1_decompositionSubgroup_smul_eq_zero_iff (A : ValuationSubring Ω)
    (g : Ω ≃ₐ[K] Ω) {x : H1 (Ω ≃ₐ[K] Ω) M} :
    explicitRes1 _ M ((g • A).decompositionSubgroup K) x = 0 ↔
      explicitRes1 _ M (A.decompositionSubgroup K) x = 0 := by
  rw [ValuationSubring.decompositionSubgroup, MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  exact explicitRes1_map_conj_eq_zero_iff M _ g

end Decomposition

end TauCeti.ContCohomology
