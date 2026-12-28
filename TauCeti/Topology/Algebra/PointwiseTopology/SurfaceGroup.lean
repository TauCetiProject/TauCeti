/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas
public import TauCeti.GroupTheory.SurfaceGroup.Free
public import TauCeti.GroupTheory.SurfaceGroup.HolonomyTuple
public import TauCeti.Topology.Algebra.PointwiseTopology.Basic

/-!
# Spaces of representations of surface groups

For a topological group `H`, the homomorphisms out of the orientable surface group
`S⁺(g, m) = ⟨a₁, b₁, …, a_g, b_g, p₁, …, p_m | [a₁, b₁] ⋯ [a_g, b_g] p₁ ⋯ p_m⟩` into `H` carry the
topology of pointwise convergence (`TauCeti.PointwiseTopology.topology`). Evaluation at the
generators identifies this space with the set of tuples `(α, β, γ)` in `H^g × H^g × H^m` whose
surface word `[α₁, β₁] ⋯ [α_g, β_g] γ₁ ⋯ γ_m` is trivial: the bijection
`TauCeti.SurfaceGroup.Orientable.homEquiv` is a homeomorphism
(`TauCeti.SurfaceGroup.Orientable.homHomeomorph`), it commutes with conjugation by `H`
(`TauCeti.SurfaceGroup.Orientable.homEquiv_conjAct_smul`), and its image is closed when `H` is
Hausdorff. With a boundary component, `m + 1 ≥ 1`, the last peripheral
element is determined by the others and the group is free, so evaluation at the other generators
is a homeomorphism onto all of `H^g × H^g × H^m`
(`TauCeti.SurfaceGroup.Orientable.isHomeomorph_eval_succ`).

Closedness needs `H` to be Hausdorff: for the indiscrete topology on a nonabelian group, the
commuting pairs, which form the image for `S⁺(1, 0) = ℤ²`, are neither empty nor everything.

## Main definitions

* `TauCeti.SurfaceGroup.Orientable.homHomeomorph`: evaluation at the generators as a
  homeomorphism onto the tuples satisfying the surface relation.
* `TauCeti.SurfaceGroup.holonomyTupleHomeomorph`: for a closed surface, the holonomy tuple as a
  homeomorphism onto the solutions of `⁅x₁, y₁⁆ ⋯ ⁅x_g, y_g⁆ = 1`.

## Main results

* `TauCeti.SurfaceGroup.isClosed_setOf_orientableWord_eq_one`: the solutions of the surface
  relation form a closed set in a Hausdorff group.
* `TauCeti.SurfaceGroup.Orientable.isClosedEmbedding_homEquiv`: evaluation at the generators is
  a closed embedding.
* `TauCeti.SurfaceGroup.Orientable.isHomeomorph_eval_succ`: with a boundary component the
  representation space is a power of `H`.

## References

* A. S. Sikora, *Character varieties*, Trans. Amer. Math. Soc. 364 (2012), 5173–5208, §5,
  Remark 24 (`Hom(F_m, G) = G^m`).
-/

public section

open Topology
open scoped TauCeti.PointwiseTopology

namespace TauCeti.SurfaceGroup

variable {g m : ℕ} {H : Type*} [Group H] [TopologicalSpace H]

section Words

/-- The orientable surface word `[α₁, β₁] ⋯ [α_g, β_g] γ₁ ⋯ γ_m` depends continuously on the
letters `(α, β, γ)`. -/
@[continuity, fun_prop]
theorem continuous_orientableWord [IsTopologicalGroup H] :
    Continuous fun t : (Fin g → H) × (Fin g → H) × (Fin m → H) ↦
      orientableWord t.1 t.2.1 t.2.2 := by
  simp_rw [orientableWord_def, List.ofFn_eq_map]
  exact (continuous_list_prod _ fun i _ ↦ by fun_prop).mul
    (continuous_list_prod _ fun j _ ↦ by fun_prop)

/-- In a Hausdorff topological group the solutions `(α, β, γ)` of the orientable surface relation
`[α₁, β₁] ⋯ [α_g, β_g] γ₁ ⋯ γ_m = 1` form a closed subset of `H^g × H^g × H^m`. -/
theorem isClosed_setOf_orientableWord_eq_one [IsTopologicalGroup H] [T2Space H] :
    IsClosed {t : (Fin g → H) × (Fin g → H) × (Fin m → H) | orientableWord t.1 t.2.1 t.2.2 = 1} :=
  isClosed_eq continuous_orientableWord continuous_const

end Words

namespace Orientable

variable [IsTopologicalGroup H]

/-- **The representation space of an orientable surface group.** Evaluation at the generators
`a₁, b₁, …, a_g, b_g, p₁, …, p_m` is a homeomorphism from `S⁺(g, m) →* H`, with the topology of
pointwise convergence, onto the tuples `(α, β, γ)` in `H^g × H^g × H^m` whose surface word
`[α₁, β₁] ⋯ [α_g, β_g] γ₁ ⋯ γ_m` is trivial. -/
def homHomeomorph :
    (Orientable g m →* H) ≃ₜ
      {t : (Fin g → H) × (Fin g → H) × (Fin m → H) // orientableWord t.1 t.2.1 t.2.2 = 1} where
  toEquiv := homEquiv
  continuous_toFun := by
    refine Continuous.subtype_mk (f := fun ρ ↦ (homEquiv ρ).val) ?_ fun ρ ↦ (homEquiv ρ).property
    simp only [homEquiv_apply]
    exact (continuous_pi fun i ↦ PointwiseTopology.continuous_eval (a g m i)).prodMk <|
      (continuous_pi fun i ↦ PointwiseTopology.continuous_eval (b g m i)).prodMk <|
        continuous_pi fun j ↦ PointwiseTopology.continuous_eval (peripheral g m j)
  continuous_invFun := by
    refine (PointwiseTopology.continuous_iff_of_closure_eq_top
      (PresentedGroup.closure_range_of _)).2 ?_
    rintro (i | i | j)
    · rw [← a_def]
      simp only [Equiv.invFun_as_coe, homEquiv_symm_apply, lift_a]
      fun_prop
    · rw [← b_def]
      simp only [Equiv.invFun_as_coe, homEquiv_symm_apply, lift_b]
      fun_prop
    · rw [← peripheral_def]
      simp only [Equiv.invFun_as_coe, homEquiv_symm_apply, lift_peripheral]
      fun_prop

@[simp]
theorem homHomeomorph_apply (ρ : Orientable g m →* H) :
    homHomeomorph ρ = homEquiv ρ :=
  (rfl)

@[simp]
theorem homHomeomorph_symm_apply
    (t : {t : (Fin g → H) × (Fin g → H) × (Fin m → H) // orientableWord t.1 t.2.1 t.2.2 = 1}) :
    homHomeomorph.symm t = homEquiv.symm t :=
  (rfl)

/-- For a Hausdorff group `H`, evaluation at the generators of `S⁺(g, m)` is a closed embedding of
`S⁺(g, m) →* H` in `H^g × H^g × H^m`. -/
theorem isClosedEmbedding_homEquiv [T2Space H] :
    IsClosedEmbedding fun ρ : Orientable g m →* H ↦
      (homEquiv ρ : (Fin g → H) × (Fin g → H) × (Fin m → H)) :=
  isClosed_setOf_orientableWord_eq_one.isClosedEmbedding_subtypeVal.comp
    homHomeomorph.isClosedEmbedding

/-- **Surfaces with boundary.** Evaluation at `a₁, b₁, …, a_g, b_g, p₁, …, p_m` is a homeomorphism
from `S⁺(g, m + 1) →* H` onto `H^g × H^g × H^m`: the last peripheral element is determined by the
others, and these form a free basis. -/
theorem isHomeomorph_eval_succ :
    IsHomeomorph fun ρ : Orientable g (m + 1) →* H ↦
      ((fun i ↦ ρ (a g (m + 1) i), fun i ↦ ρ (b g (m + 1) i),
        fun j : Fin m ↦ ρ (peripheral g (m + 1) j.castSucc)) :
          (Fin g → H) × (Fin g → H) × (Fin m → H)) := by
  convert (((freeBasis g m).liftHomeomorph (H := H)).symm.trans <|
    Homeomorph.sumArrowHomeomorphProdArrow.trans <|
      (Homeomorph.refl _).prodCongr Homeomorph.sumArrowHomeomorphProdArrow).isHomeomorph using 1
  ext ρ <;> simp [Homeomorph.sumArrowHomeomorphProdArrow, Equiv.sumArrowEquivProdArrow]

end Orientable

section HolonomyTuple

variable {Γ : Type*} [Group Γ] [IsTopologicalGroup H] (e : Orientable g 0 ≃* Γ)

/-- **The representation space of a closed surface group**, as the solution space of the surface
relation: for an isomorphism `e : S⁺(g, 0) ≃* Γ`, sending a homomorphism to its holonomy tuple is a
homeomorphism from `Γ →* H`, with the topology of pointwise convergence, onto the tuples of pairs
with `⁅x₁, y₁⁆ ⋯ ⁅x_g, y_g⁆ = 1`. -/
def holonomyTupleHomeomorph :
    (Γ →* H) ≃ₜ {x : Fin g → H × H // commutatorProduct g x = 1} where
  toEquiv := holonomyTupleEquiv e
  continuous_toFun := by
    refine continuous_induced_rng.2 (continuous_pi fun j ↦ ?_)
    simp only [Equiv.toFun_as_coe, Function.comp_apply, coe_holonomyTupleEquiv_apply,
      holonomyTuple_apply]
    exact (PointwiseTopology.continuous_eval _).inv.prodMk (PointwiseTopology.continuous_eval _).inv
  continuous_invFun := by
    refine (MonoidHom.isEmbedding_precomp_of_surjective
      (α := e.toMonoidHom) e.surjective).continuous_iff.2 ?_
    refine (PointwiseTopology.continuous_iff_of_closure_eq_top
      (PresentedGroup.closure_range_of _)).2 ?_
    rintro (i | i | j)
    · simp only [← Orientable.a_def, Function.comp_apply, Equiv.invFun_as_coe, MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom, holonomyTupleEquiv_symm_apply_a]
      exact (continuous_fst.comp ((continuous_apply i).comp continuous_subtypeVal)).inv
    · simp only [← Orientable.b_def, Function.comp_apply, Equiv.invFun_as_coe, MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom, holonomyTupleEquiv_symm_apply_b]
      exact (continuous_snd.comp ((continuous_apply i).comp continuous_subtypeVal)).inv
    · exact j.elim0

@[simp]
theorem holonomyTupleHomeomorph_apply (ρ : Γ →* H) :
    holonomyTupleHomeomorph e ρ = holonomyTupleEquiv e ρ :=
  (rfl)

@[simp]
theorem holonomyTupleHomeomorph_symm_apply
    (x : {x : Fin g → H × H // commutatorProduct g x = 1}) :
    (holonomyTupleHomeomorph e).symm x = (holonomyTupleEquiv e).symm x :=
  (rfl)

end HolonomyTuple

end TauCeti.SurfaceGroup
