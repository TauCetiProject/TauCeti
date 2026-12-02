/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas
public import TauCeti.GroupTheory.SurfaceGroup.Free
public import TauCeti.Topology.Algebra.PointwiseTopology.Basic

/-!
# Spaces of representations of surface groups

For a topological group `H`, the homomorphisms out of the orientable surface group
`S⁺(g, m) = ⟨a₁, b₁, …, a_g, b_g, p₁, …, p_m | [a₁, b₁] ⋯ [a_g, b_g] p₁ ⋯ p_m⟩` into `H` carry the
topology of pointwise convergence (`TauCeti.PointwiseTopology.topology`). Evaluation at the
generators identifies this space with the set of tuples `(α, β, γ)` in `H^g × H^g × H^m` whose
surface word `[α₁, β₁] ⋯ [α_g, β_g] γ₁ ⋯ γ_m` is trivial: the bijection
`TauCeti.SurfaceGroup.Orientable.homEquiv` is a homeomorphism
(`TauCeti.SurfaceGroup.Orientable.homHomeomorph`), it commutes with conjugation by `H`, and its
image is closed when `H` is Hausdorff. With a boundary component, `m + 1 ≥ 1`, the last peripheral
element is determined by the others and the group is free, so evaluation at the other generators
is a homeomorphism onto all of `H^g × H^g × H^m`
(`TauCeti.SurfaceGroup.Orientable.isHomeomorph_eval_succ`). The same holds for the nonorientable
surface groups `S⁻(g, m)`.

Closedness needs `H` to be Hausdorff: for the indiscrete topology on a nonabelian group, the
commuting pairs, which form the image for `S⁺(1, 0) = ℤ²`, are neither empty nor everything.

## Main definitions

* `TauCeti.SurfaceGroup.Orientable.homHomeomorph` and
  `TauCeti.SurfaceGroup.Nonorientable.homHomeomorph`: evaluation at the generators as a
  homeomorphism onto the tuples satisfying the surface relation.

## Main results

* `TauCeti.SurfaceGroup.isClosed_setOf_orientableWord_eq_one` and
  `TauCeti.SurfaceGroup.isClosed_setOf_nonorientableWord_eq_one`: the solutions of the surface
  relation form a closed set in a Hausdorff group.
* `TauCeti.SurfaceGroup.Orientable.isClosedEmbedding_homEquiv` and
  `TauCeti.SurfaceGroup.Nonorientable.isClosedEmbedding_homEquiv`: evaluation at the generators is
  a closed embedding.
* `TauCeti.SurfaceGroup.Orientable.homEquiv_conjAct_smul` and
  `TauCeti.SurfaceGroup.Nonorientable.homEquiv_conjAct_smul`: evaluation at the generators is
  equivariant for conjugation.
* `TauCeti.SurfaceGroup.Orientable.isHomeomorph_eval_succ` and
  `TauCeti.SurfaceGroup.Nonorientable.isHomeomorph_eval_succ`: with a boundary component the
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

/-- The nonorientable surface word `κ₁ ^ 2 ⋯ κ_g ^ 2 γ₁ ⋯ γ_m` depends continuously on the
letters `(κ, γ)`. -/
@[continuity, fun_prop]
theorem continuous_nonorientableWord {M : Type*} [Monoid M] [TopologicalSpace M]
    [ContinuousMul M] :
    Continuous fun t : (Fin g → M) × (Fin m → M) ↦ nonorientableWord t.1 t.2 := by
  simp_rw [nonorientableWord_def, List.ofFn_eq_map]
  exact (continuous_list_prod _ fun i _ ↦ by fun_prop).mul
    (continuous_list_prod _ fun j _ ↦ by fun_prop)

/-- In a Hausdorff topological monoid the solutions `(κ, γ)` of the nonorientable surface relation
`κ₁ ^ 2 ⋯ κ_g ^ 2 γ₁ ⋯ γ_m = 1` form a closed subset of `M^g × M^m`. -/
theorem isClosed_setOf_nonorientableWord_eq_one {M : Type*} [Monoid M] [TopologicalSpace M]
    [ContinuousMul M] [T2Space M] :
    IsClosed {t : (Fin g → M) × (Fin m → M) | nonorientableWord t.1 t.2 = 1} :=
  isClosed_eq continuous_nonorientableWord continuous_const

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

omit [TopologicalSpace H] [IsTopologicalGroup H] in
/-- Evaluation at the generators of `S⁺(g, m)` is equivariant for conjugation by `H`. -/
theorem homEquiv_conjAct_smul (k : ConjAct H) (ρ : Orientable g m →* H) :
    (homEquiv (k • ρ) : (Fin g → H) × (Fin g → H) × (Fin m → H)) =
      k • (homEquiv ρ : (Fin g → H) × (Fin g → H) × (Fin m → H)) := by
  ext <;> simp [MonoidHom.conjAct_smul_def, ConjAct.smul_def]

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

namespace Nonorientable

variable [IsTopologicalGroup H]

/-- **The representation space of a nonorientable surface group.** Evaluation at the generators
`c₁, …, c_g, p₁, …, p_m` is a homeomorphism from `S⁻(g, m) →* H`, with the topology of pointwise
convergence, onto the pairs `(κ, γ)` in `H^g × H^m` whose surface word `κ₁ ^ 2 ⋯ κ_g ^ 2 γ₁ ⋯ γ_m`
is trivial. -/
def homHomeomorph :
    (Nonorientable g m →* H) ≃ₜ
      {t : (Fin g → H) × (Fin m → H) // nonorientableWord t.1 t.2 = 1} where
  toEquiv := homEquiv
  continuous_toFun := by
    refine Continuous.subtype_mk (f := fun ρ ↦ (homEquiv ρ).val) ?_ fun ρ ↦ (homEquiv ρ).property
    simp only [homEquiv_apply]
    exact (continuous_pi fun i ↦ PointwiseTopology.continuous_eval (c g m i)).prodMk <|
      continuous_pi fun j ↦ PointwiseTopology.continuous_eval (peripheral g m j)
  continuous_invFun := by
    refine (PointwiseTopology.continuous_iff_of_closure_eq_top
      (PresentedGroup.closure_range_of _)).2 ?_
    rintro (i | j)
    · rw [← c_def]
      simp only [Equiv.invFun_as_coe, homEquiv_symm_apply, lift_c]
      fun_prop
    · rw [← peripheral_def]
      simp only [Equiv.invFun_as_coe, homEquiv_symm_apply, lift_peripheral]
      fun_prop

@[simp]
theorem homHomeomorph_apply (ρ : Nonorientable g m →* H) :
    homHomeomorph ρ = homEquiv ρ :=
  (rfl)

@[simp]
theorem homHomeomorph_symm_apply
    (t : {t : (Fin g → H) × (Fin m → H) // nonorientableWord t.1 t.2 = 1}) :
    homHomeomorph.symm t = homEquiv.symm t :=
  (rfl)

/-- For a Hausdorff group `H`, evaluation at the generators of `S⁻(g, m)` is a closed embedding of
`S⁻(g, m) →* H` in `H^g × H^m`. -/
theorem isClosedEmbedding_homEquiv [T2Space H] :
    IsClosedEmbedding fun ρ : Nonorientable g m →* H ↦
      (homEquiv ρ : (Fin g → H) × (Fin m → H)) :=
  isClosed_setOf_nonorientableWord_eq_one.isClosedEmbedding_subtypeVal.comp
    homHomeomorph.isClosedEmbedding

omit [TopologicalSpace H] [IsTopologicalGroup H] in
/-- Evaluation at the generators of `S⁻(g, m)` is equivariant for conjugation by `H`. -/
theorem homEquiv_conjAct_smul (k : ConjAct H) (ρ : Nonorientable g m →* H) :
    (homEquiv (k • ρ) : (Fin g → H) × (Fin m → H)) =
      k • (homEquiv ρ : (Fin g → H) × (Fin m → H)) := by
  ext <;> simp [MonoidHom.conjAct_smul_def, ConjAct.smul_def]

/-- **Surfaces with boundary.** Evaluation at `c₁, …, c_g, p₁, …, p_m` is a homeomorphism from
`S⁻(g, m + 1) →* H` onto `H^g × H^m`: the last peripheral element is determined by the others, and
these form a free basis. -/
theorem isHomeomorph_eval_succ :
    IsHomeomorph fun ρ : Nonorientable g (m + 1) →* H ↦
      ((fun i ↦ ρ (c g (m + 1) i), fun j : Fin m ↦ ρ (peripheral g (m + 1) j.castSucc)) :
          (Fin g → H) × (Fin m → H)) := by
  convert (((freeBasis g m).liftHomeomorph (H := H)).symm.trans
    Homeomorph.sumArrowHomeomorphProdArrow).isHomeomorph using 1
  ext ρ <;> simp [Homeomorph.sumArrowHomeomorphProdArrow, Equiv.sumArrowEquivProdArrow]

end Nonorientable

end TauCeti.SurfaceGroup
