/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.CenterProjection
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.SurfaceGroup
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Lie.Subgroup.Center

/-!
# Surface group cohomology with coefficients in the adjoint representation of a compact group

Let `G` be a compact Lie group with Lie algebra `𝔤`, let `π = S⁺(g, 0)` be the fundamental group of
the closed orientable surface of genus `g` (`TauCeti.SurfaceGroup.Orientable g 0`), and let
`ρ : π → G` be a homomorphism, the holonomy of a flat `G`-bundle over the surface. This file
computes the dimensions of the one-cocycles `Z¹(π, 𝔤_(Ad ρ))` and of the first cohomology
`H¹(π, 𝔤_(Ad ρ))` of `π` with coefficients in the adjoint representation `Ad ∘ ρ`, in terms of the
centre `𝔷` and the derived algebra `[𝔤, 𝔤]` of `𝔤`.

The Lie algebra of a compact group splits as `𝔤 = 𝔷 ⊕ [𝔤, 𝔤]`, and `Ad` preserves both summands,
so the fixed vectors of `Ad ∘ ρ` split as `𝔤^π = 𝔷^π ⊕ [𝔤, 𝔤]^π`
(`TauCeti.Lie.finrank_invariants_adjointRepresentation_comp`). An `Ad`-invariant inner product on
`𝔤` makes `𝔤_(Ad ρ)` self-dual, so the Fox calculus count of
`TauCeti.RepresentationTheory.Homological.GroupCohomology.SurfaceGroup` gives

`dim Z¹ = (2g - 1) dim 𝔤 + dim 𝔷^π + dim [𝔤, 𝔤]^π`,
`dim H¹ = (2g - 2) dim 𝔤 + 2 dim 𝔷^π + 2 dim [𝔤, 𝔤]^π`

(`finrank_cocycles₁_adjointRepresentation_comp_add_finrank`,
`finrank_H1_adjointRepresentation_comp_add_two_mul_finrank`), written without subtraction. When
`G` is connected, `G` acts trivially on `𝔷`, so `𝔷^π = 𝔷`
(`TauCeti.Lie.center_le_invariants_adjointRepresentation_comp`).

On the **regular semisimple locus**, where `ρ` fixes no nonzero vector of `[𝔤, 𝔤]`, only the
centre contributes:

`dim Z¹ = (2g - 1) dim 𝔤 + dim 𝔷^π`, `dim H¹ = (2g - 2) dim 𝔤 + 2 dim 𝔷^π`

(`finrank_cocycles₁_adjointRepresentation_comp_add_finrank_of_inf_derivedSeries_eq_bot`,
`finrank_H1_adjointRepresentation_comp_add_two_mul_finrank_of_inf_derivedSeries_eq_bot`), which
for connected `G` are `(2g - 1) dim 𝔤 + dim 𝔷` and `(2g - 2) dim 𝔤 + 2 dim 𝔷`
(`finrank_cocycles₁_adjointRepresentation_comp_add_finrank_center_of_inf_derivedSeries_eq_bot`,
`finrank_H1_adjointRepresentation_comp_add_two_mul_finrank_center_of_inf_derivedSeries_eq_bot`).
For `G = U(1)` the derived algebra vanishes, every `ρ` is regular, and `dim H¹ = 2g`. These are
the group-cohomological forms of the dimension `(2g - 2) dim 𝔤 + 2 dim 𝔷` of the moduli space of
flat `G`-connections near a connection whose holonomy has no infinitesimal centralizer in
`[𝔤, 𝔤]`, and of the dimension `(2g - 1) dim 𝔤 + dim 𝔷` of the framed moduli space there.

## Main results

All declarations are in the namespace `TauCeti.Lie`.

* `finrank_cocycles₁_adjointRepresentation_comp_add_finrank`,
  `finrank_H1_adjointRepresentation_comp_add_two_mul_finrank`: the dimensions of `Z¹(π, 𝔤_(Ad ρ))`
  and `H¹(π, 𝔤_(Ad ρ))` for a compact group, through the fixed vectors in `𝔷` and in `[𝔤, 𝔤]`.
* `finrank_cocycles₁_adjointRepresentation_comp_add_finrank_of_preconnectedSpace`,
  `finrank_H1_adjointRepresentation_comp_add_two_mul_finrank_of_preconnectedSpace`: the same for a
  connected group, with all of `𝔷` fixed.
* `finrank_cocycles₁_adjointRepresentation_comp_add_finrank_of_inf_derivedSeries_eq_bot`,
  `finrank_H1_adjointRepresentation_comp_add_two_mul_finrank_of_inf_derivedSeries_eq_bot`: the
  dimensions on the regular semisimple locus.
* `finrank_cocycles₁_adjointRepresentation_comp_add_finrank_center_of_inf_derivedSeries_eq_bot`,
  `finrank_H1_adjointRepresentation_comp_add_two_mul_finrank_center_of_inf_derivedSeries_eq_bot`:
  the same for a connected group, `(2g - 1) dim 𝔤 + dim 𝔷` and `(2g - 2) dim 𝔤 + 2 dim 𝔷`.

## References

* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Advances in
  Mathematics 54 (1984), 200–225, §1 (the Zariski tangent space `Z¹(π; 𝔤_(Ad ρ))` and the dimension
  of the representation variety at a point with small centralizer).
* J. Huebschmann, *Symplectic and Poisson structures of certain moduli spaces I*, Duke
  Mathematical Journal 80 (1995), 737–756, Theorem 2.33 (the regular part of the moduli space and
  its dimension).
-/

public section

open LieAlgebra Module groupCohomology TauCeti.SurfaceGroup
open scoped ContDiff Manifold

namespace TauCeti.Lie

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] {g : ℕ} (ρ : Orientable g 0 →* G)

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- The adjoint representation along a homomorphism into a compact Lie group has a nondegenerate
invariant form: the restriction of an `Ad`-invariant inner product. -/
private theorem exists_isInvariantForm_adjointRepresentation_comp_nondegenerate :
    ∃ B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G),
      Representation.IsInvariantForm ((adjointRepresentation ℝ I G).comp ρ) B ∧
        B.Nondegenerate := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨B, hB, hsymm, -, hsep⟩ :=
    exists_bilinForm_isInvariantForm_adjointRepresentation (I := I) (G := G)
  exact ⟨B, hB.comp ρ, hsymm.isRefl.nondegenerate_iff_separatingLeft.2 hsep⟩

/-- **The dimension of the one-cocycles of a surface group in the adjoint representation of a
compact group**: `dim Z¹(π, 𝔤_(Ad ρ)) = (2g - 1) dim 𝔤 + dim 𝔷^π + dim [𝔤, 𝔤]^π`, written without
subtraction. -/
theorem finrank_cocycles₁_adjointRepresentation_comp_add_finrank :
    finrank ℝ (cocycles₁ (Rep.of ((adjointRepresentation ℝ I G).comp ρ))) +
        finrank ℝ (GroupLieAlgebra I G) =
      2 * g * finrank ℝ (GroupLieAlgebra I G) +
        finrank ℝ (Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ⊓
          (center ℝ (GroupLieAlgebra I G)).toSubmodule :) +
        finrank ℝ (Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ⊓
          (derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule :) := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨B, hB, hB'⟩ := exists_isInvariantForm_adjointRepresentation_comp_nondegenerate (I := I) ρ
  rw [Representation.finrank_cocycles₁_orientable_add_finrank_of_isInvariantForm _ hB hB',
    finrank_invariants_adjointRepresentation_comp, add_assoc]

/-- **The Euler formula for a surface group in the adjoint representation of a compact group**:
`dim H¹(π, 𝔤_(Ad ρ)) = (2g - 2) dim 𝔤 + 2 dim 𝔷^π + 2 dim [𝔤, 𝔤]^π`, written without
subtraction. -/
theorem finrank_H1_adjointRepresentation_comp_add_two_mul_finrank :
    finrank ℝ (H1 (Rep.of ((adjointRepresentation ℝ I G).comp ρ))) +
        2 * finrank ℝ (GroupLieAlgebra I G) =
      2 * g * finrank ℝ (GroupLieAlgebra I G) +
        2 * finrank ℝ (Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ⊓
          (center ℝ (GroupLieAlgebra I G)).toSubmodule :) +
        2 * finrank ℝ (Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ⊓
          (derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule :) := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨B, hB, hB'⟩ := exists_isInvariantForm_adjointRepresentation_comp_nondegenerate (I := I) ρ
  rw [Representation.finrank_H1_orientable_add_two_mul_finrank_of_isInvariantForm _ hB hB',
    finrank_invariants_adjointRepresentation_comp]
  ring

/-- **The dimension of the one-cocycles on the regular semisimple locus**: if `ρ` fixes no nonzero
vector of `[𝔤, 𝔤]`, then `dim Z¹(π, 𝔤_(Ad ρ)) = (2g - 1) dim 𝔤 + dim 𝔷^π`, written without
subtraction. -/
theorem finrank_cocycles₁_adjointRepresentation_comp_add_finrank_of_inf_derivedSeries_eq_bot
    (h : Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ⊓
      (derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule = ⊥) :
    finrank ℝ (cocycles₁ (Rep.of ((adjointRepresentation ℝ I G).comp ρ))) +
        finrank ℝ (GroupLieAlgebra I G) =
      2 * g * finrank ℝ (GroupLieAlgebra I G) +
        finrank ℝ (Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ⊓
          (center ℝ (GroupLieAlgebra I G)).toSubmodule :) := by
  rw [finrank_cocycles₁_adjointRepresentation_comp_add_finrank, h, finrank_bot, add_zero]

/-- **The dimension of the first cohomology on the regular semisimple locus**: if `ρ` fixes no
nonzero vector of `[𝔤, 𝔤]`, then `dim H¹(π, 𝔤_(Ad ρ)) = (2g - 2) dim 𝔤 + 2 dim 𝔷^π`, written
without subtraction. For connected `G`, `𝔷^π = 𝔷`
(`TauCeti.Lie.center_le_invariants_adjointRepresentation_comp`), and this is
`(2g - 2) dim 𝔤 + 2 dim 𝔷`
(`finrank_H1_adjointRepresentation_comp_add_two_mul_finrank_center_of_inf_derivedSeries_eq_bot`).
-/
theorem finrank_H1_adjointRepresentation_comp_add_two_mul_finrank_of_inf_derivedSeries_eq_bot
    (h : Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ⊓
      (derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule = ⊥) :
    finrank ℝ (H1 (Rep.of ((adjointRepresentation ℝ I G).comp ρ))) +
        2 * finrank ℝ (GroupLieAlgebra I G) =
      2 * g * finrank ℝ (GroupLieAlgebra I G) +
        2 * finrank ℝ (Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ⊓
          (center ℝ (GroupLieAlgebra I G)).toSubmodule :) := by
  rw [finrank_H1_adjointRepresentation_comp_add_two_mul_finrank, h, finrank_bot, mul_zero,
    add_zero]

section Connected

variable [PreconnectedSpace G]

/-- **The dimension of the one-cocycles for a connected compact group**:
`dim Z¹(π, 𝔤_(Ad ρ)) = (2g - 1) dim 𝔤 + dim 𝔷 + dim [𝔤, 𝔤]^π`, written without subtraction. -/
theorem finrank_cocycles₁_adjointRepresentation_comp_add_finrank_of_preconnectedSpace :
    finrank ℝ (cocycles₁ (Rep.of ((adjointRepresentation ℝ I G).comp ρ))) +
        finrank ℝ (GroupLieAlgebra I G) =
      2 * g * finrank ℝ (GroupLieAlgebra I G) +
        finrank ℝ (center ℝ (GroupLieAlgebra I G)).toSubmodule +
        finrank ℝ (Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ⊓
          (derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule :) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  rw [finrank_cocycles₁_adjointRepresentation_comp_add_finrank,
    inf_eq_right.2 (center_le_invariants_adjointRepresentation_comp ρ)]

/-- **The Euler formula for a connected compact group**:
`dim H¹(π, 𝔤_(Ad ρ)) = (2g - 2) dim 𝔤 + 2 dim 𝔷 + 2 dim [𝔤, 𝔤]^π`, written without
subtraction. -/
theorem finrank_H1_adjointRepresentation_comp_add_two_mul_finrank_of_preconnectedSpace :
    finrank ℝ (H1 (Rep.of ((adjointRepresentation ℝ I G).comp ρ))) +
        2 * finrank ℝ (GroupLieAlgebra I G) =
      2 * g * finrank ℝ (GroupLieAlgebra I G) +
        2 * finrank ℝ (center ℝ (GroupLieAlgebra I G)).toSubmodule +
        2 * finrank ℝ (Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ⊓
          (derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule :) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  rw [finrank_H1_adjointRepresentation_comp_add_two_mul_finrank,
    inf_eq_right.2 (center_le_invariants_adjointRepresentation_comp ρ)]

/-- **The dimension of the one-cocycles on the regular semisimple locus of a connected compact
group**: if `ρ` fixes no nonzero vector of `[𝔤, 𝔤]`, then
`dim Z¹(π, 𝔤_(Ad ρ)) = (2g - 1) dim 𝔤 + dim 𝔷`, written without subtraction. -/
theorem
    finrank_cocycles₁_adjointRepresentation_comp_add_finrank_center_of_inf_derivedSeries_eq_bot
    (h : Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ⊓
      (derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule = ⊥) :
    finrank ℝ (cocycles₁ (Rep.of ((adjointRepresentation ℝ I G).comp ρ))) +
        finrank ℝ (GroupLieAlgebra I G) =
      2 * g * finrank ℝ (GroupLieAlgebra I G) +
        finrank ℝ (center ℝ (GroupLieAlgebra I G)).toSubmodule := by
  rw [finrank_cocycles₁_adjointRepresentation_comp_add_finrank_of_preconnectedSpace, h,
    finrank_bot, add_zero]

/-- **The dimension of the first cohomology on the regular semisimple locus of a connected compact
group**: if `ρ` fixes no nonzero vector of `[𝔤, 𝔤]`, then
`dim H¹(π, 𝔤_(Ad ρ)) = (2g - 2) dim 𝔤 + 2 dim 𝔷`, written without subtraction. -/
theorem
    finrank_H1_adjointRepresentation_comp_add_two_mul_finrank_center_of_inf_derivedSeries_eq_bot
    (h : Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ⊓
      (derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule = ⊥) :
    finrank ℝ (H1 (Rep.of ((adjointRepresentation ℝ I G).comp ρ))) +
        2 * finrank ℝ (GroupLieAlgebra I G) =
      2 * g * finrank ℝ (GroupLieAlgebra I G) +
        2 * finrank ℝ (center ℝ (GroupLieAlgebra I G)).toSubmodule := by
  rw [finrank_H1_adjointRepresentation_comp_add_two_mul_finrank_of_preconnectedSpace, h,
    finrank_bot, mul_zero, add_zero]

end Connected

end TauCeti.Lie
