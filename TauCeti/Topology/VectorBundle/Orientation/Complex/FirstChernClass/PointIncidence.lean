/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
public import TauCeti.Topology.VectorBundle.Orientation.Complex.Whitney.Pi
public import TauCeti.Topology.VectorBundle.Pullback

/-!
# Point incidence and the cup powers of the point class

Let `D` be a complex line bundle over `X × Y`, such as a universal line over a space `X` times a
parameter space `Y` of solutions of an equation on `X`. For a point `x ∈ X` write `D_x` for the
restriction of `D` to the slice `{x} × Y`, its pullback along `y ↦ (x, y)`. Its first Chern class
`μ = c₁(D_x) ∈ H²(Y; ℤ)` is the slant product `c₁(D) / [x]`
(`TauCeti.singularSlant_singularHomology₀Section_firstChernClass`), the point class of `Y`; along a
path from `x` to `x'` the slices are homotopic, so `μ` depends only on the path component of `x`
(`TauCeti.firstChernClass_pullback_prodMk_const_eq_of_joined`).

Fix points `x₀, …, x_r` of `X`. A section `α` of `D` restricts to sections `α(xⱼ, ·)` of the lines
`D_{xⱼ}`, and the parameters `y` with `α(xⱼ, y) = 0` for every `j` are those whose section passes
through all the points. These are the zeros of one section of the **point-incidence bundle**
`D_{x₀} ⊕ ⋯ ⊕ D_{x_r}` over `Y`, the direct sum `fun y ↦ ∀ j, D (xⱼ, y)` of the restrictions. Its
Euler class is the product of their first Chern classes
(`TauCeti.complexEulerClass_pi_of_finrank_eq_one`), so, when the points lie in the path component
of `x`,

`e(D_{x₀} ⊕ ⋯ ⊕ D_{x_r}) = μ ⌣ ⋯ ⌣ μ = μ^(r + 1)`

(`TauCeti.complexEulerClass_pi_pullback_prodMk_const_eq_degreeTwoCupMultilinear`), with no factor
from the number of points or their order. Consequently the cup power `μ^(r + 1)` is supported on the
incidence locus `Z = {y | α(xⱼ, y) = 0 for all j}`: it is the image of a class of
`H^(2r + 2)(Y, Y ∖ Z; ℤ)`
(`TauCeti.degreeTwoCupMultilinear_firstChernClass_mem_range_singularCohomologyπ`), the pull-back
of the Thom class along the incidence section. In particular `μ^(r + 1) = 0` when no parameter
has its section vanishing at all the points
(`TauCeti.degreeTwoCupMultilinear_firstChernClass_eq_zero_of_forall_exists_ne_zero`). For a
universal line over a moduli space `Y`, this places the point insertion `μ^(r + 1)` on the solutions
whose section vanishes at the `r + 1` points; identifying it with a count of those solutions needs,
in addition, transversality of the incidence section.

The cup powers are the iterated products `TopCat.degreeTwoCupMultilinear` in the coefficients
`ULift ℤ` of Euler classes; as for the Whitney product formula, `X`, `Y`, the fibres of `D` and its
model fibre lie in the lowest universe.

## Main results

* `TauCeti.firstChernClass_pullback_prodMk_const_eq_of_joined`: the first Chern classes of the
  restrictions of `D` to the slices through two points joined by a path agree.
* `TauCeti.complexEulerClass_pi_pullback_prodMk_const_eq_degreeTwoCupMultilinear`: the
  point-incidence bundle of points in the path component of `x₀` has Euler class `μ^(r + 1)`.
* `TauCeti.degreeTwoCupMultilinear_firstChernClass_mem_range_singularCohomologyπ`: `μ^(r + 1)` is
  the image of a relative class supported on the incidence locus of a section of `D`.
* `TauCeti.degreeTwoCupMultilinear_firstChernClass_eq_zero_of_forall_exists_ne_zero`: `μ^(r + 1)`
  vanishes when the incidence locus is empty.

## References

* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609 (the universal line bundles of vortex and Seiberg–Witten moduli spaces and the point
  constraints).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §§9, 14 (the Euler class of a sum of lines and its zero locus).
-/

public section

noncomputable section

open Bundle Module

namespace TauCeti

section IncidenceSection

variable {X Y F : Type} [TopologicalSpace X] [TopologicalSpace Y] {D : X × Y → Type}
  [TopologicalSpace (TotalSpace F D)]

/-- The incidence section `y ↦ (α(x₀, y), …, α(x_r, y))` of the point-incidence bundle defined by a
continuous section `α` of `D` is continuous. -/
private theorem continuous_totalSpaceMk_pi_pullback_prodMk_const {r : ℕ} {xs : Fin (r + 1) → X}
    {α : ∀ p, D p} (hα : Continuous fun p ↦ TotalSpace.mk' F p (α p)) :
    Continuous fun y ↦ TotalSpace.mk' (Fin (r + 1) → F)
      (E := fun y ↦ ∀ j, (⇑((ContinuousMap.const Y (xs j)).prodMk (ContinuousMap.id Y)) *ᵖ D) y)
      y (fun j ↦ α (xs j, y)) := by
  refine FiberBundle.Pi.continuous_iff.2 ⟨continuous_id, fun j ↦ ?_⟩
  exact (inducing_pullbackTotalSpaceEmbedding F D _).continuous_iff.2
    (continuous_id.prodMk (hα.comp (continuous_const.prodMk continuous_id)))

end IncidenceSection

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F]
  {D : X × Y → Type} [∀ p, AddCommGroup (D p)] [∀ p, Module ℝ (D p)] [∀ p, Module ℂ (D p)]
  [∀ p, IsScalarTower ℝ ℂ (D p)] [∀ p, TopologicalSpace (D p)] [TopologicalSpace (TotalSpace F D)]
  [FiberBundle F D] [VectorBundle ℂ F D]

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [∀ p, Module ℝ (D p)] [∀ p, IsScalarTower ℝ ℂ (D p)] in
/-- **The point class does not depend on the point within a path component.** For a complex vector
bundle `D` over `X × Y` and points `x, x'` of `X` joined by a path, the restrictions of `D` to the
slices `{x} × Y` and `{x'} × Y`, its pullbacks along `y ↦ (x, y)` and `y ↦ (x', y)`, have the same
first Chern class. -/
theorem firstChernClass_pullback_prodMk_const_eq_of_joined {x x' : X} (h : Joined x x') :
    firstChernClass F (⇑((ContinuousMap.const Y x).prodMk (ContinuousMap.id Y)) *ᵖ D) =
      firstChernClass F (⇑((ContinuousMap.const Y x').prodMk (ContinuousMap.id Y)) *ᵖ D) := by
  rw [firstChernClass_pullback, firstChernClass_pullback]
  -- The slice inclusion `y ↦ (x, y)` is `CartesianMonoidalCategory.lift` of the constant map and
  -- the identity, and the two slice inclusions are homotopic along the path.
  exact TopCat.singularCohomologyMap_lift_const_eq_of_joined_apply (X := TopCat.of X)
    (Y := TopCat.of Y) h (g := CategoryTheory.CategoryStruct.id (TopCat.of Y)) 2
    (firstChernClass F D)

/-- **The Euler class of the point-incidence bundle is the cup power of the point class.** For a
complex line bundle `D` over `X × Y` and points `x₀, …, x_r` of `X` in the path component of a
point `x`, the direct sum `D_{x₀} ⊕ ⋯ ⊕ D_{x_r}` of the restrictions of `D` to the slices
`{xⱼ} × Y` has Euler class `μ^(r + 1) = μ ⌣ ⋯ ⌣ μ`, where `μ = c₁(D_x) = c₁(D) / [x]`. -/
theorem complexEulerClass_pi_pullback_prodMk_const_eq_degreeTwoCupMultilinear {r : ℕ}
    (hF : finrank ℂ F = 1) (h : finrank ℂ (Fin (r + 1) → F) = r + 1) {xs : Fin (r + 1) → X}
    {x : X} (hxs : ∀ j, Joined (xs j) x) :
    complexEulerClass (Fin (r + 1) → F)
        (fun y ↦ ∀ j, (⇑((ContinuousMap.const Y (xs j)).prodMk (ContinuousMap.id Y)) *ᵖ D) y) h =
      (TopCat.of Y).degreeTwoCupMultilinear r fun _ ↦
        firstChernClass F (⇑((ContinuousMap.const Y x).prodMk (ContinuousMap.id Y)) *ᵖ D) := by
  rw [complexEulerClass_pi_of_finrank_eq_one (fun _ ↦ hF) h]
  exact congrArg _ (funext fun j ↦ firstChernClass_pullback_prodMk_const_eq_of_joined (hxs j))

/-- **The cup power of the point class is supported on the point-incidence locus.** For a complex
line bundle `D` over `X × Y` with a continuous section `α`, and points `x₀, …, x_r` of `X` in the
path component of a point `x`, the cup power `μ^(r + 1)` of `μ = c₁(D_x)` is the image in
`H^(2r + 2)(Y; ℤ)` of a class of `H^(2r + 2)(Y, Y ∖ Z; ℤ)`, where
`Z = {y | α(xⱼ, y) = 0 for all j}` is the set of parameters whose section passes through all the
points. -/
theorem degreeTwoCupMultilinear_firstChernClass_mem_range_singularCohomologyπ {r : ℕ}
    (hF : finrank ℂ F = 1) {xs : Fin (r + 1) → X} {x : X} (hxs : ∀ j, Joined (xs j) x)
    {α : ∀ p, D p} (hα : Continuous fun p ↦ TotalSpace.mk' F p (α p)) :
    (TopCat.of Y).degreeTwoCupMultilinear r (fun _ ↦
        firstChernClass F (⇑((ContinuousMap.const Y x).prodMk (ContinuousMap.id Y)) *ᵖ D)) ∈
      Set.range (TopPair.singularCohomologyπ
        (TopPair.ofSubset ({y | ∀ j, α (xs j, y) = 0}ᶜ : Set (TopCat.of Y)))
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (2 * r + 2)) := by
  have h : finrank ℂ (Fin (r + 1) → F) = r + 1 := by simp [Module.finrank_pi_fintype, hF]
  rw [← complexEulerClass_pi_pullback_prodMk_const_eq_degreeTwoCupMultilinear hF h hxs]
  refine complexEulerClass_mem_range_singularCohomologyπ _ _ h
    (continuous_totalSpaceMk_pi_pullback_prodMk_const hα) fun y hy hy₀ ↦ hy fun j ↦ ?_
  exact congrFun hy₀ j

/-- **The cup power of the point class vanishes when no section passes through all the points.**
For a complex line bundle `D` over `X × Y` with a continuous section `α`, and points `x₀, …, x_r`
of `X` in the path component of a point `x`, if for every `y` some `α(xⱼ, y)` is nonzero, then the
cup power `μ^(r + 1)` of `μ = c₁(D_x)` vanishes. -/
theorem degreeTwoCupMultilinear_firstChernClass_eq_zero_of_forall_exists_ne_zero {r : ℕ}
    (hF : finrank ℂ F = 1) {xs : Fin (r + 1) → X} {x : X} (hxs : ∀ j, Joined (xs j) x)
    {α : ∀ p, D p} (hα : Continuous fun p ↦ TotalSpace.mk' F p (α p))
    (hα₀ : ∀ y, ∃ j, α (xs j, y) ≠ 0) :
    (TopCat.of Y).degreeTwoCupMultilinear r (fun _ ↦
        firstChernClass F (⇑((ContinuousMap.const Y x).prodMk (ContinuousMap.id Y)) *ᵖ D)) = 0 := by
  have h : finrank ℂ (Fin (r + 1) → F) = r + 1 := by simp [Module.finrank_pi_fintype, hF]
  rw [← complexEulerClass_pi_pullback_prodMk_const_eq_degreeTwoCupMultilinear hF h hxs]
  refine complexEulerClass_eq_zero_of_forall_ne_zero _ _ h
    (continuous_totalSpaceMk_pi_pullback_prodMk_const hα) fun y hy ↦ ?_
  obtain ⟨j, hj⟩ := hα₀ y
  exact hj (congrFun hy j)

end TauCeti
