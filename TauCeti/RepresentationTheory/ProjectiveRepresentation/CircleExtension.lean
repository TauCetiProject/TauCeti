/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.Trivial
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.Unitary
public import TauCeti.Topology.Algebra.GroupExtension.FactorSet

/-!
# The circle extension of a projective unitary lift

A strongly continuous projective lift `D` with continuous multiplier `m` becomes an ordinary
strongly continuous unitary representation of the circle extension with product
`(z,x) (w,y) = (z w m(x,y), xy)`. The element `(z,x)` acts by `z • D x`, so both actions have the
same invariant subspaces. This transfers results on irreducible unitary representations to
projective lifts. In particular, a topologically irreducible lift of a separable group acts on a
separable space.
For coordinates, use `open scoped TauCeti.ProjectiveUnitaryLift.CircleExtension`.

Compare P. Aniello, *Square integrable projective representations and square integrable
representations modulo a relatively central subgroup (I)*, arXiv:quant-ph/0302200v3,
(15)–(17) and Theorem 2, pp. 7–9. In his convention the multiplier is `conj m`
and the circle coordinate is `z⁻¹`.
-/

public section

noncomputable section

namespace TauCeti.ProjectiveUnitaryLift

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (D : ProjectiveUnitaryLift G H)

namespace CircleExtension

/-- Trivial circle action for the central extension. Restricting this instance to the
circle target leaves the ordinary action of circle scalars on unitaries intact. -/
scoped instance : MulDistribMulAction G Circle := trivialMulDistribMulAction G Circle

end CircleExtension

open scoped CircleExtension

/-- The normalized factor set of a lift for the trivial action on the circle. -/
def circleFactorSet : FactorSet G Circle where
  toFun := Function.uncurry D.multiplier
  isMulCocycle₂' x y z := by
    simp only [Function.uncurry_apply_pair, trivialMulDistribMulAction_smul]
    exact D.multiplier_mul_mul x y z
  map_one_one' := D.multiplier_one_left 1

@[simp]
theorem circleFactorSet_apply (x y : G) :
    D.circleFactorSet (x, y) = D.multiplier x y := (rfl)

@[fun_prop]
theorem continuous_circleFactorSet : Continuous ⇑D.circleFactorSet :=
  D.continuous_multiplier

/-- The central circle extension, with the trivial action supplied by the lift's factor set. -/
abbrev CircleExtension := D.circleFactorSet.Extension

instance [IsTopologicalGroup G] : IsTopologicalGroup D.CircleExtension :=
  have : ContinuousSMul G Circle := ⟨continuous_snd⟩
  FactorSet.Extension.isTopologicalGroup D.continuous_circleFactorSet

/-- The genuine homomorphism on the circle extension, given by `(z,x) ↦ z • D x`. -/
def circleExtensionHom : D.CircleExtension →ₜ* StrongUnitary ℂ H where
  toFun x := x.left • D x.right
  map_one' := by simp
  map_mul' x y := by
    simp only [FactorSet.Extension.mul_left, FactorSet.Extension.mul_right,
      trivialMulDistribMulAction_smul, circleFactorSet_apply]
    rw [smul_mul_assoc, mul_smul_comm, D.mul_eq, mul_smul, mul_smul]
  continuous_toFun :=
    FactorSet.Extension.continuous_left.smul
      (D.continuous.comp FactorSet.Extension.continuous_right)

@[simp]
theorem circleExtensionHom_apply (x : D.CircleExtension) :
    D.circleExtensionHom x = x.left • D x.right := (rfl)

/-- The ordinary unitary representation on the central extension of the base group. -/
def circleRepresentation : ContRepresentation ℂ D.CircleExtension H :=
  StrongUnitary.toContRepresentation D.circleExtensionHom.toMonoidHom

/-- The circle representation is the representation attached to the genuine homomorphism
`TauCeti.ProjectiveUnitaryLift.circleExtensionHom`. -/
theorem circleRepresentation_def :
    D.circleRepresentation =
      StrongUnitary.toContRepresentation D.circleExtensionHom.toMonoidHom := (rfl)

@[simp]
theorem circleRepresentation_apply (x : D.CircleExtension) (v : H) :
    D.circleRepresentation x v = (x.left : ℂ) • D x.right v := by
  rw [circleRepresentation_def, StrongUnitary.toContRepresentation_apply_apply]
  exact StrongUnitary.circle_smul_apply _ _ _

theorem isUnitary_circleRepresentation : D.circleRepresentation.IsUnitary :=
  StrongUnitary.isUnitary_toContRepresentation _

@[fun_prop]
theorem continuous_circleRepresentation_apply (v : H) :
    Continuous fun x => D.circleRepresentation x v := by
  simp only [circleRepresentation_def, StrongUnitary.toContRepresentation_apply_apply]
  exact StrongUnitary.continuous_iff_forall_continuous.mp D.circleExtensionHom.continuous v

/-- A complex subspace is invariant under the circle representation exactly when it is invariant
under the lift. -/
theorem forall_circleRepresentation_mem_iff (V : Submodule ℂ H) :
    (∀ x, ∀ v ∈ V, D.circleRepresentation x v ∈ V) ↔ ∀ x, ∀ v ∈ V, D x v ∈ V := by
  refine ⟨fun h x v hv => by simpa using h ⟨1, x⟩ v hv, fun h x v hv => ?_⟩
  rw [circleRepresentation_apply]
  exact V.smul_mem _ (h _ v hv)

/-- Passing to the central extension preserves and reflects irreducibility. -/
@[simp]
theorem isTopologicallyIrreducible_circleRepresentation_iff :
    D.circleRepresentation.IsTopologicallyIrreducible ↔ D.IsTopologicallyIrreducible := by
  simp only [ContRepresentation.isTopologicallyIrreducible_iff_forall_closed_invariant,
    isTopologicallyIrreducible_iff, forall_circleRepresentation_mem_iff]

variable {D}

/-- A topologically irreducible lift of a separable group acts on a separable Hilbert space. -/
theorem IsTopologicallyIrreducible.separableSpace [TopologicalSpace.SeparableSpace G]
    (h : D.IsTopologicallyIrreducible) : TopologicalSpace.SeparableSpace H := by
  have := h.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have e := (FactorSet.Extension.homeomorphProd D.circleFactorSet).symm
  have : TopologicalSpace.SeparableSpace D.CircleExtension :=
    e.surjective.denseRange.separableSpace e.continuous
  have hd := (D.isTopologicallyIrreducible_circleRepresentation_iff.mpr h).dense_span hv
  apply hd.isSeparable_iff.mp
  exact (TopologicalSpace.isSeparable_range (D.continuous_circleRepresentation_apply v)).span

end TauCeti.ProjectiveUnitaryLift
