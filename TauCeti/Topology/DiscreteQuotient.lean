/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.DiscreteQuotient

/-!
# Continuous projections, images and finite separation for discrete quotients

`DiscreteQuotient.projContinuousMap` bundles the projection onto a discrete quotient as a
continuous map. For the quotient attached to a locally constant function,
`LocallyConstant.lift_proj` computes its lift on the image of each point.

For a continuous open map `f : X → Y` from a compact space to a Hausdorff space,
`DiscreteQuotient.imageQuotient` is the discrete quotient of `Y` that separates the images of the
classes of a discrete quotient `A` of `X`. A discrete quotient `B` of `Y` refines it if and only if
each point of `Y` in the `B`-class of `f x` lifts to the `A`-class of `x`
(`DiscreteQuotient.le_imageQuotient_iff`).

On a profinite set, two distinct points are separated by some discrete quotient
(`DiscreteQuotient.eq_of_forall_proj_eq`). Taking the meet over all pairs, finitely many points are
separated by a single discrete quotient (`DiscreteQuotient.exists_injOn_proj`). Consequently an
infinite profinite set has finite discrete quotients with arbitrarily many points
(`DiscreteQuotient.exists_lt_natCard`).
-/

public section

namespace DiscreteQuotient

variable {X : Type*} [TopologicalSpace X]

/-- The projection onto a discrete quotient, bundled as a continuous map. -/
def projContinuousMap (Q : DiscreteQuotient X) : C(X, Q) :=
  ⟨Q.proj, Q.proj_continuous⟩

/-- The bundled quotient projection has underlying function `DiscreteQuotient.proj`. -/
@[simp]
theorem coe_projContinuousMap (Q : DiscreteQuotient X) : ⇑Q.projContinuousMap = Q.proj :=
  (rfl)

section ImageQuotient

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace X] [T2Space Y]

/-- The discrete quotient of the target of a continuous open map `f`, from a compact space to a
Hausdorff space, that separates the images of the classes of a discrete quotient `A` of the source:
two points are equivalent if they lie in the images of the same classes of `A`. -/
noncomputable def imageQuotient (A : DiscreteQuotient X) (f : C(X, Y)) (hf : IsOpenMap f) :
    DiscreteQuotient Y :=
  have h (a : A) : IsClopen (f '' (A.proj ⁻¹' {a})) :=
    ⟨((A.isClosed_preimage {a}).isCompact.image f.continuous).isClosed,
      hf _ (A.isOpen_preimage {a})⟩
  letI := Fintype.ofFinite A
  Finset.univ.inf fun a : A ↦ ofIsClopen (h a)

/-- Two points are equivalent in `A.imageQuotient f hf` if and only if they lie in the images of the
same classes of `A`. -/
theorem imageQuotient_rel (A : DiscreteQuotient X) (f : C(X, Y)) (hf : IsOpenMap f) {y y' : Y} :
    (A.imageQuotient f hf).toSetoid y y' ↔
      ∀ a : A, y ∈ f '' (A.proj ⁻¹' {a}) ↔ y' ∈ f '' (A.proj ⁻¹' {a}) := by
  let := Fintype.ofFinite A
  refine ⟨fun h a ↦ ?_, fun h ↦ ?_⟩
  · exact (Finset.inf_le (Finset.mem_univ a) : A.imageQuotient f hf ≤ _) h
  · exact Finset.inf_induction (p := fun Q : DiscreteQuotient Y ↦ Q.toSetoid y y') trivial
      (fun _ h₁ _ h₂ ↦ ⟨h₁, h₂⟩) fun a _ ↦ h a

/-- A discrete quotient `B` of the target refines `A.imageQuotient f hf` if and only if every point
in the `B`-class of `f x` is the image of a point in the `A`-class of `x`. -/
theorem le_imageQuotient_iff {A : DiscreteQuotient X} {f : C(X, Y)} {hf : IsOpenMap f}
    {B : DiscreteQuotient Y} :
    B ≤ A.imageQuotient f hf ↔
      ∀ x y, B.toSetoid (f x) y → ∃ x', A.toSetoid x x' ∧ f x' = y := by
  refine ⟨fun h x y hxy ↦ ?_, fun h y y' hy ↦ (A.imageQuotient_rel f hf).2 fun a ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨x', hx', rfl⟩ := ((A.imageQuotient_rel f hf).1 (h hxy) (A.proj x)).1 ⟨x, rfl, rfl⟩
    exact ⟨x', A.symm _ _ (Quotient.exact hx'), rfl⟩
  · rintro ⟨x, rfl, rfl⟩
    obtain ⟨x', hx', rfl⟩ := h x y' hy
    exact ⟨x', (Quotient.sound hx').symm, rfl⟩
  · rintro ⟨x, rfl, rfl⟩
    obtain ⟨x', hx', rfl⟩ := h x y (B.symm _ _ hy)
    exact ⟨x', (Quotient.sound hx').symm, rfl⟩

end ImageQuotient

variable [CompactSpace X] [T2Space X]
  [TotallyDisconnectedSpace X]

/-- Finitely many points of a profinite set are mapped to distinct points of a single discrete
quotient. -/
theorem exists_injOn_proj (s : Finset X) :
    ∃ Q : DiscreteQuotient X, Set.InjOn Q.proj s := by
  classical
  have hsep (p : X × X) : ∃ Q : DiscreteQuotient X, p.1 ≠ p.2 → Q.proj p.1 ≠ Q.proj p.2 := by
    by_cases hp : p.1 = p.2
    · exact ⟨⊤, fun h ↦ (h hp).elim⟩
    · obtain ⟨Q, hQ⟩ := not_forall.mp (mt eq_of_forall_proj_eq hp)
      exact ⟨Q, fun _ ↦ hQ⟩
  choose Q hQ using hsep
  refine ⟨(s ×ˢ s).inf Q, fun x hx y hy hxy ↦ by_contra fun hne ↦ hQ (x, y) hne ?_⟩
  have hle : (s ×ˢ s).inf Q ≤ Q (x, y) := Finset.inf_le (Finset.mk_mem_product hx hy)
  rw [← ofLE_proj hle x, ← ofLE_proj hle y, hxy]

/-- An infinite profinite set has finite discrete quotients with arbitrarily many points. -/
theorem exists_lt_natCard [Infinite X] (n : ℕ) :
    ∃ Q : DiscreteQuotient X, n < Nat.card Q := by
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq X (n + 1)
  obtain ⟨Q, hQ⟩ := exists_injOn_proj s
  have := Nat.card_le_card_of_injective _ hQ.injective
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, hs] at this
  exact ⟨Q, this⟩

end DiscreteQuotient

namespace LocallyConstant

/-- Evaluating the lift at the image of a point recovers the locally constant function. -/
@[simp]
theorem lift_proj {X Y : Type*} [TopologicalSpace X] (f : LocallyConstant X Y) (x : X) :
    f.lift (f.discreteQuotient.proj x) = f x :=
  congrFun f.lift_comp_proj x

end LocallyConstant
