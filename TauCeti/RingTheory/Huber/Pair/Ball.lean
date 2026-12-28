/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ConcreteCategory.Forget
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import TauCeti.RingTheory.Huber.Pair.Category

/-!
# The ball on Huber pairs

The integral elements of a Huber pair give the points of the ball. Passing to the pair
with the same ring and all power-bounded elements induces the inclusion on points.
We compute its range and prove that it is bijective precisely when the two subrings
coincide. For a perfectoid field pair `(C, C⁺)` with `C⁺ ⊊ O_C`, the missing lift
obstructs the field-pair test for partial properness of the ball over a point.
-/

public section

open CategoryTheory

namespace TauCeti.HuberPairCat

open Huber

universe u

/-- The points of the ball on Huber pairs, with maps induced by the underlying ring maps. -/
-- Expose the object types so that a point can be used as an element of the plus subring.
@[expose] def ballPoints : HuberPairCat.{u} ⥤ Type u :=
  let S : Subfunctor (forget HuberPairCat.{u}) :=
    { obj X := X.pair.plus
      map f := fun {_} hx ↦ f.hom.map_mem_plus _ hx }
  S.toFunctor

/-- Ball points are the elements of the plus subring. -/
theorem ballPoints_obj (X : HuberPairCat.{u}) : ballPoints.obj X = ↥X.pair.plus := rfl

/-- On points, a morphism acts by its underlying ring map. -/
@[simp]
theorem ballPoints_map_apply {X Y : HuberPairCat.{u}} (f : X ⟶ Y) (x : X.pair.plus) :
    (ballPoints.map f x : Y.pair.plus).val = f.hom.toRingHom x := rfl

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
variable (P : Pair A)

/-- The common containment used for the point comparison and the inducing morphism. -/
private theorem plus_subset_powerBounded :
    (P.plus : Set A) ⊆ (Pair.powerBounded A).plus := by
  rw [Pair.powerBounded_plus]
  exact P.isRingOfIntegralElements.le_powerBoundedSubring

/-- The comparison of ball points with those of the power-bounded pair is induced by
the identity of the underlying ring. -/
def ballPointComparison : P.plus → (Pair.powerBounded A).plus :=
  Set.inclusion (plus_subset_powerBounded P)

/-- The comparison preserves the underlying ring element. -/
@[simp]
theorem coe_ballPointComparison (x : P.plus) : (ballPointComparison P x : A) = (x : A) :=
  (rfl)

/-- The comparison is the ball map of any morphism of these pairs over the identity. -/
theorem ballPoints_map_eq_ballPointComparison
    (f : of P ⟶ of (Pair.powerBounded A)) (hf : f.hom.toRingHom = RingHom.id A) :
    ballPoints.map f = TypeCat.ofHom (X := ballPoints.obj (of P))
      (Y := ballPoints.obj (of (Pair.powerBounded A))) (ballPointComparison P) := by
  apply TypeCat.homEquiv.injective
  funext (x : P.plus)
  apply Subtype.ext
  -- The type-category hom equivalence evaluates the underlying function on each point.
  change (ballPoints.map f x : (Pair.powerBounded A).plus).val = (ballPointComparison P x).val
  rw [ballPoints_map_apply, coe_ballPointComparison, hf, RingHom.id_apply]

/-- The comparison is induced by a morphism of Huber pairs over the identity. -/
theorem exists_ballPoints_map_eq_ballPointComparison :
    ∃ f : of P ⟶ of (Pair.powerBounded A),
      f.hom.toRingHom = RingHom.id A ∧
        ballPoints.map f = TypeCat.ofHom (X := ballPoints.obj (of P))
          (Y := ballPoints.obj (of (Pair.powerBounded A))) (ballPointComparison P) := by
  let f : Pair.Hom P (Pair.powerBounded A) :=
    { toRingHom := RingHom.id A
      continuous_toRingHom := continuous_id
      map_mem_plus := fun _ h ↦ plus_subset_powerBounded P h }
  have hf : (ofHom f).hom.toRingHom = RingHom.id A := by
    rw [hom_ofHom]
  exact ⟨ofHom f, hf, ballPoints_map_eq_ballPointComparison P _ hf⟩

/-- The image is the subset of power-bounded points in the chosen plus subring. -/
@[simp]
theorem range_ballPointComparison :
    Set.range (ballPointComparison P) =
      {x : (Pair.powerBounded A).plus | (x : A) ∈ P.plus} :=
  Set.range_inclusion (plus_subset_powerBounded P)

/-- A power-bounded element comes from a ball point exactly when it belongs to the
chosen ring of integral elements. -/
theorem mem_range_ballPointComparison (x : (Pair.powerBounded A).plus) :
    x ∈ Set.range (ballPointComparison P) ↔ (x : A) ∈ P.plus := by
  simp

/-- The comparison is always injective. -/
theorem ballPointComparison_injective : Function.Injective (ballPointComparison P) :=
  Set.inclusion_injective (plus_subset_powerBounded P)

/-- The comparison is bijective exactly for the power-bounded pair. -/
@[simp]
theorem ballPointComparison_bijective_iff :
    Function.Bijective (ballPointComparison P) ↔ P.plus = powerBoundedSubring A := by
  constructor
  · intro h
    have he : P.plus = (Pair.powerBounded A).plus :=
      SetLike.coe_injective (Set.eq_of_inclusion_surjective (h := plus_subset_powerBounded P) h.2)
    exact he.trans Pair.powerBounded_plus
  · intro h
    refine ⟨ballPointComparison_injective P, fun x ↦ ?_⟩
    apply (mem_range_ballPointComparison P x).mpr
    rw [h]
    exact (Pair.powerBounded_plus (A := A)).le x.property

/-- If the plus subring is strictly smaller than the power-bounded subring of `A`,
some power-bounded point has no lift. For perfectoid field pairs `(C, C⁺)` with
`C⁺ ⊊ O_C`, this obstructs partial properness of the ball over a point. -/
theorem exists_notMem_range_ballPointComparison (h : P.plus ≠ powerBoundedSubring A) :
    ∃ x : (Pair.powerBounded A).plus, x ∉ Set.range (ballPointComparison P) := by
  by_contra! hsurj
  exact h ((ballPointComparison_bijective_iff P).mp ⟨ballPointComparison_injective P, hsurj⟩)

end TauCeti.HuberPairCat
