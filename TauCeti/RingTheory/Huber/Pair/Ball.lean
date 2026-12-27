/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Pair.Category

/-!
# The ball on Huber pairs

The integral elements of a Huber pair give the points of the ball. Passing to the pair
with the same ring and all power-bounded elements induces the inclusion on points.
We compute its range and prove that it is bijective precisely when the two subrings
coincide. In particular a proper open bounded valuation subring of a Huber field
obstructs the field-pair test for partial properness over a point.

This is the point calculation of DiamondSixOperations S5.1.
-/

public section

open CategoryTheory

namespace TauCeti.HuberPairCat

open Huber

universe u

/-- The points of the ball on Huber pairs, with maps induced by the underlying ring maps. -/
@[expose] def ballPoints : HuberPairCat.{u} ⥤ Type u where
  obj X := X.pair.plus
  map f := TypeCat.ofHom fun x ↦ ⟨f.hom.toRingHom x, f.hom.map_mem_plus x x.property⟩
  map_id X := by
    apply TypeCat.homEquiv.injective
    funext x
    exact Subtype.ext (DFunLike.congr_fun (Pair.Hom.toRingHom_id X.pair) (x : X))
  map_comp {X Y Z} f g := by
    apply TypeCat.homEquiv.injective
    funext x
    apply Subtype.ext
    exact DFunLike.congr_fun (Pair.Hom.toRingHom_comp g.hom f.hom) (x : X)

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
variable (P : Pair A)

/-- The comparison of ball points with those of the power-bounded pair is induced by
the identity of the underlying ring. -/
def ballPointComparison : P.plus → (Pair.powerBounded A).plus :=
  fun x ↦ ⟨x, (Pair.powerBounded_plus (A := A)).ge
    (P.isRingOfIntegralElements.le_powerBoundedSubring x.property)⟩

/-- The comparison is the ball map of any morphism of these pairs over the identity. -/
theorem ballPoints_map_eq_ballPointComparison
    (f : of P ⟶ of (Pair.powerBounded A)) (hf : f.hom.toRingHom = RingHom.id A) :
    ballPoints.map f = TypeCat.ofHom (X := ballPoints.obj (of P))
      (Y := ballPoints.obj (of (Pair.powerBounded A))) (ballPointComparison P) := by
  apply TypeCat.homEquiv.injective
  funext x
  apply Subtype.ext
  change f.hom.toRingHom (Subtype.val (show P.plus from x)) = Subtype.val (show P.plus from x)
  exact DFunLike.congr_fun hf (Subtype.val (show P.plus from x))

/-- The comparison is induced by a morphism of Huber pairs over the identity. -/
theorem exists_ballPoints_map_eq_ballPointComparison :
    ∃ f : of P ⟶ of (Pair.powerBounded A),
      f.hom.toRingHom = RingHom.id A ∧
        ballPoints.map f = TypeCat.ofHom (X := ballPoints.obj (of P))
          (Y := ballPoints.obj (of (Pair.powerBounded A))) (ballPointComparison P) := by
  let f : Pair.Hom P (Pair.powerBounded A) :=
    { toRingHom := RingHom.id A
      continuous_toRingHom := continuous_id
      map_mem_plus := fun _ h ↦ (Pair.powerBounded_plus (A := A)).ge
        (P.isRingOfIntegralElements.le_powerBoundedSubring h) }
  have hf : (ofHom f).hom.toRingHom = RingHom.id A := by
    rw [hom_ofHom]
  exact ⟨ofHom f, hf, ballPoints_map_eq_ballPointComparison P _ hf⟩

/-- A power-bounded element comes from a ball point exactly when it belongs to the
chosen ring of integral elements. -/
theorem mem_range_ballPointComparison (x : (Pair.powerBounded A).plus) :
    x ∈ Set.range (ballPointComparison P) ↔ (x : A) ∈ P.plus := by
  constructor
  · rintro ⟨y, rfl⟩
    exact y.property
  · intro hx
    refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
    exact Eq.refl _

/-- The comparison is always injective. -/
theorem ballPointComparison_injective : Function.Injective (ballPointComparison P) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun y : (Pair.powerBounded A).plus ↦ (y : A)) h)

/-- The comparison is bijective exactly for the power-bounded pair. -/
theorem ballPointComparison_bijective_iff :
    Function.Bijective (ballPointComparison P) ↔ P.plus = powerBoundedSubring A := by
  constructor
  · intro h
    refine le_antisymm P.isRingOfIntegralElements.le_powerBoundedSubring ?_
    intro x hx
    let y : (Pair.powerBounded A).plus := ⟨x, (Pair.powerBounded_plus (A := A)).ge hx⟩
    exact (mem_range_ballPointComparison P y).mp (h.2 y)
  · intro h
    refine ⟨ballPointComparison_injective P, fun x ↦ ?_⟩
    apply (mem_range_ballPointComparison P x).mpr
    rw [h]
    exact (Pair.powerBounded_plus (A := A)).le x.property

/-- For a proper ring of integral elements, a power-bounded point has no lift.
For a Huber field pair this violates the existence part of the partial properness
test for the ball over a point. -/
theorem exists_not_mem_range_ballPointComparison (h : P.plus ≠ powerBoundedSubring A) :
    ∃ x : (Pair.powerBounded A).plus, x ∉ Set.range (ballPointComparison P) := by
  by_contra! hsurj
  exact h ((ballPointComparison_bijective_iff P).mp ⟨ballPointComparison_injective P, hsurj⟩)

end TauCeti.HuberPairCat
