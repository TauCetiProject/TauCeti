/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Pair
public import TauCeti.RingTheory.Huber.Pair.Category
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
import TauCeti.RingTheory.Huber.OpenIdeal

/-!
# Power-bounded Huber pairs and relative fibre products

A continuous ring homomorphism `φ : A → B` out of a Tate ring carries power-bounded elements to
power-bounded elements (`TauCeti.Huber.IsPowerBounded.map_of_isTateRing`), so it is a morphism
`(A, A°) → (B, B°)` of the Huber pairs `TauCeti.Huber.Pair.powerBounded`.

## Main definitions and results

* `TauCeti.Huber.Pair.powerBoundedHom`: a continuous ring homomorphism out of a Tate ring, as a
  morphism of the Huber pairs of power-bounded elements.

* `HuberPairCat.toPowerBounded` induces restriction from `R°` to `R⁺` on functors of Huber pairs.
* `HuberPairCat.toRingHom_toPowerBounded` identifies the underlying ring homomorphism.
* `HuberPairCat.isPullback_powerBounded` compares the relative fibre products when the
  square at `(R, R°)` is a pullback and the fibre products exist.
* `HuberPairCat.pullback_map_powerBounded_comp` compares the maps for two such squares
  and their composite when all three fibre products exist.

## References

* Peter Scholze, *Étale cohomology of diamonds*, Proposition 18.6, p. 103.
-/

public section

namespace TauCeti.Huber.Pair

variable {A B : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]

/-- A continuous ring homomorphism `φ : A → B` out of a Tate ring preserves power-boundedness, so
it is a morphism `(A, A°) → (B, B°)` of the Huber pairs of power-bounded elements. -/
noncomputable def powerBoundedHom (φ : A →+* B) (hφ : Continuous φ) :
    (powerBounded A).Hom (powerBounded B) where
  toRingHom := φ
  continuous_toRingHom := hφ
  map_mem_plus _ ha := by
    rw [powerBounded_plus] at ha ⊢
    exact mem_powerBoundedSubring.mpr <| (mem_powerBoundedSubring.mp ha).map_of_isTateRing
      hφ.continuousAt

/-- The underlying ring homomorphism of `powerBoundedHom φ hφ` is `φ`. -/
@[simp]
theorem Hom.toRingHom_powerBoundedHom (φ : A →+* B) (hφ : Continuous φ) :
    (powerBoundedHom φ hφ).toRingHom = φ := (rfl)

end TauCeti.Huber.Pair

namespace TauCeti.HuberPairCat

open CategoryTheory Limits Huber

universe u

/-- The identity on the underlying ring from `(R, R⁺)` to `(R, R°)`. -/
def toPowerBounded (S : HuberPairCat.{u}) : S ⟶ of (Pair.powerBounded S) :=
  ofHom {
    toRingHom := RingHom.id S
    continuous_toRingHom := continuous_id
    map_mem_plus := by
      intro x hx
      rw [RingHom.id_apply, Pair.powerBounded_plus]
      exact S.pair.isRingOfIntegralElements.le_powerBoundedSubring hx }

/-- The map to the power-bounded pair induces the identity on the underlying ring. -/
@[simp]
theorem toRingHom_toPowerBounded (S : HuberPairCat.{u}) :
    S.toPowerBounded.hom.toRingHom = RingHom.id S := (rfl)

variable {C : Type*} [Category* C] {X Y X' Y' X'' Y'' : HuberPairCat.{u} ⥤ C}

section
variable (S : HuberPairCat.{u}) (f : X ⟶ Y) (f' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
  (h : IsPullback (f'.app (of (Pair.powerBounded S))) (a.app (of (Pair.powerBounded S)))
    (b.app (of (Pair.powerBounded S))) (f.app (of (Pair.powerBounded S))))
  [HasPullback (f.app (of (Pair.powerBounded S))) (Y.map S.toPowerBounded)]
  [HasPullback (f'.app (of (Pair.powerBounded S))) (Y'.map S.toPowerBounded)]

/-- If the square at `(R, R°)` is a pullback, the map between the relative fibre products
at `(R, R⁺)` is a base change along `b.app S`, provided both fibre products exist. -/
theorem isPullback_powerBounded :
    IsPullback
      (pullback.map _ _ _ _ (a.app _) (b.app S) (b.app _) h.w
        (b.naturality S.toPowerBounded))
      (pullback.snd _ _) (pullback.snd _ _) (b.app S) :=
  h.pullback_map_snd (b.naturality S.toPowerBounded)

variable (f'' : X'' ⟶ Y'') (c : X'' ⟶ X') (d : Y'' ⟶ Y')
  (h' : IsPullback (f''.app (of (Pair.powerBounded S))) (c.app (of (Pair.powerBounded S)))
    (d.app (of (Pair.powerBounded S))) (f'.app (of (Pair.powerBounded S))))
  [HasPullback (f''.app (of (Pair.powerBounded S))) (Y''.map S.toPowerBounded)]

/-- For two successive pullback squares at `(R, R°)` and the three indicated fibre products,
the map of relative fibre products for the composite is the composite of the two maps. -/
theorem pullback_map_powerBounded_comp :
    pullback.map _ _ _ _ (c.app _) (d.app S) (d.app _) h'.w
      (d.naturality S.toPowerBounded) ≫
    pullback.map _ _ _ _ (a.app _) (b.app S) (b.app _) h.w
      (b.naturality S.toPowerBounded) =
    pullback.map _ _ _ _ ((c ≫ a).app _) ((d ≫ b).app S) ((d ≫ b).app _)
      (h'.paste_vert h).w ((d ≫ b).naturality S.toPowerBounded) :=
  pullback.map_comp _ _ _ _ _ _ _ _ _ _

end

end TauCeti.HuberPairCat
