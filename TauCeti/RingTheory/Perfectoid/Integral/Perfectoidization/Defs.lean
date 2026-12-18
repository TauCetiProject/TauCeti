/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Integral.Basic
import Mathlib.Algebra.Ring.ULift
import TauCeti.RingTheory.Perfectoid.Integral.Map

/-!
# Perfectoidizations

A ring homomorphism `i : B →+* C` is a *perfectoidization* of `B` if every ring homomorphism
from `B` to an integral perfectoid ring factors uniquely through `i`. The predicate
`TauCeti.Perfectoid.IsPerfectoidization.{v}` asks this for targets in `Type v`; it is meant to
be used when `C` is itself integral perfectoid.

## Main declarations

* `TauCeti.Perfectoid.IsPerfectoidization`: the universal property of a perfectoidization.
* `TauCeti.Perfectoid.IsPerfectoidization.lift`: the induced map to an integral perfectoid ring.
* `TauCeti.Perfectoid.IsPerfectoidization.comp_ringEquiv`: precomposing a perfectoidization
  with a ring isomorphism gives a perfectoidization.
* `TauCeti.Perfectoid.IsPerfectoidization.down`: the universal property for targets in a larger
  universe implies it for targets in a smaller one.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Corollary 7.3.
-/

public section

namespace TauCeti.Perfectoid

universe v w u₁ u₂ u₃

/-- A ring homomorphism `i : B →+* C` is a *perfectoidization* (for targets in `Type v`) if
every ring homomorphism from `B` to an integral perfectoid ring `T : Type v` factors uniquely
through `i`. This is meant for an integral perfectoid ring `C`. -/
structure IsPerfectoidization.{v', w₁, w₂} (p : ℕ) [Fact p.Prime] {B : Type w₁} {C : Type w₂}
    [CommRing B] [CommRing C] (i : B →+* C) : Prop where
  /-- Precomposition with `i` is a bijection onto the maps from `B` to an integral perfectoid
  ring. -/
  bijective : ∀ (T : Type v') [CommRing T] [IsIntegralPerfectoid p T],
    Function.Bijective fun g : C →+* T ↦ g.comp i

namespace IsPerfectoidization

variable {p : ℕ} [Fact p.Prime] {A : Type u₃} {B : Type u₁} {C : Type u₂}
  [CommRing A] [CommRing B] [CommRing C] {i : B →+* C}

/-- A map is a perfectoidization if every map from its source to an integral perfectoid ring
factors uniquely through it. -/
theorem of_existsUnique
    (h : ∀ (T : Type v) [CommRing T] [IsIntegralPerfectoid p T] (f : B →+* T),
      ∃! g : C →+* T, g.comp i = f) :
    IsPerfectoidization.{v} p i where
  bijective T _ _ := Function.bijective_iff_existsUnique _ |>.mpr (h T)

section Lift

variable (h : IsPerfectoidization.{v} p i) {T : Type v} [CommRing T] [IsIntegralPerfectoid p T]
include h

/-- Every map from `B` to an integral perfectoid ring factors uniquely through a
perfectoidization of `B`. -/
theorem existsUnique (f : B →+* T) : ∃! g : C →+* T, g.comp i = f :=
  Function.bijective_iff_existsUnique _ |>.mp (h.bijective T) f

/-- The map from a perfectoidization of `B` induced by a map from `B` to an integral
perfectoid ring. -/
noncomputable def lift (f : B →+* T) : C →+* T :=
  Function.surjInv (h.bijective T).surjective f

/-- The map induced by `f` on a perfectoidization extends `f`. -/
theorem lift_comp (f : B →+* T) : (h.lift f).comp i = f :=
  Function.surjInv_eq (h.bijective T).surjective f

/-- The map induced by `f` on a perfectoidization extends `f`, pointwise. -/
@[simp]
theorem lift_apply (f : B →+* T) (b : B) : h.lift f (i b) = f b :=
  RingHom.congr_fun (h.lift_comp f) b

/-- Two maps from a perfectoidization to an integral perfectoid ring agreeing on the image of
`B` are equal. -/
theorem hom_ext {g g' : C →+* T} (H : g.comp i = g'.comp i) : g = g' :=
  (h.bijective T).injective H

/-- A map from a perfectoidization extending `f` is the induced map. -/
theorem eq_lift {f : B →+* T} {g : C →+* T} (H : g.comp i = f) : g = h.lift f :=
  h.hom_ext (H.trans (h.lift_comp f).symm)

end Lift

/-- Precomposition with a ring isomorphism preserves being a perfectoidization. -/
theorem comp_ringEquiv (h : IsPerfectoidization.{v} p i) (e : A ≃+* B) :
    IsPerfectoidization.{v} p (i.comp e.toRingHom) := by
  refine of_existsUnique fun T _ _ f ↦ ?_
  refine ⟨h.lift (f.comp e.symm.toRingHom), ?_, fun g hg ↦ h.eq_lift ?_⟩
  · dsimp only
    rw [← RingHom.comp_assoc, h.lift_comp, RingHom.comp_assoc,
      RingEquiv.symm_toRingHom_comp_toRingHom, RingHom.comp_id]
  · rw [← hg, RingHom.comp_assoc, RingHom.comp_assoc, RingEquiv.toRingHom_comp_symm_toRingHom,
      RingHom.comp_id]

/-- Precomposing with a ring isomorphism gives a perfectoidization exactly when the original map
is one. -/
theorem comp_ringEquiv_iff (e : A ≃+* B) :
    IsPerfectoidization.{v} p (i.comp e.toRingHom) ↔ IsPerfectoidization.{v} p i := by
  refine ⟨fun h' ↦ ?_, fun h' ↦ h'.comp_ringEquiv e⟩
  have := h'.comp_ringEquiv e.symm
  rwa [RingHom.comp_assoc, RingEquiv.toRingHom_comp_symm_toRingHom, RingHom.comp_id] at this

/-- The universal property of a perfectoidization for targets in `Type (max v w)` implies it
for targets in `Type v`. -/
theorem down (h : IsPerfectoidization.{max v w} p i) : IsPerfectoidization.{v} p i := by
  refine of_existsUnique fun T _ _ f ↦ ?_
  let e : ULift.{w} T ≃+* T := ULift.ringEquiv
  have : IsIntegralPerfectoid p (ULift.{w} T) := .of_ringEquiv e.symm
  refine ⟨e.toRingHom.comp (h.lift (e.symm.toRingHom.comp f)), ?_, fun g hg ↦ ?_⟩
  · dsimp only
    rw [RingHom.comp_assoc, h.lift_comp, ← RingHom.comp_assoc,
      RingEquiv.toRingHom_comp_symm_toRingHom, RingHom.id_comp]
  · rw [← RingHom.id_comp g, ← RingEquiv.toRingHom_comp_symm_toRingHom e, RingHom.comp_assoc]
    congr 1
    refine h.eq_lift ?_
    rw [RingHom.comp_assoc, hg]

end IsPerfectoidization

end TauCeti.Perfectoid
