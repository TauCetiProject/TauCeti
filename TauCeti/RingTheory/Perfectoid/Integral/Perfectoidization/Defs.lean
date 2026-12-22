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
* `TauCeti.Perfectoid.IsPerfectoidization.id`: the identity of a ring is a perfectoidization.
* `TauCeti.Perfectoid.IsPerfectoidization.ringEquiv`: two perfectoidizations of the same ring
  by integral perfectoid rings are isomorphic.
* `TauCeti.Perfectoid.IsPerfectoidization.comp_ringEquiv`: precomposing a perfectoidization
  with a ring isomorphism gives a perfectoidization.
* `TauCeti.Perfectoid.IsPerfectoidization.postcomp_ringEquiv` transports the universal
  property along an isomorphism of the target.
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
@[simp]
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

/-- The identity of a ring is a perfectoidization. -/
protected theorem id : IsPerfectoidization.{v} p (RingHom.id B) :=
  of_existsUnique fun _ _ _ f ↦ ⟨f, f.comp_id, fun g hg ↦ g.comp_id.symm.trans hg⟩

section RingEquiv

variable {C' : Type u₂} [CommRing C'] [IsIntegralPerfectoid p C] [IsIntegralPerfectoid p C']
  {i' : B →+* C'} (h : IsPerfectoidization.{u₂} p i) (h' : IsPerfectoidization.{u₂} p i')

/-- Two perfectoidizations of `B` by integral perfectoid rings in the same universe are
isomorphic, compatibly with the maps from `B`. -/
noncomputable def ringEquiv : C ≃+* C' :=
  RingEquiv.ofRingHom (h.lift i') (h'.lift i) (h'.hom_ext <| RingHom.ext fun _ ↦ by simp)
    (h.hom_ext <| RingHom.ext fun _ ↦ by simp)

/-- The comparison isomorphism between two perfectoidizations is the induced map. -/
theorem coe_ringEquiv : (h.ringEquiv h' : C →+* C') = h.lift i' :=
  (rfl)

/-- The comparison isomorphism between two perfectoidizations commutes with the maps
from `B`. -/
@[simp]
theorem ringEquiv_comp : (h.ringEquiv h' : C →+* C').comp i = i' := by
  rw [coe_ringEquiv, lift_comp]

/-- The comparison isomorphism between two perfectoidizations commutes with the maps
from `B`, pointwise. -/
@[simp]
theorem ringEquiv_apply (b : B) : h.ringEquiv h' (i b) = i' b :=
  RingHom.congr_fun (h.ringEquiv_comp h') b

/-- The inverse of the comparison isomorphism is the comparison isomorphism in the other
direction. -/
@[simp]
theorem ringEquiv_symm : (h.ringEquiv h').symm = h'.ringEquiv h :=
  (rfl)

end RingEquiv

/-- Precomposition with a ring isomorphism preserves being a perfectoidization. -/
theorem comp_ringEquiv (h : IsPerfectoidization.{v} p i) (e : A ≃+* B) :
    IsPerfectoidization.{v} p (i.comp e.toRingHom) := by
  refine of_existsUnique fun T _ _ f ↦ ⟨h.lift (f.comp e.symm.toRingHom),
    RingHom.ext fun _ ↦ by simp, fun g hg ↦ h.eq_lift <| RingHom.ext fun _ ↦ ?_⟩
  simp [← hg]

/-- Precomposing with a ring isomorphism gives a perfectoidization exactly when the original map
is one. -/
theorem comp_ringEquiv_iff (e : A ≃+* B) :
    IsPerfectoidization.{v} p (i.comp e.toRingHom) ↔ IsPerfectoidization.{v} p i :=
  ⟨fun h' ↦ by simpa [RingHom.comp_assoc] using h'.comp_ringEquiv e.symm,
    fun h' ↦ h'.comp_ringEquiv e⟩

/-- Postcomposition with a ring isomorphism preserves being a perfectoidization. -/
theorem postcomp_ringEquiv (h : IsPerfectoidization.{v} p i) (e : C ≃+* A) :
    IsPerfectoidization.{v} p (e.toRingHom.comp i) := by
  refine of_existsUnique fun T _ _ f ↦ ⟨(h.lift f).comp e.symm.toRingHom,
    RingHom.ext fun _ ↦ by simp, fun g hg ↦ ?_⟩
  have he : g.comp e.toRingHom = h.lift f := h.eq_lift (by rw [RingHom.comp_assoc, hg])
  exact RingHom.ext fun x ↦ by simp [← he]

/-- A map is a perfectoidization exactly when its composite with a target isomorphism is. -/
theorem postcomp_ringEquiv_iff (e : C ≃+* A) :
    IsPerfectoidization.{v} p (e.toRingHom.comp i) ↔ IsPerfectoidization.{v} p i :=
  ⟨fun h ↦ by simpa [← RingHom.comp_assoc] using h.postcomp_ringEquiv e.symm,
    fun h ↦ h.postcomp_ringEquiv e⟩

/-- The universal property of a perfectoidization for targets in `Type (max v w)` implies it
for targets in `Type v`. -/
theorem down (h : IsPerfectoidization.{max v w} p i) : IsPerfectoidization.{v} p i := by
  refine of_existsUnique fun T _ _ f ↦ ?_
  let e : ULift.{w} T ≃+* T := ULift.ringEquiv
  have : IsIntegralPerfectoid p (ULift.{w} T) := .of_ringEquiv e.symm
  refine ⟨e.toRingHom.comp (h.lift (e.symm.toRingHom.comp f)), RingHom.ext fun _ ↦ by simp,
    fun g hg ↦ RingHom.ext fun x ↦ ?_⟩
  have he := h.eq_lift (f := e.symm.toRingHom.comp f) (g := e.symm.toRingHom.comp g)
    (RingHom.ext fun _ ↦ by simp [← hg])
  simpa using congrArg e (RingHom.congr_fun he x)

end IsPerfectoidization

end TauCeti.Perfectoid
