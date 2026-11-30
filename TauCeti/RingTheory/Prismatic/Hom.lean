/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Rigidity

/-!
# Maps of prisms; orientable and crystalline prisms

A *map of prisms* `(A, I) → (B, J)` (Bhatt and Scholze, Definition 3.2) is a `δ`-map `f : A → B`
with `f(I) ⊆ J`. By rigidity (`TauCeti.Prism.map_ideal_eq`) the extended ideal `I B` is then all
of `J`. Maps of prisms contain the identities and are closed under composition, and a map is
determined by its underlying ring homomorphism. A map of prisms commutes with the Frobenius
lifts.

A prism is *orientable* if its ideal is principal, and *crystalline* if its ideal is `(p)`; a
crystalline prism is orientable.

## Main definitions

* `TauCeti.Prism.Hom P Q`: maps of prisms `P → Q`, with `TauCeti.Prism.Hom.id` and
  `TauCeti.Prism.Hom.comp`.
* `TauCeti.Prism.IsOrientable`, `TauCeti.Prism.IsCrystalline`.

## Main results

* `TauCeti.Prism.Hom.ext`: maps of prisms with the same underlying ring homomorphism are equal.
* `TauCeti.Prism.Hom.map_ideal_eq`: rigidity, `I B = J`.
* `TauCeti.Prism.Hom.comp_frobenius`: maps of prisms commute with the Frobenius lifts.
* `TauCeti.Prism.IsCrystalline.isOrientable`: crystalline prisms are orientable.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022), §3,
  Definition 3.2 and Example 3.3.
-/

public section

namespace TauCeti.Prism

open DeltaRing

variable {p : ℕ} [Fact p.Prime] {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C]
  [CommRing D] [DeltaRing p A] [DeltaRing p B] [DeltaRing p C] [DeltaRing p D]

/-- A **map of prisms** `(A, I) → (B, J)` (Bhatt and Scholze, Definition 3.2): a `δ`-map
`f : A → B` with `f(I) ⊆ J`. -/
@[ext]
structure Hom (P : Prism p A) (Q : Prism p B) where
  /-- The underlying ring homomorphism. -/
  toRingHom : A →+* B
  /-- The underlying ring homomorphism is a `δ`-map. -/
  isDeltaMap : IsDeltaMap p toRingHom
  /-- The ideal of the source is carried into the ideal of the target. -/
  map_ideal_le : P.ideal.map toRingHom ≤ Q.ideal

namespace Hom

variable {P : Prism p A} {Q : Prism p B} {R : Prism p C} {S : Prism p D}

/-- The identity map of a prism. -/
def id (P : Prism p A) : Hom P P where
  toRingHom := RingHom.id A
  isDeltaMap := isDeltaMap_id p A
  map_ideal_le := by rw [Ideal.map_id]

/-- The composite of two maps of prisms. -/
def comp (g : Hom Q R) (f : Hom P Q) : Hom P R where
  toRingHom := g.toRingHom.comp f.toRingHom
  isDeltaMap := g.isDeltaMap.comp f.isDeltaMap
  map_ideal_le := by
    rw [← Ideal.map_map]
    exact (Ideal.map_mono f.map_ideal_le).trans g.map_ideal_le

/-- The ring homomorphism underlying the identity map is the identity. -/
@[simp]
theorem id_toRingHom (P : Prism p A) : (id P).toRingHom = RingHom.id A :=
  (rfl)

/-- The ring homomorphism underlying a composite is the composite. -/
@[simp]
theorem comp_toRingHom (g : Hom Q R) (f : Hom P Q) :
    (g.comp f).toRingHom = g.toRingHom.comp f.toRingHom :=
  (rfl)

/-- The identity is a left unit for composition. -/
@[simp]
theorem id_comp (f : Hom P Q) : (id Q).comp f = f :=
  Hom.ext (by rw [comp_toRingHom, id_toRingHom, RingHom.id_comp])

/-- The identity is a right unit for composition. -/
@[simp]
theorem comp_id (f : Hom P Q) : f.comp (id P) = f :=
  Hom.ext (by rw [comp_toRingHom, id_toRingHom, RingHom.comp_id])

/-- Composition of maps of prisms is associative. -/
theorem comp_assoc (h : Hom R S) (g : Hom Q R) (f : Hom P Q) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  Hom.ext (by simp only [comp_toRingHom, RingHom.comp_assoc])

/-- **Rigidity**: a map of prisms `(A, I) → (B, J)` has `I B = J`. -/
theorem map_ideal_eq (f : Hom P Q) : P.ideal.map f.toRingHom = Q.ideal :=
  Prism.map_ideal_eq P Q f.isDeltaMap f.map_ideal_le

/-- A map of prisms commutes with the Frobenius lifts. -/
theorem comp_frobenius (f : Hom P Q) :
    f.toRingHom.comp (frobenius p A) = (frobenius p B).comp f.toRingHom :=
  f.isDeltaMap.comp_frobenius

end Hom

/-- A prism is **orientable** if its ideal is principal; a generator is an orientation. -/
def IsOrientable (P : Prism p A) : Prop :=
  P.ideal.IsPrincipal

/-- A prism is **crystalline** if its ideal is `(p)` (Bhatt and Scholze, Example 3.3). -/
def IsCrystalline (P : Prism p A) : Prop :=
  P.ideal = Ideal.span {(p : A)}

/-- A crystalline prism is orientable, with orientation `p`. -/
theorem IsCrystalline.isOrientable {P : Prism p A} (h : P.IsCrystalline) : P.IsOrientable := by
  rw [IsOrientable, show P.ideal = Ideal.span {(p : A)} from h]
  exact ⟨⟨p, rfl⟩⟩

end TauCeti.Prism
