/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Rigidity

/-!
# Maps of prisms

A *map of prisms* `(A, I) → (B, J)` (Bhatt and Scholze, Definition 3.2) is a `δ`-map `f : A → B`
with `f(I) ⊆ J`. By rigidity (`TauCeti.Prism.map_ideal_eq`) the extended ideal `I B` is then all
of `J`. Maps of prisms contain the identities and are closed under composition, and a map is
determined by its underlying ring homomorphism. A map of prisms commutes with the Frobenius
lifts.

## Main definitions

* `TauCeti.Prism.Hom P Q`: maps of prisms `P → Q`, with `TauCeti.Prism.Hom.id` and
  `TauCeti.Prism.Hom.comp`.
* `TauCeti.Prism.Hom.ofComp`: maps of `δ`-algebras over a prism are maps of prisms.
* `TauCeti.Prism.toBaseChange`: the map `(A, I) → (B, I B)` to the extended prism.

## Main results

* `TauCeti.Prism.Hom.ext`: maps of prisms with the same underlying ring homomorphism are equal.
* `TauCeti.Prism.Hom.map_mem`, `TauCeti.Prism.Hom.map_delta`,
  `TauCeti.Prism.Hom.map_frobenius`: elementwise compatibility with the ideals, `δ` and the
  Frobenius lifts.
* `TauCeti.Prism.Hom.map_ideal_eq`: rigidity, `I B = J`.
* `TauCeti.Prism.Hom.prism_eq_of_toRingHom_eq`: the target prism is determined by the underlying
  ring homomorphism.
* `TauCeti.Prism.Hom.comp_frobenius`: maps of prisms commute with the Frobenius lifts.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022), §3,
  Definition 3.2.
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

instance : FunLike (Hom P Q) A B where
  coe f := f.toRingHom
  coe_injective _ _ h := Hom.ext (DFunLike.coe_injective h)

instance : RingHomClass (Hom P Q) A B where
  map_add f := f.toRingHom.map_add
  map_mul f := f.toRingHom.map_mul
  map_zero f := f.toRingHom.map_zero
  map_one f := f.toRingHom.map_one

@[simp]
theorem coe_toRingHom (f : Hom P Q) : ⇑f.toRingHom = f :=
  (rfl)

/-- A map of prisms carries the ideal of the source into the ideal of the target. -/
theorem map_mem (f : Hom P Q) {x : A} (hx : x ∈ P.ideal) : f x ∈ Q.ideal :=
  f.map_ideal_le (Ideal.mem_map_of_mem _ hx)

/-- A map of prisms commutes with `δ`. -/
@[simp]
theorem map_delta (f : Hom P Q) (x : A) : f (delta p x) = delta p (f x) :=
  f.isDeltaMap.map_delta x

/-- A map of prisms commutes with the Frobenius lifts, elementwise. -/
@[simp]
theorem map_frobenius (f : Hom P Q) (x : A) : f (frobenius p A x) = frobenius p B (f x) :=
  f.isDeltaMap.map_frobenius x

/-- The identity map of a prism. -/
protected def id (P : Prism p A) : Hom P P where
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
theorem id_toRingHom (P : Prism p A) : (Hom.id P).toRingHom = RingHom.id A :=
  (rfl)

@[simp]
theorem id_apply (P : Prism p A) (x : A) : Hom.id P x = x :=
  (rfl)

/-- The identity map of a prism is the identity function. -/
@[simp]
theorem coe_id (P : Prism p A) : ⇑(Hom.id P) = id :=
  (rfl)

/-- The ring homomorphism underlying a composite is the composite. -/
@[simp]
theorem comp_toRingHom (g : Hom Q R) (f : Hom P Q) :
    (g.comp f).toRingHom = g.toRingHom.comp f.toRingHom :=
  (rfl)

@[simp]
theorem comp_apply (g : Hom Q R) (f : Hom P Q) (x : A) : g.comp f x = g (f x) :=
  (rfl)

/-- The identity is a left unit for composition. -/
@[simp]
theorem id_comp (f : Hom P Q) : (Hom.id Q).comp f = f :=
  Hom.ext (by rw [comp_toRingHom, id_toRingHom, RingHom.id_comp])

/-- The identity is a right unit for composition. -/
@[simp]
theorem comp_id (f : Hom P Q) : f.comp (Hom.id P) = f :=
  Hom.ext (by rw [comp_toRingHom, id_toRingHom, RingHom.comp_id])

/-- Composition of maps of prisms is associative. -/
theorem comp_assoc (h : Hom R S) (g : Hom Q R) (f : Hom P Q) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  Hom.ext (by simp only [comp_toRingHom, RingHom.comp_assoc])

/-- **Rigidity**: a map of prisms `(A, I) → (B, J)` has `I B = J`. -/
@[simp]
theorem map_ideal_eq (f : Hom P Q) : P.ideal.map f.toRingHom = Q.ideal :=
  Prism.map_ideal_eq P Q f.isDeltaMap f.map_ideal_le

/-- A map of prisms commutes with the Frobenius lifts. -/
theorem comp_frobenius (f : Hom P Q) :
    f.toRingHom.comp (frobenius p A) = (frobenius p B).comp f.toRingHom :=
  f.isDeltaMap.comp_frobenius

/-- Orientability passes along a map of prisms. -/
theorem isOrientable (f : Hom P Q) (ho : P.IsOrientable) : Q.IsOrientable := by
  rw [Q.isOrientable_iff, ← f.map_ideal_eq]
  have := P.isOrientable_iff.mp ho
  infer_instance

@[simp]
theorem map_idealOfDefinition (f : Hom P Q) :
    P.idealOfDefinition.map f.toRingHom = Q.idealOfDefinition := by
  rw [idealOfDefinition, Ideal.map_sup, Ideal.map_span_natCast, f.map_ideal_eq]

/-- The morphism of Hodge–Tate structure rings induced by a map of prisms. -/
def quotientMap (f : Hom P Q) : (A ⧸ P.ideal) →+* (B ⧸ Q.ideal) :=
  Ideal.quotientMap _ f.toRingHom (Ideal.map_le_iff_le_comap.mp f.map_ideal_le)

@[simp]
theorem quotientMap_mk (f : Hom P Q) (a : A) :
    f.quotientMap (Ideal.Quotient.mk P.ideal a) = Ideal.Quotient.mk Q.ideal (f a) :=
  Ideal.quotientMap_mk

@[simp]
theorem quotientMap_id (P : Prism p A) : (Hom.id P).quotientMap = RingHom.id _ := by
  exact Ideal.Quotient.ringHom_ext rfl

@[simp]
theorem quotientMap_comp (g : Hom Q R) (f : Hom P Q) :
    (g.comp f).quotientMap = g.quotientMap.comp f.quotientMap := by
  exact Ideal.Quotient.ringHom_ext rfl

/-- The map from `B/IB` to `D/ID` associated to an `A`-algebra map from `B` to `D`. -/
def quotientTo (f : Hom P Q) {D : Type*} [CommRing D] [Algebra A D] :
    letI := f.toRingHom.toAlgebra
    (B →ₐ[A] D) → (B ⧸ Q.ideal) →+* (D ⧸ P.ideal.map (algebraMap A D)) := by
  let := f.toRingHom.toAlgebra
  intro φ
  refine Ideal.quotientMap _ φ.toRingHom (Ideal.map_le_iff_le_comap.mp ?_)
  rw [← f.map_ideal_eq, Ideal.map_map]
  exact le_of_eq (congrArg (fun g ↦ P.ideal.map g) (RingHom.ext φ.commutes))

@[simp]
theorem quotientTo_mk (f : Hom P Q) {D : Type*} [CommRing D] [Algebra A D] :
    letI := f.toRingHom.toAlgebra
    ∀ (φ : B →ₐ[A] D) (b : B),
      f.quotientTo φ (Ideal.Quotient.mk Q.ideal b) = Ideal.Quotient.mk _ (φ b) := by
  intro φ b
  simp only [quotientTo, Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

/-- Compare the induced quotient morphism to the quotient algebra map. -/
theorem quotientMap_eq_iff (f : Hom P Q) (a : A ⧸ P.ideal) (b : B) :
    letI := f.toRingHom.toAlgebra
    f.quotientMap a = Ideal.Quotient.mk Q.ideal b ↔
      algebraMap (A ⧸ P.ideal) (B ⧸ P.ideal.map (algebraMap A B)) a = Ideal.Quotient.mk _ b := by
  let := f.toRingHom.toAlgebra
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [quotientMap_mk, Ideal.Quotient.algebraMap_quotient_map_quotient, Ideal.Quotient.eq,
    Ideal.Quotient.eq, RingHom.algebraMap_toAlgebra, f.map_ideal_eq]
  rfl

/-- Two prisms on the same `δ`-ring receiving maps from `(A, I)` with the same underlying ring
homomorphism are equal: their ideal is `I B`, by rigidity. -/
theorem prism_eq_of_toRingHom_eq {Q' : Prism p B} (f : Hom P Q) (f' : Hom P Q')
    (h : f.toRingHom = f'.toRingHom) : Q = Q' := by
  ext1
  rw [← f.map_ideal_eq, ← f'.map_ideal_eq, h]

/-- **Maps of `δ`-algebras over a prism are maps of prisms.** Let `(A, I) → (B, J)` and
`(A, I) → (C, K)` be maps of prisms. A `δ`-map `B → C` compatible with the maps from `A` carries `J`
into `K`, since `J = I B`. -/
def ofComp {R : Prism p C} (f : Hom P Q) (g : Hom P R) (h : B →+* C) (hh : IsDeltaMap p h)
    (hc : h.comp f.toRingHom = g.toRingHom) : Hom Q R where
  toRingHom := h
  isDeltaMap := hh
  map_ideal_le := by rw [← f.map_ideal_eq, Ideal.map_map, hc, g.map_ideal_eq]

@[simp]
theorem ofComp_toRingHom {R : Prism p C} (f : Hom P Q) (g : Hom P R) (h : B →+* C)
    (hh : IsDeltaMap p h) (hc : h.comp f.toRingHom = g.toRingHom) :
    (ofComp f g h hh hc).toRingHom = h :=
  (rfl)

/-- `ofComp f g h hh hc` acts on elements as `h`. -/
@[simp]
theorem ofComp_apply {R : Prism p C} (f : Hom P Q) (g : Hom P R) (h : B →+* C)
    (hh : IsDeltaMap p h) (hc : h.comp f.toRingHom = g.toRingHom) (x : B) :
    ofComp f g h hh hc x = h x :=
  (rfl)

@[simp]
theorem ofComp_comp {R : Prism p C} (f : Hom P Q) (g : Hom P R) (h : B →+* C)
    (hh : IsDeltaMap p h) (hc : h.comp f.toRingHom = g.toRingHom) :
    (ofComp f g h hh hc).comp f = g :=
  Hom.ext (by rw [comp_toRingHom, ofComp_toRingHom, hc])

end Hom

section BaseChange

variable (P : Prism p A) [Algebra A B] (hf : IsDeltaMap p (algebraMap A B))

/-- The map of prisms `(A, I) → (B, I B)` to the extended prism. -/
def toBaseChange (hB : IsDerivedComplete (Ideal.span {(p : B)} ⊔ P.ideal.map (algebraMap A B)) B)
    (ht : ∀ b : B, (∀ a ∈ P.ideal, algebraMap A B a * b = 0) → b = 0) :
    Hom P (P.baseChange hf hB ht) where
  toRingHom := algebraMap A B
  isDeltaMap := hf
  map_ideal_le := (P.baseChange_ideal hf hB ht).ge

@[simp]
theorem toBaseChange_toRingHom
    (hB : IsDerivedComplete (Ideal.span {(p : B)} ⊔ P.ideal.map (algebraMap A B)) B)
    (ht : ∀ b : B, (∀ a ∈ P.ideal, algebraMap A B a * b = 0) → b = 0) :
    (P.toBaseChange hf hB ht).toRingHom = algebraMap A B :=
  (rfl)

/-- The map to the extended prism acts on elements as the structure map of the algebra. -/
@[simp]
theorem toBaseChange_apply
    (hB : IsDerivedComplete (Ideal.span {(p : B)} ⊔ P.ideal.map (algebraMap A B)) B)
    (ht : ∀ b : B, (∀ a ∈ P.ideal, algebraMap A B a * b = 0) → b = 0) (a : A) :
    P.toBaseChange hf hB ht a = algebraMap A B a :=
  (rfl)

end BaseChange

end TauCeti.Prism
