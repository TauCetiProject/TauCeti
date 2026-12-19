/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.ZFSet
public import TauCeti.SetTheory.ZFC.Class.Transitive

/-!
# Classes of sets as structures for the language of set theory

A class of sets `C : ZFClass`, read as the type `↥C` of its elements with the membership they
inherit from the universe `ZFSet`, is a structure for the first-order language of set theory
`FirstOrder.Language.set`. This extends the structure `ZFSet.instStructureCoe` on a set to
arbitrary classes, such as the class of all ordinals or an inner model, which are not sets; for
the class of members of a set it is the same structure (`ZFSet.coeClassEquiv`).

A class embeds into the universe, and a class `C` included in a class `D` embeds into `D`. When
`C` is transitive, every member of an element of `C` lies in `C`, so these embeddings are end
extensions and `Δ₀` formulas, whose quantifiers are bounded by an element, are absolute: such a
formula holds in `C` exactly when it holds at the same elements in the universe, or in `D`. This
is how statements about a transitive class are compared with the same statements read in the
universe. Every class satisfies Foundation, since membership is well-founded, and a transitive
class satisfies Extensionality.

## Main declarations

* `ZFClass.instStructure`: a class of sets as a structure for the language of set theory, with the
  inherited membership.
* `ZFClass.subtypeEmbedding`: a class embeds into the universe of sets.
* `ZFClass.inclusion`: a class embeds into every class including it.
* `ZFSet.coeClassEquiv`: a set and the class of its members are isomorphic structures.
* `ZFClass.IsTransitive.realize_val_comp`, `ZFClass.IsTransitive.formula_realize_val_comp`: `Δ₀`
  formulas are absolute between a transitive class and the universe of sets.
* `ZFClass.IsTransitive.realize_inclusion_comp`,
  `ZFClass.IsTransitive.formula_realize_inclusion_comp`: `Δ₀` formulas are absolute between a
  transitive class and a class including it.
* `ZFClass.realize_foundation`: every class satisfies Foundation.
* `ZFClass.IsTransitive.realize_extensionality`: a transitive class satisfies Extensionality.

## References

* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapter 12
  (transitive models and the absoluteness of `Δ₀` formulas).
* Kenneth Kunen, *Set Theory*, Studies in Logic 34, College Publications (2011), Chapter II.
-/

public section

universe u

open FirstOrder Language Structure

namespace ZFClass

variable {C D : ZFClass.{u}}

/-- A class of sets `C` is a structure for the language of set theory, as the type of its elements
with the membership they inherit from the universe of sets. -/
instance instStructure (C : ZFClass.{u}) : Language.set.Structure C where
  RelMap | .mem => fun x ↦ (x 0 : ZFSet.{u}) ∈ (x 1 : ZFSet.{u})

/-- In a class `C` with the inherited membership, the membership symbol holds of a pair exactly
when its first entry, coerced to `ZFSet`, belongs to its second. -/
@[simp]
theorem relMap_mem (x : Fin 2 → C) :
    RelMap Language.mem x ↔ (x 0 : ZFSet.{u}) ∈ (x 1 : ZFSet.{u}) :=
  Iff.rfl

/-- A class of sets, with the inherited membership, embeds into the universe of sets as a
structure. -/
def subtypeEmbedding (C : ZFClass.{u}) : C ↪[Language.set] ZFSet.{u} where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_rel' := by
    rintro _ ⟨⟩ x
    rfl

/-- The embedding of a class into the universe sends an element to itself. -/
@[simp]
theorem coe_subtypeEmbedding (C : ZFClass.{u}) : ⇑C.subtypeEmbedding = Subtype.val :=
  (rfl)

/-- A class of sets `C` included in a class `D` embeds into `D` as a structure, by the inclusion
of elements. -/
def inclusion (h : C ⊆ D) : C ↪[Language.set] D where
  toFun := Set.inclusion h
  inj' := Set.inclusion_injective h
  map_rel' := by
    rintro _ ⟨⟩ x
    rfl

/-- The embedding of a class into a larger class is the inclusion of elements. -/
@[simp]
theorem coe_inclusion (h : C ⊆ D) : ⇑(inclusion h) = Set.inclusion h :=
  (rfl)

/-- Embedding a class into a larger class and then into the universe is embedding it into the
universe. -/
@[simp]
theorem subtypeEmbedding_comp_inclusion (h : C ⊆ D) :
    D.subtypeEmbedding.comp (inclusion h) = C.subtypeEmbedding :=
  Embedding.ext fun _ ↦ rfl

/-- Every class of sets satisfies Foundation, since membership is well-founded. -/
@[simp high]
theorem realize_foundation (C : ZFClass.{u}) : C ⊨ set.foundation :=
  set.realize_foundation_of_wellFounded <| by
    simp only [relMap_mem, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact InvImage.wf Subtype.val ZFSet.mem_wf

/-- A transitive class satisfies Extensionality: two of its elements with the same elements in it
have the same elements, all of which belong to it. -/
@[simp high]
theorem IsTransitive.realize_extensionality (hC : C.IsTransitive) :
    C ⊨ set.extensionality := by
  rw [set.realize_extensionality]
  refine fun x y h ↦ Subtype.ext <| ZFSet.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · simpa using (h ⟨z, hC.mem_trans hz x.prop⟩).1 (by simpa using hz)
  · simpa using (h ⟨z, hC.mem_trans hz y.prop⟩).2 (by simpa using hz)

section Absoluteness

variable {α : Type*} {n : ℕ} {φ : Language.set.BoundedFormula α n}

/-- **Absoluteness of `Δ₀` formulas for transitive classes.** A `Δ₀` formula holds in a transitive
class `C`, with the inherited membership, exactly when it holds in the universe of sets at the same
elements. -/
theorem IsTransitive.realize_val_comp (hC : C.IsTransitive) (hφ : φ.IsDeltaZero) {v : α → C}
    {xs : Fin n → C} :
    φ.Realize (Subtype.val ∘ v) (Subtype.val ∘ xs) ↔ φ.Realize v xs :=
  hφ.realize_embedding C.subtypeEmbedding fun x y hy ↦ ⟨⟨y, hC.mem_trans hy x.prop⟩, rfl⟩

/-- **Absoluteness of `Δ₀` formulas for transitive classes.** A `Δ₀` formula with no bound
variables holds in a transitive class `C`, with the inherited membership, exactly when it holds in
the universe of sets at the same elements. -/
theorem IsTransitive.formula_realize_val_comp {φ : Language.set.Formula α} (hC : C.IsTransitive)
    (hφ : φ.IsDeltaZero) {v : α → C} :
    φ.Realize (Subtype.val ∘ v) ↔ φ.Realize v := by
  rw [Formula.Realize, Formula.Realize, ← hC.realize_val_comp hφ]
  exact Iff.of_eq (congrArg _ (Subsingleton.elim _ _))

/-- **Absoluteness of `Δ₀` formulas between classes.** A `Δ₀` formula holds in a transitive class
`C` exactly when it holds at the same elements in a class `D` including `C`. Only `C` needs to be
transitive: the members, in `D`, of an element of `C` are then its members in the universe, which
lie in `C`. -/
theorem IsTransitive.realize_inclusion_comp (hC : C.IsTransitive) (h : C ⊆ D)
    (hφ : φ.IsDeltaZero) {v : α → C} {xs : Fin n → C} :
    φ.Realize (Set.inclusion h ∘ v) (Set.inclusion h ∘ xs) ↔ φ.Realize v xs :=
  hφ.realize_embedding (inclusion h) fun x y hy ↦ ⟨⟨y, hC.mem_trans hy x.prop⟩, rfl⟩

/-- **Absoluteness of `Δ₀` formulas between classes.** A `Δ₀` formula with no bound variables holds
in a transitive class `C` exactly when it holds at the same elements in a class `D` including
`C`. -/
theorem IsTransitive.formula_realize_inclusion_comp {φ : Language.set.Formula α}
    (hC : C.IsTransitive) (h : C ⊆ D) (hφ : φ.IsDeltaZero) {v : α → C} :
    φ.Realize (Set.inclusion h ∘ v) ↔ φ.Realize v := by
  rw [Formula.Realize, Formula.Realize, ← hC.realize_inclusion_comp h hφ]
  exact Iff.of_eq (congrArg _ (Subsingleton.elim _ _))

end Absoluteness

end ZFClass

namespace ZFSet

/-- A set `M` and the class `(M : Set ZFSet)` of its members carry the same structure for the
language of set theory: the identity of elements is an isomorphism between `ZFSet.instStructureCoe`
and `ZFClass.instStructure`. -/
def coeClassEquiv (M : ZFSet.{u}) : M ≃[Language.set] (M : Set ZFSet.{u}) where
  toEquiv := Equiv.subtypeEquivRight fun _ ↦ SetLike.mem_coe.symm
  map_rel' := by
    rintro _ ⟨⟩ x
    rfl

/-- The isomorphism `ZFSet.coeClassEquiv` does not change the underlying set of an element. -/
theorem coe_coeClassEquiv_apply (M : ZFSet.{u}) (x : M) :
    ((M.coeClassEquiv x : (M : Set ZFSet.{u})) : ZFSet.{u}) = x :=
  (rfl)

/-- The inverse of the isomorphism `ZFSet.coeClassEquiv` does not change the underlying set of an
element. -/
theorem coe_coeClassEquiv_symm_apply (M : ZFSet.{u}) (x : (M : Set ZFSet.{u})) :
    ((M.coeClassEquiv.symm x : M) : ZFSet.{u}) = x :=
  (rfl)

end ZFSet
