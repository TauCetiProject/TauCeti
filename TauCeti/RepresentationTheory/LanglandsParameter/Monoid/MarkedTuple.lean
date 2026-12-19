/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.CategoryTheory.Limits.Sifted
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts

/-!
# The category of marked tuples in a monoid

For a monoid `Γ`, a marked tuple is an alphabet `I` together with a map `u : I → Γ`. A morphism
`(I, u) ⟶ (J, u')` is a substitution `v : I → FreeMonoid J` of words for letters whose evaluation
in `Γ` returns the source tuple: `FreeMonoid.lift u' ∘ v = u`. These form the category
`TauCeti.MarkedTuple Γ`, which indexes diagrams of "words in letters marked by `Γ`".

Disjoint union of alphabets is the binary coproduct and the empty alphabet is initial, so the
category is nonempty and has binary coproducts. By Mathlib, it is therefore sifted
(`CategoryTheory.IsSifted`). The alphabets are arbitrary types; the finite alphabets are closed
under the coproduct and the empty object.

## Main results

* `TauCeti.MarkedTuple Γ`: the objects, an alphabet with a marking in `Γ`.
* `TauCeti.MarkedTuple.Hom`: the substitutions evaluating to the source tuple, with the category
  structure given by `TauCeti.MarkedTuple.Hom.id` and `TauCeti.MarkedTuple.Hom.comp`.
* `TauCeti.MarkedTuple.sum`: the concatenation of two tuples, with `TauCeti.MarkedTuple.inl`,
  `TauCeti.MarkedTuple.inr` and `TauCeti.MarkedTuple.desc`.
* `TauCeti.MarkedTuple.sumIsColimit`: the concatenation is a binary coproduct.
* `TauCeti.MarkedTuple.empty` and `TauCeti.MarkedTuple.isInitialEmpty`: the empty tuple is initial.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Section VIII.3.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

universe u v

/-- A marked tuple in the monoid `Γ`: an alphabet together with an element of `Γ` for each
letter. -/
structure MarkedTuple (Γ : Type u) [Monoid Γ] where
  /-- The alphabet of the tuple. -/
  alphabet : Type v
  /-- The element of `Γ` marking each letter. -/
  mark : alphabet → Γ

namespace MarkedTuple

variable {Γ : Type u} [Monoid Γ]

/-- A morphism of marked tuples `X ⟶ Y`: a word in the letters of `Y` for each letter of `X`,
such that the word evaluates in `Γ` to the mark of the letter. -/
@[ext]
structure Hom (X Y : MarkedTuple.{u, v} Γ) where
  /-- The word substituted for each letter of `X`. -/
  word : X.alphabet → FreeMonoid Y.alphabet
  /-- Evaluating the word of a letter by the marks of `Y` gives the mark of the letter. -/
  lift_word (i : X.alphabet) : FreeMonoid.lift Y.mark (word i) = X.mark i

/-- The identity substitution: each letter is replaced by itself. -/
@[expose] def Hom.id (X : MarkedTuple.{u, v} Γ) : Hom X X where
  word i := FreeMonoid.of i
  lift_word _ := FreeMonoid.lift_eval_of _ _

/-- The composite of two substitutions: extend the second multiplicatively to words and apply it
to the words of the first. -/
@[expose] def Hom.comp {X Y Z : MarkedTuple.{u, v} Γ} (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  word i := FreeMonoid.lift g.word (f.word i)
  lift_word i := by
    rw [FreeMonoid.hom_map_lift]
    have : FreeMonoid.lift Z.mark ∘ g.word = Y.mark := funext g.lift_word
    rw [this]
    exact f.lift_word i

/-- Extending the substitution of each letter by itself to words is the identity. -/
private theorem lift_of_apply {α : Type*} (w : FreeMonoid α) :
    FreeMonoid.lift (FreeMonoid.of : α → FreeMonoid α) w = w :=
  DFunLike.congr_fun (FreeMonoid.hom_eq (f := FreeMonoid.lift FreeMonoid.of)
    (g := MonoidHom.id _) fun _ ↦ FreeMonoid.lift_eval_of _ _) w

/-- The marked tuples in `Γ`, with substitutions evaluating to the source tuple as morphisms. -/
instance : Category (MarkedTuple.{u, v} Γ) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp f := by exact Hom.ext (funext fun _ ↦ FreeMonoid.lift_eval_of _ _)
  comp_id f := by exact Hom.ext (funext fun i ↦ lift_of_apply (f.word i))
  assoc f g h := by
    exact Hom.ext (funext fun i ↦
      FreeMonoid.hom_map_lift (FreeMonoid.lift h.word) g.word (f.word i))

/-- The identity substitutes each letter by itself. -/
@[simp]
theorem id_word (X : MarkedTuple.{u, v} Γ) (i : X.alphabet) :
    Hom.word (𝟙 X) i = FreeMonoid.of i :=
  (rfl)

/-- A composite substitutes the words of the second morphism into the words of the first. -/
@[simp]
theorem comp_word {X Y Z : MarkedTuple.{u, v} Γ} (f : X ⟶ Y) (g : Y ⟶ Z) (i : X.alphabet) :
    Hom.word (f ≫ g) i = FreeMonoid.lift (Hom.word g) (Hom.word f i) :=
  (rfl)

/-- Two morphisms of marked tuples are equal if they substitute the same word for each letter. -/
@[ext]
theorem hom_ext {X Y : MarkedTuple.{u, v} Γ} {f g : X ⟶ Y} (h : Hom.word f = Hom.word g) : f = g :=
  Hom.ext h

/-- The concatenation of two marked tuples: the disjoint union of the alphabets, marked by the
two markings. -/
@[expose] def sum (X Y : MarkedTuple.{u, v} Γ) : MarkedTuple Γ where
  alphabet := X.alphabet ⊕ Y.alphabet
  mark := Sum.elim X.mark Y.mark

/-- The inclusion of the first tuple into the concatenation: a letter is sent to itself. -/
def inl (X Y : MarkedTuple.{u, v} Γ) : X ⟶ sum X Y where
  word i := FreeMonoid.of (Sum.inl i)
  lift_word _ := (rfl)

/-- The inclusion of the second tuple into the concatenation: a letter is sent to itself. -/
def inr (X Y : MarkedTuple.{u, v} Γ) : Y ⟶ sum X Y where
  word i := FreeMonoid.of (Sum.inr i)
  lift_word _ := (rfl)

/-- The substitution out of the concatenation that is given on the two parts. -/
def desc {X Y T : MarkedTuple.{u, v} Γ} (f : X ⟶ T) (g : Y ⟶ T) : sum X Y ⟶ T where
  word := Sum.elim f.word g.word
  lift_word := by
    rintro (i | j)
    · exact f.lift_word i
    · exact g.lift_word j

/-- The concatenation of two marked tuples is their binary coproduct. -/
def sumIsColimit (X Y : MarkedTuple.{u, v} Γ) : IsColimit (BinaryCofan.mk (inl X Y) (inr X Y)) :=
  BinaryCofan.IsColimit.mk _ (fun f g ↦ desc f g)
    (fun _ _ ↦ hom_ext (funext fun _ ↦ rfl))
    (fun _ _ ↦ hom_ext (funext fun _ ↦ rfl))
    (fun f g m e₁ e₂ ↦ hom_ext (funext fun x ↦ by
      obtain i | j : X.alphabet ⊕ Y.alphabet := x
      · exact congr_fun (congrArg Hom.word e₁) i
      · exact congr_fun (congrArg Hom.word e₂) j))

/-- Marked tuples have binary coproducts, given by concatenation. -/
instance : HasBinaryCoproducts (MarkedTuple.{u, v} Γ) := by
  have : ∀ X Y : MarkedTuple.{u, v} Γ, HasColimit (pair X Y) :=
    fun X Y ↦ ⟨⟨⟨_, sumIsColimit X Y⟩⟩⟩
  apply hasBinaryCoproducts_of_hasColimit_pair

/-- The empty marked tuple: the empty alphabet. -/
@[expose] def empty (Γ : Type u) [Monoid Γ] : MarkedTuple.{u, v} Γ where
  alphabet := PEmpty
  mark e := e.elim

/-- The empty marked tuple is initial: it has exactly one morphism to each marked tuple. -/
def isInitialEmpty : IsInitial (empty.{u, v} Γ) :=
  IsInitial.ofUniqueHom
    (fun _ ↦ { word := fun x ↦ PEmpty.elim x, lift_word := fun x ↦ PEmpty.elim x })
    (fun _ _ ↦ hom_ext (funext fun x ↦ PEmpty.elim x))

/-- The category of marked tuples is nonempty. -/
instance : _root_.Nonempty (MarkedTuple.{u, v} Γ) :=
  ⟨empty Γ⟩

/-- The category of marked tuples is sifted, since it is nonempty with binary coproducts. -/
example : IsSifted (MarkedTuple.{u, v} Γ) := inferInstance

end MarkedTuple

end TauCeti
