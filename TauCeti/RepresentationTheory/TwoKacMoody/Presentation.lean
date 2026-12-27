/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Computad.AdjoinInverses
public import TauCeti.RepresentationTheory.TwoKacMoody.Family

/-!
# Rouquier's Kac–Moody 2-category

For a Kac–Moody root datum and Rouquier parameters, the objects of the presented strict linear
2-category are the weights. Its generators are the raising and lowering arrows and their dots,
crossings, units and counits. We impose Brundan's quiver Hecke and triangle relations and adjoin
inverses for the mixed-colour sideways crossings and for the same-colour matrices of the
categorical commutator relation. The matrices express finite direct sums in the additive
envelopes of the hom-categories.

## References

* Raphaël Rouquier, *2-Kac–Moody algebras*, arXiv:0812.5023, §4.1.3.
* Jonathan Brundan, *On the definition of Kac–Moody 2-category*, arXiv:1501.00350, Definition 1.1.
-/

public noncomputable section

universe w w₁ v₁ u₁ u uX

namespace TauCeti.TwoKacMoody

open CategoryTheory Bicategory Quiver TwoComputad TauCeti.Bicategory

variable {I : Type u} {X : Type uX} [AddCommGroup X] {A : SymmetrizableDatum I}

/-- The type `X` of weights of a root datum `D`, carrying the quiver of the generating
`1`-morphisms. -/
@[expose]
def Weight (_ : KacMoodyRootDatum A X) : Type uX := X

/-- The generating `1`-morphisms of the Kac–Moody `2`-category. -/
inductive Generator (D : KacMoodyRootDatum A X) : Weight D → Weight D → Type (max u uX)
  /-- The generator `Eᵢ1_x : x → y`, for `y = x + αᵢ`. -/
  | E (i : I) {x y : X} (h : x + D.root i = y) : Generator D x y
  /-- The generator `Fᵢ1_y : y → x`, for `x = y - αᵢ`. -/
  | F (i : I) {x y : X} (h : x + D.root i = y) : Generator D y x

/-- The quiver of generating `1`-morphisms. -/
instance (D : KacMoodyRootDatum A X) : Quiver (Weight D) := ⟨Generator D⟩

/-- `Eᵢ1_x`, as an arrow of the quiver of generating `1`-morphisms. -/
abbrev arrowE (D : KacMoodyRootDatum A X) (i : I) {x y : X} (h : x + D.root i = y) :
    @Quiver.Hom (Weight D) _ x y :=
  Generator.E i h

/-- `Fᵢ1_y`, as an arrow of the quiver of generating `1`-morphisms. -/
abbrev arrowF (D : KacMoodyRootDatum A X) (i : I) {x y : X} (h : x + D.root i = y) :
    @Quiver.Hom (Weight D) _ y x :=
  Generator.F i h

variable {D : KacMoodyRootDatum A X}

variable (D) in
/-- The generating `2`-morphisms of the Kac–Moody `2`-category. -/
inductive Cell : ∀ {a b : Weight D}, Path a b → Path a b → Type (max u uX)
  /-- The dot `Eᵢ1_x ⟶ Eᵢ1_x`. -/
  | dot (i : I) {x y : X} (h : x + D.root i = y) :
      Cell (.cons .nil (arrowE D i h)) (.cons .nil (arrowE D i h))
  /-- The crossing `EᵢEⱼ1_x ⟶ EⱼEᵢ1_x`. -/
  | crossing {i j : I} {x y y' z : X} (hj : x + D.root j = y) (hi : y + D.root i = z)
      (hi' : x + D.root i = y') (hj' : y' + D.root j = z) :
      Cell (.cons (.cons .nil (arrowE D j hj)) (arrowE D i hi))
        (.cons (.cons .nil (arrowE D i hi')) (arrowE D j hj'))
  /-- The unit `1_x ⟶ FᵢEᵢ1_x`. -/
  | unit (i : I) {x y : X} (h : x + D.root i = y) :
      Cell .nil (.cons (.cons .nil (arrowE D i h)) (arrowF D i h))
  /-- The counit `EᵢFᵢ1_y ⟶ 1_y`. -/
  | counit (i : I) {x y : X} (h : x + D.root i = y) :
      Cell (.cons (.cons .nil (arrowF D i h)) (arrowE D i h)) .nil

variable (D) in
/-- The `2`-computad of generators of the Kac–Moody `2`-category. -/
abbrev computad : TwoComputad where
  Obj := Weight D
  Cell := Cell D

/-- Interpretations of the generators of the Kac–Moody `2`-category in a bicategory `C` are the same
as Kac–Moody families in `C`. -/
-- The inverse interpretation's object and arrow maps compute in the types of its cells.
@[expose, simps apply_obj apply_E apply_F apply_dot apply_crossing apply_unit apply_counit]
def familyEquiv (D : KacMoodyRootDatum A X) (C : Type u₁) [Bicategory.{w₁, v₁} C] :
    (computad D).Interpretation C ≃ Family D C where
  toFun J :=
    { obj := J.obj
      E i _ _ h := J.map (arrowE D i h)
      F i _ _ h := J.map (arrowF D i h)
      dot i _ _ h := J.cell (Cell.dot i h)
      crossing hj hi hi' hj' := J.cell (Cell.crossing hj hi hi' hj')
      unit i _ _ h := J.cell (Cell.unit i h)
      counit i _ _ h := J.cell (Cell.counit i h) }
  invFun G :=
    { obj := G.obj
      map := fun
        | .E i h => G.E i h
        | .F i h => G.F i h
      cell := fun
        | .dot i h => G.dot i h
        | .crossing hj hi hi' hj' => G.crossing hj hi hi' hj'
        | .unit i h => G.unit i h
        | .counit i h => G.counit i h }
  left_inv J := by
    refine Interpretation.ext rfl (heq_of_eq ?_) ?_
    · funext x y e
      cases e <;> rfl
    · -- The types of the two sides agree at each generating `2`-morphism, but only propositionally
      -- at a variable one, so the functions are compared one argument at a time.
      refine Function.hfunext rfl fun a a' ha ↦ ?_
      cases ha
      refine Function.hfunext rfl fun b b' hb ↦ ?_
      cases hb
      refine Function.hfunext rfl fun p p' hp ↦ ?_
      cases hp
      refine Function.hfunext rfl fun q q' hq ↦ ?_
      cases hq
      refine Function.hfunext rfl fun α α' hα ↦ ?_
      cases hα
      cases α <;> rfl
  right_inv G := rfl

section FamilyEquiv

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] (G : Family D C)

@[simp]
theorem familyEquiv_symm_apply_obj (x : Weight D) :
    ((familyEquiv D C).symm G).obj x = G.obj x := rfl

@[simp]
theorem familyEquiv_symm_apply_map_E (i : I) {x y : X} (h : x + D.root i = y) :
    ((familyEquiv D C).symm G).map (arrowE D i h) = G.E i h := rfl

@[simp]
theorem familyEquiv_symm_apply_map_F (i : I) {x y : X} (h : x + D.root i = y) :
    ((familyEquiv D C).symm G).map (arrowF D i h) = G.F i h := rfl

@[simp]
theorem familyEquiv_symm_apply_cell_dot (i : I) {x y : X} (h : x + D.root i = y) :
    ((familyEquiv D C).symm G).cell (Cell.dot i h) = G.dot i h := rfl

@[simp]
theorem familyEquiv_symm_apply_cell_crossing {i j : I} {x y y' z : X} (hj : x + D.root j = y)
    (hi : y + D.root i = z) (hi' : x + D.root i = y') (hj' : y' + D.root j = z) :
    ((familyEquiv D C).symm G).cell (Cell.crossing hj hi hi' hj') = G.crossing hj hi hi' hj' := rfl

@[simp]
theorem familyEquiv_symm_apply_cell_unit (i : I) {x y : X} (h : x + D.root i = y) :
    ((familyEquiv D C).symm G).cell (Cell.unit i h) = G.unit i h := rfl

@[simp]
theorem familyEquiv_symm_apply_cell_counit (i : I) {x y : X} (h : x + D.root i = y) :
    ((familyEquiv D C).symm G).cell (Cell.counit i h) = G.counit i h := rfl

end FamilyEquiv

variable (D) in
/-- The generators, as a Kac–Moody family in the free strict linear `2`-category on them. The
relations are stated as identities between `2`-morphisms built from this family. -/
-- The object and arrow fields compute in the types of the generating cells.
@[expose, simps obj E F dot crossing unit counit]
def freeFamily (k : Type w) [CommRing k] : Family D ((computad D).LinearFree k) where
  obj x := ⟨⟨x⟩⟩
  E i _ _ h := LinearFree.ofPath (S := computad D) k (.cons .nil (arrowE D i h))
  F i _ _ h := LinearFree.ofPath (S := computad D) k (.cons .nil (arrowF D i h))
  dot i _ _ h := LinearFree.cell (S := computad D) k (.dot i h)
  crossing hj hi hi' hj' := LinearFree.cell (S := computad D) k (.crossing hj hi hi' hj')
  unit i _ _ h := LinearFree.cell (S := computad D) k (.unit i h)
  counit i _ _ h := LinearFree.cell (S := computad D) k (.counit i h)

variable {k : Type w} [CommRing k]


/-! ### The relations and the inverted matrices -/

variable (P : KLR.Parameters A k)

variable (D) in
/-- The quiver Hecke and adjunction relations with parameters `P`, as `2`-morphisms of the free
linear `2`-category on the generators. -/
def relations : (computad D).LinearRelations k :=
  fun _ _ _ _ ↦ {ζ | ∃ η θ, (freeFamily D k).Rel P η θ ∧ η - θ = ζ}

@[simp]
theorem mem_relations {x y : (computad D).LinearFree k} {f g : x ⟶ y} {ζ : f ⟶ g} :
    ζ ∈ relations D P f g ↔ ∃ η θ, (freeFamily D k).Rel P η θ ∧ η - θ = ζ :=
  Iff.rfl

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] [∀ a b : C, Preadditive (a ⟶ b)]

variable [∀ a b : C, Linear k (a ⟶ b)] [LocallyPreadditive C] [LocallyLinear k C] in
/-- An interpretation kills the quiver Hecke and triangle relations exactly when it identifies
the two sides of each relation. -/
theorem satisfies_relations_iff (J : (computad D).Interpretation C) :
    J.Satisfies (relations D P) ↔
      ∀ ⦃x y : (computad D).LinearFree k⦄ ⦃f g : x ⟶ y⦄ ⦃η θ : f ⟶ g⦄,
        (freeFamily D k).Rel P η θ → (J.linearLift k).map₂ η = (J.linearLift k).map₂ θ := by
  have mapSub {x y : (computad D).LinearFree k} {f g : x ⟶ y} (η θ : f ⟶ g) :
      (J.linearLift k).map₂ (η - θ) = (J.linearLift k).map₂ η - (J.linearLift k).map₂ θ :=
    ((J.linearLift k).mapFunctor x y).map_sub
  rw [Interpretation.satisfies_iff]
  constructor
  · intro h _ _ _ _ η θ hrel
    simpa only [mapSub, sub_eq_zero] using h (η - θ) ((mem_relations P).2 ⟨η, θ, hrel, rfl⟩)
  · intro h _ _ _ _ η hη
    obtain ⟨α, β, hrel, rfl⟩ := (mem_relations P).1 hη
    exact (mapSub α β).trans (sub_eq_zero.mpr (h hrel))

variable (D) in
/-- The indices of the matrices of `2`-morphisms which are inverted in the Kac–Moody
`2`-category. -/
inductive Inversion : Type (max u uX)
  /-- The sideways crossing `σ : EⱼFᵢ1_y ⟶ FᵢEⱼ1_y`, for `i ≠ j`. -/
  | sideways {i j : I} (hij : i ≠ j) {x x' y y' : X} (hi : x + D.root i = y)
      (hj : x + D.root j = x') (hj' : y + D.root j = y') (hi' : x' + D.root i = y')
  /-- The matrix `ρ` at the weight `y`, for the colour `i`. -/
  | rho (i : I) {x y z : X} (h : x + D.root i = y) (h' : y + D.root i = z)

variable (D k) in
/-- The matrices of `2`-morphisms of the free linear `2`-category which are inverted in the
Kac–Moody `2`-category. -/
@[expose]
def invertedMatrix : Inversion D → CellMatrix k (computad D)
  | .sideways _ hi hj hj' hi' =>
    .of (p := .cons (.cons .nil (arrowF D _ hi)) (arrowE D _ hj))
      (q := .cons (.cons .nil (arrowE D _ hj')) (arrowF D _ hi'))
      ((freeFamily D k).sideways hi hj hj' hi')
  | .rho i h h' =>
    let G := freeFamily D k
    { ι := (G.rhoSource i h).ι
      κ := (G.rhoTarget i h').ι
      source := (G.rhoSource i h).X
      target := (G.rhoTarget i h').X
      entry := G.rho i h h' }

/-- A mapped sideways matrix is invertible exactly when the mapped crossing is invertible. -/
@[simp]
theorem isIso_map_invertedMatrix_sideways_iff
    {i j : I} (hij : i ≠ j) {x x' y y' : X} (hi : x + D.root i = y)
    (hj : x + D.root j = x') (hj' : y + D.root j = y') (hi' : x' + D.root i = y')
    (F : PrelaxFunctor ((computad D).LinearFree k) C) :
    IsIso ((invertedMatrix D k (.sideways hij hi hj hj' hi')).map F) ↔
      IsIso (F.map₂ ((freeFamily D k).sideways hi hj hj' hi')) :=
  CellMatrix.isIso_map_of_iff _ F

/-- The entries of the mapped commutation matrix are the images of the corresponding
entries of `Family.rho` for the free family. -/
@[simp]
theorem invertedMatrix_rho_map_apply (i : I) {x y z : X}
    (h : x + D.root i = y) (h' : y + D.root i = z)
    (F : PrelaxFunctor ((computad D).LinearFree k) C)
    (a : ((freeFamily D k).rhoSource i h).ι) (b : ((freeFamily D k).rhoTarget i h').ι) :
    (invertedMatrix D k (.rho i h h')).map F a b = F.map₂ ((freeFamily D k).rho i h h' a b) :=
  CellMatrix.map_apply (invertedMatrix D k (.rho i h h')) F a b

/-! ### The Kac–Moody `2`-category -/

variable (D) in
/-- The **Kac–Moody `2`-category** `𝒰(P)` of the root datum `D` and the parameters `P`: the strict
`k`-linear `2`-category presented by the generators `TauCeti.TwoKacMoody.computad D` and the quiver
Hecke and adjunction relations, with inverses adjoined to the sideways crossings
`EⱼFᵢ1_x ⟶ FᵢEⱼ1_x` for `i ≠ j` and to the matrices `ρ`. -/
abbrev KacMoodyTwoCategory : Type uX :=
  (adjoinInverses (invertedMatrix D k)).Presented
    (adjoinInversesRelations (invertedMatrix D k) (relations D P))

namespace KacMoodyTwoCategory

variable (D) in
/-- The strict linear pseudofunctor from the free linear `2`-category on the generators to the
Kac–Moody `2`-category. -/
abbrev ofFree : StrictPseudofunctor ((computad D).LinearFree k) (KacMoodyTwoCategory D P) :=
  (Presented.quotientFunctor (relations D P)).comp
    (Presented.adjoinInversesFunctor (invertedMatrix D k) (relations D P))

/-- The quotient identifies the two sides of each defining quiver Hecke or triangle relation. -/
theorem ofFree_map₂_eq {x y : (computad D).LinearFree k} {f g : x ⟶ y} {η θ : f ⟶ g}
    (h : (freeFamily D k).Rel P η θ) : (ofFree D P).map₂ η = (ofFree D P).map₂ θ :=
  congrArg (Presented.adjoinInversesFunctor (invertedMatrix D k) (relations D P)).map₂
    (Presented.map₂_eq ((mem_relations P).2 ⟨η, θ, h, rfl⟩))

variable (D C) [∀ a b : C, Linear k (a ⟶ b)] [LocallyPreadditive C] [LocallyLinear k C]

/-- A locally linear strict 2-functor from the Kac–Moody 2-category is determined uniquely by
a Kac–Moody family whose interpretation identifies the sides of each quiver Hecke and triangle
relation and makes the specified matrices invertible. -/
def strictPseudofunctorEquiv [Bicategory.Strict C] :
    {F : StrictPseudofunctor (KacMoodyTwoCategory D P) C // F.toPrelaxFunctor.LocallyLinear k} ≃
      {G : Family D C //
        let J := (familyEquiv D C).symm G
        (∀ ⦃x y : (computad D).LinearFree k⦄ ⦃f g : x ⟶ y⦄ ⦃η θ : f ⟶ g⦄,
          (freeFamily D k).Rel P η θ → (J.linearLift k).map₂ η = (J.linearLift k).map₂ θ) ∧
        ∀ j, IsIso ((invertedMatrix D k j).map (J.linearLift k).toPrelaxFunctor)} :=
  (adjoinInversesPresentedInterpretationEquiv (invertedMatrix D k) C (relations D P)).trans
    ((familyEquiv D C).subtypeEquiv fun J => by
      dsimp only
      rw [Equiv.symm_apply_apply, satisfies_relations_iff])

/-- The universal equivalence reads off the images of the original generating arrows and cells. -/
@[simp]
theorem strictPseudofunctorEquiv_apply_val [Bicategory.Strict C]
    (F : {F : StrictPseudofunctor (KacMoodyTwoCategory D P) C //
      F.toPrelaxFunctor.LocallyLinear k}) :
    (strictPseudofunctorEquiv D P C F).val =
      familyEquiv D C (Interpretation.ofStrictPseudofunctor
        ((Linearization.embedding k).comp
          ((Presented.quotientFunctor (adjoinInversesRelations
            (invertedMatrix D k) (relations D P))).comp F.val))).restrict := by
  unfold strictPseudofunctorEquiv
  rw [Equiv.trans_apply, Equiv.subtypeEquiv_apply]
  exact congrArg (familyEquiv D C) (adjoinInversesPresentedInterpretationEquiv_apply_val ..)

/-- The functor induced by a Kac–Moody family restricts to its strict linear lift on the
free 2-category. -/
theorem ofFree_comp_strictPseudofunctorEquiv_symm [Bicategory.Strict C]
    (G : {G : Family D C //
      let J := (familyEquiv D C).symm G
      (∀ ⦃x y : (computad D).LinearFree k⦄ ⦃f g : x ⟶ y⦄ ⦃η θ : f ⟶ g⦄,
        (freeFamily D k).Rel P η θ → (J.linearLift k).map₂ η = (J.linearLift k).map₂ θ) ∧
      ∀ j, IsIso ((invertedMatrix D k j).map (J.linearLift k).toPrelaxFunctor)}) :
    (ofFree D P).comp ((strictPseudofunctorEquiv D P C).symm G).val =
      ((familyEquiv D C).symm G.val).strictLinearLift k := by
  rw [strictPseudofunctorEquiv, Equiv.symm_trans_apply,
    adjoinInversesPresentedInterpretationEquiv_symm_apply_val]
  unfold ofFree
  rw [StrictPseudofunctor.comp_assoc, Presented.adjoinInversesFunctor_comp_strictPresentedLift,
    Interpretation.quotientFunctor_comp_strictPresentedLift]
  simp only [adjoinInversesInterpretationEquiv_symm_apply_val,
    Interpretation.restrict_extendInverses, Equiv.subtypeEquiv_symm, Equiv.subtypeEquiv_apply]

end KacMoodyTwoCategory

end TauCeti.TwoKacMoody
