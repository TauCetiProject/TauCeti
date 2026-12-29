/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Adjunction.Mate
public import TauCeti.CategoryTheory.Preadditive.Mat
public import TauCeti.RepresentationTheory.TwoKacMoody.Family

/-!
# Changing right adjoints in a Kac–Moody family

The invertibility conditions for a 2-representation do not depend on the chosen
right adjunctions. The sideways crossing is a mate of the upward crossing, and the
commutation matrix changes by isomorphisms on its raising–lowering and
lowering–raising summands and by identities on the other summands.

The inversion conditions are those of Brundan, *On the definition of Kac–Moody 2-category*,
arXiv:1501.00350, Definition 1.1.
-/

public section

universe u v w uI uX

namespace TauCeti.TwoKacMoody.Family

open CategoryTheory Bicategory

variable {I : Type uI} {X : Type uX} [AddCommGroup X] {A : SymmetrizableDatum I}
  {D : KacMoodyRootDatum A X} {C : Type u} [Bicategory.{w, v} C] (G : Family D C)

/-- Replace the lowering 1-morphisms, units and counits of a family by chosen right
adjunctions to its raising 1-morphisms. -/
abbrev withRightAdjoints
    (R : ∀ (i : I) ⦃x y : X⦄, x + D.root i = y → (G.obj y ⟶ G.obj x))
    (adj : ∀ (i : I) ⦃x y : X⦄ (h : x + D.root i = y), G.E i h ⊣ R i h) :
    Family D C :=
  { G with
    F := R
    unit := fun i _ _ h ↦ (adj i h).unit
    counit := fun i _ _ h ↦ (adj i h).counit }

variable {R S : ∀ (i : I) ⦃x y : X⦄, x + D.root i = y → (G.obj y ⟶ G.obj x)}
  (adj₁ : ∀ (i : I) ⦃x y : X⦄ (h : x + D.root i = y), G.E i h ⊣ R i h)
  (adj₂ : ∀ (i : I) ⦃x y : X⦄ (h : x + D.root i = y), G.E i h ⊣ S i h)

/-- With chosen right adjunctions, the sideways crossing is the bicategorical mate of the
upward crossing. -/
theorem withRightAdjoints_sideways_eq_mateEquiv
    {i j : I} {x x' y y' : X} (hi : x + D.root i = y) (hj : x + D.root j = x')
    (hj' : y + D.root j = y') (hi' : x' + D.root i = y') :
    (G.withRightAdjoints R adj₁).sideways hi hj hj' hi' =
      mateEquiv (adj₁ i hi) (adj₁ i hi') (G.crossing hj hi' hi hj') := by
  rw [sideways_def, Bicategory.mateEquiv_apply, Adjunction.homEquiv₂_apply,
    Adjunction.homEquiv₁_apply]
  simp only [Category.assoc]

/-- The sideways crossings for two choices of right adjunction are related by whiskering the
canonical comparison isomorphisms. -/
theorem withRightAdjoints_sideways_naturality
    {i j : I} {x x' y y' : X} (hi : x + D.root i = y) (hj : x + D.root j = x')
    (hj' : y + D.root j = y') (hi' : x' + D.root i = y') :
    (Bicategory.conjugateIsoEquiv (adj₁ i hi) (adj₂ i hi) (Iso.refl _)).hom ▷ G.E j hj ≫
        (G.withRightAdjoints S adj₂).sideways hi hj hj' hi' =
      (G.withRightAdjoints R adj₁).sideways hi hj hj' hi' ≫
        G.E j hj' ◁
          (Bicategory.conjugateIsoEquiv (adj₁ i hi') (adj₂ i hi') (Iso.refl _)).hom := by
  rw [withRightAdjoints_sideways_eq_mateEquiv, withRightAdjoints_sideways_eq_mateEquiv]
  have hs := conjugateEquiv_mateEquiv_vcomp (adj₁ i hi) (adj₂ i hi) (adj₂ i hi')
    (𝟙 _) (G.crossing hj hi' hi hj')
  have ht := mateEquiv_conjugateEquiv_vcomp (adj₁ i hi) (adj₁ i hi') (adj₂ i hi')
    (G.crossing hj hi' hi hj') (𝟙 _)
  simp only [leftAdjointConjugateSquare.vcomp, leftAdjointSquareConjugate.vcomp,
    rightAdjointConjugateSquare.vcomp, rightAdjointSquareConjugate.vcomp,
    Bicategory.conjugateIsoEquiv_apply_hom, Iso.refl_hom, id_whiskerRight, whiskerLeft_id,
    Category.comp_id, Category.id_comp] at hs ht ⊢
  exact hs.symm.trans ht

/-- Invertibility of a sideways crossing is independent of the chosen right adjunctions. -/
theorem isIso_withRightAdjoints_sideways_iff
    {i j : I} {x x' y y' : X} (hi : x + D.root i = y) (hj : x + D.root j = x')
    (hj' : y + D.root j = y') (hi' : x' + D.root i = y') :
    IsIso ((G.withRightAdjoints R adj₁).sideways hi hj hj' hi') ↔
      IsIso ((G.withRightAdjoints S adj₂).sideways hi hj hj' hi') := by
  let e := Bicategory.conjugateIsoEquiv (adj₁ i hi') (adj₂ i hi') (Iso.refl _)
  rw [← isIso_comp_right_iff _ (G.E j hj' ◁ e.hom),
    ← G.withRightAdjoints_sideways_naturality adj₁ adj₂ hi hj hj' hi', isIso_comp_left_iff]

/-- Whiskering the comparison of right adjoints before a dotted counit changes it to
the dotted counit for the first adjunction. -/
theorem withRightAdjoints_dotCounit_naturality
    (i : I) {x y : X} (h : x + D.root i = y) (r : ℕ) :
    (Bicategory.conjugateIsoEquiv (adj₁ i h) (adj₂ i h) (Iso.refl _)).hom ▷ G.E i h ≫
        (G.withRightAdjoints S adj₂).dotCounit i h r =
      (G.withRightAdjoints R adj₁).dotCounit i h r := by
  have hc := (Adjunction.conjugateEquiv_eq_iff_counit
    (adj₁ i h) (adj₂ i h) (𝟙 _) (conjugateEquiv (adj₁ i h) (adj₂ i h) (𝟙 _))).mp rfl
  simpa [dotCounit_def, Bicategory.conjugateIsoEquiv, ← whisker_exchange_assoc] using
    congrArg (fun f ↦ R i h ◁ (End.of (G.dot i h) ^ r).asHom ≫ f) hc

/-- Whiskering the comparison of right adjoints after a dotted unit changes it to
the dotted unit for the second adjunction. -/
theorem withRightAdjoints_unitDot_naturality
    (i : I) {x y : X} (h : x + D.root i = y) (r : ℕ) :
    (G.withRightAdjoints R adj₁).unitDot i h r ≫
        G.E i h ◁ (Bicategory.conjugateIsoEquiv (adj₁ i h) (adj₂ i h) (Iso.refl _)).hom =
      (G.withRightAdjoints S adj₂).unitDot i h r := by
  have hu := (Adjunction.conjugateEquiv_eq_iff
    (adj₁ i h) (adj₂ i h) (𝟙 _) (conjugateEquiv (adj₁ i h) (adj₂ i h) (𝟙 _))).mp rfl
  simpa [unitDot_def, Bicategory.conjugateIsoEquiv, Category.assoc, whisker_exchange] using
    congrArg (fun f ↦ f ≫ (End.of (G.dot i h) ^ r).asHom ▷ S i h) hu.symm

variable [∀ a b : C, Preadditive (a ⟶ b)]

/-- Invertibility of the commutation matrix at any weight is independent of the chosen
right adjunctions, including when one or both families of identity summands are empty. -/
theorem isIso_withRightAdjoints_rho_iff
    (i : I) {x y z : X} (h : x + D.root i = y) (h' : y + D.root i = z) :
    IsIso ((G.withRightAdjoints R adj₁).rho i h h') ↔
      IsIso ((G.withRightAdjoints S adj₂).rho i h h') := by
  let G₁ := G.withRightAdjoints R adj₁
  let G₂ := G.withRightAdjoints S adj₂
  let source : G₁.rhoSource i h ≅ G₂.rhoSource i h :=
    Mat_.isoOfEquiv (Equiv.refl _) fun
      | .inl _ => Bicategory.conjugateIsoEquiv (adj₁ i h) (adj₂ i h) (Iso.refl _) ▷ᵢ G.E i h
      | .inr _ => Iso.refl _
  let target : G₁.rhoTarget i h' ≅ G₂.rhoTarget i h' :=
    Mat_.isoOfEquiv (Equiv.refl _) fun
      | .inl _ => G.E i h' ◁ᵢ
          Bicategory.conjugateIsoEquiv (adj₁ i h') (adj₂ i h') (Iso.refl _)
      | .inr _ => Iso.refl _
  have comm : G₁.rho i h h' = source.hom ≫ G₂.rho i h h' ≫ target.inv := by
    funext a b
    -- The comparison matrices are diagonal, so each entry uses only its row and column.
    dsimp only [source, target]
    rw [Mat_.isoOfEquiv_hom_comp_apply, Mat_.comp_isoOfEquiv_inv_apply]
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        simp only [G₁, G₂, Equiv.refl_apply, rho_inl_inl, Sum.elim_inl, whiskerRightIso_hom]
        rw [← Category.assoc, Iso.eq_comp_inv, whiskerLeftIso_hom]
        exact (G.withRightAdjoints_sideways_naturality adj₁ adj₂ h h h' h').symm
      | inr r =>
        simpa only [G₁, G₂, Equiv.refl_apply, rho_inl_inr, Sum.elim_inl, Sum.elim_inr,
          whiskerRightIso_hom, Iso.refl_inv, Category.comp_id]
          using (G.withRightAdjoints_dotCounit_naturality adj₁ adj₂ i h r).symm
    | inr r =>
      cases b with
      | inl b =>
        simp only [G₁, G₂, Equiv.refl_apply, rho_inr_inl, Sum.elim_inl, Sum.elim_inr,
          Iso.refl_hom, Category.id_comp]
        rw [Iso.eq_comp_inv, whiskerLeftIso_hom]
        exact G.withRightAdjoints_unitDot_naturality adj₁ adj₂ i h' r
      | inr s =>
        have hr := r.isLt
        have hs := s.isLt
        omega
  rw [comm, isIso_comp_left_iff, isIso_comp_right_iff]

end TauCeti.TwoKacMoody.Family
