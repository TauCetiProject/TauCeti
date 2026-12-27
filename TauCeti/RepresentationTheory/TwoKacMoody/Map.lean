/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Linear.Functor
public import TauCeti.RepresentationTheory.TwoKacMoody.Family
import TauCeti.CategoryTheory.Linear.Conj

/-!
# Images of Kac–Moody families under pseudofunctors

A pseudofunctor `Φ : C ⥤ᵖ C'` sends a Kac–Moody family `G` in `C` to one in `C'`, whose crossings,
units and counits are the images of those of `G` composed with the comparison isomorphisms of `Φ`.
This file shows that every construction with Kac–Moody families which enters the definition of the
Kac–Moody `2`-category commutes with this operation, up to the comparison isomorphisms. It follows
that the relations hold in the image as soon as `Φ` identifies their two sides, and that a linear
pseudofunctor sends actions of the Kac–Moody `2`-category to actions. In particular the images of
the generators under a linear pseudofunctor out of the Kac–Moody `2`-category form an action.

## Main definitions

* `TauCeti.TwoKacMoody.Family.map`: the image of a Kac–Moody family under a pseudofunctor.

## Main results

* `TauCeti.TwoKacMoody.Family.map_map`: compatibility with composition of pseudofunctors.
* `TauCeti.TwoKacMoody.Family.map_satisfies_iff`: the image of `G` satisfies the relations exactly
  when `Φ` identifies the two sides of each relation of `G`.
* `TauCeti.TwoKacMoody.Family.isIso_sideways_map_iff`,
  `TauCeti.TwoKacMoody.Family.isIso_rho_map_iff`: the same for the invertibility of the sideways
  crossings and of the matrices `ρ`.
* `TauCeti.TwoKacMoody.Family.IsAction.map`: linear pseudofunctors preserve actions.

## References

* Raphaël Rouquier, *2-Kac–Moody algebras*, arXiv:0812.5023, §4.1.
* Jonathan Brundan, *On the definition of Kac–Moody 2-category*, arXiv:1501.00350, §1.
-/

public section

universe w w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃ u uX

namespace TauCeti.TwoKacMoody.Family

open CategoryTheory Bicategory

variable {I : Type u} {X : Type uX} [AddCommGroup X] {A : SymmetrizableDatum I}
  {D : KacMoodyRootDatum A X} {C : Type u₁} [Bicategory.{w₁, v₁} C] (G : Family D C)

variable {C' : Type u₂} [Bicategory.{w₂, v₂} C']

/-- The image of a Kac–Moody family under a pseudofunctor. The images of the crossings, units and
counits are composed with the comparison isomorphisms of the pseudofunctor. -/
@[expose, simps]
def map (Φ : C ⥤ᵖ C') : Family D C' where
  obj x := Φ.obj (G.obj x)
  E i _ _ h := Φ.map (G.E i h)
  F i _ _ h := Φ.map (G.F i h)
  dot i _ _ h := Φ.map₂ (G.dot i h)
  crossing hj hi hi' hj' :=
    (Φ.mapComp _ _).inv ≫ Φ.map₂ (G.crossing hj hi hi' hj') ≫ (Φ.mapComp _ _).hom
  unit i _ _ h := (Φ.mapId _).inv ≫ Φ.map₂ (G.unit i h) ≫ (Φ.mapComp _ _).hom
  counit i _ _ h := (Φ.mapComp _ _).inv ≫ Φ.map₂ (G.counit i h) ≫ (Φ.mapId _).hom

/-! The next lemmas compute images of composites of whiskered `2`-morphisms, for arbitrary
`1`-morphisms. -/

section Coherence

variable (Φ : C ⥤ᵖ C') {a b c d e : C}

/-- The comparison isomorphism for a composite of three `1`-morphisms. -/
private abbrev mapComp₃ (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    Φ.map ((f ≫ g) ≫ h) ≅ (Φ.map f ≫ Φ.map g) ≫ Φ.map h :=
  Φ.mapComp (f ≫ g) h ≪≫ whiskerRightIso (Φ.mapComp f g) (Φ.map h)

private theorem conj_eq_conj_iff {f f' : a ⟶ b} {g g' : a ⟶ b} (i : f ≅ f') (j : g ≅ g')
    {η θ : f ⟶ g} : i.inv ≫ η ≫ j.hom = i.inv ≫ θ ≫ j.hom ↔ η = θ := by
  simp

section Comp

variable {C'' : Type u₃} [Bicategory.{w₃, v₃} C''] (Ψ : C' ⥤ᵖ C'')

/-! The comparison isomorphisms of `Φ.comp Ψ` unfold to the images under `Ψ` of those of `Φ`,
followed by those of `Ψ`; this is the final `rfl` in the next three proofs. -/

private theorem map_crossing_aux {f : a ⟶ b} {g : b ⟶ c} {f' : a ⟶ d} {g' : d ⟶ c}
    (τ : f ≫ g ⟶ f' ≫ g') :
    (Ψ.mapComp _ _).inv ≫ Ψ.map₂ ((Φ.mapComp _ _).inv ≫ Φ.map₂ τ ≫ (Φ.mapComp _ _).hom) ≫
        (Ψ.mapComp _ _).hom =
      ((Φ.comp Ψ).mapComp _ _).inv ≫ (Φ.comp Ψ).map₂ τ ≫ ((Φ.comp Ψ).mapComp _ _).hom := by
  refine Eq.trans (b := (((Ψ.mapComp _ _).inv ≫ Ψ.map₂ (Φ.mapComp _ _).inv) ≫
    Ψ.map₂ (Φ.map₂ τ) ≫ Ψ.map₂ (Φ.mapComp _ _).hom ≫ (Ψ.mapComp _ _).hom)) ?_ rfl
  simp

private theorem map_unit_aux {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ⟶ f ≫ g) :
    (Ψ.mapId _).inv ≫ Ψ.map₂ ((Φ.mapId _).inv ≫ Φ.map₂ η ≫ (Φ.mapComp _ _).hom) ≫
        (Ψ.mapComp _ _).hom =
      ((Φ.comp Ψ).mapId _).inv ≫ (Φ.comp Ψ).map₂ η ≫ ((Φ.comp Ψ).mapComp _ _).hom := by
  refine Eq.trans (b := (((Ψ.mapId _).inv ≫ Ψ.map₂ (Φ.mapId _).inv) ≫
    Ψ.map₂ (Φ.map₂ η) ≫ Ψ.map₂ (Φ.mapComp _ _).hom ≫ (Ψ.mapComp _ _).hom)) ?_ rfl
  simp

private theorem map_counit_aux {f : a ⟶ b} {g : b ⟶ a} (ε : g ≫ f ⟶ 𝟙 b) :
    (Ψ.mapComp _ _).inv ≫ Ψ.map₂ ((Φ.mapComp _ _).inv ≫ Φ.map₂ ε ≫ (Φ.mapId _).hom) ≫
        (Ψ.mapId _).hom =
      ((Φ.comp Ψ).mapComp _ _).inv ≫ (Φ.comp Ψ).map₂ ε ≫ ((Φ.comp Ψ).mapId _).hom := by
  refine Eq.trans (b := (((Ψ.mapComp _ _).inv ≫ Ψ.map₂ (Φ.mapComp _ _).inv) ≫
    Ψ.map₂ (Φ.map₂ ε) ≫ Ψ.map₂ (Φ.mapId _).hom ≫ (Ψ.mapId _).hom)) ?_ rfl
  simp

end Comp

private theorem isIso_conj_iff {f f' : a ⟶ b} {g g' : a ⟶ b} (i : f ≅ f') (j : g ≅ g')
    (η : f ⟶ g) : IsIso (i.inv ≫ η ≫ j.hom) ↔ IsIso η := by
  rw [isIso_comp_left_iff, isIso_comp_right_iff]

private theorem map_sideways_aux {f : a ⟶ b} {f' : b ⟶ a} {g : a ⟶ c} {g' : b ⟶ d} {h : c ⟶ d}
    {h' : d ⟶ c} (η : 𝟙 c ⟶ h ≫ h') (τ : g ≫ h ⟶ f ≫ g') (ε : f' ≫ f ⟶ 𝟙 b) :
    Φ.map f' ◁ ((ρ_ _).inv ≫ Φ.map g ◁ ((Φ.mapId _).inv ≫ Φ.map₂ η ≫ (Φ.mapComp _ _).hom) ≫
      (α_ _ _ _).inv ≫ ((Φ.mapComp _ _).inv ≫ Φ.map₂ τ ≫ (Φ.mapComp _ _).hom) ▷ Φ.map h' ≫
        (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
          ((Φ.mapComp _ _).inv ≫ Φ.map₂ ε ≫ (Φ.mapId _).hom) ▷ (Φ.map g' ≫ Φ.map h') ≫
            (λ_ _).hom =
      (Φ.mapComp _ _).inv ≫ Φ.map₂ (f' ◁ ((ρ_ _).inv ≫ g ◁ η ≫ (α_ _ _ _).inv ≫ τ ▷ h' ≫
        (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ ε ▷ (g' ≫ h') ≫ (λ_ _).hom) ≫
          (Φ.mapComp _ _).hom := by
  have h₁ : (Φ.mapComp f' g).inv ≫ (ρ_ _).inv ≫ Φ.map (f' ≫ g) ◁ (Φ.mapId c).inv ≫
      (Φ.mapComp f' g).hom ▷ Φ.map (𝟙 c) = (ρ_ _).inv ≫ (Φ.map f' ≫ Φ.map g) ◁ (Φ.mapId c).inv := by
    rw [whisker_exchange]
    simp
  have h₂ : Φ.map (𝟙 b) ◁ (Φ.mapComp g' h').inv ≫ (Φ.mapId b).hom ▷ Φ.map (g' ≫ h') ≫
      (λ_ _).hom ≫ (Φ.mapComp g' h').hom =
        (Φ.mapId b).hom ▷ (Φ.map g' ≫ Φ.map h') ≫ (λ_ _).hom := by
    rw [whisker_exchange_assoc]
    simp
  simp [Φ.map₂_iso_inv, h₂, reassoc_of% h₁]

private theorem map_whiskerLeft_aux (f : a ⟶ b) {g : b ⟶ c} {h : c ⟶ d} {g' : b ⟶ e} {h' : e ⟶ d}
    (τ : g ≫ h ⟶ g' ≫ h') :
    (α_ _ _ _).hom ≫ Φ.map f ◁ ((Φ.mapComp _ _).inv ≫ Φ.map₂ τ ≫ (Φ.mapComp _ _).hom) ≫
        (α_ _ _ _).inv =
      (mapComp₃ Φ f g h).inv ≫ Φ.map₂ ((α_ _ _ _).hom ≫ f ◁ τ ≫ (α_ _ _ _).inv) ≫
        (mapComp₃ Φ f g' h').hom := by
  simp [Φ.map₂_iso_inv]

private theorem map_whiskerRight_aux {f : a ⟶ b} {g : b ⟶ c} {f' : a ⟶ e} {g' : e ⟶ c}
    (τ : f ≫ g ⟶ f' ≫ g') (h : c ⟶ d) :
    ((Φ.mapComp _ _).inv ≫ Φ.map₂ τ ≫ (Φ.mapComp _ _).hom) ▷ Φ.map h =
      (mapComp₃ Φ f g h).inv ≫ Φ.map₂ (τ ▷ h) ≫ (mapComp₃ Φ f' g' h).hom := by
  simp

private theorem map_leftZigzag_aux {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    leftZigzag ((Φ.mapId _).inv ≫ Φ.map₂ η ≫ (Φ.mapComp _ _).hom)
        ((Φ.mapComp _ _).inv ≫ Φ.map₂ ε ≫ (Φ.mapId _).hom) = (λ_ _).hom ≫ (ρ_ _).inv ↔
      Φ.map₂ (leftZigzag η ε) = Φ.map₂ ((λ_ _).hom ≫ (ρ_ _).inv) := by
  rw [← conj_eq_conj_iff (Φ.mapComp (𝟙 a) f ≪≫ whiskerRightIso (Φ.mapId a) (Φ.map f))
    (Φ.mapComp f (𝟙 b) ≪≫ whiskerLeftIso (Φ.map f) (Φ.mapId b))]
  apply Eq.congr <;> simp [bicategoricalComp, Φ.map₂_iso_inv]

private theorem map_rightZigzag_aux {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ⟶ f ≫ g)
    (ε : g ≫ f ⟶ 𝟙 b) :
    rightZigzag ((Φ.mapId _).inv ≫ Φ.map₂ η ≫ (Φ.mapComp _ _).hom)
        ((Φ.mapComp _ _).inv ≫ Φ.map₂ ε ≫ (Φ.mapId _).hom) = (ρ_ _).hom ≫ (λ_ _).inv ↔
      Φ.map₂ (rightZigzag η ε) = Φ.map₂ ((ρ_ _).hom ≫ (λ_ _).inv) := by
  rw [← conj_eq_conj_iff (Φ.mapComp g (𝟙 a) ≪≫ whiskerLeftIso (Φ.map g) (Φ.mapId a))
    (Φ.mapComp (𝟙 b) g ≪≫ whiskerRightIso (Φ.mapId b) (Φ.map g))]
  apply Eq.congr <;> simp [bicategoricalComp, Φ.map₂_iso_inv]

private theorem asHom_pow_map₂ {f : a ⟶ b} (η : f ⟶ f) (r : ℕ) :
    (End.of (Φ.map₂ η) ^ r).asHom = Φ.map₂ (End.of η ^ r).asHom :=
  congrArg End.asHom (map_pow ((Φ.mapFunctor a b).mapEnd f) (End.of η) r).symm

private theorem map_dotCounit_aux {f : a ⟶ b} {g : b ⟶ a} (δ : f ⟶ f) (ε : g ≫ f ⟶ 𝟙 b) (r : ℕ) :
    Φ.map g ◁ (End.of (Φ.map₂ δ) ^ r).asHom ≫ (Φ.mapComp _ _).inv ≫ Φ.map₂ ε ≫ (Φ.mapId _).hom =
      (Φ.mapComp _ _).inv ≫ Φ.map₂ (g ◁ (End.of δ ^ r).asHom ≫ ε) ≫ (Φ.mapId _).hom := by
  simp [asHom_pow_map₂]

private theorem map_unitDot_aux {f : a ⟶ b} {g : b ⟶ a} (δ : f ⟶ f) (η : 𝟙 a ⟶ f ≫ g) (r : ℕ) :
    ((Φ.mapId _).inv ≫ Φ.map₂ η ≫ (Φ.mapComp _ _).hom) ≫ (End.of (Φ.map₂ δ) ^ r).asHom ▷ Φ.map g =
      (Φ.mapId _).inv ≫ Φ.map₂ (η ≫ (End.of δ ^ r).asHom ▷ g) ≫ (Φ.mapComp _ _).hom := by
  simp [asHom_pow_map₂]

section Linear

variable {k : Type w} [CommRing k] [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]
  [∀ a b : C', Preadditive (a ⟶ b)] [∀ a b : C', Linear k (a ⟶ b)]
  [Φ.toPrelaxFunctor.LocallyLinear k]

/-- Ordered evaluation of a polynomial at endomorphisms commutes with a linear pseudofunctor,
followed by conjugation by an isomorphism. -/
private theorem asHom_orderedProdEval_conj {m : ℕ} {f : a ⟶ b} {f' : Φ.obj a ⟶ Φ.obj b}
    (i : Φ.map f ≅ f') (x : Fin m → End f) (x' : Fin m → End f')
    (hx : ∀ r, (x' r).asHom = i.inv ≫ Φ.map₂ (x r).asHom ≫ i.hom) (p : MvPolynomial (Fin m) k) :
    (orderedProdEval x' p).asHom = i.inv ≫ Φ.map₂ (orderedProdEval x p).asHom ≫ i.hom := by
  let ψ : End f →ₐ[k] End f' :=
    (i.conjAlgEquiv k).toAlgHom.comp ((Φ.mapFunctor a b).mapEndAlgHom k f)
  have hψ (y : End f) : (ψ y).asHom = i.inv ≫ Φ.map₂ y.asHom ≫ i.hom :=
    (congrArg End.asHom (i.conjAlgEquiv_apply _)).trans <| (i.conj_apply_asHom _).trans <|
      congrArg (i.inv ≫ · ≫ i.hom) ((Φ.mapFunctor a b).mapEndAlgHom_asHom k f y)
  have : x' = ψ ∘ x := funext fun r ↦ End.ext ((hx r).trans (hψ (x r)).symm)
  rw [this, ← ψ.map_orderedProdEval, hψ]

private theorem map_evalDots₂_aux {f : a ⟶ b} {g : b ⟶ c} (γ : f ⟶ f) (δ : g ⟶ g)
    (p : MvPolynomial (Fin 2) k) :
    (orderedProdEval ![End.of (Φ.map f ◁ Φ.map₂ δ), End.of (Φ.map₂ γ ▷ Φ.map g)] p).asHom =
      (Φ.mapComp f g).inv ≫ Φ.map₂ (orderedProdEval ![End.of (f ◁ δ), End.of (γ ▷ g)] p).asHom ≫
        (Φ.mapComp f g).hom :=
  asHom_orderedProdEval_conj Φ (Φ.mapComp f g) _ _ (fun r ↦ by fin_cases r <;> simp) p

private theorem map_evalDots₃_aux {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} (β : f ⟶ f) (γ : g ⟶ g)
    (δ : h ⟶ h) (p : MvPolynomial (Fin 3) k) :
    (orderedProdEval ![End.of ((Φ.map f ≫ Φ.map g) ◁ Φ.map₂ δ),
        End.of ((Φ.map₂ β ▷ Φ.map g) ▷ Φ.map h),
        End.of ((Φ.map f ◁ Φ.map₂ γ) ▷ Φ.map h)] p).asHom =
      (mapComp₃ Φ f g h).inv ≫ Φ.map₂ (orderedProdEval ![End.of ((f ≫ g) ◁ δ),
        End.of ((β ▷ g) ▷ h), End.of ((f ◁ γ) ▷ h)] p).asHom ≫ (mapComp₃ Φ f g h).hom :=
  asHom_orderedProdEval_conj Φ (mapComp₃ Φ f g h) _ _ (fun r ↦ by
    fin_cases r
    · simp [Φ.map₂_whisker_left (f ≫ g), whisker_exchange, -comp_whiskerLeft]
    · simp
    · simp [Φ.map₂_whisker_right (f ◁ γ), -whisker_assoc]) p

/-- The crossing of the two left strands, as a function of the crossing. -/
private abbrev left₃ {B : Type*} [Bicategory B] {a b c d e : B} (f : a ⟶ b) {g : b ⟶ c} {h : c ⟶ d}
    {g' : b ⟶ e} {h' : e ⟶ d} (τ : g ≫ h ⟶ g' ≫ h') : (f ≫ g) ≫ h ⟶ (f ≫ g') ≫ h' :=
  (α_ _ _ _).hom ≫ f ◁ τ ≫ (α_ _ _ _).inv

/-- The image of a crossing, as a function of the crossing. -/
private abbrev mapCross {f : a ⟶ b} {g : b ⟶ c} {f' : a ⟶ e} {g' : e ⟶ c} (τ : f ≫ g ⟶ f' ≫ g') :
    Φ.map f ≫ Φ.map g ⟶ Φ.map f' ≫ Φ.map g' :=
  (Φ.mapComp _ _).inv ≫ Φ.map₂ τ ≫ (Φ.mapComp _ _).hom

omit [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C', Preadditive (a ⟶ b)] in
private theorem dot_crossing_aux {f : a ⟶ b} {g : b ⟶ c} {g' : a ⟶ e} {f' : e ⟶ c}
    (δ : g ⟶ g) (δ' : g' ⟶ g') (τ : f ≫ g ⟶ g' ≫ f') :
    Φ.map f ◁ Φ.map₂ δ ≫ mapCross Φ τ = mapCross Φ τ ≫ Φ.map₂ δ' ▷ Φ.map f' ↔
      Φ.map₂ (f ◁ δ ≫ τ) = Φ.map₂ (τ ≫ δ' ▷ f') := by
  rw [← conj_eq_conj_iff (Φ.mapComp f g) (Φ.mapComp g' f')]
  apply Eq.congr <;> simp

private theorem dot_crossing_self_aux [Φ.toPrelaxFunctor.LocallyAdditive] {f : a ⟶ b} {g : b ⟶ c}
    (δ : g ⟶ g) (δ' : f ⟶ f) (τ : f ≫ g ⟶ f ≫ g) :
    Φ.map f ◁ Φ.map₂ δ ≫ mapCross Φ τ = mapCross Φ τ ≫ Φ.map₂ δ' ▷ Φ.map g + 𝟙 _ ↔
      Φ.map₂ (f ◁ δ ≫ τ) = Φ.map₂ (τ ≫ δ' ▷ g + 𝟙 _) := by
  rw [← conj_eq_conj_iff (Φ.mapComp f g) (Φ.mapComp f g)]
  apply Eq.congr <;> simp

omit [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C', Preadditive (a ⟶ b)] in
private theorem crossing_dot_aux {f : a ⟶ b} {g : b ⟶ c} {g' : a ⟶ e} {f' : e ⟶ c}
    (δ : f ⟶ f) (δ' : f' ⟶ f') (τ : f ≫ g ⟶ g' ≫ f') :
    mapCross Φ τ ≫ Φ.map g' ◁ Φ.map₂ δ' = Φ.map₂ δ ▷ Φ.map g ≫ mapCross Φ τ ↔
      Φ.map₂ (τ ≫ g' ◁ δ') = Φ.map₂ (δ ▷ g ≫ τ) := by
  rw [← conj_eq_conj_iff (Φ.mapComp f g) (Φ.mapComp g' f')]
  apply Eq.congr <;> simp

private theorem crossing_dot_self_aux [Φ.toPrelaxFunctor.LocallyAdditive] {f : a ⟶ b} {g : b ⟶ c}
    (δ : f ⟶ f) (δ' : g ⟶ g) (τ : f ≫ g ⟶ f ≫ g) :
    mapCross Φ τ ≫ Φ.map f ◁ Φ.map₂ δ' = Φ.map₂ δ ▷ Φ.map g ≫ mapCross Φ τ + 𝟙 _ ↔
      Φ.map₂ (τ ≫ f ◁ δ') = Φ.map₂ (δ ▷ g ≫ τ + 𝟙 _) := by
  rw [← conj_eq_conj_iff (Φ.mapComp f g) (Φ.mapComp f g)]
  apply Eq.congr <;> simp

private theorem crossing_crossing_aux {f : a ⟶ b} {g : b ⟶ c} {g' : a ⟶ e} {f' : e ⟶ c}
    (τ : f ≫ g ⟶ g' ≫ f') (τ' : g' ≫ f' ⟶ f ≫ g) (γ : f ⟶ f) (δ : g ⟶ g)
    (p : MvPolynomial (Fin 2) k) :
    mapCross Φ τ ≫ mapCross Φ τ' =
        (orderedProdEval ![End.of (Φ.map f ◁ Φ.map₂ δ), End.of (Φ.map₂ γ ▷ Φ.map g)] p).asHom ↔
      Φ.map₂ (τ ≫ τ') = Φ.map₂ (orderedProdEval ![End.of (f ◁ δ), End.of (γ ▷ g)] p).asHom := by
  have h : mapCross Φ τ ≫ mapCross Φ τ' =
      (Φ.mapComp f g).inv ≫ Φ.map₂ (τ ≫ τ') ≫ (Φ.mapComp f g).hom := by simp
  rw [h, map_evalDots₂_aux, conj_eq_conj_iff]

section Braid

variable {c' g m n : C} {p₁ : a ⟶ b} {p₂ : b ⟶ c} {p₃ : c ⟶ d} {q₂ : b ⟶ c'} {q₃ : c' ⟶ d}
  {r₁ : a ⟶ g} {r₂ : g ⟶ c'} {s₂ : g ⟶ n} {s₃ : n ⟶ d} {t₁ : a ⟶ m} {t₂ : m ⟶ c} {u₂ : m ⟶ n}

omit [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C', Preadditive (a ⟶ b)] in
private theorem map_braid_left_aux (τ₁ : p₂ ≫ p₃ ⟶ q₂ ≫ q₃) (τ₂ : p₁ ≫ q₂ ⟶ r₁ ≫ r₂)
    (τ₃ : r₂ ≫ q₃ ⟶ s₂ ≫ s₃) :
    left₃ (Φ.map p₁) (mapCross Φ τ₁) ≫ mapCross Φ τ₂ ▷ Φ.map q₃ ≫
        left₃ (Φ.map r₁) (mapCross Φ τ₃) =
      (mapComp₃ Φ _ _ _).inv ≫ Φ.map₂ (left₃ p₁ τ₁ ≫ τ₂ ▷ q₃ ≫ left₃ r₁ τ₃) ≫
        (mapComp₃ Φ _ _ _).hom := by
  simp only [left₃, mapCross, map_whiskerLeft_aux, map_whiskerRight_aux, Category.assoc,
    Iso.hom_inv_id_assoc, Φ.map₂_comp]

omit [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C', Preadditive (a ⟶ b)] in
private theorem map_braid_right_aux (τ₁ : p₁ ≫ p₂ ⟶ t₁ ≫ t₂) (τ₂ : t₂ ≫ p₃ ⟶ u₂ ≫ s₃)
    (τ₃ : t₁ ≫ u₂ ⟶ r₁ ≫ s₂) :
    mapCross Φ τ₁ ▷ Φ.map p₃ ≫ left₃ (Φ.map t₁) (mapCross Φ τ₂) ≫ mapCross Φ τ₃ ▷ Φ.map s₃ =
      (mapComp₃ Φ _ _ _).inv ≫ Φ.map₂ (τ₁ ▷ p₃ ≫ left₃ t₁ τ₂ ≫ τ₃ ▷ s₃) ≫
        (mapComp₃ Φ _ _ _).hom := by
  simp only [left₃, mapCross, map_whiskerLeft_aux, map_whiskerRight_aux, Category.assoc,
    Iso.hom_inv_id_assoc, Φ.map₂_comp]

omit [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C', Preadditive (a ⟶ b)] in
private theorem braid_aux (τ₁ : p₂ ≫ p₃ ⟶ q₂ ≫ q₃) (τ₂ : p₁ ≫ q₂ ⟶ r₁ ≫ r₂)
    (τ₃ : r₂ ≫ q₃ ⟶ s₂ ≫ s₃) (τ₁' : p₁ ≫ p₂ ⟶ t₁ ≫ t₂) (τ₂' : t₂ ≫ p₃ ⟶ u₂ ≫ s₃)
    (τ₃' : t₁ ≫ u₂ ⟶ r₁ ≫ s₂) :
    left₃ (Φ.map p₁) (mapCross Φ τ₁) ≫ mapCross Φ τ₂ ▷ Φ.map q₃ ≫
          left₃ (Φ.map r₁) (mapCross Φ τ₃) =
        mapCross Φ τ₁' ▷ Φ.map p₃ ≫ left₃ (Φ.map t₁) (mapCross Φ τ₂') ≫
          mapCross Φ τ₃' ▷ Φ.map s₃ ↔
      Φ.map₂ (left₃ p₁ τ₁ ≫ τ₂ ▷ q₃ ≫ left₃ r₁ τ₃) =
        Φ.map₂ (τ₁' ▷ p₃ ≫ left₃ t₁ τ₂' ≫ τ₃' ▷ s₃) := by
  rw [map_braid_left_aux, map_braid_right_aux, conj_eq_conj_iff]

private theorem braid_self_aux (τ₁ : p₂ ≫ p₃ ⟶ q₂ ≫ q₃) (τ₂ : p₁ ≫ q₂ ⟶ p₁ ≫ q₂)
    (τ₃ : q₂ ≫ q₃ ⟶ p₂ ≫ p₃) (τ₁' : p₁ ≫ p₂ ⟶ t₁ ≫ t₂) (τ₂' : t₂ ≫ p₃ ⟶ t₂ ≫ p₃)
    (τ₃' : t₁ ≫ t₂ ⟶ p₁ ≫ p₂) (β : p₁ ⟶ p₁) (γ : p₂ ⟶ p₂) (δ : p₃ ⟶ p₃)
    (p : MvPolynomial (Fin 3) k) :
    left₃ (Φ.map p₁) (mapCross Φ τ₁) ≫ mapCross Φ τ₂ ▷ Φ.map q₃ ≫
          left₃ (Φ.map p₁) (mapCross Φ τ₃) =
        mapCross Φ τ₁' ▷ Φ.map p₃ ≫ left₃ (Φ.map t₁) (mapCross Φ τ₂') ≫
          mapCross Φ τ₃' ▷ Φ.map p₃ +
            (orderedProdEval ![End.of ((Φ.map p₁ ≫ Φ.map p₂) ◁ Φ.map₂ δ),
              End.of ((Φ.map₂ β ▷ Φ.map p₂) ▷ Φ.map p₃),
              End.of ((Φ.map p₁ ◁ Φ.map₂ γ) ▷ Φ.map p₃)] p).asHom ↔
      Φ.map₂ (left₃ p₁ τ₁ ≫ τ₂ ▷ q₃ ≫ left₃ p₁ τ₃) =
        Φ.map₂ (τ₁' ▷ p₃ ≫ left₃ t₁ τ₂' ≫ τ₃' ▷ p₃ +
          (orderedProdEval ![End.of ((p₁ ≫ p₂) ◁ δ), End.of ((β ▷ p₂) ▷ p₃),
            End.of ((p₁ ◁ γ) ▷ p₃)] p).asHom) := by
  have : Φ.toPrelaxFunctor.LocallyAdditive := PrelaxFunctor.LocallyLinear.toLocallyAdditive k
  rw [map_braid_left_aux, map_braid_right_aux, map_evalDots₃_aux, ← Preadditive.comp_add,
    ← Preadditive.add_comp, conj_eq_conj_iff, PrelaxFunctor.LocallyAdditive.map₂_add]

end Braid

end Linear

end Coherence

variable (Φ : C ⥤ᵖ C')

/-- The image of a family under a composite of pseudofunctors is the image of its image. -/
@[simp]
theorem map_map {C'' : Type u₃} [Bicategory.{w₃, v₃} C''] (Ψ : C' ⥤ᵖ C'') :
    (G.map Φ).map Ψ = G.map (Φ.comp Ψ) := by
  refine Family.ext rfl HEq.rfl HEq.rfl HEq.rfl (heq_of_eq ?_) (heq_of_eq ?_) (heq_of_eq ?_)
  · funext i j x y y' z hj hi hi' hj'
    exact map_crossing_aux Φ Ψ _
  · funext i x y h
    exact map_unit_aux Φ Ψ _
  · funext i x y h
    exact map_counit_aux Φ Ψ _

/-- The sideways crossing of the image of a family is the image of the sideways crossing, up to the
comparison isomorphisms. -/
theorem map_sideways {i j : I} {x x' y y' : X} (hi : x + D.root i = y) (hj : x + D.root j = x')
    (hj' : y + D.root j = y') (hi' : x' + D.root i = y') :
    (G.map Φ).sideways hi hj hj' hi' =
      (Φ.mapComp _ _).inv ≫ Φ.map₂ (G.sideways hi hj hj' hi') ≫ (Φ.mapComp _ _).hom :=
  map_sideways_aux Φ (G.unit i hi') (G.crossing hj hi' hi hj') (G.counit i hi)

/-- A sideways crossing of the image of a family is invertible exactly when the image of the
sideways crossing is. -/
theorem isIso_sideways_map_iff {i j : I} {x x' y y' : X} (hi : x + D.root i = y)
    (hj : x + D.root j = x') (hj' : y + D.root j = y') (hi' : x' + D.root i = y') :
    IsIso ((G.map Φ).sideways hi hj hj' hi') ↔ IsIso (Φ.map₂ (G.sideways hi hj hj' hi')) := by
  rw [map_sideways]
  exact isIso_conj_iff (Φ.mapComp _ _) (Φ.mapComp _ _) _

/-- The dotted counits of the image of a family are the images of the dotted counits, up to the
comparison isomorphisms. -/
theorem map_dotCounit (i : I) {x y : X} (h : x + D.root i = y) (r : ℕ) :
    (G.map Φ).dotCounit i h r =
      (Φ.mapComp _ _).inv ≫ Φ.map₂ (G.dotCounit i h r) ≫ (Φ.mapId _).hom :=
  map_dotCounit_aux Φ (G.dot i h) (G.counit i h) r

/-- The dotted units of the image of a family are the images of the dotted units, up to the
comparison isomorphisms. -/
theorem map_unitDot (i : I) {x y : X} (h : x + D.root i = y) (r : ℕ) :
    (G.map Φ).unitDot i h r =
      (Φ.mapId _).inv ≫ Φ.map₂ (G.unitDot i h r) ≫ (Φ.mapComp _ _).hom :=
  map_unitDot_aux Φ (G.dot i h) (G.unit i h) r

section Satisfies

variable {k : Type w} [CommRing k] {P : KLR.Parameters A k}
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]
  [∀ a b : C', Preadditive (a ⟶ b)] [∀ a b : C', Linear k (a ⟶ b)]
  [Φ.toPrelaxFunctor.LocallyLinear k]

/-- The image of a family under a linear pseudofunctor `Φ` satisfies the quiver Hecke and adjunction
relations exactly when `Φ` identifies the two sides of each of these relations for the family. -/
theorem map_satisfies_iff : (G.map Φ).Satisfies P ↔
    ∀ ⦃a b : C⦄ ⦃f g : a ⟶ b⦄ ⦃η θ : f ⟶ g⦄, G.Rel P η θ → Φ.map₂ η = Φ.map₂ θ := by
  have : Φ.toPrelaxFunctor.LocallyAdditive := PrelaxFunctor.LocallyLinear.toLocallyAdditive k
  refine ⟨fun h _ _ _ _ _ _ hr ↦ ?_, fun h ↦ (satisfies_iff _ _).2 fun _ _ _ _ _ _ hr ↦ ?_⟩
  · cases hr with
    | dot_crossing_of_ne hij hj hi hi' hj' =>
      exact (dot_crossing_aux Φ ..).1 (h.eq_of_rel (.dot_crossing_of_ne hij hj hi hi' hj'))
    | dot_crossing_self i h₁ h₂ =>
      exact (dot_crossing_self_aux Φ ..).1 (h.eq_of_rel (.dot_crossing_self i h₁ h₂))
    | crossing_dot_of_ne hij hj hi hi' hj' =>
      exact (crossing_dot_aux Φ ..).1 (h.eq_of_rel (.crossing_dot_of_ne hij hj hi hi' hj'))
    | crossing_dot_self i h₁ h₂ =>
      exact (crossing_dot_self_aux Φ ..).1 (h.eq_of_rel (.crossing_dot_self i h₁ h₂))
    | crossing_crossing hj hi hi' hj' =>
      exact (crossing_crossing_aux Φ ..).1 (h.eq_of_rel (.crossing_crossing hj hi hi' hj'))
    | braid_of_ne hil hl hj hi hlj hjl hli hil' hji hij hjli hilj hijl =>
      exact (braid_aux Φ ..).1 (h.eq_of_rel
        (.braid_of_ne hil hl hj hi hlj hjl hli hil' hji hij hjli hilj hijl))
    | braid_self i j hi hj hii hij hji hiij hiji =>
      exact (braid_self_aux Φ ..).1 (h.eq_of_rel (.braid_self i j hi hj hii hij hji hiij hiji))
    | left_triangle i h₁ =>
      exact (map_leftZigzag_aux Φ ..).1 (h.eq_of_rel (.left_triangle i h₁))
    | right_triangle i h₁ =>
      exact (map_rightZigzag_aux Φ ..).1 (h.eq_of_rel (.right_triangle i h₁))
  · cases hr with
    | dot_crossing_of_ne hij hj hi hi' hj' =>
      exact (dot_crossing_aux Φ ..).2 (h (.dot_crossing_of_ne hij hj hi hi' hj'))
    | dot_crossing_self i h₁ h₂ =>
      exact (dot_crossing_self_aux Φ ..).2 (h (.dot_crossing_self i h₁ h₂))
    | crossing_dot_of_ne hij hj hi hi' hj' =>
      exact (crossing_dot_aux Φ ..).2 (h (.crossing_dot_of_ne hij hj hi hi' hj'))
    | crossing_dot_self i h₁ h₂ =>
      exact (crossing_dot_self_aux Φ ..).2 (h (.crossing_dot_self i h₁ h₂))
    | crossing_crossing hj hi hi' hj' =>
      exact (crossing_crossing_aux Φ ..).2 (h (.crossing_crossing hj hi hi' hj'))
    | braid_of_ne hil hl hj hi hlj hjl hli hil' hji hij hjli hilj hijl =>
      exact (braid_aux Φ ..).2 (h
        (.braid_of_ne hil hl hj hi hlj hjl hli hil' hji hij hjli hilj hijl))
    | braid_self i j hi hj hii hij hji hiij hiji =>
      exact (braid_self_aux Φ ..).2 (h (.braid_self i j hi hj hii hij hji hiij hiji))
    | left_triangle i h₁ =>
      exact (map_leftZigzag_aux Φ ..).2 (h (.left_triangle i h₁))
    | right_triangle i h₁ =>
      exact (map_rightZigzag_aux Φ ..).2 (h (.right_triangle i h₁))

end Satisfies

section Rho

variable [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C', Preadditive (a ⟶ b)]
  [Φ.toPrelaxFunctor.LocallyAdditive]

/-- The matrix `ρ` of the image of a family is invertible exactly when the entrywise image of the
matrix `ρ` of the family is invertible. -/
theorem isIso_rho_map_iff (i : I) {x y z : X} (h : x + D.root i = y) (h' : y + D.root i = z) :
    IsIso ((G.map Φ).rho i h h') ↔
      IsIso ((Φ.mapFunctor _ _).mapMatrix.map (G.rho i h h')) := by
  refine (Mat_.isIso_iff_of_equiv
    (M := (Φ.mapFunctor _ _).mapMatrix.obj (G.rhoSource i h)) (M' := (G.map Φ).rhoSource i h)
    (N := (Φ.mapFunctor _ _).mapMatrix.obj (G.rhoTarget i h')) (N' := (G.map Φ).rhoTarget i h')
    (Equiv.refl (Unit ⊕ Fin (-D.coroot i y).toNat)) (Equiv.refl (Unit ⊕ Fin (D.coroot i y).toNat))
    (fun | Sum.inl _ => Φ.mapComp _ _ | Sum.inr _ => Φ.mapId _)
    (fun | Sum.inl _ => Φ.mapComp _ _ | Sum.inr _ => Φ.mapId _) ?_).symm
  rintro (_ | r) (_ | s)
  · exact (Iso.inv_comp_eq _).1 (G.map_sideways Φ h h h' h').symm
  · exact (Iso.inv_comp_eq _).1 (G.map_dotCounit Φ i h s).symm
  · exact (Iso.inv_comp_eq _).1 (G.map_unitDot Φ i h' r).symm
  · exact (congrArg (· ≫ _) (PrelaxFunctor.LocallyAdditive.map₂_zero Φ.toPrelaxFunctor _ _)).trans
      (Limits.zero_comp.trans Limits.comp_zero.symm)

end Rho

/-- A linear pseudofunctor carries actions of the Kac–Moody `2`-category to actions. -/
theorem IsAction.map {k : Type w} [CommRing k] {P : KLR.Parameters A k}
    [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]
    [∀ a b : C', Preadditive (a ⟶ b)] [∀ a b : C', Linear k (a ⟶ b)] {G : Family D C}
    (hG : G.IsAction P) (Φ : C ⥤ᵖ C') [Φ.toPrelaxFunctor.LocallyLinear k] :
    (G.map Φ).IsAction P where
  satisfies := (G.map_satisfies_iff Φ).2 fun _ _ _ _ _ _ h ↦
    congrArg Φ.map₂ (hG.satisfies.eq_of_rel h)
  isIso_sideways hij _ _ _ _ hi hj hj' hi' := by
    have := hG.isIso_sideways hij hi hj hj' hi'
    exact (G.isIso_sideways_map_iff Φ hi hj hj' hi').2 inferInstance
  isIso_rho i _ _ _ h h' := by
    have := hG.isIso_rho i h h'
    have : Φ.toPrelaxFunctor.LocallyAdditive := PrelaxFunctor.LocallyLinear.toLocallyAdditive k
    exact (G.isIso_rho_map_iff Φ i h h').2 inferInstance

end TauCeti.TwoKacMoody.Family
