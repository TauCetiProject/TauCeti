/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Linear.Functor
public import TauCeti.RepresentationTheory.TwoKacMoody.Family
public import TauCeti.CategoryTheory.Bicategory.Functor.Pseudofunctor
import TauCeti.CategoryTheory.Bicategory.Adjunction.Pseudofunctor
import TauCeti.CategoryTheory.Linear.Conj

/-!
# Images of Kac–Moody families under pseudofunctors

A pseudofunctor `Φ : C ⥤ᵖ C'` sends a Kac–Moody family `G` in `C` to one in `C'`, whose crossings,
units and counits are the images of those of `G` composed with the comparison isomorphisms of `Φ`.
For a locally linear pseudofunctor, the relations hold in the image exactly when it identifies
the two sides of each relation. Sideways crossings commute with any pseudofunctor up to its
comparisons, and matrices `ρ` commute with locally additive pseudofunctors up to the corresponding
isomorphisms of summands. Thus a locally linear pseudofunctor sends actions to actions.

## Main definitions

* `TauCeti.TwoKacMoody.Family.map`: the image of a Kac–Moody family under a pseudofunctor.

## Main results

* `TauCeti.TwoKacMoody.Family.map_map`: compatibility with composition of pseudofunctors.
* `TauCeti.TwoKacMoody.Family.map_satisfies_iff`: the image of `G` satisfies the relations exactly
  when the locally linear `Φ` identifies the two sides of each relation of `G`.
* `TauCeti.TwoKacMoody.Family.isIso_sideways_map_iff`,
  `TauCeti.TwoKacMoody.Family.isIso_rho_map_iff`: the same for the invertibility of the sideways
  crossings and, for locally additive `Φ`, of the matrices `ρ`.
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
    Iso.homCongr (Φ.mapComp _ _) (Φ.mapComp _ _) (Φ.map₂ (G.crossing hj hi hi' hj'))
  unit i _ _ h := Iso.homCongr (Φ.mapId _) (Φ.mapComp _ _) (Φ.map₂ (G.unit i h))
  counit i _ _ h := Iso.homCongr (Φ.mapComp _ _) (Φ.mapId _) (Φ.map₂ (G.counit i h))

/-! The next lemmas compute images of composites of whiskered `2`-morphisms, for arbitrary
`1`-morphisms. -/

section Coherence

variable (Φ : C ⥤ᵖ C') {a b c d e : C}

section Linear

variable {k : Type w} [CommSemiring k]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]
  [∀ a b : C', Preadditive (a ⟶ b)] [∀ a b : C', Linear k (a ⟶ b)]
  [Φ.toPrelaxFunctor.LocallyLinear k]

private theorem map_evalDots₂_aux {f : a ⟶ b} {g : b ⟶ c} (γ : f ⟶ f) (δ : g ⟶ g)
    (p : MvPolynomial (Fin 2) k) :
    (orderedProdEval ![End.of (Φ.map f ◁ Φ.map₂ δ), End.of (Φ.map₂ γ ▷ Φ.map g)] p).asHom =
      (Φ.mapComp f g).inv ≫ Φ.map₂ (orderedProdEval ![End.of (f ◁ δ), End.of (γ ▷ g)] p).asHom ≫
        (Φ.mapComp f g).hom :=
  (Φ.mapFunctor a c).asHom_orderedProdEval_conj k (Φ.mapComp f g) _ _ (fun r ↦ by
    dsimp only [PrelaxFunctor.mapFunctor]
    fin_cases r <;> simp) p

private theorem map_evalDots₃_aux {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} (β : f ⟶ f) (γ : g ⟶ g)
    (δ : h ⟶ h) (p : MvPolynomial (Fin 3) k) :
    (orderedProdEval ![End.of ((Φ.map f ≫ Φ.map g) ◁ Φ.map₂ δ),
        End.of ((Φ.map₂ β ▷ Φ.map g) ▷ Φ.map h),
        End.of ((Φ.map f ◁ Φ.map₂ γ) ▷ Φ.map h)] p).asHom =
      (Φ.mapComp₃ f g h).inv ≫ Φ.map₂ (orderedProdEval ![End.of ((f ≫ g) ◁ δ),
        End.of ((β ▷ g) ▷ h), End.of ((f ◁ γ) ▷ h)] p).asHom ≫ (Φ.mapComp₃ f g h).hom :=
  (Φ.mapFunctor a d).asHom_orderedProdEval_conj k (Φ.mapComp₃ f g h) _ _ (fun r ↦ by
    dsimp only [PrelaxFunctor.mapFunctor]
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
  Iso.homCongr (Φ.mapComp _ _) (Φ.mapComp _ _) (Φ.map₂ τ)

omit [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C', Preadditive (a ⟶ b)] in
private theorem dot_crossing_aux {f : a ⟶ b} {g : b ⟶ c} {g' : a ⟶ e} {f' : e ⟶ c}
    (δ : g ⟶ g) (δ' : g' ⟶ g') (τ : f ≫ g ⟶ g' ≫ f') :
    Φ.map f ◁ Φ.map₂ δ ≫ mapCross Φ τ = mapCross Φ τ ≫ Φ.map₂ δ' ▷ Φ.map f' ↔
      Φ.map₂ (f ◁ δ ≫ τ) = Φ.map₂ (τ ≫ δ' ▷ f') := by
  refine Iff.trans ?_ ((Φ.mapComp f g).homCongr (Φ.mapComp g' f')).apply_eq_iff_eq
  apply Eq.congr <;> simp

private theorem dot_crossing_self_aux [Φ.toPrelaxFunctor.LocallyAdditive] {f : a ⟶ b} {g : b ⟶ c}
    (δ : g ⟶ g) (δ' : f ⟶ f) (τ : f ≫ g ⟶ f ≫ g) :
    Φ.map f ◁ Φ.map₂ δ ≫ mapCross Φ τ = mapCross Φ τ ≫ Φ.map₂ δ' ▷ Φ.map g + 𝟙 _ ↔
      Φ.map₂ (f ◁ δ ≫ τ) = Φ.map₂ (τ ≫ δ' ▷ g + 𝟙 _) := by
  refine Iff.trans ?_ ((Φ.mapComp f g).homCongr (Φ.mapComp f g)).apply_eq_iff_eq
  apply Eq.congr <;> simp

omit [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C', Preadditive (a ⟶ b)] in
private theorem crossing_dot_aux {f : a ⟶ b} {g : b ⟶ c} {g' : a ⟶ e} {f' : e ⟶ c}
    (δ : f ⟶ f) (δ' : f' ⟶ f') (τ : f ≫ g ⟶ g' ≫ f') :
    mapCross Φ τ ≫ Φ.map g' ◁ Φ.map₂ δ' = Φ.map₂ δ ▷ Φ.map g ≫ mapCross Φ τ ↔
      Φ.map₂ (τ ≫ g' ◁ δ') = Φ.map₂ (δ ▷ g ≫ τ) := by
  refine Iff.trans ?_ ((Φ.mapComp f g).homCongr (Φ.mapComp g' f')).apply_eq_iff_eq
  apply Eq.congr <;> simp

private theorem crossing_dot_self_aux [Φ.toPrelaxFunctor.LocallyAdditive] {f : a ⟶ b} {g : b ⟶ c}
    (δ : f ⟶ f) (δ' : g ⟶ g) (τ : f ≫ g ⟶ f ≫ g) :
    mapCross Φ τ ≫ Φ.map f ◁ Φ.map₂ δ' = Φ.map₂ δ ▷ Φ.map g ≫ mapCross Φ τ + 𝟙 _ ↔
      Φ.map₂ (τ ≫ f ◁ δ') = Φ.map₂ (δ ▷ g ≫ τ + 𝟙 _) := by
  refine Iff.trans ?_ ((Φ.mapComp f g).homCongr (Φ.mapComp f g)).apply_eq_iff_eq
  apply Eq.congr <;> simp

private theorem crossing_crossing_aux {f : a ⟶ b} {g : b ⟶ c} {g' : a ⟶ e} {f' : e ⟶ c}
    (τ : f ≫ g ⟶ g' ≫ f') (τ' : g' ≫ f' ⟶ f ≫ g) (γ : f ⟶ f) (δ : g ⟶ g)
    (p : MvPolynomial (Fin 2) k) :
    mapCross Φ τ ≫ mapCross Φ τ' =
        (orderedProdEval ![End.of (Φ.map f ◁ Φ.map₂ δ), End.of (Φ.map₂ γ ▷ Φ.map g)] p).asHom ↔
      Φ.map₂ (τ ≫ τ') = Φ.map₂ (orderedProdEval ![End.of (f ◁ δ), End.of (γ ▷ g)] p).asHom := by
  have h : mapCross Φ τ ≫ mapCross Φ τ' =
      (Φ.mapComp f g).inv ≫ Φ.map₂ (τ ≫ τ') ≫ (Φ.mapComp f g).hom := by simp
  rw [h, map_evalDots₂_aux]
  exact ((Φ.mapComp f g).homCongr (Φ.mapComp f g)).apply_eq_iff_eq

section Braid

variable {c' g m n : C} {p₁ : a ⟶ b} {p₂ : b ⟶ c} {p₃ : c ⟶ d} {q₂ : b ⟶ c'} {q₃ : c' ⟶ d}
  {r₁ : a ⟶ g} {r₂ : g ⟶ c'} {s₂ : g ⟶ n} {s₃ : n ⟶ d} {t₁ : a ⟶ m} {t₂ : m ⟶ c} {u₂ : m ⟶ n}

omit [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C', Preadditive (a ⟶ b)] in
private theorem map_braid_left_aux (τ₁ : p₂ ≫ p₃ ⟶ q₂ ≫ q₃) (τ₂ : p₁ ≫ q₂ ⟶ r₁ ≫ r₂)
    (τ₃ : r₂ ≫ q₃ ⟶ s₂ ≫ s₃) :
    left₃ (Φ.map p₁) (mapCross Φ τ₁) ≫ mapCross Φ τ₂ ▷ Φ.map q₃ ≫
        left₃ (Φ.map r₁) (mapCross Φ τ₃) =
      (Φ.mapComp₃ _ _ _).inv ≫ Φ.map₂ (left₃ p₁ τ₁ ≫ τ₂ ▷ q₃ ≫ left₃ r₁ τ₃) ≫
        (Φ.mapComp₃ _ _ _).hom := by
  simp only [left₃, mapCross, Iso.homCongr_apply, Pseudofunctor.map₂_whiskerLeft_mapComp₃,
    Pseudofunctor.map₂_whiskerRight_mapComp₃, Category.assoc, Iso.hom_inv_id_assoc, Φ.map₂_comp]

omit [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C', Preadditive (a ⟶ b)] in
private theorem map_braid_right_aux (τ₁ : p₁ ≫ p₂ ⟶ t₁ ≫ t₂) (τ₂ : t₂ ≫ p₃ ⟶ u₂ ≫ s₃)
    (τ₃ : t₁ ≫ u₂ ⟶ r₁ ≫ s₂) :
    mapCross Φ τ₁ ▷ Φ.map p₃ ≫ left₃ (Φ.map t₁) (mapCross Φ τ₂) ≫ mapCross Φ τ₃ ▷ Φ.map s₃ =
      (Φ.mapComp₃ _ _ _).inv ≫ Φ.map₂ (τ₁ ▷ p₃ ≫ left₃ t₁ τ₂ ≫ τ₃ ▷ s₃) ≫
        (Φ.mapComp₃ _ _ _).hom := by
  simp only [left₃, mapCross, Iso.homCongr_apply, Pseudofunctor.map₂_whiskerLeft_mapComp₃,
    Pseudofunctor.map₂_whiskerRight_mapComp₃, Category.assoc, Iso.hom_inv_id_assoc, Φ.map₂_comp]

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
  rw [map_braid_left_aux, map_braid_right_aux]
  exact ((Φ.mapComp₃ p₁ p₂ p₃).homCongr (Φ.mapComp₃ r₁ s₂ s₃)).apply_eq_iff_eq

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
    ← Preadditive.add_comp, PrelaxFunctor.LocallyAdditive.map₂_add]
  exact ((Φ.mapComp₃ p₁ p₂ p₃).homCongr (Φ.mapComp₃ p₁ p₂ p₃)).apply_eq_iff_eq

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
    simp only [map_crossing, Pseudofunctor.comp_map₂, Pseudofunctor.comp_mapComp]
    exact (congrArg _ ((Ψ.mapFunctor _ _).map_homCongr _ _ _)).trans
      (Iso.homCongr_trans _ _ _ _ _).symm
  · funext i x y h
    simp only [map_unit, Pseudofunctor.comp_map₂, Pseudofunctor.comp_mapId,
      Pseudofunctor.comp_mapComp]
    exact (congrArg _ ((Ψ.mapFunctor _ _).map_homCongr _ _ _)).trans
      (Iso.homCongr_trans _ _ _ _ _).symm
  · funext i x y h
    simp only [map_counit, Pseudofunctor.comp_map₂, Pseudofunctor.comp_mapId,
      Pseudofunctor.comp_mapComp]
    exact (congrArg _ ((Ψ.mapFunctor _ _).map_homCongr _ _ _)).trans
      (Iso.homCongr_trans _ _ _ _ _).symm

/-- The identity pseudofunctor fixes a Kac–Moody family. -/
@[simp]
theorem map_id : G.map (Pseudofunctor.id C) = G := by
  refine Family.ext rfl HEq.rfl HEq.rfl HEq.rfl (heq_of_eq ?_) (heq_of_eq ?_) (heq_of_eq ?_)
  · funext i j x y y' z hj hi hi' hj'
    simp only [map_crossing, Pseudofunctor.id_mapComp]
    exact Iso.homCongr_refl _
  · funext i x y h
    simp only [map_unit, Pseudofunctor.id_mapComp, Pseudofunctor.id_mapId]
    exact Iso.homCongr_refl _
  · funext i x y h
    simp only [map_counit, Pseudofunctor.id_mapComp, Pseudofunctor.id_mapId]
    exact Iso.homCongr_refl _

/-- The left crossing of a mapped family is the mapped left crossing, with comparison maps. -/
theorem map_crossingLeft {i j l : I} {x x' y y' z : X} (hl : x + D.root l = x')
    (hj : x' + D.root j = y) (hi : y + D.root i = z) (hi' : x' + D.root i = y')
    (hj' : y' + D.root j = z) :
    (G.map Φ).crossingLeft hl hj hi hi' hj' =
      (Φ.mapComp₃ _ _ _).inv ≫ Φ.map₂ (G.crossingLeft hl hj hi hi' hj') ≫
        (Φ.mapComp₃ _ _ _).hom := by
  rw [crossingLeft_def, crossingLeft_def]
  simp only [map_crossing, Iso.homCongr_apply]
  -- The mapped `E` strands in the whiskering and associators reduce to `Φ.map` of the strands.
  exact Φ.map₂_whiskerLeft_mapComp₃ (G.E l hl) (G.crossing hj hi hi' hj')

/-- The sideways crossing of the image of a family is the image of the sideways crossing, up to the
comparison isomorphisms. -/
theorem map_sideways {i j : I} {x x' y y' : X} (hi : x + D.root i = y) (hj : x + D.root j = x')
    (hj' : y + D.root j = y') (hi' : x' + D.root i = y') :
    (G.map Φ).sideways hi hj hj' hi' =
      (Φ.mapComp _ _).inv ≫ Φ.map₂ (G.sideways hi hj hj' hi') ≫ (Φ.mapComp _ _).hom := by
  rw [sideways_def, sideways_def]
  simp only [map_unit, map_crossing, map_counit, Iso.homCongr_apply]
  -- The mapped `E` and `F` strands in the mate pasting reduce to their images under `Φ.map`.
  exact Φ.map₂_mate_pasting (G.unit i hi') (G.crossing hj hi' hi hj') (G.counit i hi)

/-- A sideways crossing of the image of a family is invertible exactly when the image of the
sideways crossing is. -/
theorem isIso_sideways_map_iff {i j : I} {x x' y y' : X} (hi : x + D.root i = y)
    (hj : x + D.root j = x') (hj' : y + D.root j = y') (hi' : x' + D.root i = y') :
    IsIso ((G.map Φ).sideways hi hj hj' hi') ↔ IsIso (Φ.map₂ (G.sideways hi hj hj' hi')) := by
  rw [map_sideways]
  let sourceIso := Φ.mapComp (G.F i hi) (G.E j hj)
  let targetIso := Φ.mapComp (G.E j hj') (G.F i hi')
  let η := Φ.map₂ (G.sideways hi hj hj' hi')
  exact (isIso_comp_left_iff sourceIso.inv (η ≫ targetIso.hom)).trans
    (isIso_comp_right_iff η targetIso.hom)

/-- The dotted counits of the image of a family are the images of the dotted counits, up to the
comparison isomorphisms. -/
theorem map_dotCounit (i : I) {x y : X} (h : x + D.root i = y) (r : ℕ) :
    (G.map Φ).dotCounit i h r =
      (Φ.mapComp _ _).inv ≫ Φ.map₂ (G.dotCounit i h r) ≫ (Φ.mapId _).hom := by
  rw [dotCounit_def, dotCounit_def]
  -- The dependent whiskering blocks simplification by `map_F`. Reduce the `Family.map`
  -- projections together and expand the counit's `Iso.homCongr`, retaining `End.of` for powers.
  change Φ.map (G.F i h) ◁ (End.of (Φ.map₂ (G.dot i h)) ^ r).asHom ≫
    (Φ.mapComp _ _).inv ≫ Φ.map₂ (G.counit i h) ≫ (Φ.mapId _).hom = _
  simp only [Φ.toPrelaxFunctor.asHom_pow_map₂, PrelaxFunctor.map₂_comp,
    Pseudofunctor.map₂_whisker_left, Category.assoc, Iso.inv_hom_id_assoc]

/-- The dotted units of the image of a family are the images of the dotted units, up to the
comparison isomorphisms. -/
theorem map_unitDot (i : I) {x y : X} (h : x + D.root i = y) (r : ℕ) :
    (G.map Φ).unitDot i h r =
      (Φ.mapId _).inv ≫ Φ.map₂ (G.unitDot i h r) ≫ (Φ.mapComp _ _).hom := by
  rw [unitDot_def, unitDot_def]
  -- The dependent whiskering blocks simplification by `map_F`. Reduce the `Family.map`
  -- projections together and expand the unit's `Iso.homCongr`, retaining `End.of` for powers.
  change ((Φ.mapId _).inv ≫ Φ.map₂ (G.unit i h) ≫ (Φ.mapComp _ _).hom) ≫
    (End.of (Φ.map₂ (G.dot i h)) ^ r).asHom ▷ Φ.map (G.F i h) = _
  simp only [Φ.toPrelaxFunctor.asHom_pow_map₂, PrelaxFunctor.map₂_comp,
    Pseudofunctor.map₂_whisker_right, Category.assoc, Iso.inv_hom_id, Category.comp_id]

section EvalDots

variable {k : Type w} [CommSemiring k]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]
  [∀ a b : C', Preadditive (a ⟶ b)] [∀ a b : C', Linear k (a ⟶ b)]
  [Φ.toPrelaxFunctor.LocallyLinear k]

/-- Evaluating at two dots commutes with a locally linear pseudofunctor up to comparison. -/
theorem map_evalDots₂ {i j : I} {x y z : X} (hj : x + D.root j = y) (hi : y + D.root i = z)
    (p : MvPolynomial (Fin 2) k) :
    (G.map Φ).evalDots₂ hj hi p =
      (Φ.mapComp _ _).inv ≫ Φ.map₂ (G.evalDots₂ hj hi p) ≫ (Φ.mapComp _ _).hom := by
  rw [evalDots₂_def, evalDots₂_def]
  simp only [map_dot]
  -- The strand projections in the whiskered dots reduce together with their hom types.
  exact map_evalDots₂_aux Φ (G.dot j hj) (G.dot i hi) p

/-- Evaluating at three dots commutes with a locally linear pseudofunctor up to comparison. -/
theorem map_evalDots₃ {i j l : I} {x y y' z : X} (hl : x + D.root l = y)
    (hj : y + D.root j = y') (hi : y' + D.root i = z) (p : MvPolynomial (Fin 3) k) :
    (G.map Φ).evalDots₃ hl hj hi p =
      (Φ.mapComp₃ _ _ _).inv ≫ Φ.map₂ (G.evalDots₃ hl hj hi p) ≫ (Φ.mapComp₃ _ _ _).hom := by
  rw [evalDots₃_def, evalDots₃_def]
  simp only [map_dot]
  -- As for two dots, the strand projections in the whiskering reduce with their hom types.
  exact map_evalDots₃_aux Φ (G.dot l hl) (G.dot j hj) (G.dot i hi) p

end EvalDots

section Satisfies

variable {k : Type w} [CommRing k] {P : KLR.Parameters A k}
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]
  [∀ a b : C', Preadditive (a ⟶ b)] [∀ a b : C', Linear k (a ⟶ b)]

private theorem transport_relation
    {a b : C} {f g : a ⟶ b} {η θ : f ⟶ g} (hr : G.Rel P η θ)
    {a' b' : C'} {f' g' : a' ⟶ b'} {η' θ' : f' ⟶ g'} (hr' : (G.map Φ).Rel P η' θ')
    (h : η' = θ' ↔ Φ.map₂ η = Φ.map₂ θ) :
    ((G.map Φ).Satisfies P → Φ.map₂ η = Φ.map₂ θ) ∧
      ((∀ ⦃a b : C⦄ ⦃f g : a ⟶ b⦄ ⦃η θ : f ⟶ g⦄, G.Rel P η θ → Φ.map₂ η = Φ.map₂ θ) →
        η' = θ') :=
  ⟨fun hm ↦ h.mp (hm.eq_of_rel hr'), fun hm ↦ h.mpr (hm hr)⟩

variable [Φ.toPrelaxFunctor.LocallyLinear k]

/-- The image of a family under a linear pseudofunctor `Φ` satisfies the quiver Hecke and adjunction
relations exactly when `Φ` identifies the two sides of each of these relations for the family. -/
theorem map_satisfies_iff : (G.map Φ).Satisfies P ↔
    ∀ ⦃a b : C⦄ ⦃f g : a ⟶ b⦄ ⦃η θ : f ⟶ g⦄, G.Rel P η θ → Φ.map₂ η = Φ.map₂ θ := by
  have : Φ.toPrelaxFunctor.LocallyAdditive := PrelaxFunctor.LocallyLinear.toLocallyAdditive k
  -- The relation transport lemmas match by reducing the dependent projections of `Family.map`
  -- together. Rewriting an underlying 1-morphism by itself would change the type of its cells.
  -- The mapped crossings, units and counits also reduce through `Iso.homCongr`.
  constructor
  case' mp => intro h _ _ _ _ _ _ hr; cases hr
  case' mpr => intro h; refine (satisfies_iff _ _).2 (fun _ _ _ _ _ _ hr ↦ ?_); cases hr
  case' mp.dot_crossing_of_ne hij _ _ _ _ hj hi hi' hj' |
      mpr.dot_crossing_of_ne hij _ _ _ _ hj hi hi' hj' =>
    have hRel := G.transport_relation Φ (P := P)
      (.dot_crossing_of_ne hij hj hi hi' hj') (.dot_crossing_of_ne hij hj hi hi' hj')
      (dot_crossing_aux Φ ..)
  case' mp.dot_crossing_self i _ _ _ h₁ h₂ | mpr.dot_crossing_self i _ _ _ h₁ h₂ =>
    have hRel := G.transport_relation Φ (P := P)
      (.dot_crossing_self i h₁ h₂) (.dot_crossing_self i h₁ h₂) (dot_crossing_self_aux Φ ..)
  case' mp.crossing_dot_of_ne hij _ _ _ _ hj hi hi' hj' |
      mpr.crossing_dot_of_ne hij _ _ _ _ hj hi hi' hj' =>
    have hRel := G.transport_relation Φ (P := P)
      (.crossing_dot_of_ne hij hj hi hi' hj') (.crossing_dot_of_ne hij hj hi hi' hj')
      (crossing_dot_aux Φ ..)
  case' mp.crossing_dot_self i _ _ _ h₁ h₂ | mpr.crossing_dot_self i _ _ _ h₁ h₂ =>
    have hRel := G.transport_relation Φ (P := P)
      (.crossing_dot_self i h₁ h₂) (.crossing_dot_self i h₁ h₂) (crossing_dot_self_aux Φ ..)
  case' mp.crossing_crossing hj hi hi' hj' | mpr.crossing_crossing hj hi hi' hj' =>
    have hRel := G.transport_relation Φ (P := P)
      (.crossing_crossing hj hi hi' hj') (.crossing_crossing hj hi hi' hj') (by
        simp only [evalDots₂_def]
        exact (crossing_crossing_aux Φ ..))
  case' mp.braid_of_ne hil _ _ _ _ _ _ _ _ hl hj hi hlj hjl hli hil' hji hij hjli hilj hijl |
      mpr.braid_of_ne hil _ _ _ _ _ _ _ _ hl hj hi hlj hjl hli hil' hji hij hjli hilj hijl =>
    have hRel := G.transport_relation Φ (P := P)
      (.braid_of_ne hil hl hj hi hlj hjl hli hil' hji hij hjli hilj hijl)
      (.braid_of_ne hil hl hj hi hlj hjl hli hil' hji hij hjli hilj hijl) (by
        simp only [crossingLeft_def]
        exact (braid_aux Φ ..))
  case' mp.braid_self i j _ _ _ _ _ _ hi hj hii hij hji hiij hiji |
      mpr.braid_self i j _ _ _ _ _ _ hi hj hii hij hji hiij hiji =>
    have hRel := G.transport_relation Φ (P := P)
      (.braid_self i j hi hj hii hij hji hiij hiji)
      (.braid_self i j hi hj hii hij hji hiij hiji) (by
        simp only [crossingLeft_def, evalDots₃_def]
        exact (braid_self_aux Φ ..))
  case' mp.left_triangle i _ _ h₁ | mpr.left_triangle i _ _ h₁ =>
    have hRel := G.transport_relation Φ (P := P)
      (.left_triangle i h₁) (.left_triangle i h₁) (Φ.map_leftZigzag_iff ..)
  case' mp.right_triangle i _ _ h₁ | mpr.right_triangle i _ _ h₁ =>
    have hRel := G.transport_relation Φ (P := P)
      (.right_triangle i h₁) (.right_triangle i h₁) (Φ.map_rightZigzag_iff ..)
  all_goals first | exact hRel.1 h | exact hRel.2 h

end Satisfies

section Rho

variable [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C', Preadditive (a ⟶ b)]

/-- The matrix `ρ` of the image family is invertible exactly when its entrywise image is
invertible. This comparison only uses the pseudofunctor's composition and identity isomorphisms. -/
theorem isIso_rho_map_iff_entrywise (i : I) {x y z : X}
    (h : x + D.root i = y) (h' : y + D.root i = z) :
    IsIso ((G.map Φ).rho i h h') ↔
      IsIso (show
        (⟨_, fun a ↦ Φ.map ((G.rhoSource i h).X a)⟩ : Mat_ (Φ.obj (G.obj y) ⟶ Φ.obj (G.obj y))) ⟶
          ⟨_, fun b ↦ Φ.map ((G.rhoTarget i h').X b)⟩
        from fun a b ↦ Φ.map₂ (G.rho i h h' a b)) := by
  refine (Mat_.isIso_iff_of_equiv
    (M := ⟨(G.rhoSource i h).ι, fun a ↦ Φ.map ((G.rhoSource i h).X a)⟩)
    (N := ⟨(G.rhoTarget i h').ι, fun b ↦ Φ.map ((G.rhoTarget i h').X b)⟩)
    (M' := (G.map Φ).rhoSource i h) (N' := (G.map Φ).rhoTarget i h')
    (Equiv.refl (Unit ⊕ Fin (-D.coroot i y).toNat)) (Equiv.refl (Unit ⊕ Fin (D.coroot i y).toNat))
    (fun | Sum.inl _ => Φ.mapComp _ _ | Sum.inr _ => Φ.mapId _)
    (fun | Sum.inl _ => Φ.mapComp _ _ | Sum.inr _ => Φ.mapId _) ?_).symm
  rintro (_ | r) (_ | s)
  · simp only [Equiv.refl_apply, rho_inl_inl]
    exact (Iso.inv_comp_eq _).1 (G.map_sideways Φ h h h' h').symm
  · simp only [Equiv.refl_apply, rho_inl_inr]
    exact (Iso.inv_comp_eq _).1 (G.map_dotCounit Φ i h s).symm
  · simp only [Equiv.refl_apply, rho_inr_inl]
    exact (Iso.inv_comp_eq _).1 (G.map_unitDot Φ i h' r).symm
  · -- The two identity blocks never occur together.
    have hr := r.isLt
    have hs := s.isLt
    omega

/-- Under a locally additive pseudofunctor, the matrix `ρ` of the image family is invertible
exactly when the functor on matrices sends the original matrix `ρ` to an invertible matrix. -/
theorem isIso_rho_map_iff [Φ.toPrelaxFunctor.LocallyAdditive] (i : I) {x y z : X}
    (h : x + D.root i = y) (h' : y + D.root i = z) :
    IsIso ((G.map Φ).rho i h h') ↔
      IsIso ((Φ.mapFunctor _ _).mapMatrix.map (G.rho i h h')) :=
  (G.isIso_rho_map_iff_entrywise Φ i h h').trans <| by
    refine iff_of_eq (congrArg (fun m ↦ IsIso m) ?_)
    apply Mat_.hom_ext
    intro a b
    exact ((Φ.mapFunctor _ _).mapMatrix_map_apply (G.rho i h h') a b).symm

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
