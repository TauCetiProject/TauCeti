/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Inserter.UniversalProperty
public import TauCeti.RepresentationTheory.Species.Basic
import TauCeti.Logic.Function.Extend

/-!
# Relabelling division-ring species

Any map of vertex types pulls back a species and its representations. Taking a subtype
inclusion restricts to a full subquiver. Taking a bijection relabels the vertices and
gives an equivalence `(S.comapFunctor e).asEquivalence` of representation categories.

For an injection we can extend a representation by zero. We extend first the spaces,
then the maps, using `Function.Injective.surjective_pi_comp_right` for both dependent
families. For a bijection we also lift the vertex morphisms via `Equiv.piCongrLeft`.
-/

public section

open CategoryTheory

universe u v w w'

namespace TauCeti.Species

variable {ι : Type v} {κ : Type w} {η : Type w'} (S : Species.{u} ι)

/-- Pull back both endpoints of every bimodule along a vertex map. -/
abbrev comap (f : κ → ι) : Species.{u} κ where
  D i := S.D (f i)
  M i j := S.M (f i) (f j)

/-- Pull back a representation and its morphisms by reindexing all components. -/
@[expose, implicit_reducible]
def comapFunctor (f : κ → ι) : S.Rep ⥤ (S.comap f).Rep :=
  -- Expose the vertex spaces so that `simp` can match the endpoints of the maps.
  delta% Inserter.lift _ _ (Inserter.proj _ _ ⋙ Pi.comap _ f)
    (Functor.whiskerRight (Inserter.τ _ _) (Pi.comap _ (Prod.map f f)))

@[simp]
theorem comapFunctor_obj_obj (f : κ → ι) (X : S.Rep) (i : κ) :
    ((S.comapFunctor f).obj X).obj i = X.obj (f i) := (rfl)

@[simp]
theorem comapFunctor_obj_hom (f : κ → ι) (X : S.Rep) (i j : κ) :
    ((S.comapFunctor f).obj X).hom (i, j) = X.hom (f i, f j) := (rfl)

@[simp]
theorem comapFunctor_map_hom (f : κ → ι) {X Y : S.Rep} (g : X ⟶ Y) (i : κ) :
    ((S.comapFunctor f).map g).hom i = g.hom (f i) := (rfl)

@[simp]
theorem comapFunctor_id : S.comapFunctor id = 𝟭 S.Rep := (rfl)

/-- Successive restrictions amount to restriction along the composite. -/
theorem comapFunctor_comp (f : κ → ι) (g : η → κ) :
    S.comapFunctor (f ∘ g) = S.comapFunctor f ⋙ (S.comap f).comapFunctor g := (rfl)

/-- Dimension vectors pull back along the vertex map. -/
@[simp]
theorem dimensionVector_comapFunctor_obj (f : κ → ι) (X : S.Rep) :
    (S.comap f).dimensionVector ((S.comapFunctor f).obj X) = S.dimensionVector X ∘ f := by
  funext i
  simp only [Function.comp_apply, dimensionVector_apply]
  rfl

/-- Seeing every vertex suffices to detect equality of morphisms. -/
theorem faithful_comapFunctor {f : κ → ι} (hf : Function.Surjective f) :
    (S.comapFunctor f).Faithful where
  map_injective {X Y} g h he := by
    apply Inserter.hom_ext
    funext i
    obtain ⟨j, rfl⟩ := hf i
    exact congrArg (fun k ↦ k.hom j) he

/-- A representation of a full subquiver extends to the original species. -/
theorem comapFunctor_obj_surjective {f : κ → ι} (hf : Function.Injective f) :
    Function.Surjective (S.comapFunctor f).obj := by
  rintro @⟨V, a⟩
  obtain ⟨W, rfl⟩ := hf.surjective_pi_comp_right
    (G := fun i ↦ FGModuleCat.{u} (S.D i)) (fun i ↦ FGModuleCat.of (S.D i) PUnit) V
  obtain ⟨b, rfl⟩ := (hf.prodMap hf).surjective_pi_comp_right
    (G := fun p : ι × ι ↦ (S.tensor p.1 p.2).obj (W p.1) ⟶ W p.2) (fun _ ↦ 0) a
  exact ⟨{ obj := W, hom := b }, rfl⟩

/-- Relabelling by a vertex equivalence gives an equivalence of representation categories. -/
instance isEquivalence_comapFunctor (e : κ ≃ ι) : (S.comapFunctor e).IsEquivalence where
  faithful := S.faithful_comapFunctor e.surjective
  full := by
    constructor
    intro X Y g
    obtain ⟨f, hf⟩ := (Equiv.piCongrLeft (fun i ↦ X.obj i ⟶ Y.obj i) e).symm.surjective g.hom
    refine ⟨S.homMk f ?_, Inserter.hom_ext hf⟩
    intro i j
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    have h : ∀ k, f (e k) = g.hom k := congrFun hf
    rw [h, h]
    exact (S.comap e).comm g i j
  essSurj := Functor.essSurj_of_surj (S.comapFunctor_obj_surjective e.injective)

end TauCeti.Species
