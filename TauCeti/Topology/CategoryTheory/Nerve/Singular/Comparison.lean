/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CategoryTheory.Nerve.Singular.Basic
public import TauCeti.Topology.CategoryTheory.Nerve
public import Mathlib.AlgebraicTopology.SingularSet

/-!
# Comparing the diagonal singular nerve with the topological nerve

Give the total space of arrows the coproduct topology over pairs of objects.
The geometric simplex is connected, so a continuous family of composable arrows
has constant objects. Consequently the singular simplices with fixed objects
are exactly the diagonal of the singular sets of the topological nerve.
-/

@[expose] public section

noncomputable section

open CategoryTheory SimplexCategory Topology

namespace TauCeti.SingularNerve

variable {C : Type} [Category.{0} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]

/-- Express a total arrow as an element of the coproduct of the morphism spaces. -/
def totalEquiv (C : Type) [Category.{0} C] :
    Quiver.Total C ≃ Σ X : C, Σ Y : C, (X ⟶ Y) where
  toFun f := ⟨f.left, f.right, f.hom⟩
  invFun f := ⟨f.1, f.2.1, f.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The coproduct topology, used locally to allow other topologies on total arrows. -/
@[instance_reducible]
def totalTopology (C : Type) [Category.{0} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)] :
    TopologicalSpace (Quiver.Total C) :=
  TopologicalSpace.induced (totalEquiv C) inferInstance

attribute [local instance] totalTopology

lemma isEmbedding_totalMk (X Y : C) : IsEmbedding (@Quiver.Total.mk C _ X Y) := by
  have he : IsEmbedding (totalEquiv C) := IsEmbedding.induced (totalEquiv C).injective
  exact he.of_comp_iff.mp (IsEmbedding.sigmaMk.comp IsEmbedding.sigmaMk)

lemma total_left_constant {A : Type} [TopologicalSpace A] [PreconnectedSpace A]
    {f : A → Quiver.Total C} (h : Continuous f) (s t : A) : (f s).left = (f t).left := by
  let : TopologicalSpace C := ⊥
  have : DiscreteTopology C := ⟨rfl⟩
  have he : IsEmbedding (totalEquiv C) := IsEmbedding.induced (totalEquiv C).injective
  have hf : Continuous (fun x ↦ (f x).left) :=
    (show Continuous (@Sigma.fst C (fun X ↦ Σ Y : C, (X ⟶ Y))) from
      continuous_sigma_iff.mpr fun _ ↦ continuous_const).comp (he.continuous.comp h)
  exact (isPreconnected_range hf).subsingleton (Set.mem_range_self s) (Set.mem_range_self t)

namespace NerveSimplex

variable {d e : SimplexCategory}

/-- Evaluate each arrow of the family at one point of the simplex. -/
def evaluate (x : NerveSimplex C d) (t : toTop₀.obj d) : ComposableArrows C d.len where
  obj := x.obj
  map f := x.hom (leOfHom f) t
  map_id i := x.hom_id i t
  map_comp f g := x.hom_comp (leOfHom f) (leOfHom g) t

/-- A singular simplex of the corresponding level of the topological nerve. -/
def toContinuousMap (x : NerveSimplex C d) :
    ContinuousMap (toTop₀.obj d) (ComposableArrows C d.len) where
  toFun := x.evaluate
  continuous_toFun := ComposableArrows.continuous_iff.mpr fun i j h ↦ by
    simp only [ComposableArrows.totalArrow_def]
    exact (isEmbedding_totalMk (x.obj i) (x.obj j)).continuous.comp (x.continuous h)

lemma evaluate_pull (f : d ⟶ e) (x : NerveSimplex C e) (t : toTop₀.obj d) :
    (x.pull f).evaluate t =
      (TauCeti.topologicalNerve C).map f.op (x.evaluate (toTop₀.map f t)) := rfl

lemma toContinuousMap_injective :
    Function.Injective (toContinuousMap (C := C) (d := d)) := by
  rintro ⟨X, f, _, _, _⟩ ⟨Y, g, _, _, _⟩ h
  have hobj : X = Y := congrArg (fun F ↦ F.obj)
    (DFunLike.congr_fun h (Classical.arbitrary (toTop₀.obj d)))
  subst Y
  refine NerveSimplex.ext rfl ?_
  apply heq_of_eq
  funext i j h' t
  have hh := congrArg (fun F ↦ F.totalArrow i j h') (DFunLike.congr_fun h t)
  rw [ComposableArrows.totalArrow_def, ComposableArrows.totalArrow_def] at hh
  exact eq_of_heq (Quiver.Total.mk.inj hh).2.2

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] in
private lemma total_transport {X Y X' Y' : C} (a : X' = X) (b : Y = Y') (f : X ⟶ Y) :
    Quiver.Total.mk X' Y' (eqToHom a ≫ f ≫ eqToHom b) = Quiver.Total.mk X Y f := by
  subst X' Y'
  simp

lemma toContinuousMap_surjective :
    Function.Surjective (toContinuousMap (C := C) (d := d)) := by
  intro F
  let s := Classical.arbitrary (toTop₀.obj d)
  have hc := ComposableArrows.continuous_iff.mp F.continuous
  have h (t : toTop₀.obj d) (i : Fin (d.len + 1)) : (F s).obj i = (F t).obj i :=
    by simpa only [ComposableArrows.totalArrow_left] using total_left_constant (hc i i le_rfl) s t
  let f {i j : Fin (d.len + 1)} (a : i ≤ j) (t : toTop₀.obj d) :
      (F s).obj i ⟶ (F s).obj j :=
    eqToHom (h t i) ≫ (F t).map (homOfLE a) ≫ eqToHom (h t j).symm
  have hf {i j} (a : i ≤ j) (t : toTop₀.obj d) :
      Quiver.Total.mk _ _ (f a t) = (F t).totalArrow i j a :=
    by rw [ComposableArrows.totalArrow_def]; exact total_transport _ _ _
  refine ⟨⟨(F s).obj, @f, ?_, ?_, ?_⟩, ?_⟩
  · intro i j a
    apply (isEmbedding_totalMk _ _).continuous_iff.mpr
    simp only [Function.comp_def, hf]
    exact hc i j a
  · intro i t
    simp [f]
  · intro i j k a b t
    simp only [f, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← CategoryTheory.Functor.map_comp_assoc]
    rfl
  · apply ContinuousMap.ext
    intro t
    apply ComposableArrows.ext_of_totalArrow
    intro i j a
    rw [ComposableArrows.totalArrow_def]
    exact hf a t

/-- Parameterized arrows and continuous simplices of the nerve determine each other. -/
def continuousMapEquiv :
    NerveSimplex C d ≃ ContinuousMap (toTop₀.obj d) (ComposableArrows C d.len) :=
  Equiv.ofBijective toContinuousMap ⟨toContinuousMap_injective, toContinuousMap_surjective⟩

end NerveSimplex

/-- The singular nerve is the diagonal of the singular construction applied
levelwise to the topological nerve. -/
def singularNerveIso (C : Type) [Category.{0} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)] :
    topNerve C ≅ Functor.diag _ ⋙
      Functor.uncurry.obj (TauCeti.topologicalNerve C ⋙ TopCat.toSSet) :=
  NatIso.ofComponents (fun d ↦ (NerveSimplex.continuousMapEquiv.trans
    (((TauCeti.topologicalNerve C).obj d).toSSetObjEquiv d).symm).toIso) (by
      intro d e f
      ext x
      rfl)

end TauCeti.SingularNerve

end

end
