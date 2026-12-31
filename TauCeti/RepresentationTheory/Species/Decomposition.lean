/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.CategoryTheory.Preadditive.Indecomposable.Pi
public import TauCeti.RepresentationTheory.Species.Preadditive
import TauCeti.Logic.Function.Extend

/-!
# Decomposing a species along a partition of its vertices

If every bimodule between distinct fibers of `p` is zero, restriction to the fibers
identifies the representation category with the product of the representation categories
of the fibers. For connected components, take `p = S.supportGraph.connectedComponentMk`
and apply `S.decompositionEquivalence p S.subsingleton_of_connectedComponentMk_ne`.
Empty fibers and loops are allowed.

Vertex spaces and within-fiber maps glue for any partition, by assigning zero to the
remaining maps. The vanishing hypothesis ensures that the missing morphism squares
commute automatically. An indecomposable representation then lives on just one fiber.
We glue the spaces and morphisms by `Equiv.piCongrFiberwise`, and extend the structure
maps as in `Species.comapFunctor_obj_surjective`.
The classification uses `CategoryTheory.Pi.indecomposableSkeletonEquivSigma`.
Its inverse extends a representative by zero to the other fibers and glues the family.

## Reference

J. Lemay, *Valued Graphs and the Representation Theory of Lie Algebras*, Definitions 3.1
and 7.2, for the conventions on species and representations.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace TauCeti.Species

variable {ι : Type v} {κ : Type w} (S : Species.{u} ι) (p : ι → κ)

/-- The simple graph of a species, forgetting orientations, multiplicities and loops. -/
def supportGraph : SimpleGraph ι :=
  SimpleGraph.fromRel fun i j ↦ Nontrivial (S.M i j)

@[simp]
theorem supportGraph_adj (i j : ι) :
    S.supportGraph.Adj i j ↔ i ≠ j ∧ (Nontrivial (S.M i j) ∨ Nontrivial (S.M j i)) :=
  SimpleGraph.fromRel_adj _ _ _

/-- No nonzero arrow bimodule joins distinct connected components. -/
theorem subsingleton_of_connectedComponentMk_ne (i j : ι)
    (h : S.supportGraph.connectedComponentMk i ≠ S.supportGraph.connectedComponentMk j) :
    Subsingleton (S.M i j) := by
  apply not_nontrivial_iff_subsingleton.mp
  intro hij
  exact h (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
    ((S.supportGraph_adj i j).mpr ⟨ne_of_apply_ne _ h, Or.inl hij⟩))

/-- The full subspecies on the vertices labelled `k`. -/
abbrev fiber (k : κ) := S.comap (Subtype.val : {i // p i = k} → ι)

/-- The support graph on a fiber is the corresponding induced subgraph. -/
theorem supportGraph_fiber (k : κ) :
    (S.fiber p k).supportGraph = S.supportGraph.induce {i | p i = k} := by
  ext i j
  simp only [supportGraph_adj, SimpleGraph.induce_adj, ne_eq, Subtype.ext_iff]

/-- Restricting to one connected component gives a connected species. -/
theorem connected_supportGraph_fiber (c : S.supportGraph.ConnectedComponent) :
    (S.fiber S.supportGraph.connectedComponentMk c).supportGraph.Connected := by
  rw [supportGraph_fiber]
  exact c.connected_toSimpleGraph

/-- Simultaneous restriction to all fibers of a vertex labelling. -/
@[expose, implicit_reducible]
def restrictToFibers : S.Rep ⥤ ∀ k, (S.fiber p k).Rep :=
  -- The morphism formula uses the equality of vertex spaces by computation.
  Functor.pi' fun k ↦ S.comapFunctor (Subtype.val : {i // p i = k} → ι)

@[simp]
theorem restrictToFibers_obj (X : S.Rep) (k : κ) :
    (S.restrictToFibers p).obj X k =
      (S.comapFunctor (Subtype.val : {i // p i = k} → ι)).obj X := (rfl)

@[simp]
theorem restrictToFibers_map_hom {X Y : S.Rep} (f : X ⟶ Y) (k : κ) (i : {i // p i = k}) :
    ((S.restrictToFibers p).map f k).hom i = f.hom i.val := (rfl)

/-- Restriction to all fibers is additive, even when arrows cross the partition. -/
instance additive_restrictToFibers : (S.restrictToFibers p).Additive :=
  Pi.additive_pi' fun k ↦ S.comapFunctor (Subtype.val : {i // p i = k} → ι)

/-- Every vertex belongs to a fiber, so restriction detects equality of morphisms. -/
instance faithful_restrictToFibers : (S.restrictToFibers p).Faithful where
  map_injective {X Y} f g h := by
    apply Inserter.hom_ext
    funext i
    exact congrArg (fun y ↦ (y (p i)).hom ⟨i, rfl⟩) h

/-- Every family of fiber representations is the restriction of a representation. -/
theorem restrictToFibers_obj_surjective : Function.Surjective (S.restrictToFibers p).obj := by
  intro Y
  -- First glue the vertex spaces, before extending the dependent family of maps.
  suffices ∀ (V : ∀ k, ∀ i : {i // p i = k}, FGModuleCat.{u} (S.D i.val))
      (a : ∀ k, ∀ q : {i // p i = k} × {i // p i = k},
        (S.tensor q.1.val q.2.val).obj (V k q.1) ⟶ V k q.2),
      ∃ X, (S.restrictToFibers p).obj X = fun k ↦ { obj := V k, hom := a k } from
    this (fun k ↦ (Y k).obj) (fun k ↦ (Y k).hom)
  intro V
  obtain ⟨W, rfl⟩ := (Equiv.piCongrFiberwise (f := p)
    (γ₁ := fun i ↦ FGModuleCat.{u} (S.D i)) (fun _ ↦ Equiv.refl _)).surjective V
  intro a
  let r : (Σ k, {i // p i = k} × {i // p i = k}) → ι × ι := fun q ↦ (q.2.1.val, q.2.2.val)
  have hr : Function.Injective r := by
    rintro ⟨k, ⟨i, hi⟩, ⟨j, hj⟩⟩ ⟨l, ⟨i', hi'⟩, ⟨j', hj'⟩⟩ h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    obtain rfl := hi.symm.trans hi'
    rfl
  obtain ⟨b, hb⟩ := hr.surjective_pi_comp_right
    (G := fun q : ι × ι ↦ (S.tensor q.1 q.2).obj (W q.1) ⟶ W q.2) (fun _ ↦ 0)
    (fun q ↦ a q.1 q.2)
  have ha : (fun k (q : {i // p i = k} × {i // p i = k}) ↦ b (q.1.val, q.2.val)) = a :=
    funext fun k ↦ funext fun q ↦ congrFun hb ⟨k, q⟩
  subst a
  exact ⟨{ obj := W, hom := b }, rfl⟩

/-- If the fibers have no arrows between them, all families of morphisms glue. -/
theorem full_restrictToFibers (h : ∀ i j, p i ≠ p j → Subsingleton (S.M i j)) :
    (S.restrictToFibers p).Full where
  map_surjective {X Y} g := by
    obtain ⟨f, he⟩ := (Equiv.piCongrFiberwise (f := p)
      (γ₁ := fun i ↦ X.obj i ⟶ Y.obj i) (fun _ ↦ Equiv.refl _)).surjective (fun k ↦ (g k).hom)
    have hf (k : κ) (i : {i // p i = k}) : f i.val = (g k).hom i := congrFun (congrFun he k) i
    refine ⟨S.homMk f ?_, funext fun k ↦ Inserter.hom_ext (funext fun i ↦ hf k i)⟩
    intro i j
    by_cases hij : p i = p j
    · have leg (k : κ) (a b : {i // p i = k}) :
          (S.tensor a.val b.val).map (f a.val) ≫ Y.hom (a.val, b.val) =
            X.hom (a.val, b.val) ≫ f b.val := by
        rw [hf k a, hf k b]
        exact (S.fiber p k).comm (g k) a b
      exact leg (p i) ⟨i, rfl⟩ ⟨j, hij.symm⟩
    · have := h i j hij
      exact (S.isZero_tensor_obj i j (X.obj i)).eq_of_src _ _

/-- Restriction is an equivalence when no nonzero bimodule crosses the partition. -/
noncomputable def decompositionEquivalence
    (h : ∀ i j, p i ≠ p j → Subsingleton (S.M i j)) :
    S.Rep ≌ ∀ k, (S.fiber p k).Rep :=
  letI : (S.restrictToFibers p).IsEquivalence :=
    { full := S.full_restrictToFibers p h
      essSurj := Functor.essSurj_of_surj (S.restrictToFibers_obj_surjective p) }
  (S.restrictToFibers p).asEquivalence

variable (h : ∀ i j, p i ≠ p j → Subsingleton (S.M i j))

@[simp]
theorem decompositionEquivalence_functor :
    (S.decompositionEquivalence p h).functor = S.restrictToFibers p := (rfl)

/-- The equivalence acts additively on morphisms by restriction. -/
instance additive_decompositionEquivalence_functor :
    (S.decompositionEquivalence p h).functor.Additive :=
  inferInstanceAs (S.restrictToFibers p).Additive

/-- The dimension vector of a glued family has the prescribed value at every vertex. -/
@[simp]
theorem dimensionVector_decompositionEquivalence_inverse_obj
    (Y : ∀ k, (S.fiber p k).Rep) (i : ι) :
    S.dimensionVector ((S.decompositionEquivalence p h).inverse.obj Y) i =
      (S.fiber p (p i)).dimensionVector (Y (p i)) ⟨i, rfl⟩ := by
  simpa only [Functor.comp_obj, Functor.id_obj, decompositionEquivalence_functor,
    restrictToFibers_obj, fiber, dimensionVector_comapFunctor_obj, Function.comp_apply] using
    congrFun ((S.fiber p (p i)).dimensionVector_eq_of_iso
      (Pi.isoApp ((S.decompositionEquivalence p h).counitIso.app Y) (p i))) ⟨i, rfl⟩

include h in
/-- An indecomposable representation is supported on one fiber, on which its
restriction is indecomposable. -/
theorem indecomposable_iff_fiber (X : S.Rep) :
    Indecomposable X ↔ ∃ k, Indecomposable ((S.restrictToFibers p).obj X k) ∧
      ∀ l, l ≠ k → IsZero ((S.restrictToFibers p).obj X l) := by
  rw [← (S.decompositionEquivalence p h).indecomposable_functor_obj_iff X]
  exact Pi.indecomposable_iff _

/-- Indecomposable classes form the disjoint union of the classes on the fibers. -/
noncomputable def indecomposableClassesEquivSigma :
    S.IndecomposableClasses ≃ Σ k, (S.fiber p k).IndecomposableClasses :=
  (S.decompositionEquivalence p h).indecomposableSkeletonEquiv.trans
    (Pi.indecomposableSkeletonEquivSigma _)

/-- The class on the supporting fiber is computed by restriction. -/
theorem indecomposableClassesEquivSigma_toSkeleton {X : S.Rep} (hX : Indecomposable X)
    {k : κ} (hk : Indecomposable ((S.restrictToFibers p).obj X k)) :
    S.indecomposableClassesEquivSigma p h (toSkeleton ⟨X, hX⟩) =
      ⟨k, toSkeleton ⟨_, hk⟩⟩ := by
  rw [indecomposableClassesEquivSigma, Equiv.trans_apply,
    Equivalence.indecomposableSkeletonEquiv_toSkeleton]
  exact Pi.indecomposableSkeletonEquivSigma_toSkeleton _ _ hk

open scoped ZeroObject in
/-- To recover the global class, extend the representative by zero to the other
fibers and apply the inverse of the decomposition equivalence. -/
@[simp]
theorem indecomposableClassesEquivSigma_symm_toSkeleton [DecidableEq κ]
    {k : κ} {X : (S.fiber p k).Rep} (hX : Indecomposable X) :
    (S.indecomposableClassesEquivSigma p h).symm ⟨k, toSkeleton ⟨X, hX⟩⟩ =
      toSkeleton ⟨(S.decompositionEquivalence p h).inverse.obj (Pi.single k X),
        (S.decompositionEquivalence p h).symm.indecomposable_functor_obj
          (Pi.indecomposable_single hX)⟩ := by
  rw [indecomposableClassesEquivSigma, Equiv.symm_trans_apply,
    Pi.indecomposableSkeletonEquivSigma_symm_toSkeleton]
  exact (S.decompositionEquivalence p h).indecomposableSkeletonEquiv_symm_toSkeleton
    (Pi.indecomposable_single hX)

include h in
/-- For a finite partition, finite representation type can be checked on each fiber. -/
theorem finite_indecomposableClasses_iff [Finite κ] :
    Finite S.IndecomposableClasses ↔ ∀ k, Finite (S.fiber p k).IndecomposableClasses := by
  rw [(S.indecomposableClassesEquivSigma p h).finite_iff]
  constructor
  · intro _ k
    exact Finite.of_injective (Sigma.mk (β := fun j ↦ (S.fiber p j).IndecomposableClasses) k)
      sigma_mk_injective
  · intro _
    infer_instance

include h in
/-- In finite type the numbers of indecomposable classes add across the partition. -/
theorem card_indecomposableClasses_eq_sum [Fintype κ]
    [∀ k, Finite (S.fiber p k).IndecomposableClasses] :
    Nat.card S.IndecomposableClasses = ∑ k, Nat.card (S.fiber p k).IndecomposableClasses := by
  rw [Nat.card_congr (S.indecomposableClassesEquivSigma p h), Nat.card_sigma]

end TauCeti.Species
