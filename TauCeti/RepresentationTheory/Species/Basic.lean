/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Inserter.Basic
public import Mathlib.CategoryTheory.Pi.Basic
public import TauCeti.RepresentationTheory.Species.Tensor.Basic
import TauCeti.Algebra.Category.FGModuleCat.Zero

/-!
# Representations of division-ring species

At an arrow from `i` to `j`, tensoring a left space at `i` with the arrow bimodule gives
a left space at `j`. A representation maps this space to the one at `j`. Taking these
maps together gives an object of Mathlib's `CategoryTheory.Inserter`. Its morphism
condition is precisely the family of commuting squares, one for each ordered pair.

We use `Species.Arrow.tensorFunctor` for the balanced tensor products. Finiteness of the
vertex set can be imposed separately. Neither the category nor its dimension vectors
require a common field, compatible duals or an acyclic orientation.

The vertex functors compute on objects so that the component formulas for morphisms
are equalities in a single hom-set, without transports.

## Reference

J. Lemay, *Valued Graphs and the Representation Theory of Lie Algebras*, Definitions 3.1
and 7.2 (arXiv:1109.2107v1, Definitions 2.1 and 6.2). We use the representation convention
there with the duality and valuation requirements on a modulation omitted.
-/

public section

open CategoryTheory

universe u v

namespace TauCeti

/-- A division-ring species on `ι`. An arrow from `i` to `j` is a bimodule with left
scalars at `j` and right scalars at `i`. Parallel arrows are combined by direct sum
and an absent arrow has zero bimodule. A finite species has `[Finite ι]`. -/
structure Species (ι : Type v) where
  /-- Vertex division rings. -/
  D : ι → Type u
  [divisionRing : ∀ i, DivisionRing (D i)]
  /-- The bimodule for each ordered pair of vertices, in source–target order. -/
  M : ι → ι → Type u
  [addCommGroup : ∀ i j, AddCommGroup (M i j)]
  [leftModule : ∀ i j, Module (D j) (M i j)]
  [rightModule : ∀ i j, Module (D i)ᵐᵒᵖ (M i j)]
  [commute : ∀ i j, SMulCommClass (D j) (D i)ᵐᵒᵖ (M i j)]
  [finiteLeft : ∀ i j, Module.Finite (D j) (M i j)]
  [finiteRight : ∀ i j, Module.Finite (D i)ᵐᵒᵖ (M i j)]

attribute [instance] Species.divisionRing Species.addCommGroup Species.leftModule
  Species.rightModule Species.commute Species.finiteLeft Species.finiteRight

namespace Species

variable {ι : Type v} (S : Species.{u} ι)

/-- View a single ordered pair as an arrow with its two endpoint rings. -/
abbrev arrowAt (i j : ι) : Arrow.{u} where
  left := S.D j
  right := S.D i
  carrier := S.M i j

/-- Balanced tensor product along the arrow from `i` to `j`. -/
abbrev tensor (i j : ι) : FGModuleCat.{u} (S.D i) ⥤ FGModuleCat.{u} (S.D j) :=
  (S.arrowAt i j).tensorFunctor ((S.arrowAt i j).finiteLeft_def.mpr (S.finiteLeft i j))

/-- Tensoring along an ordered pair is additive. Specializing the arrow instance
here keeps both vertex rings in the types used by the representation category. -/
instance additive_tensor (i j : ι) : (S.tensor i j).Additive :=
  let add (M : Arrow.{u}) (h : M.FiniteLeft) : (M.tensorFunctor h).Additive := inferInstance
  add (S.arrowAt i j) ((S.arrowAt i j).finiteLeft_def.mpr (S.finiteLeft i j))

/-- A zero arrow bimodule gives a zero domain for every structure map at that arrow. -/
theorem isZero_tensor_obj (i j : ι) [Subsingleton (S.M i j)] (X : FGModuleCat.{u} (S.D i)) :
    Limits.IsZero ((S.tensor i j).obj X) := by
  rw [FGModuleCat.isZero_iff_subsingleton, ← Module.finrank_eq_zero_iff_of_free (S.D j)]
  rw [(S.arrowAt i j).finrank_tensorFunctor_obj, Module.finrank_zero_of_subsingleton, zero_mul]

/-- Send a family of vertex spaces to the domains of the structure maps. -/
abbrev tensorSources : ((i : ι) → FGModuleCat.{u} (S.D i)) ⥤
    ((p : ι × ι) → FGModuleCat.{u} (S.D p.2)) :=
  Functor.pi' fun p ↦ Pi.eval _ p.1 ⋙ S.tensor p.1 p.2

/-- A representation with finite-dimensional vertex spaces. For `X : S.Rep` the
vertex spaces are `X.obj i` and the structure maps are `X.hom (i, j)`. A morphism
`f` acts by the vertex maps `f.hom i`. -/
abbrev Rep :=
  Inserter S.tensorSources (Pi.comap (fun i ↦ FGModuleCat.{u} (S.D i)) Prod.snd)

/-- Assemble a representation from its spaces and its maps in source–target order. -/
abbrev repMk (V : ∀ i, FGModuleCat.{u} (S.D i))
    (a : ∀ i j, (S.tensor i j).obj (V i) ⟶ V j) : S.Rep where
  obj := V
  hom p := a p.1 p.2

/-- Assemble a morphism by checking its squares one arrow at a time. -/
abbrev homMk {X Y : S.Rep} (f : ∀ i, X.obj i ⟶ Y.obj i)
    (w : ∀ i j, (S.tensor i j).map (f i) ≫ Y.hom (i, j) = X.hom (i, j) ≫ f j) :
    X ⟶ Y where
  hom := f
  comm := funext fun p ↦ w p.1 p.2

/-- The morphism square for an individual arrow. -/
@[reassoc (attr := simp)]
theorem comm {X Y : S.Rep} (f : X ⟶ Y) (i j : ι) :
    (S.tensor i j).map (f.hom i) ≫ Y.hom (i, j) = X.hom (i, j) ≫ f.hom j :=
  congrFun f.comm (i, j)

/-- Evaluation at a vertex forgets all the other spaces and all arrow maps. -/
@[expose, implicit_reducible, simps! obj map]
def eval (i : ι) : S.Rep ⥤ FGModuleCat.{u} (S.D i) :=
  Inserter.proj _ _ ⋙ Pi.eval _ i

/-- Vertex dimensions over the individual division rings, with integer coordinates
as in the single-arrow reflection formula. -/
noncomputable def dimensionVector (X : S.Rep) : ι → ℤ :=
  fun i ↦ Module.finrank (S.D i) (X.obj i)

-- Simplify reindexing before expanding a coordinate into a rank.
@[simp low]
theorem dimensionVector_apply (X : S.Rep) (i : ι) :
    S.dimensionVector X i = Module.finrank (S.D i) (X.obj i) := (rfl)

/-- Isomorphic representations have the same dimension vector. -/
theorem dimensionVector_eq_of_iso {X Y : S.Rep} (e : X ≅ Y) :
    S.dimensionVector X = S.dimensionVector Y := by
  funext i
  simp only [dimensionVector_apply]
  exact congrArg Nat.cast (FGModuleCat.isoToLinearEquiv ((S.eval i).mapIso e)).finrank_eq

end Species

end TauCeti
