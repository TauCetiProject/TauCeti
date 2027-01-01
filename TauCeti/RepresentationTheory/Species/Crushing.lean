/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Quiver.Subquiver
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import TauCeti.LinearAlgebra.FreeModule.RegularRightModule
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.DirectSum
public import TauCeti.RepresentationTheory.Species.Cartan
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Crushing parallel arrows of a species

A `QuiverSpecies` assigns a bimodule to each individual arrow of a quiver.
Its representations have one structure map per arrow. When each pair of vertices
has finitely many arrows, `QuiverSpecies.crush` combines their bimodules by direct
sum to give a `Species`. The two valuations add separately.

The comparison uses `BalancedTensorProduct.directSumLeftHomEquiv` at each ordered
pair. Restriction to every summand detects the commuting square for the sum, so
both functors keep the vertex spaces and vertex maps. Loops and empty arrow
families are allowed.

## Reference

J. Lemay, *Valued Graphs and the Representation Theory of Lie Algebras*,
Definitions 6.3 and 7.2 (arXiv:1109.2107v1, Definitions 5.3 and 6.2).
We use the bimodule and representation constructions without a modulation hypothesis.
-/

public section

open CategoryTheory _root_.DirectSum TauCeti.BalancedTensorProduct

universe u v w

namespace TauCeti

/-- A division-ring species before parallel arrows have been combined. Each arrow
`a : i ⟶ j` carries a bimodule with left scalars at `j` and right scalars at `i`. -/
structure QuiverSpecies (ι : Type v) [Quiver.{w} ι] where
  /-- The division ring at each vertex. -/
  D : ι → Type (max u w)
  [divisionRing : ∀ i, DivisionRing (D i)]
  /-- The bimodule on each individual arrow. -/
  M : ∀ i j : ι, (i ⟶ j) → Type (max u w)
  [addCommGroup : ∀ i j a, AddCommGroup (M i j a)]
  [leftModule : ∀ i j a, Module (D j) (M i j a)]
  [rightModule : ∀ i j a, Module (D i)ᵐᵒᵖ (M i j a)]
  [commute : ∀ i j a, SMulCommClass (D j) (D i)ᵐᵒᵖ (M i j a)]
  [finiteLeft : ∀ i j a, Module.Finite (D j) (M i j a)]
  [finiteRight : ∀ i j a, Module.Finite (D i)ᵐᵒᵖ (M i j a)]

attribute [instance] QuiverSpecies.divisionRing QuiverSpecies.addCommGroup
  QuiverSpecies.leftModule QuiverSpecies.rightModule QuiverSpecies.commute
  QuiverSpecies.finiteLeft QuiverSpecies.finiteRight

namespace QuiverSpecies

variable {ι : Type v} [Quiver.{w} ι] (S : QuiverSpecies.{u} ι)

/-- The bimodule on a single arrow with its two endpoint division rings. -/
abbrev arrowAt {i j : ι} (a : i ⟶ j) : Species.Arrow.{max u w} where
  left := S.D j
  right := S.D i
  carrier := S.M i j a

/-- Tensor along an individual arrow, balancing over the source division ring. -/
abbrev tensor {i j : ι} (a : i ⟶ j) :
    FGModuleCat.{max u w} (S.D i) ⥤ FGModuleCat.{max u w} (S.D j) :=
  (S.arrowAt a).tensorFunctor ((S.arrowAt a).finiteLeft_def.mpr (S.finiteLeft i j a))

/-- The family of sources of the structure maps, indexed by individual arrows. -/
abbrev tensorSources : ((i : ι) → FGModuleCat.{max u w} (S.D i)) ⥤
    ((a : Quiver.Total ι) → FGModuleCat.{max u w} (S.D a.right)) :=
  Functor.pi' fun a ↦ Pi.eval _ a.left ⋙ S.tensor a.hom

/-- Representations with finite-dimensional vertex spaces. The map on `a : i ⟶ j`
is `X.hom ⟨i, j, a⟩`, and the morphism square is checked separately for each arrow. -/
abbrev Rep :=
  Inserter S.tensorSources (Pi.comap (fun i ↦ FGModuleCat.{max u w} (S.D i)) Quiver.Total.right)

/-- Assemble a representation from its vertex spaces and individual structure maps. -/
abbrev repMk (V : ∀ i, FGModuleCat.{max u w} (S.D i))
    (h : ∀ i j (a : i ⟶ j), (S.tensor a).obj (V i) ⟶ V j) : S.Rep where
  obj := V
  hom a := h a.left a.right a.hom

/-- Assemble a morphism from its vertex maps and one commuting square per arrow. -/
abbrev homMk {X Y : S.Rep} (f : ∀ i, X.obj i ⟶ Y.obj i)
    (h : ∀ i j (a : i ⟶ j), (S.tensor a).map (f i) ≫ Y.hom ⟨i, j, a⟩ =
      X.hom ⟨i, j, a⟩ ≫ f j) : X ⟶ Y where
  hom := f
  comm := funext fun a ↦ h a.left a.right a.hom

/-- The commuting square at an individual arrow. -/
@[reassoc (attr := simp)]
theorem comm {X Y : S.Rep} (f : X ⟶ Y) {i j : ι} (a : i ⟶ j) :
    (S.tensor a).map (f.hom i) ≫ Y.hom ⟨i, j, a⟩ = X.hom ⟨i, j, a⟩ ≫ f.hom j :=
  congrFun f.comm ⟨i, j, a⟩

/-- Dimensions over the vertex division rings, in the coordinates of `Species.dimensionVector`. -/
noncomputable def dimensionVector (X : S.Rep) : ι → ℤ :=
  fun i ↦ Module.finrank (S.D i) (X.obj i)

@[simp low]
theorem dimensionVector_apply (X : S.Rep) (i : ι) :
    S.dimensionVector X i = Module.finrank (S.D i) (X.obj i) := (rfl)

/-- Isomorphic representations have the same dimension vector, even with infinitely
many parallel arrows. -/
theorem dimensionVector_eq_of_iso {X Y : S.Rep} (e : X ≅ Y) :
    S.dimensionVector X = S.dimensionVector Y := by
  funext i
  let ev : S.Rep ⥤ FGModuleCat.{max u w} (S.D i) := Inserter.proj _ _ ⋙ Pi.eval _ i
  simp only [dimensionVector_apply]
  exact congrArg Nat.cast (FGModuleCat.isoToLinearEquiv (ev.mapIso e)).finrank_eq

/-- Combine the bimodules on parallel arrows, including the empty sum at an absent edge. -/
abbrev crush [∀ i j : ι, Finite (i ⟶ j)] : Species.{max u w} ι where
  D := S.D
  M i j := ⨁ a : i ⟶ j, S.M i j a

/-- Both ranks of a crushed edge are sums over its original arrows, with source rank first. -/
theorem valuation_crush [∀ i j : ι, Fintype (i ⟶ j)] (i j : ι) :
    S.crush.valuation i j =
      ∑ a : i ⟶ j, (Module.finrank (S.D i)ᵐᵒᵖ (S.M i j a), Module.finrank (S.D j) (S.M i j a)) := by
  apply Prod.ext <;> simp [crush, Prod.fst_sum, Prod.snd_sum]

variable [∀ i j : ι, Finite (i ⟶ j)]
variable {i j : ι}

/-- A structure map for the crushed arrow amounts to one for each original arrow. -/
noncomputable def crushHomEquiv (i j : ι) (V : FGModuleCat.{max u w} (S.D i))
    (W : FGModuleCat.{max u w} (S.D j)) :
    ((S.crush.tensor i j).obj V ⟶ W) ≃ (∀ a : i ⟶ j, (S.tensor a).obj V ⟶ W) :=
  ConcreteCategory.homEquiv.trans <|
    (directSumLeftHomEquiv ℤ (S.D i) (S.D j) (S.M i j) V W).toEquiv.trans <|
      Equiv.piCongrRight fun a ↦
        (ConcreteCategory.homEquiv (X := (S.tensor a).obj V) (Y := W)).symm

variable {V V' : FGModuleCat.{max u w} (S.D i)} {W W' : FGModuleCat.{max u w} (S.D j)}

/-- The component at an arrow is restriction along the inclusion of that summand. -/
@[simp]
theorem crushHomEquiv_tmul [DecidableEq (i ⟶ j)] (f : (S.crush.tensor i j).obj V ⟶ W)
    (a : i ⟶ j) (m : S.M i j a) (x : V) :
    (S.crushHomEquiv i j V W f a).hom.hom (tmul ℤ (S.D i) m x) =
      f.hom.hom (tmul ℤ (S.D i) (DirectSum.of (S.M i j) a m) x) :=
  directSumLeftHomEquiv_tmul ℤ (S.D i) (S.D j) (S.M i j) V W f.hom.hom a m x

/-- On each summand the combined map evaluates as the given component. -/
@[simp]
theorem crushHomEquiv_symm_tmul [DecidableEq (i ⟶ j)]
    (f : ∀ a : i ⟶ j, (S.tensor a).obj V ⟶ W) (a : i ⟶ j) (m : S.M i j a) (x : V) :
    ((S.crushHomEquiv i j V W).symm f).hom.hom
      (tmul ℤ (S.D i) (DirectSum.of (S.M i j) a m) x) =
      (f a).hom.hom (tmul ℤ (S.D i) m x) := by
  rw [← crushHomEquiv_tmul, Equiv.apply_symm_apply]

/-- Restriction is natural in the source space. -/
@[simp]
theorem crushHomEquiv_map_comp (g : V ⟶ V') (f : (S.crush.tensor i j).obj V' ⟶ W) (a : i ⟶ j) :
    S.crushHomEquiv i j V W ((S.crush.tensor i j).map g ≫ f) a =
      (S.tensor a).map g ≫ S.crushHomEquiv i j V' W f a := by
  classical
  refine FGModuleCat.hom_ext (LinearMap.toAddMonoidHom_injective
    (BalancedTensorProduct.addHom_ext fun m x ↦ ?_))
  simp only [LinearMap.toAddMonoidHom_coe, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
  rw [crushHomEquiv_tmul, FGModuleCat.hom_hom_comp, LinearMap.comp_apply,
    Species.Arrow.tensorFunctor_map_tmul, Species.Arrow.tensorFunctor_map_tmul, crushHomEquiv_tmul]

/-- Restriction is natural in the target space. -/
@[simp]
theorem crushHomEquiv_comp (f : (S.crush.tensor i j).obj V ⟶ W) (g : W ⟶ W') (a : i ⟶ j) :
    S.crushHomEquiv i j V W' (f ≫ g) a = S.crushHomEquiv i j V W f a ≫ g := by
  classical
  refine FGModuleCat.hom_ext (LinearMap.toAddMonoidHom_injective
    (BalancedTensorProduct.addHom_ext fun m x ↦ ?_))
  simp only [LinearMap.toAddMonoidHom_coe]
  rw [crushHomEquiv_tmul, FGModuleCat.hom_hom_comp, FGModuleCat.hom_hom_comp]
  simp only [LinearMap.comp_apply]
  rw [crushHomEquiv_tmul]

/-- A square for an arrow sum commutes exactly when all its component squares do. -/
theorem crush_comm_iff (p : V ⟶ V') (q : W ⟶ W')
    (f : (S.crush.tensor i j).obj V ⟶ W) (g : (S.crush.tensor i j).obj V' ⟶ W') :
    (S.crush.tensor i j).map p ≫ g = f ≫ q ↔
      ∀ a : i ⟶ j, (S.tensor a).map p ≫ S.crushHomEquiv i j V' W' g a =
        S.crushHomEquiv i j V W f a ≫ q := by
  rw [← (S.crushHomEquiv i j V W').injective.eq_iff, funext_iff]
  exact forall_congr' fun a ↦ by rw [crushHomEquiv_map_comp, crushHomEquiv_comp]

noncomputable section

-- The functors compute on vertices so that the component formulas have matching endpoints.
/-- Combine the structure maps on parallel arrows, leaving the vertex spaces and maps fixed. -/
@[expose, implicit_reducible]
def crushFunctor : S.Rep ⥤ S.crush.Rep where
  obj X := S.crush.repMk X.obj fun i j ↦
    (S.crushHomEquiv i j (X.obj i) (X.obj j)).symm fun a ↦ X.hom ⟨i, j, a⟩
  map {X Y} f := S.crush.homMk f.hom fun i j ↦ by
    apply (S.crush_comm_iff (i := i) (j := j) (f.hom i) (f.hom j) _ _).mpr
    intro a
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact S.comm f a
  map_id _ := Inserter.hom_ext rfl
  map_comp _ _ := Inserter.hom_ext rfl

/-- Separate a structure map on a direct sum into its restrictions to individual arrows. -/
@[expose, implicit_reducible]
def expandFunctor : S.crush.Rep ⥤ S.Rep where
  obj X := S.repMk X.obj fun i j ↦ S.crushHomEquiv i j (X.obj i) (X.obj j) (X.hom (i, j))
  map f := S.homMk f.hom fun i j ↦ (S.crush_comm_iff _ _ _ _).mp (S.crush.comm f i j)
  map_id _ := Inserter.hom_ext rfl
  map_comp _ _ := Inserter.hom_ext rfl

@[simp]
theorem crushFunctor_obj_obj (X : S.Rep) (i : ι) :
    (S.crushFunctor.obj X).obj i = X.obj i := (rfl)

@[simp]
theorem crushFunctor_obj_hom (X : S.Rep) (i j : ι) :
    (S.crushFunctor.obj X).hom (i, j) =
      (S.crushHomEquiv i j (X.obj i) (X.obj j)).symm fun a ↦ X.hom ⟨i, j, a⟩ := (rfl)

@[simp]
theorem crushFunctor_map_hom {X Y : S.Rep} (f : X ⟶ Y) (i : ι) :
    (S.crushFunctor.map f).hom i = f.hom i := (rfl)

@[simp]
theorem expandFunctor_obj_obj (X : S.crush.Rep) (i : ι) :
    (S.expandFunctor.obj X).obj i = X.obj i := (rfl)

@[simp]
theorem expandFunctor_obj_hom (X : S.crush.Rep) (a : i ⟶ j) :
    (S.expandFunctor.obj X).hom ⟨i, j, a⟩ =
      S.crushHomEquiv i j (X.obj i) (X.obj j) (X.hom (i, j)) a := (rfl)

@[simp]
theorem expandFunctor_map_hom {X Y : S.crush.Rep} (f : X ⟶ Y) (i : ι) :
    (S.expandFunctor.map f).hom i = f.hom i := (rfl)

-- Evaluate on pure tensors before unfolding the individual structure maps.
/-- The combined map on a tensor supported at a single arrow. -/
@[simp↓]
theorem crushFunctor_obj_hom_tmul (X : S.Rep) [DecidableEq (i ⟶ j)] (a : i ⟶ j)
    (m : S.M i j a) (x : X.obj i) :
    ((S.crushFunctor.obj X).hom (i, j)).hom.hom
      (tmul ℤ (S.D i) (DirectSum.of (S.M i j) a m) x) =
      (X.hom ⟨i, j, a⟩).hom.hom (tmul ℤ (S.D i) m x) := by
  rw [crushFunctor_obj_hom, crushHomEquiv_symm_tmul]

/-- Restriction evaluates by including the arrow bimodule into the direct sum. -/
@[simp↓]
theorem expandFunctor_obj_hom_tmul (X : S.crush.Rep) [DecidableEq (i ⟶ j)] (a : i ⟶ j)
    (m : S.M i j a) (x : X.obj i) :
    ((S.expandFunctor.obj X).hom ⟨i, j, a⟩).hom.hom (tmul ℤ (S.D i) m x) =
      (X.hom (i, j)).hom.hom (tmul ℤ (S.D i) (DirectSum.of (S.M i j) a m) x) := by
  rw [expandFunctor_obj_hom, crushHomEquiv_tmul]

-- Simplify composites before rewriting either functor's structure maps.
/-- Restricting the combined structure map recovers each original arrow. -/
@[simp high]
theorem expandFunctor_obj_crushFunctor_obj_hom (X : S.Rep) (a : i ⟶ j) :
    (S.expandFunctor.obj (S.crushFunctor.obj X)).hom ⟨i, j, a⟩ = X.hom ⟨i, j, a⟩ :=
  congrFun ((S.crushHomEquiv i j (X.obj i) (X.obj j)).apply_symm_apply
    fun b ↦ X.hom ⟨i, j, b⟩) a

/-- A structure map is recovered by combining its restrictions. -/
@[simp high]
theorem crushFunctor_obj_expandFunctor_obj_hom (X : S.crush.Rep) (i j : ι) :
    (S.crushFunctor.obj (S.expandFunctor.obj X)).hom (i, j) = X.hom (i, j) :=
  (S.crushHomEquiv i j (X.obj i) (X.obj j)).symm_apply_apply (X.hom (i, j))

/-- Crushing preserves the dimension vector over the vertex division rings. -/
@[simp]
theorem dimensionVector_crushFunctor_obj (X : S.Rep) :
    S.crush.dimensionVector (S.crushFunctor.obj X) = S.dimensionVector X := by
  funext i
  rw [Species.dimensionVector_apply, dimensionVector_apply]
  rfl

/-- Expanding preserves the dimension vector over the vertex division rings. -/
@[simp]
theorem dimensionVector_expandFunctor_obj (X : S.crush.Rep) :
    S.dimensionVector (S.expandFunctor.obj X) = S.crush.dimensionVector X := by
  funext i
  rw [dimensionVector_apply, Species.dimensionVector_apply]
  rfl

-- Expose the functors so the component formulas below have matching vertex spaces.
/-- Crushing parallel arrows gives an equivalence of representation categories.
The unit and counit have identity maps at every vertex. -/
@[expose, implicit_reducible, simps functor inverse]
def crushEquivalence : S.Rep ≌ S.crush.Rep :=
  -- Both composites fix vertex spaces and vertex maps. Only the structure map changes.
  let component {C : Type _} {D : Type _} [Category.{_} C] [Category.{_} D]
      {F G : C ⥤ D} (X : Inserter F G) (h : F.obj X.obj ⟶ G.obj X.obj)
      (e : h = X.hom) : ({ obj := X.obj, hom := h } : Inserter F G) ≅ X :=
    Inserter.mkIso (Iso.refl X.obj) (by simp [e])
  let naturality {V W : (k : ι) → FGModuleCat.{max u w} (S.D k)} (f : V ⟶ W) :
      f ≫ 𝟙 W = 𝟙 V ≫ f := by simp
  { functor := S.crushFunctor
    inverse := S.expandFunctor
    unitIso := NatIso.ofComponents (fun X ↦
      (component X (S.expandFunctor.obj (S.crushFunctor.obj X)).hom
        (funext fun a ↦ S.expandFunctor_obj_crushFunctor_obj_hom X a.hom)).symm)
      fun f ↦ Inserter.hom_ext (naturality f.hom)
    counitIso := NatIso.ofComponents (fun X ↦
      component X (S.crushFunctor.obj (S.expandFunctor.obj X)).hom
        (funext fun p ↦ S.crushFunctor_obj_expandFunctor_obj_hom X p.1 p.2))
      fun f ↦ Inserter.hom_ext (naturality f.hom)
    functor_unitIso_comp X := Inserter.hom_ext (Category.id_comp _) }

@[simp]
theorem crushEquivalence_unitIso_hom_app_hom (X : S.Rep) (i : ι) :
    (S.crushEquivalence.unitIso.hom.app X).hom i = 𝟙 (X.obj i) := (rfl)

@[simp]
theorem crushEquivalence_unitIso_inv_app_hom (X : S.Rep) (i : ι) :
    (S.crushEquivalence.unitIso.inv.app X).hom i = 𝟙 (X.obj i) := (rfl)

@[simp]
theorem crushEquivalence_counitIso_hom_app_hom (X : S.crush.Rep) (i : ι) :
    (S.crushEquivalence.counitIso.hom.app X).hom i = 𝟙 (X.obj i) := (rfl)

@[simp]
theorem crushEquivalence_counitIso_inv_app_hom (X : S.crush.Rep) (i : ι) :
    (S.crushEquivalence.counitIso.inv.app X).hom i = 𝟙 (X.obj i) := (rfl)

end

section Regular

variable (ι : Type v) [Quiver.{w} ι] (D : Type (max u w)) [DivisionRing D]

/-- Put the same division ring at every vertex and its regular bimodule on each arrow. -/
abbrev regular : QuiverSpecies.{u} ι where
  D _ := D
  M _ _ _ := D

/-- With regular arrow bimodules both ranks count the arrows from source to target. -/
@[simp]
theorem valuation_crush_regular [∀ i j : ι, Fintype (i ⟶ j)] (i j : ι) :
    (regular ι D).crush.valuation i j =
      (Fintype.card (i ⟶ j), Fintype.card (i ⟶ j)) := by
  rw [valuation_crush]
  apply Prod.ext <;> simp [regular]

end Regular

end QuiverSpecies

end TauCeti
