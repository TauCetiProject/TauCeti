/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.RepresentationTheory.Species.Tensor.VertexSpace
import TauCeti.Algebra.Group.Pi.Lemmas
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Representations of a species as modules over its tensor ring

A representation `X` of a species with finitely many vertices gives a left module over the
tensor ring: the product of the vertex spaces, on which the vertex rings act coordinatewise and
an arrow from `i` to `j` reads the coordinate at `i` and writes to the coordinate at `j`.
This is the functor `S.moduleFunctor`. Its value at `X` has the spaces of `X` as vertex spaces
(`S.vertexSpaceEquiv`). The functor is fully faithful, and its essential image consists of
the modules whose vertex spaces are finite dimensional. This gives the equivalence
`S.repEquivalence`.

Oriented cycles and infinite-dimensional tensor rings are allowed. In their presence a finitely
generated module can have infinite-dimensional vertex spaces, for instance the tensor ring of a
loop over itself, so finite generation does not describe the essential image in general.

## Reference

J. Lemay, *Valued Graphs and the Representation Theory of Lie Algebras*, Proposition 7.3
(arXiv:1109.2107v1, Proposition 6.3). The statement there is for finitely generated modules.
We replace these by modules with finite-dimensional vertex spaces, as cycles require.
-/

public noncomputable section

open CategoryTheory MulOpposite

universe u v w

namespace TauCeti.Species

open BalancedTensorProduct

attribute [local instance 100] BalancedTensorProduct.leftModule

variable {ι : Type v} (S : Species.{u} ι)

section Action

variable (X : S.Rep)

/-- The action of an arrow element of a representation, from the space at the source to the
space at the target. -/
def arrowAction (i j : ι) : S.M i j →+ X.obj i →+ X.obj j where
  toFun m :=
    { toFun x := (X.hom (i, j)).hom.hom (tmul ℤ (S.D i) m x)
      map_zero' := by rw [tmul_zero, map_zero]
      map_add' x y := by rw [tmul_add, map_add] }
  map_zero' := AddMonoidHom.ext fun x ↦
    (congrArg (X.hom (i, j)).hom.hom (zero_tmul (k := ℤ) (A := S.D i) x)).trans (map_zero _)
  map_add' m m' := AddMonoidHom.ext fun x ↦
    (congrArg (X.hom (i, j)).hom.hom (add_tmul (k := ℤ) (A := S.D i) m m' x)).trans (map_add _ _ _)

/-- An arrow element acts by the structure map on the corresponding pure tensor. -/
theorem arrowAction_apply (i j : ι) (m : S.M i j) (x : X.obj i) :
    S.arrowAction X i j m x = (X.hom (i, j)).hom.hom (tmul ℤ (S.D i) m x) := (rfl)

/-- The target ring acts on the arrow factor. -/
@[simp]
theorem arrowAction_smul (i j : ι) (d : S.D j) (m : S.M i j) (x : X.obj i) :
    S.arrowAction X i j (d • m) x = d • S.arrowAction X i j m x := by
  rw [arrowAction_apply, arrowAction_apply, ← smul_tmul_left]
  exact (X.hom (i, j)).hom.hom.map_smul d _

/-- The source ring can be moved from the arrow to the vector. -/
@[simp]
theorem arrowAction_op_smul (i j : ι) (d : S.D i) (m : S.M i j) (x : X.obj i) :
    S.arrowAction X i j (op d • m) x = S.arrowAction X i j m (d • x) := by
  rw [arrowAction_apply, arrowAction_apply, balance]

/-- Morphisms of representations commute with the action of arrow elements. -/
theorem hom_arrowAction {X Y : S.Rep} (f : X ⟶ Y) (i j : ι) (m : S.M i j) (x : X.obj i) :
    (f.hom j).hom.hom (S.arrowAction X i j m x) =
      S.arrowAction Y i j m ((f.hom i).hom.hom x) := by
  have h := congrArg (fun g ↦ g.hom.hom (tmul ℤ (S.D i) m x)) (S.comm f i j)
  refine h.symm.trans (congrArg (Y.hom (i, j)).hom.hom ?_)
  exact Arrow.tensorFunctor_map_tmul (S.arrowAt i j) _ (f.hom i) m x

attribute [local instance low] Classical.decEq

/-- An arrow element as an endomorphism of the product of the vertex spaces. It reads the
coordinate at the source and writes to the coordinate at the target. -/
private def arrowEnd (i j : ι) : S.M i j →+ AddMonoid.End (∀ i, X.obj i) :=
  AddMonoidHom.mk' (fun m ↦ AddMonoidHom.mk' (fun x ↦ Pi.single j (S.arrowAction X i j m (x i)))
    fun x y ↦ by rw [Pi.add_apply, map_add, Pi.single_add]) fun m m' ↦ AddMonoidHom.ext fun x ↦
      (congrArg (Pi.single j) (by rw [map_add, add_apply])).trans
        (Pi.single_add (f := fun i ↦ X.obj i) j _ _)

private theorem arrowEnd_apply (i j : ι) (m : S.M i j) (x : ∀ i, X.obj i) :
    S.arrowEnd X i j m x = Pi.single j (S.arrowAction X i j m (x i)) := rfl

private theorem toAddMonoidEnd_apply (s : ∀ i, S.D i) (x : ∀ i, X.obj i) :
    Module.toAddMonoidEnd (∀ i, S.D i) (∀ i, X.obj i) s x = fun i ↦ s i • x i := rfl

/-- The action of the tensor ring on the product of the vertex spaces. -/
private def totalAction : S.TensorRing →+* AddMonoid.End (∀ i, X.obj i) :=
  TensorRing.lift S (Module.toAddMonoidEnd (∀ i, S.D i) (∀ i, X.obj i)) (S.arrowEnd X)
    (fun s i j m ↦ DFunLike.ext _ _ fun x ↦ by
      rw [AddMonoid.End.coe_mul, Function.comp_apply, arrowEnd_apply, arrowEnd_apply,
        arrowAction_smul, toAddMonoidEnd_apply]
      funext k
      obtain rfl | hk := eq_or_ne k j
      · simp
      · simp [hk])
    (fun s i j m ↦ DFunLike.ext _ _ fun x ↦ by
      rw [AddMonoid.End.coe_mul, Function.comp_apply, arrowEnd_apply, arrowEnd_apply,
        arrowAction_op_smul, toAddMonoidEnd_apply])

/-- The module over the tensor ring carried by a representation. Its elements are the families
of vectors at all vertices, accessed through `totalEquiv`. -/
def TotalSpace : Type (max u v) := ∀ i, X.obj i

instance : AddCommGroup (S.TotalSpace X) := inferInstanceAs (AddCommGroup (∀ i, X.obj i))

/-- The tensor ring acts through the vertex rings and the structure maps. -/
@[no_expose] instance : Module S.TensorRing (S.TotalSpace X) :=
  Module.compHom (∀ i, X.obj i) (S.totalAction X)

/-- The coordinates of an element of the total space at the vertices. -/
def totalEquiv : S.TotalSpace X ≃+ ∀ i, X.obj i := AddEquiv.refl _

private theorem totalEquiv_smul (r : S.TensorRing) (x : S.TotalSpace X) :
    S.totalEquiv X (r • x) = S.totalAction X r (S.totalEquiv X x) := rfl

/-- The vertex coefficients act coordinatewise. -/
@[simp]
theorem totalEquiv_base_smul (s : ∀ i, S.D i) (x : S.TotalSpace X) (i : ι) :
    S.totalEquiv X (S.base s • x) i = s i • S.totalEquiv X x i := by
  rw [totalEquiv_smul, totalAction, TensorRing.lift_base, toAddMonoidEnd_apply]

/-- An arrow reads the coordinate at its source and writes to the coordinate at its target. -/
@[simp]
theorem totalEquiv_arrow_smul [DecidableEq ι] (i j : ι) (m : S.M i j) (x : S.TotalSpace X) :
    S.totalEquiv X (S.arrow i j m • x) =
      Pi.single j (S.arrowAction X i j m (S.totalEquiv X x i)) := by
  rw [Pi.single_decidableEq, totalEquiv_smul, totalAction, TensorRing.lift_arrow, arrowEnd_apply]

/-- The coefficients at a vertex act on its coordinate and kill the others. -/
@[simp]
theorem totalEquiv_coefficient_smul [DecidableEq ι] (i : ι) (d : S.D i) (x : S.TotalSpace X) :
    S.totalEquiv X (S.coefficient i d • x) = Pi.single i (d • S.totalEquiv X x i) := by
  funext k
  rw [← base_single, totalEquiv_base_smul]
  obtain rfl | hk := eq_or_ne k i
  · rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk, zero_smul]

/-- The vertex space of the total space at `i` is the space of the representation at `i`. -/
def vertexSpaceEquiv (i : ι) : S.vertexSpace (S.TotalSpace X) i ≃ₗ[S.D i] X.obj i where
  toFun x := S.totalEquiv X x i
  invFun v := ⟨(S.totalEquiv X).symm (Pi.single i v), by
    rw [mem_vertexSpace_iff, ← (S.totalEquiv X).injective.eq_iff, totalEquiv_coefficient_smul,
      AddEquiv.apply_symm_apply, Pi.single_eq_same, one_smul]⟩
  map_add' x y := by rw [AddSubgroup.coe_add, map_add, Pi.add_apply]
  map_smul' d x := by
    rw [coe_smul_vertexSpace, totalEquiv_coefficient_smul, Pi.single_eq_same, RingHom.id_apply]
  left_inv x := Subtype.ext <| (S.totalEquiv X).injective <| by
    conv_rhs => rw [← (S.mem_vertexSpace_iff).mp x.property, totalEquiv_coefficient_smul, one_smul]
    rw [AddEquiv.apply_symm_apply]
  right_inv v := (congrFun ((S.totalEquiv X).apply_symm_apply _) i).trans
    (Pi.single_eq_same (M := fun i ↦ X.obj i) i v)

/-- The comparison of vertex spaces reads off a coordinate. -/
@[simp]
theorem vertexSpaceEquiv_apply (i : ι) (x : S.vertexSpace (S.TotalSpace X) i) :
    S.vertexSpaceEquiv X i x = S.totalEquiv X x i := (rfl)

/-- The inverse comparison extends a vector by zero. -/
@[simp]
theorem totalEquiv_vertexSpaceEquiv_symm [DecidableEq ι] (i : ι) (v : X.obj i) :
    S.totalEquiv X ((S.vertexSpaceEquiv X i).symm v) = Pi.single i v := by
  rw [Pi.single_decidableEq]
  exact (S.totalEquiv X).apply_symm_apply _

/-- An arrow acts on the total space through the structure map of the representation. -/
theorem arrow_smul_vertexSpaceEquiv_symm (i j : ι) (m : S.M i j) (v : X.obj i) :
    S.arrow i j m • ((S.vertexSpaceEquiv X i).symm v : S.TotalSpace X) =
      (S.vertexSpaceEquiv X j).symm (S.arrowAction X i j m v) := by
  apply (S.totalEquiv X).injective
  simp

/-- The dimension vector of a representation consists of the dimensions of the vertex spaces
of its total space. -/
theorem finrank_vertexSpace_totalSpace (i : ι) :
    (Module.finrank (S.D i) (S.vertexSpace (S.TotalSpace X) i) : ℤ) = S.dimensionVector X i := by
  rw [dimensionVector_apply, (S.vertexSpaceEquiv X i).finrank_eq]

/-- All vertex spaces of a total space are finite dimensional. -/
theorem finiteVertexSpaces_totalSpace :
    S.finiteVertexSpaces (ModuleCat.of S.TensorRing (S.TotalSpace X)) :=
  (S.finiteVertexSpaces_iff _).mpr fun i ↦ Module.Finite.equiv (S.vertexSpaceEquiv X i).symm

end Action

section Functor

variable {X Y : S.Rep}

/-- A morphism of representations acts coordinatewise on total spaces. -/
def totalMap (f : X ⟶ Y) : S.TotalSpace X →ₗ[S.TensorRing] S.TotalSpace Y :=
  letI φ : S.TotalSpace X →+ S.TotalSpace Y := (S.totalEquiv Y).symm.toAddMonoidHom.comp
    ((AddMonoidHom.piMap fun i ↦ (f.hom i).hom.hom.toAddMonoidHom).comp
      (S.totalEquiv X).toAddMonoidHom)
  { φ with
    map_smul' := TensorRing.map_smul_of_generators S φ
      (fun s x ↦ (S.totalEquiv Y).injective <| funext fun i ↦ by
        simp [φ])
      (fun i j m x ↦ (S.totalEquiv Y).injective <| funext fun k ↦ by
        classical
        obtain rfl | hk := eq_or_ne k j
        · simp [φ, hom_arrowAction]
        · simp [φ, hk]) }

/-- The coordinates of the image are the images of the coordinates. -/
@[simp]
theorem totalEquiv_totalMap (f : X ⟶ Y) (x : S.TotalSpace X) (i : ι) :
    S.totalEquiv Y (S.totalMap f x) i = (f.hom i).hom.hom (S.totalEquiv X x i) := (rfl)

/-- A morphism of representations can be recovered from its action on total spaces. -/
theorem totalMap_injective : Function.Injective (S.totalMap (X := X) (Y := Y)) := by
  classical
  refine fun f g h ↦ Inserter.hom_ext (funext fun i ↦ FGModuleCat.hom_ext ?_)
  refine LinearMap.ext fun v ↦ ?_
  have := congrArg (fun k ↦ S.totalEquiv Y (k ((S.vertexSpaceEquiv X i).symm v)) i) h
  simpa using this

/-- Every linear map between total spaces comes from a morphism of representations, namely its
restrictions to the vertex spaces. -/
theorem totalMap_surjective : Function.Surjective (S.totalMap (X := X) (Y := Y)) := by
  classical
  intro g
  let φ (i : ι) : X.obj i →ₗ[S.D i] Y.obj i := (S.vertexSpaceEquiv Y i).toLinearMap ∘ₗ
    S.vertexSpaceMap g i ∘ₗ (S.vertexSpaceEquiv X i).symm.toLinearMap
  have hφ (i : ι) (v : X.obj i) : ((S.vertexSpaceEquiv Y i).symm (φ i v) : S.TotalSpace Y) =
      g ((S.vertexSpaceEquiv X i).symm v) := by
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      coe_vertexSpaceMap_apply]
  have hφ' (i j : ι) (m : S.M i j) (v : X.obj i) :
      S.arrowAction Y i j m (φ i v) = φ j (S.arrowAction X i j m v) := by
    apply (S.vertexSpaceEquiv Y j).symm.injective
    apply Subtype.ext
    rw [← arrow_smul_vertexSpaceEquiv_symm, hφ, hφ, ← map_smul, arrow_smul_vertexSpaceEquiv_symm]
  refine ⟨S.homMk (fun i ↦ FGModuleCat.ofHom (φ i)) fun i j ↦ ?_, ?_⟩
  · refine FGModuleCat.hom_ext (LinearMap.toAddMonoidHom_injective (addHom_ext fun m v ↦ ?_))
    exact (congrArg (Y.hom (i, j)).hom.hom (Arrow.tensorFunctor_map_tmul (S.arrowAt i j) _
      (FGModuleCat.ofHom (φ i)) m v)).trans (hφ' i j m v)
  · refine LinearMap.ext fun x ↦ (S.totalEquiv Y).injective (funext fun i ↦ ?_)
    have hx : ((S.vertexSpaceEquiv X i).symm (S.totalEquiv X x i) : S.TotalSpace X) =
        S.coefficient i 1 • x := (S.totalEquiv X).injective (by simp)
    rw [totalEquiv_totalMap]
    calc φ i (S.totalEquiv X x i)
        = S.totalEquiv Y ((S.vertexSpaceEquiv Y i).symm (φ i (S.totalEquiv X x i))) i := by simp
      _ = S.totalEquiv Y (g x) i := by
        rw [hφ, hx, map_smul, totalEquiv_coefficient_smul, Pi.single_eq_same, one_smul]

section OfVertexSpaces

variable [Fintype ι] {N : Type w} [AddCommGroup N] [Module S.TensorRing N]
  (e : ∀ i, X.obj i ≃ₗ[S.D i] S.vertexSpace N i)

/-- Add up the images of the coordinates in the vertex spaces of a module. -/
private def sumCoordinates : S.TotalSpace X →+ N :=
  ∑ i, (S.vertexSpace N i).subtype.comp ((e i).toAddEquiv.toAddMonoidHom.comp
    ((Pi.evalAddMonoidHom _ i).comp (S.totalEquiv X).toAddMonoidHom))

private theorem sumCoordinates_apply (x : S.TotalSpace X) :
    S.sumCoordinates e x = ∑ i, (e i (S.totalEquiv X x i) : N) := by
  simp [sumCoordinates]

private theorem sumCoordinates_bijective : Function.Bijective (S.sumCoordinates e) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun n ↦ ?_⟩
  · refine (S.totalEquiv X).injective (funext fun i ↦ (e i).injective (Subtype.ext ?_))
    have h := congrArg (S.coefficient i 1 • ·) hx
    simp only [sumCoordinates_apply, Finset.smul_sum, smul_zero] at h
    rw [Finset.sum_eq_single i (fun k _ hk ↦ S.coefficient_smul_coe_vertexSpace_of_ne hk.symm 1 _)
      (by simp), (S.mem_vertexSpace_iff).mp (e i (S.totalEquiv X x i)).property] at h
    simpa using h
  · refine ⟨(S.totalEquiv X).symm fun i ↦
      (e i).symm ⟨S.coefficient i 1 • n, S.coefficient_smul_mem_vertexSpace i 1 n⟩, ?_⟩
    simp only [sumCoordinates_apply, AddEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact S.sum_coefficient_one_smul n

/-- A module is the total space of a representation whose spaces are its vertex spaces, with the
matching action of the arrows. -/
private def totalSpaceEquivOfVertexSpaces
    (he : ∀ i j m v, (e j (S.arrowAction X i j m v) : N) = S.arrow i j m • (e i v : N)) :
    S.TotalSpace X ≃ₗ[S.TensorRing] N :=
  (AddEquiv.ofBijective _ (S.sumCoordinates_bijective e)).toLinearEquiv <|
    TensorRing.map_smul_of_generators S (S.sumCoordinates e)
      (fun s x ↦ by
        simp only [sumCoordinates_apply, Finset.smul_sum, totalEquiv_base_smul, map_smul,
          base_smul_coe_vertexSpace])
      (fun i j m x ↦ by
        classical
        rw [sumCoordinates_apply, sumCoordinates_apply, Finset.smul_sum, totalEquiv_arrow_smul,
          Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp),
          Finset.sum_eq_single i
            (fun k _ hk ↦ S.arrow_smul_coe_vertexSpace_of_ne hk.symm m _) (by simp),
          Pi.single_eq_same, he])

end OfVertexSpaces

variable {S} in
/-- A module with finite-dimensional vertex spaces over the tensor ring of a species with finitely
many vertices is the total space of a representation. -/
theorem exists_nonempty_totalSpace_linearEquiv [Finite ι] {N : Type w} [AddCommGroup N]
    [Module S.TensorRing N] (hN : ∀ i, Module.Finite (S.D i) (S.vertexSpace N i)) :
    ∃ X : S.Rep, Nonempty (S.TotalSpace X ≃ₗ[S.TensorRing] N) := by
  let := Fintype.ofFinite ι
  -- Coordinates on the vertex spaces give models in the universe of the division rings.
  let e (i : ι) : (Fin (Module.finrank (S.D i) (S.vertexSpace N i)) → S.D i) ≃ₗ[S.D i]
    S.vertexSpace N i := (Module.finBasis (S.D i) (S.vertexSpace N i)).equivFun.symm
  let X : S.Rep := S.repMk (fun i ↦ FGModuleCat.of (S.D i) _) fun i j ↦
    ConcreteCategory.ofHom ((e j).symm.toLinearMap ∘ₗ S.vertexArrow N i j ∘ₗ
      lTensorLeft ℤ (S.M i j) (S.D j) (e i).toLinearMap)
  refine ⟨X, ⟨S.totalSpaceEquivOfVertexSpaces (X := X) e fun i j m v ↦ ?_⟩⟩
  have h : S.arrowAction X i j m v = (e j).symm (S.vertexArrow N i j
      (lTensorLeft ℤ (S.M i j) (S.D j) (e i).toLinearMap (tmul ℤ (S.D i) m v))) :=
    S.arrowAction_apply X i j m v
  rw [h, LinearEquiv.apply_symm_apply, lTensorLeft_apply, lTensor_tmul, coe_vertexArrow_tmul,
    LinearEquiv.coe_toLinearMap]

/-- The functor sending a representation to its total space, a module over the tensor ring. -/
@[expose, simps! obj map]
def moduleFunctor : S.Rep ⥤ ModuleCat.{max u v} S.TensorRing where
  obj X := ModuleCat.of S.TensorRing (S.TotalSpace X)
  map f := ModuleCat.ofHom (S.totalMap f)
  map_id X := ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    (S.totalEquiv X).injective <| funext fun i ↦ S.totalEquiv_totalMap (𝟙 X) x i
  map_comp {X Y Z} f g := ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    (S.totalEquiv Z).injective <| funext fun i ↦ by
      simp

instance : S.moduleFunctor.Faithful where
  map_injective h := S.totalMap_injective (congrArg ModuleCat.Hom.hom h)

instance : S.moduleFunctor.Full where
  map_surjective g := (S.totalMap_surjective g.hom).imp fun _ h ↦ ModuleCat.hom_ext h

/-- For finitely many vertices the essential image of `moduleFunctor` consists of the modules
with finite-dimensional vertex spaces. -/
theorem essImage_moduleFunctor [Finite ι] : S.moduleFunctor.essImage = S.finiteVertexSpaces := by
  ext N
  constructor
  · rintro ⟨X, ⟨e⟩⟩
    exact S.finiteVertexSpaces.prop_of_iso e (S.finiteVertexSpaces_totalSpace X)
  · intro hN
    obtain ⟨X, ⟨e⟩⟩ := exists_nonempty_totalSpace_linearEquiv ((S.finiteVertexSpaces_iff N).mp hN)
    exact ⟨X, ⟨e.toModuleIso⟩⟩

/-- `moduleFunctor` with values in the modules with finite-dimensional vertex spaces. -/
abbrev finiteModuleFunctor :
    S.Rep ⥤ (finiteVertexSpaces.{u, v, max u v} S).FullSubcategory :=
  S.finiteVertexSpaces.lift S.moduleFunctor S.finiteVertexSpaces_totalSpace

/-- For finitely many vertices `finiteModuleFunctor` is an equivalence. -/
instance [Finite ι] : S.finiteModuleFunctor.IsEquivalence where
  faithful := .of_comp_iso (S.finiteVertexSpaces.liftCompιIso S.moduleFunctor _)
  full := .of_comp_faithful_iso (S.finiteVertexSpaces.liftCompιIso S.moduleFunctor _)
  essSurj := (S.finiteVertexSpaces.essSurj_lift_iff S.moduleFunctor _).mpr
    S.essImage_moduleFunctor.ge

/-- **Representations of a species are modules over its tensor ring.** For finitely many
vertices, finite-dimensional representations are equivalent to the modules over the tensor ring
with finite-dimensional vertex spaces. Oriented cycles are allowed. -/
def repEquivalence [Finite ι] :
    S.Rep ≌ (finiteVertexSpaces.{u, v, max u v} S).FullSubcategory :=
  S.finiteModuleFunctor.asEquivalence

/-- The equivalence sends a representation to its total space. -/
@[simp]
theorem repEquivalence_functor [Finite ι] : S.repEquivalence.functor = S.finiteModuleFunctor :=
  (rfl)

end Functor

end TauCeti.Species
