/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.GradedPair.Window.Basic
public import TauCeti.RepresentationTheory.Quiver.Representation.ExtendByZero

/-!
# Enlargement of finite windows for graded pairs

Including a graded pair in a larger window extends its line-quiver representation by zero.
Restriction back to the original window recovers the original representation, naturally in
morphisms. The same extension and restriction operate on finite-dimensional representations.
-/

public noncomputable section

open CategoryTheory
open scoped ModuleCat

namespace TauCeti.GradedPair.InWindow

variable {w : NonemptyInterval ℤ} {d : StepDirection} {P Q : InWindow w d}

section Enlargement

open StepDirection

variable {W : NonemptyInterval ℤ}

/-- Include a window into a larger window by matching the integer degrees of its vertices and
sending each arrow to the corresponding consecutive-degree arrow. -/
@[implicit_reducible]
def windowEmbedding (d : StepDirection) (h : w ≤ W) :
    QuiverEmbedding (WindowVertex w) (WindowVertex W) :=
  let atDegree (i : WindowVertex w) := ((d.mem_range_windowDegree_iff W).2
    (NonemptyInterval.coe_subset_coe.mpr h (d.windowDegree_mem w i))).choose
  have atDegree_eq (i : WindowVertex w) : d.windowDegree W (atDegree i) = d.windowDegree w i :=
    ((d.mem_range_windowDegree_iff W).2
      (NonemptyInterval.coe_subset_coe.mpr h (d.windowDegree_mem w i))).choose_spec
  { obj := atDegree
    map := fun {i j} e ↦
      ((d.nonempty_hom_iff_windowDegree_eq_add_step W (atDegree i) (atDegree j)).2 (by
        rw [atDegree_eq i, atDegree_eq j]
        exact d.windowDegree_arrow w e)).some
    obj_injective := fun {i j} hij ↦ d.windowDegree_injective w <|
      (atDegree_eq i).symm.trans ((congrArg (d.windowDegree W) hij).trans (atDegree_eq j))
    map_injective := fun _ ↦ Subsingleton.elim _ _ }

@[simp]
theorem windowDegree_windowEmbedding_obj (d : StepDirection) (h : w ≤ W) (i : WindowVertex w) :
    d.windowDegree W ((windowEmbedding d h).obj i) = d.windowDegree w i := by
  exact ((d.mem_range_windowDegree_iff W).2
    (NonemptyInterval.coe_subset_coe.mpr h (d.windowDegree_mem w i))).choose_spec

/-- The image of a window embedding consists of the vertices whose degrees lie in the smaller
window. -/
@[simp↓]
theorem mem_range_windowEmbedding_obj_iff (d : StepDirection) (h : w ≤ W) (j : WindowVertex W) :
    j ∈ Set.range (windowEmbedding d h).obj ↔ d.windowDegree W j ∈ w := by
  constructor
  · rintro ⟨i, rfl⟩
    simpa only [windowDegree_windowEmbedding_obj] using d.windowDegree_mem w i
  · intro hj
    obtain ⟨i, hi⟩ := (d.mem_range_windowDegree_iff w).2 hj
    exact ⟨i, d.windowDegree_injective W ((windowDegree_windowEmbedding_obj d h i).trans hi)⟩

/-- Include a graded pair supported in a smaller window into the category for the larger window.
The carrier is definitionally the same, so operators and intertwiners act on the original
coordinate spaces. -/
@[expose, implicit_reducible]
def enlargeFunctor (d : StepDirection) (h : w ≤ W) : InWindow w d ⥤ InWindow W d where
  obj P := ⟨P.space, P.pair, fun i ↦ NonemptyInterval.coe_subset_coe.mpr h (P.degree_mem i)⟩
  map f := ⟨f.toLinearMap, f.isHomogeneous, f.intertwines⟩
  map_id _ := Hom.ext rfl
  map_comp _ _ := Hom.ext rfl

/-- Enlarging the window preserves the graded coordinate space. -/
@[simp]
theorem enlargeFunctor_obj_space (h : w ≤ W) (P : InWindow w d) :
    ((enlargeFunctor d h).obj P).space = P.space :=
  (rfl)

/-- Enlarging the window preserves the homogeneous operator. -/
@[simp]
theorem enlargeFunctor_obj_pair_operator (h : w ≤ W) (P : InWindow w d) :
    ((enlargeFunctor d h).obj P).pair.operator = P.pair.operator :=
  (rfl)

/-- The enlargement of a morphism has the same underlying linear map. -/
@[simp]
theorem enlargeFunctor_map_toLinearMap (h : w ≤ W) (f : P ⟶ Q) :
    ((enlargeFunctor d h).map f).toLinearMap = f.toLinearMap :=
  (rfl)

/-- The new vertices of an enlarged window have zero space. -/
@[simp]
theorem enlargeFunctor_grade_eq_bot (h : w ≤ W) (P : InWindow w d) (j : WindowVertex W)
    (hj : d.windowDegree W j ∉ w) :
    ((enlargeFunctor d h).obj P).space.grade (d.windowDegree W j) = ⊥ :=
  P.grade_eq_bot hj

/-- An arrow incident to a newly added vertex is a zero map. -/
@[simp]
theorem enlargeFunctor_arrowMap_eq_zero (h : w ≤ W) (P : InWindow w d) {i j : WindowVertex W}
    (e : i ⟶ j) (he : d.windowDegree W i ∉ w ∨ d.windowDegree W j ∉ w) :
    ((enlargeFunctor d h).obj P).arrowMap e = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rcases he with hi | hj
  · have hx : (x.val : P.space.Carrier) = 0 := P.eq_zero_of_notMem hi x
    rw [coe_arrowMap, hx, map_zero]
    rfl
  · exact P.eq_zero_of_notMem hj (((enlargeFunctor d h).obj P).arrowMap e x)

/-- Restrict representations along the inclusion of a smaller window. The vertex spaces reduce
to the original spaces at the included vertices, so the component maps have the original types. -/
@[expose, implicit_reducible]
def restrictRepFunctor (d : StepDirection) (h : w ≤ W) : FiniteRep W ⥤ FiniteRep w :=
  let F := Paths.lift ((windowEmbedding d h).toPrefunctor ⋙q Paths.of (WindowVertex W))
  let G := (Functor.whiskeringLeft (Paths (WindowVertex w)) (Paths (WindowVertex W))
    (ModuleCat ℂ)).obj F
  ObjectProperty.lift _ (ObjectProperty.ι (IsFinDim ℂ (WindowVertex W)) ⋙ G)
    (fun M ↦ isFinDim_iff.2 fun i ↦ isFinDim_iff.1 M.property (F.obj i))

/-- A vertex of the restriction has the space of its image in the larger window. -/
@[simp]
theorem restrictRepFunctor_obj_obj_obj (d : StepDirection) (h : w ≤ W) (M : FiniteRep W)
    (i : Paths (WindowVertex w)) :
    ((restrictRepFunctor d h).obj M).obj.obj i = M.obj.obj ((windowEmbedding d h).obj i) :=
  (rfl)

/-- The restriction sends an arrow to the map of its image in the larger window. -/
@[simp]
theorem restrictRepFunctor_obj_obj_map_arrow (d : StepDirection) (h : w ≤ W) (M : FiniteRep W)
    {i j : WindowVertex w} (e : i ⟶ j) :
    ((restrictRepFunctor d h).obj M).obj.map e.toPath =
      M.obj.map ((windowEmbedding d h).map e).toPath :=
  congrArg (fun p ↦ M.obj.map p)
    (Paths.lift_toPath ((windowEmbedding d h).toPrefunctor ⋙q Paths.of (WindowVertex W)) e)

/-- A restricted morphism acts by the original component at the image vertex. -/
@[simp]
theorem restrictRepFunctor_map_hom_app (d : StepDirection) (h : w ≤ W) {M N : FiniteRep W}
    (f : M ⟶ N) (i : Paths (WindowVertex w)) :
    ((restrictRepFunctor d h).map f).hom.app i = f.hom.app ((windowEmbedding d h).obj i) :=
  (rfl)

/-- Extend a finite-dimensional representation by zero along the inclusion of windows. -/
@[expose, implicit_reducible]
def extendRepFunctor (d : StepDirection) (h : w ≤ W) : FiniteRep w ⥤ FiniteRep W :=
  ObjectProperty.lift _
    (ObjectProperty.ι (IsFinDim ℂ (WindowVertex w)) ⋙
      (windowEmbedding d h).extendByZeroFunctor ℂ)
    (fun M ↦ by
      dsimp only [Functor.comp_obj, ObjectProperty.ι_obj]
      rw [QuiverEmbedding.extendByZeroFunctor_obj]
      exact (windowEmbedding d h).isFinDim_extendByZeroRep M.property)

/-- Forgetting finite dimensionality recovers the existing extension-by-zero functor object. -/
@[simp]
theorem extendRepFunctor_obj_obj (d : StepDirection) (h : w ≤ W) (M : FiniteRep w) :
    ((extendRepFunctor d h).obj M).obj =
      ((windowEmbedding d h).extendByZeroFunctor ℂ).obj M.obj :=
  (rfl)

/-- The extension of a morphism is the existing extension-by-zero natural transformation. -/
@[simp]
theorem extendRepFunctor_map_hom (d : StepDirection) (h : w ≤ W) {M N : FiniteRep w}
    (f : M ⟶ N) :
    ((extendRepFunctor d h).map f).hom =
      ((windowEmbedding d h).extendByZeroFunctor ℂ).map f.hom :=
  (rfl)

private def extendRestrictRepIso (d : StepDirection) (h : w ≤ W) (M : FiniteRep w) :
    ((restrictRepFunctor d h).obj ((extendRepFunctor d h).obj M)).obj ≅ M.obj :=
  let φ := windowEmbedding d h
  let F := Paths.lift (φ.toPrefunctor ⋙q Paths.of (WindowVertex W))
  Functor.isoWhiskerLeft F (eqToIso (φ.extendByZeroFunctor_obj (M := M.obj))) ≪≫
    Paths.liftNatIso (fun i ↦ (φ.extendByZeroRepVertexSpaceEquiv M.obj i).toModuleIso)
      (fun {i j} e ↦ by
        dsimp only [F]
        erw [Functor.comp_map, Paths.lift_toPath]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        -- Read composition through the vertex equivalences before applying the arrow formula.
        change φ.extendByZeroRepVertexSpaceEquiv M.obj j
          (QuiverRep.mapₗ ℂ _ (φ.extendByZeroRep M.obj) (φ.map e).toPath x) =
          (M.obj.map e.toPath) (φ.extendByZeroRepVertexSpaceEquiv M.obj i x)
        erw [QuiverEmbedding.extendByZeroRepVertexSpaceEquiv_apply,
          QuiverEmbedding.extendByZeroRepFiberEquiv_map_apply,
          QuiverEmbedding.extendByZeroMap_map_apply,
          QuiverEmbedding.extendByZeroRepVertexSpaceEquiv_apply]
        rfl)

/-- Extending a finite representation by zero and restricting back recovers it naturally. -/
def extendRestrictIso (d : StepDirection) (h : w ≤ W) :
    extendRepFunctor d h ⋙ restrictRepFunctor d h ≅ 𝟭 (FiniteRep w) :=
  NatIso.ofComponents (fun M ↦ ObjectProperty.isoMk _ (extendRestrictRepIso d h M))
    (fun {M N} f ↦ by
      apply ObjectProperty.hom_ext
      apply NatTrans.ext
      funext i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      simp only [Functor.comp_map, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
        restrictRepFunctor_map_hom_app, extendRepFunctor_map_hom, extendRestrictRepIso,
        ModuleCat.comp_apply]
      exact (windowEmbedding d h).extendByZeroFunctor_map_app_apply f.hom i x)

/-- At a retained vertex, the round trip evaluates the unique fiber coordinate. -/
@[simp]
theorem extendRestrictIso_hom_app (d : StepDirection) (h : w ≤ W) (M : FiniteRep w)
    (i : Paths (WindowVertex w)) :
    ((extendRestrictIso d h).hom.app M).hom.app i =
      (eqToHom ((windowEmbedding d h).extendByZeroFunctor_obj (M := M.obj))).app
        ((windowEmbedding d h).obj i) ≫
      ((windowEmbedding d h).extendByZeroRepVertexSpaceEquiv M.obj i).toModuleIso.hom :=
  (rfl)

/-- The inverse round trip inserts the vector into the unique fiber coordinate. -/
@[simp]
theorem extendRestrictIso_inv_app (d : StepDirection) (h : w ≤ W) (M : FiniteRep w)
    (i : Paths (WindowVertex w)) :
    ((extendRestrictIso d h).inv.app M).hom.app i =
      ((windowEmbedding d h).extendByZeroRepVertexSpaceEquiv M.obj i).toModuleIso.inv ≫
      (eqToHom ((windowEmbedding d h).extendByZeroFunctor_obj (M := M.obj)).symm).app
        ((windowEmbedding d h).obj i) :=
  (rfl)

private def gradeIso (S : GradedCoordSpace) {a b : ℤ} (hab : a = b) :
    ModuleCat.of ℂ (S.grade a) ≅ ModuleCat.of ℂ (S.grade b) :=
  eqToIso (congrArg (fun c ↦ ModuleCat.of ℂ (S.grade c)) hab)

private theorem coe_gradeIso_hom (S : GradedCoordSpace) {a b : ℤ} (hab : a = b)
    (x : S.grade a) :
    ((gradeIso S hab).hom.hom x : S.Carrier) = x := by
  subst b
  rfl

private def enlargeRestrictRepIso (h : w ≤ W) (P : InWindow w d) :
    ((restrictRepFunctor d h).obj ((toRepFunctor W d).obj ((enlargeFunctor d h).obj P))).obj ≅
      P.toRep :=
  Paths.liftNatIso (fun i ↦ gradeIso P.space (windowDegree_windowEmbedding_obj d h i))
    (fun {i j} e ↦ by
      simp only [restrictRepFunctor_obj_obj_map_arrow, toRep_map_arrow]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      let X := (enlargeFunctor d h).obj P
      let e' := (windowEmbedding d h).map e
      let x' : X.space.grade (d.windowDegree W ((windowEmbedding d h).obj i)) := x
      let hi := windowDegree_windowEmbedding_obj d h i
      let hj := windowDegree_windowEmbedding_obj d h j
      calc
        _ = (X.arrowMap e' x').val := coe_gradeIso_hom P.space hj _
        _ = P.pair.operator x'.val := X.coe_arrowMap e' x'
        _ = P.pair.operator ((gradeIso P.space hi).hom.hom x').val :=
          (congrArg P.pair.operator (coe_gradeIso_hom P.space hi x')).symm
        _ = _ := (P.coe_arrowMap e _).symm)

/-- Enlarging a pair and then restricting its representation back to the smaller window
recovers the original representation naturally in graded intertwiners. -/
def enlargeRestrictIso (d : StepDirection) (h : w ≤ W) :
    enlargeFunctor d h ⋙ toRepFunctor W d ⋙ restrictRepFunctor d h ≅ toRepFunctor w d :=
  NatIso.ofComponents (fun P ↦ ObjectProperty.isoMk _ (enlargeRestrictRepIso h P))
    (fun {P Q} f ↦ by
      apply ObjectProperty.hom_ext
      apply NatTrans.ext
      funext i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      let j : WindowVertex w := i
      let a := d.windowDegree W ((windowEmbedding d h).obj j)
      let b := d.windowDegree w j
      let x' : P.space.grade a := x
      let hi : a = b := windowDegree_windowEmbedding_obj d h j
      simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Functor.comp_map,
        restrictRepFunctor_map_hom_app, toRepFunctor_map_hom, toRepMap_app]
      erw [toRepMap_app]
      calc
        _ = ((f.isHomogeneous.restrict a) x').val := coe_gradeIso_hom Q.space hi _
        _ = f.toLinearMap x'.val := f.isHomogeneous.coe_restrict_apply a x'
        _ = f.toLinearMap ((gradeIso P.space hi).hom.hom x').val :=
          (congrArg f.toLinearMap (coe_gradeIso_hom P.space hi x')).symm
        _ = _ := (f.isHomogeneous.coe_restrict_apply b _).symm)

-- Simplify these applications before `Functor.comp_obj` rewrites the dependent object arguments.
/-- The forward comparison preserves the underlying vector at each vertex of the smaller window. -/
@[simp↓]
theorem coe_enlargeRestrictIso_hom_app (h : w ≤ W) (P : InWindow w d)
    (i : Paths (WindowVertex w))
    (x : P.space.grade (d.windowDegree W ((windowEmbedding d h).obj i))) :
    (((((enlargeRestrictIso d h).hom.app P).hom.app i).hom x).val : P.space.Carrier) = x.val :=
  coe_gradeIso_hom P.space (windowDegree_windowEmbedding_obj d h i) x

/-- The inverse comparison preserves the underlying vector at each vertex of the smaller window. -/
@[simp↓]
theorem coe_enlargeRestrictIso_inv_app (h : w ≤ W) (P : InWindow w d)
    (i : Paths (WindowVertex w)) (x : P.space.grade (d.windowDegree w i)) :
    (((((enlargeRestrictIso d h).inv.app P).hom.app i).hom x).val : P.space.Carrier) = x.val :=
  coe_gradeIso_hom P.space (windowDegree_windowEmbedding_obj d h i).symm x

private def enlargeExtendByZeroApp (h : w ≤ W) (P : InWindow w d) (j : WindowVertex W) :
    P.space.grade (d.windowDegree W j) →ₗ[ℂ]
      ∀ u : (windowEmbedding d h).Fiber j, QuiverRep.vertexSpace ℂ _ P.toRep u.val :=
  LinearMap.pi fun u ↦
    (gradeIso P.space ((congrArg (d.windowDegree W) u.property).symm.trans
      (windowDegree_windowEmbedding_obj d h u.val))).hom.hom

private theorem coe_enlargeExtendByZeroApp (h : w ≤ W) (P : InWindow w d) (j : WindowVertex W)
    (x : P.space.grade (d.windowDegree W j)) (u : (windowEmbedding d h).Fiber j) :
    (enlargeExtendByZeroApp h P j x u : P.space.grade (d.windowDegree w u.val)).val = x.val :=
  coe_gradeIso_hom P.space _ x

private theorem enlargeExtendByZeroApp_bijective (h : w ≤ W) (P : InWindow w d)
    (j : WindowVertex W) :
    Function.Bijective (enlargeExtendByZeroApp h P j) := by
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · apply Subtype.ext
    by_cases hj : j ∈ Set.range (windowEmbedding d h).obj
    · obtain ⟨i, hi⟩ := hj
      simpa only [coe_enlargeExtendByZeroApp] using congrArg Subtype.val (congrFun hxy ⟨i, hi⟩)
    · have hdeg := mt (mem_range_windowEmbedding_obj_iff d h j).2 hj
      exact (P.eq_zero_of_notMem hdeg x).trans (P.eq_zero_of_notMem hdeg y).symm
  · by_cases hj : j ∈ Set.range (windowEmbedding d h).obj
    · obtain ⟨i, rfl⟩ := hj
      let e := (gradeIso P.space (windowDegree_windowEmbedding_obj d h i)).toLinearEquiv
      refine ⟨e.symm (y ⟨i, rfl⟩), funext fun u ↦ ?_⟩
      obtain rfl : u = ⟨i, rfl⟩ := Subsingleton.elim _ _
      exact e.apply_symm_apply _
    · exact ⟨0, funext fun u ↦ (hj ⟨u.val, u.property⟩).elim⟩

private theorem enlargeExtendByZeroApp_arrow (h : w ≤ W) (P : InWindow w d) {i j : WindowVertex W}
    (e : i ⟶ j) (x : P.space.grade (d.windowDegree W i)) :
    enlargeExtendByZeroApp h P j (((enlargeFunctor d h).obj P).arrowMap e x) =
      (windowEmbedding d h).extendByZeroMap P.toRep e (enlargeExtendByZeroApp h P i x) := by
  funext u
  apply Subtype.ext
  by_cases hi : i ∈ Set.range (windowEmbedding d h).obj
  · obtain ⟨a, rfl⟩ := hi
    obtain ⟨b, rfl⟩ := u
    have hd := d.windowDegree_arrow W e
    rw [windowDegree_windowEmbedding_obj, windowDegree_windowEmbedding_obj] at hd
    obtain ⟨f⟩ := (d.nonempty_hom_iff_windowDegree_eq_add_step w a b).2 hd
    have he : (windowEmbedding d h).map f = e := Subsingleton.elim _ _
    rw [← he, QuiverEmbedding.extendByZeroMap_map_apply, coe_enlargeExtendByZeroApp, coe_arrowMap]
    have hf : QuiverRep.mapₗ ℂ _ P.toRep f.toPath = P.arrowMap f :=
      congrArg ModuleCat.Hom.hom (P.toRep_map_arrow f)
    erw [hf, coe_arrowMap, coe_enlargeExtendByZeroApp, enlargeFunctor_obj_pair_operator]
  · have hx := P.eq_zero_of_notMem (mt (mem_range_windowEmbedding_obj_iff d h i).2 hi) x
    rw [QuiverEmbedding.extendByZeroMap_apply_of_not_exists _ _ _
      (fun ⟨v, _, _⟩ ↦ hi ⟨v.val, v.property⟩), coe_enlargeExtendByZeroApp, coe_arrowMap, hx,
      map_zero]
    rfl

private def enlargeExtendByZeroVertexIso (h : w ≤ W) (P : InWindow w d) (j : WindowVertex W) :
    ((enlargeFunctor d h).obj P).toRep.obj (j : Paths (WindowVertex W)) ≅
      ((windowEmbedding d h).extendByZeroRep P.toRep).obj (j : Paths (WindowVertex W)) :=
  (LinearEquiv.ofBijective (enlargeExtendByZeroApp h P j)
    (enlargeExtendByZeroApp_bijective h P j)).toModuleIso ≪≫
      (eqToIso ((windowEmbedding d h).extendByZeroRep_obj P.toRep j)).symm

private theorem enlargeExtendByZeroVertexIso_hom (h : w ≤ W) (P : InWindow w d)
    (j : WindowVertex W) :
    (enlargeExtendByZeroVertexIso h P j).hom = ModuleCat.ofHom (enlargeExtendByZeroApp h P j) ≫
      eqToHom ((windowEmbedding d h).extendByZeroRep_obj P.toRep j).symm :=
  (rfl)

private def enlargeExtendByZeroRepIso (h : w ≤ W) (P : InWindow w d) :
    ((enlargeFunctor d h).obj P).toRep ≅ (windowEmbedding d h).extendByZeroRep P.toRep :=
  Paths.liftNatIso (enlargeExtendByZeroVertexIso h P)
    (fun {i j} e ↦ by
      apply (cancel_mono (eqToHom ((windowEmbedding d h).extendByZeroRep_obj P.toRep j))).mp
      simp only [toRep_map_arrow, QuiverEmbedding.extendByZeroRep_map_toPath,
        enlargeExtendByZeroVertexIso_hom]
      let arrow := ModuleCat.ofHom (((enlargeFunctor d h).obj P).arrowMap e)
      let compare (v : WindowVertex W) := ModuleCat.ofHom (enlargeExtendByZeroApp h P v)
      let extended := ModuleCat.ofHom ((windowEmbedding d h).extendByZeroMap P.toRep e)
      let fiberIso (v : WindowVertex W) :=
        eqToIso ((windowEmbedding d h).extendByZeroRep_obj P.toRep v)
      -- Give the transports a common type before cancelling them in the arrow square.
      change (arrow ≫ compare j ≫ (fiberIso j).inv) ≫ (fiberIso j).hom =
        ((compare i ≫ (fiberIso i).inv) ≫ (fiberIso i).hom ≫ extended ≫ (fiberIso j).inv) ≫
          (fiberIso j).hom
      simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id]
      exact ModuleCat.hom_ext (LinearMap.ext (enlargeExtendByZeroApp_arrow h P e)))

private theorem enlargeExtendByZeroApp_naturality (h : w ≤ W) (f : P ⟶ Q) (j : WindowVertex W)
    (x : P.space.grade (d.windowDegree W j)) :
    enlargeExtendByZeroApp h Q j (f.isHomogeneous.restrict (d.windowDegree W j) x) =
      (windowEmbedding d h).extendByZeroApp (toRepMap f) j (enlargeExtendByZeroApp h P j x) := by
  funext u
  apply Subtype.ext
  rw [QuiverEmbedding.extendByZeroApp_apply]
  erw [toRepMap_app]
  -- Read the two component maps as restrictions of the same intertwiner on the carrier.
  change (enlargeExtendByZeroApp h Q j (f.isHomogeneous.restrict (d.windowDegree W j) x) u :
    Q.space.grade _).val =
    (f.isHomogeneous.restrict (d.windowDegree w u.val) (enlargeExtendByZeroApp h P j x u)).val
  erw [coe_enlargeExtendByZeroApp, LinearMap.IsHomogeneous.coe_restrict_apply,
    LinearMap.IsHomogeneous.coe_restrict_apply, coe_enlargeExtendByZeroApp]

/-- Restricting an enlarged pair to its larger window gives the extension by zero of its
representation in the smaller window, naturally in graded intertwiners. -/
def enlargeExtendByZeroIso (d : StepDirection) (h : w ≤ W) :
    enlargeFunctor d h ⋙ toRepFunctor W d ⋙
      ObjectProperty.ι (IsFinDim ℂ (WindowVertex W)) ≅
      toRepFunctor w d ⋙ ObjectProperty.ι (IsFinDim ℂ (WindowVertex w)) ⋙
        (windowEmbedding d h).extendByZeroFunctor ℂ :=
  NatIso.ofComponents (fun P ↦ enlargeExtendByZeroRepIso h P ≪≫
    (eqToIso ((windowEmbedding d h).extendByZeroFunctor_obj (M := P.toRep))).symm)
    (fun {P Q} f ↦ by
      apply NatTrans.ext
      funext j
      let v : WindowVertex W := j
      apply (cancel_mono (eqToHom ((Functor.congr_obj
        ((windowEmbedding d h).extendByZeroFunctor_obj (M := Q.toRep)) j).trans
          ((windowEmbedding d h).extendByZeroRep_obj Q.toRep v)))).mp
      simp only [NatTrans.comp_app, Functor.comp_map, ObjectProperty.ι_map, toRepFunctor_map_hom,
        enlargeExtendByZeroRepIso, Paths.liftNatIso_hom_app, Iso.trans_hom, Iso.symm_hom,
        eqToIso.inv, eqToHom_app]
      erw [(windowEmbedding d h).extendByZeroFunctor_map_app (toRepMap f) v,
        enlargeExtendByZeroVertexIso_hom h Q v, enlargeExtendByZeroVertexIso_hom h P v]
      rw [toRepMap_app]
      let restrict := ModuleCat.ofHom (f.isHomogeneous.restrict (d.windowDegree W v))
      let compare (X : InWindow w d) := ModuleCat.ofHom (enlargeExtendByZeroApp h X v)
      let extended := ModuleCat.ofHom ((windowEmbedding d h).extendByZeroApp (toRepMap f) v)
      let functorObj (X : InWindow w d) := Functor.congr_obj
        ((windowEmbedding d h).extendByZeroFunctor_obj (M := X.toRep)) (v : Paths _)
      let fiberObj (X : InWindow w d) := (windowEmbedding d h).extendByZeroRep_obj X.toRep v
      let objEq (X : InWindow w d) := (functorObj X).trans (fiberObj X)
      -- Identify the transports at the vertex before cancelling them in the morphism square.
      change (restrict ≫ compare Q ≫ eqToHom (fiberObj Q).symm ≫ eqToHom (functorObj Q).symm) ≫
        eqToHom (objEq Q) =
        ((compare P ≫ eqToHom (fiberObj P).symm ≫ eqToHom (functorObj P).symm) ≫
          eqToHom (objEq P) ≫ extended ≫ eqToHom (objEq Q).symm) ≫ eqToHom (objEq Q)
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id,
        Category.id_comp]
      exact ModuleCat.hom_ext (LinearMap.ext (enlargeExtendByZeroApp_naturality h f v)))

/-- At a retained vertex, the forward extension-by-zero comparison preserves the carrier vector. -/
@[simp↓]
theorem coe_enlargeExtendByZeroIso_hom_app (h : w ≤ W) (P : InWindow w d)
    (i : WindowVertex w)
    (x : P.space.grade (d.windowDegree W ((windowEmbedding d h).obj i))) :
    ((windowEmbedding d h).extendByZeroRepVertexSpaceEquiv P.toRep i
      ((eqToHom ((windowEmbedding d h).extendByZeroFunctor_obj (M := P.toRep))).app
        ((windowEmbedding d h).obj i)
        (((enlargeExtendByZeroIso d h).hom.app P).app ((windowEmbedding d h).obj i) x))).val =
      x.val := by
  let φ := windowEmbedding d h
  let j := φ.obj i
  let e := eqToIso (φ.extendByZeroRep_obj P.toRep j)
  let q := eqToIso (Functor.congr_obj (φ.extendByZeroFunctor_obj (M := P.toRep))
    (j : Paths (WindowVertex W)))
  have hc : ((enlargeExtendByZeroIso d h).hom.app P).app (j : Paths _) =
      ModuleCat.ofHom (enlargeExtendByZeroApp h P j) ≫ e.inv ≫ q.inv := by
    simp only [enlargeExtendByZeroIso, NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.symm_hom,
      eqToIso.inv, enlargeExtendByZeroRepIso]
    erw [NatTrans.comp_app, Paths.liftNatIso_hom_app, enlargeExtendByZeroVertexIso_hom]
    erw [eqToHom_app, Category.assoc]
  erw [hc, QuiverEmbedding.extendByZeroRepVertexSpaceEquiv_apply,
    QuiverEmbedding.extendByZeroRepFiberEquiv_apply, eqToHom_app]
  -- Express the transports as module maps so the inverse pairs cancel before evaluation.
  change ((e.hom (q.hom ((ModuleCat.ofHom (enlargeExtendByZeroApp h P j) ≫
    e.inv ≫ q.inv) x))) ⟨i, rfl⟩).val = x.val
  have ht : (ModuleCat.ofHom (enlargeExtendByZeroApp h P j) ≫ e.inv ≫ q.inv) ≫
      q.hom ≫ e.hom = ModuleCat.ofHom (enlargeExtendByZeroApp h P j) := by simp
  have hx := ConcreteCategory.congr_hom ht x
  erw [ModuleCat.comp_apply, ModuleCat.comp_apply] at hx
  exact (congrArg (fun y ↦ (y ⟨i, rfl⟩).val) hx).trans
    (coe_enlargeExtendByZeroApp h P j x ⟨i, rfl⟩)

/-- At a retained vertex, the inverse extension-by-zero comparison preserves the carrier vector. -/
@[simp↓]
theorem coe_enlargeExtendByZeroIso_inv_app (h : w ≤ W) (P : InWindow w d)
    (i : WindowVertex w) (x : P.space.grade (d.windowDegree w i)) :
    ((((enlargeExtendByZeroIso d h).inv.app P).app ((windowEmbedding d h).obj i)
      ((eqToHom ((windowEmbedding d h).extendByZeroFunctor_obj (M := P.toRep)).symm).app
        ((windowEmbedding d h).obj i)
        (((windowEmbedding d h).extendByZeroRepVertexSpaceEquiv P.toRep i).symm x))) :
      P.space.grade (d.windowDegree W ((windowEmbedding d h).obj i))).val = x.val := by
  let φ := windowEmbedding d h
  let j := φ.obj i
  let e := φ.extendByZeroRepVertexSpaceEquiv P.toRep i
  let q := eqToIso (Functor.congr_obj (φ.extendByZeroFunctor_obj (M := P.toRep))
    (j : Paths (WindowVertex W)))
  let z := q.inv (e.symm x)
  let a := (enlargeExtendByZeroIso d h).app P
  have hx := coe_enlargeExtendByZeroIso_hom_app h P i (a.inv.app j z)
  -- Read the functor equality transport as a module map before cancelling the isomorphisms.
  erw [eqToHom_app] at hx
  change (e (q.hom (a.hom.app j (a.inv.app j z)))).val = (a.inv.app j z).val at hx
  have hi : a.hom.app j (a.inv.app j z) = z :=
    ConcreteCategory.congr_hom (congr_app a.inv_hom_id j) z
  have hq : q.hom z = e.symm x := ConcreteCategory.congr_hom q.inv_hom_id (e.symm x)
  erw [hi, hq, e.apply_symm_apply] at hx
  erw [eqToHom_app]
  exact hx.symm

end Enlargement

end TauCeti.GradedPair.InWindow
