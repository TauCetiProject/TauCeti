/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.UniformSpace.Pi
public import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Topological and algebraic API for `RingCat.sectionsSubring`

For a diagram of rings `F : J ⥤ RingCat.{v}`, Mathlib's `RingCat.sectionsSubring F` is the subring
of `∀ j, F.obj j` consisting of compatible families `(F.map g).hom (x i) = x j` for all morphisms
`g : i ⟶ j`. This file equips `RingCat.sectionsSubring F` with its projection, universal-property,
unit, topological, cofiltered-surjectivity, density, and initial-functor reindexing API:

* `TauCeti.SectionsSubring.eval` and `TauCeti.SectionsSubring.lift`: coordinate projections,
  extensionality (`TauCeti.SectionsSubring.ext_iff`), and the universal property for ring
  homomorphisms.
* `TauCeti.SectionsSubring.isUnit_iff`: an element is a unit in `RingCat.sectionsSubring F` if and
  only if every coordinate is a unit.
* `TauCeti.SectionsSubring.isClosed`, `TauCeti.SectionsSubring.compactSpace`,
  `TauCeti.SectionsSubring.completeSpace`: closedness, compactness, and completeness in the
  subspace topology from `∀ j, F.obj j` when transition maps are continuous and coordinate rings
  are Hausdorff.
* `TauCeti.SectionsSubring.surjective_eval` and
  `TauCeti.SectionsSubring.denseRange_of_forall_surjective_eval`: for cofiltered finite surjective
  systems, every coordinate projection is surjective, and any ring homomorphism surjecting onto
  every finite coordinate has dense range.
* `TauCeti.SectionsSubring.restrict`, `TauCeti.SectionsSubring.restrictEquiv`,
  `TauCeti.SectionsSubring.restrictHomeomorph`: restriction to an initial subdiagram `G : K ⥤ J` is
  a topological ring isomorphism preserving all retained coordinate evaluations.
-/

public section

open CategoryTheory

namespace TauCeti.SectionsSubring

section Algebraic

universe u v w

variable {J : Type u} [Category.{w} J] (F : J ⥤ RingCat.{v})

/-- The `j`-th coordinate projection from `RingCat.sectionsSubring F` to `F.obj j`. -/
def eval (j : J) : RingCat.sectionsSubring F →+* F.obj j :=
  (Pi.evalRingHom (fun j ↦ F.obj j) j).comp (RingCat.sectionsSubring F).subtype

@[simp]
theorem eval_apply (j : J) (x : RingCat.sectionsSubring F) : eval F j x = x.val j := by
  rw [eval]
  rfl

theorem map_eval {i j : J} (g : i ⟶ j) (x : RingCat.sectionsSubring F) :
    (F.map g).hom (eval F i x) = eval F j x :=
  x.property g

theorem map_comp_eval {i j : J} (g : i ⟶ j) :
    (F.map g).hom.comp (eval F i) = eval F j :=
  RingHom.ext fun x ↦ map_eval F g x

/-- Two compatible sections agree if and only if all their coordinate evaluations agree. -/
theorem ext_iff {x y : RingCat.sectionsSubring F} :
    x = y ↔ ∀ j, eval F j x = eval F j y :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦ Subtype.ext (funext h)⟩

/-- Universal property of `RingCat.sectionsSubring F`: a compatible family of ring homomorphisms
into the coordinate rings lifts uniquely to `RingCat.sectionsSubring F`. -/
def lift {S : Type*} [NonAssocSemiring S] (φ : ∀ j, S →+* F.obj j)
    (hφ : ∀ {i j} (g : i ⟶ j) (s : S), (F.map g).hom (φ i s) = φ j s) :
    S →+* RingCat.sectionsSubring F :=
  (RingHom.pi φ).codRestrict (RingCat.sectionsSubring F) fun s _ _ g ↦ hφ g s

theorem eval_lift {S : Type*} [NonAssocSemiring S] (φ : ∀ j, S →+* F.obj j)
    (hφ : ∀ {i j} (g : i ⟶ j) (s : S), (F.map g).hom (φ i s) = φ j s) (j : J) (s : S) :
    eval F j (lift F φ hφ s) = φ j s := by
  rw [eval, lift]
  rfl

@[simp]
theorem eval_comp_lift {S : Type*} [NonAssocSemiring S] (φ : ∀ j, S →+* F.obj j)
    (hφ : ∀ {i j} (g : i ⟶ j) (s : S), (F.map g).hom (φ i s) = φ j s) (j : J) :
    (eval F j).comp (lift F φ hφ) = φ j :=
  RingHom.ext fun s ↦ eval_lift F φ hφ j s

/-- Two ring homomorphisms into `RingCat.sectionsSubring F` are equal if their compositions with
all coordinate projections agree. -/
theorem hom_ext {S : Type*} [NonAssocSemiring S] {g₁ g₂ : S →+* RingCat.sectionsSubring F}
    (h : ∀ j, (eval F j).comp g₁ = (eval F j).comp g₂) : g₁ = g₂ :=
  RingHom.ext fun s ↦ (ext_iff F).mpr fun j ↦ RingHom.congr_fun (h j) s

/-- An element of `RingCat.sectionsSubring F` is a unit if and only if each of its coordinates is
a unit. -/
theorem isUnit_iff {x : RingCat.sectionsSubring F} :
    IsUnit x ↔ ∀ j, IsUnit (eval F j x) := by
  refine ⟨fun hx j ↦ hx.map (eval F j), fun hx ↦ ?_⟩
  choose u hu using hx
  have hinv : (fun j ↦ (↑(u j)⁻¹ : F.obj j)) ∈ RingCat.sectionsSubring F := by
    intro i j g
    have hmap : (F.map g).hom (u i : F.obj i) = (u j : F.obj j) := by
      rw [hu i, hu j]
      exact map_eval F g x
    calc (F.map g).hom ↑(u i)⁻¹ = (F.map g).hom ↑(u i)⁻¹ * ((u j : F.obj j) * ↑(u j)⁻¹) := by
          simp
      _ = ((F.map g).hom ↑(u i)⁻¹ * (F.map g).hom (u i : F.obj i)) * ↑(u j)⁻¹ := by
          rw [hmap, mul_assoc]
      _ = ↑(u j)⁻¹ := by
          rw [← map_mul, Units.inv_mul, map_one, one_mul]
  refine isUnit_iff_exists.mpr ⟨⟨_, hinv⟩, Subtype.ext (funext fun j ↦ ?_),
    Subtype.ext (funext fun j ↦ ?_)⟩
  · simp [← eval_apply F j x, ← hu j]
  · simp [← eval_apply F j x, ← hu j]

end Algebraic

section Topological

universe u v w

variable {J : Type u} [Category.{w} J] (F : J ⥤ RingCat.{v})

/-- Every coordinate projection `eval F j` is continuous for the subspace topology inherited from
`∀ j, F.obj j`. -/
theorem continuous_eval [∀ j, TopologicalSpace (F.obj j)] (j : J) :
    Continuous (eval F j) :=
  (continuous_apply j).comp continuous_subtypeVal

/-- A compatible family of continuous ring homomorphisms lifts continuously to
`RingCat.sectionsSubring F`. -/
theorem continuous_lift [∀ j, TopologicalSpace (F.obj j)] {S : Type*} [NonAssocSemiring S]
    [TopologicalSpace S] (φ : ∀ j, S →+* F.obj j)
    (hφ : ∀ {i j} (g : i ⟶ j) (s : S), (F.map g).hom (φ i s) = φ j s)
    (hcont : ∀ j, Continuous (φ j)) : Continuous (lift F φ hφ) :=
  (continuous_pi hcont).subtype_mk _

/-- When each coordinate ring is Hausdorff and transition maps are continuous,
`RingCat.sectionsSubring F` is closed in `∀ j, F.obj j`. -/
theorem isClosed [∀ j, TopologicalSpace (F.obj j)] [∀ j, T2Space (F.obj j)]
    (hcont : ∀ {i j} (g : i ⟶ j), Continuous (F.map g).hom) :
    IsClosed (RingCat.sectionsSubring F : Set (∀ j, F.obj j)) := by
  have heq : (RingCat.sectionsSubring F : Set (∀ j, F.obj j)) =
      ⋂ (i : J) (j : J) (g : i ⟶ j), {x : ∀ k, F.obj k | (F.map g).hom (x i) = x j} := by
    ext x
    simp [RingCat.sectionsSubring, Functor.sections]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun g ↦
    isClosed_eq ((hcont g).comp (continuous_apply i)) (continuous_apply j)

/-- When each coordinate ring is compact Hausdorff and transition maps are continuous,
`RingCat.sectionsSubring F` is compact. -/
theorem compactSpace [∀ j, TopologicalSpace (F.obj j)] [∀ j, CompactSpace (F.obj j)]
    [∀ j, T2Space (F.obj j)] (hcont : ∀ {i j} (g : i ⟶ j), Continuous (F.map g).hom) :
    CompactSpace (RingCat.sectionsSubring F) :=
  isCompact_iff_compactSpace.mp (isClosed F hcont).isCompact

/-- When each coordinate ring is a complete Hausdorff uniform space and transition maps are
continuous, `RingCat.sectionsSubring F` is complete. -/
theorem completeSpace [∀ j, UniformSpace (F.obj j)] [∀ j, CompleteSpace (F.obj j)]
    [∀ j, T2Space (F.obj j)] (hcont : ∀ {i j} (g : i ⟶ j), Continuous (F.map g).hom) :
    CompleteSpace (RingCat.sectionsSubring F) :=
  (isClosed F hcont).completeSpace_coe

end Topological

section Cofiltered

universe u v w

variable {J : Type u} [Category.{w} J] (F : J ⥤ RingCat.{v}) [IsCofiltered J]

/-- For a cofiltered system of finite rings with surjective transitions, every coordinate projection
from `RingCat.sectionsSubring F` is surjective. -/
theorem surjective_eval [∀ j, Finite (F.obj j)]
    (hs : ∀ {i j} (g : i ⟶ j), Function.Surjective (F.map g).hom) (j : J) :
    Function.Surjective (eval F j) := by
  have : ∀ k : J, Nonempty ((F ⋙ forget RingCat).obj k) := fun k ↦ ⟨(0 : F.obj k)⟩
  have : ∀ k : J, Finite ((F ⋙ forget RingCat).obj k) := fun k ↦ inferInstanceAs (Finite (F.obj k))
  have h := (F ⋙ forget RingCat).eval_section_surjective_of_surjective (fun _ _ g ↦ hs g) j
  intro y
  obtain ⟨⟨s, hs_compat⟩, hval⟩ := h y
  exact ⟨⟨s, hs_compat⟩, hval⟩

/-- Over a cofiltered diagram, any ring homomorphism into `RingCat.sectionsSubring F` whose
composition with every coordinate projection is surjective has dense range. -/
theorem denseRange_of_forall_surjective_eval {H : Type*} [Semiring H]
    [∀ j, TopologicalSpace (F.obj j)] (φ : H →+* RingCat.sectionsSubring F)
    (hφ : ∀ j, Function.Surjective ((eval F j).comp φ)) : DenseRange φ := by
  rw [DenseRange, dense_iff_inter_open]
  rintro U ⟨V, hV, rfl⟩ ⟨x, hx⟩
  obtain ⟨S, W, hW, hsub⟩ := isOpen_pi_iff.mp hV x.val hx
  obtain ⟨k, hk⟩ := IsCofiltered.inf_objs_exists S
  obtain ⟨h, hh⟩ := hφ k (x.val k)
  refine ⟨φ h, hsub fun j hj ↦ ?_, h, rfl⟩
  obtain ⟨g⟩ := hk hj
  have hval : (φ h).val j = x.val j := by
    calc (φ h).val j = (F.map g).hom (eval F k (φ h)) := (map_eval F g (φ h)).symm
      _ = (F.map g).hom (x.val k) := congrArg (F.map g).hom hh
      _ = x.val j := map_eval F g x
  rw [hval]
  exact (hW j hj).2

end Cofiltered

section Initial

universe u u' v w w'

variable {J : Type u} [Category.{w} J] (F : J ⥤ RingCat.{v})
  {K : Type u'} [Category.{w'} K] (G : K ⥤ J)

/-- Restriction of compatible sections along a functor `G : K ⥤ J`. -/
def restrict : RingCat.sectionsSubring F →+* RingCat.sectionsSubring (G ⋙ F) :=
  lift (G ⋙ F) (fun k ↦ eval F (G.obj k)) fun g x ↦ map_eval F (G.map g) x

theorem eval_restrict (k : K) (x : RingCat.sectionsSubring F) :
    eval (G ⋙ F) k (restrict F G x) = eval F (G.obj k) x := by
  rw [restrict, lift, eval]
  rfl

/-- Restriction along `G : K ⥤ J` is continuous. -/
theorem continuous_restrict [t : ∀ j, TopologicalSpace (F.obj j)] :
    @Continuous _ _ inferInstance
      (@instTopologicalSpaceSubtype (∀ k, (G ⋙ F).obj k)
        (· ∈ RingCat.sectionsSubring (G ⋙ F))
        (@Pi.topologicalSpace K (fun k ↦ (G ⋙ F).obj k) fun k ↦ t (G.obj k)))
      (restrict F G) := by
  refine continuous_induced_rng.mpr (@continuous_pi _ _ _ _ (fun k ↦ t (G.obj k)) _ fun k ↦ ?_)
  exact continuous_eval F (G.obj k)

variable [G.Initial]

private noncomputable def extendVal (y : RingCat.sectionsSubring (G ⋙ F)) (j : J) : F.obj j :=
  let c : CostructuredArrow G j := Classical.arbitrary (CostructuredArrow G j)
  (F.map c.hom).hom (eval (G ⋙ F) c.left y)

private theorem extendVal_eq (y : RingCat.sectionsSubring (G ⋙ F)) {j : J}
    (c : CostructuredArrow G j) :
    extendVal F G y j = (F.map c.hom).hom (eval (G ⋙ F) c.left y) := by
  refine CategoryTheory.constant_of_preserves_morphisms
    (fun d : CostructuredArrow G j ↦ (F.map d.hom).hom (eval (G ⋙ F) d.left y))
    (fun {d₁ d₂} u ↦ ?_) (Classical.arbitrary _) c
  have hw : G.map u.left ≫ d₂.hom = d₁.hom := CostructuredArrow.w u
  rw [← hw, Functor.map_comp, RingCat.hom_comp, RingHom.comp_apply]
  exact congrArg (F.map d₂.hom).hom (map_eval (G ⋙ F) u.left y)

private theorem extendVal_mem (y : RingCat.sectionsSubring (G ⋙ F)) :
    (fun j ↦ extendVal F G y j) ∈ RingCat.sectionsSubring F := by
  intro i j g
  let c : CostructuredArrow G i := Classical.arbitrary (CostructuredArrow G i)
  let c' : CostructuredArrow G j := CostructuredArrow.mk (c.hom ≫ g)
  dsimp only
  rw [extendVal_eq F G y c, extendVal_eq F G y c']
  simp [c', Functor.map_comp]

private noncomputable def extend :
    RingCat.sectionsSubring (G ⋙ F) →+* RingCat.sectionsSubring F where
  toFun y := ⟨fun j ↦ extendVal F G y j, extendVal_mem F G y⟩
  map_one' := Subtype.ext <| funext fun j ↦ by
    dsimp only
    rw [extendVal_eq F G 1 (Classical.arbitrary (CostructuredArrow G j))]
    simp
  map_mul' y₁ y₂ := Subtype.ext <| funext fun j ↦ by
    let c := Classical.arbitrary (CostructuredArrow G j)
    simp only [Subring.coe_mul, Pi.mul_apply, extendVal_eq F G (y₁ * y₂) c, extendVal_eq F G y₁ c,
      extendVal_eq F G y₂ c, map_mul]
  map_zero' := Subtype.ext <| funext fun j ↦ by
    dsimp only
    rw [extendVal_eq F G 0 (Classical.arbitrary (CostructuredArrow G j))]
    simp
  map_add' y₁ y₂ := Subtype.ext <| funext fun j ↦ by
    let c := Classical.arbitrary (CostructuredArrow G j)
    simp only [Subring.coe_add, Pi.add_apply, extendVal_eq F G (y₁ + y₂) c,
      extendVal_eq F G y₁ c, extendVal_eq F G y₂ c, map_add]

private theorem val_extend (y : RingCat.sectionsSubring (G ⋙ F)) (j : J) :
    (extend F G y).val j = extendVal F G y j := by
  rw [extend]
  rfl

private theorem eval_extend (y : RingCat.sectionsSubring (G ⋙ F)) (j : J) :
    eval F j (extend F G y) = extendVal F G y j := by
  rw [eval_apply, val_extend]

/-- Restriction to an initial subdiagram `G : K ⥤ J` is a ring isomorphism. -/
noncomputable def restrictEquiv :
    RingCat.sectionsSubring F ≃+* RingCat.sectionsSubring (G ⋙ F) :=
  RingEquiv.ofRingHom (restrict F G) (extend F G)
    (hom_ext (G ⋙ F) fun k ↦ RingHom.ext fun y ↦ by
      simp only [RingHom.comp_apply, RingHom.id_apply, eval_restrict, eval_extend]
      rw [extendVal_eq F G y (CostructuredArrow.mk (𝟙 (G.obj k)))]
      simp)
    (hom_ext F fun j ↦ RingHom.ext fun x ↦ by
      let c := Classical.arbitrary (CostructuredArrow G j)
      simp only [RingHom.comp_apply, RingHom.id_apply, eval_extend]
      rw [extendVal_eq F G (restrict F G x) c, eval_restrict]
      exact map_eval F c.hom x)

@[simp]
theorem restrictEquiv_apply (x : RingCat.sectionsSubring F) :
    restrictEquiv F G x = restrict F G x := by
  rw [restrictEquiv]
  rfl

theorem eval_restrictEquiv_symm (y : RingCat.sectionsSubring (G ⋙ F)) (k : K) :
    eval F (G.obj k) ((restrictEquiv F G).symm y) = eval (G ⋙ F) k y := by
  have h := congrArg (eval (G ⋙ F) k) ((restrictEquiv F G).apply_symm_apply y)
  simpa only [restrictEquiv_apply, eval_restrict] using h

/-- The inverse of `restrictEquiv` is continuous when all transition maps are continuous. -/
theorem continuous_restrictEquiv_symm [t : ∀ j, TopologicalSpace (F.obj j)]
    (hcont : ∀ {i j} (g : i ⟶ j), Continuous (F.map g).hom) :
    @Continuous _ _
      (@instTopologicalSpaceSubtype (∀ k, (G ⋙ F).obj k)
        (· ∈ RingCat.sectionsSubring (G ⋙ F))
        (@Pi.topologicalSpace K (fun k ↦ (G ⋙ F).obj k) fun k ↦ t (G.obj k)))
      inferInstance (restrictEquiv F G).symm := by
  let _ : ∀ k, TopologicalSpace ((G ⋙ F).obj k) := fun k ↦ t (G.obj k)
  refine Continuous.subtype_mk (continuous_pi fun j ↦ ?_) _
  let c := Classical.arbitrary (CostructuredArrow G j)
  have hfun : (fun y : RingCat.sectionsSubring (G ⋙ F) ↦ extendVal F G y j) =
      fun y ↦ (F.map c.hom).hom (eval (G ⋙ F) c.left y) :=
    funext fun y ↦ extendVal_eq F G y c
  rw [hfun]
  exact (hcont c.hom).comp (@continuous_eval K _ (G ⋙ F) (fun k ↦ t (G.obj k)) c.left)

/-- Restriction to an initial subdiagram `G : K ⥤ J` is a homeomorphism when all transition maps
are continuous. -/
noncomputable def restrictHomeomorph [t : ∀ j, TopologicalSpace (F.obj j)]
    (hcont : ∀ {i j} (g : i ⟶ j), Continuous (F.map g).hom) :
    @Homeomorph (RingCat.sectionsSubring F) (RingCat.sectionsSubring (G ⋙ F)) inferInstance
      (@instTopologicalSpaceSubtype (∀ k, (G ⋙ F).obj k)
        (· ∈ RingCat.sectionsSubring (G ⋙ F))
        (@Pi.topologicalSpace K (fun k ↦ (G ⋙ F).obj k) fun k ↦ t (G.obj k))) :=
  @Homeomorph.mk (RingCat.sectionsSubring F) (RingCat.sectionsSubring (G ⋙ F)) inferInstance
    (@instTopologicalSpaceSubtype (∀ k, (G ⋙ F).obj k)
      (· ∈ RingCat.sectionsSubring (G ⋙ F))
      (@Pi.topologicalSpace K (fun k ↦ (G ⋙ F).obj k) fun k ↦ t (G.obj k)))
    (restrictEquiv F G).toEquiv
    (continuous_restrict F G)
    (continuous_restrictEquiv_symm F G hcont)

@[simp]
theorem restrictHomeomorph_apply [t : ∀ j, TopologicalSpace (F.obj j)]
    (hcont : ∀ {i j} (g : i ⟶ j), Continuous (F.map g).hom) (x : RingCat.sectionsSubring F) :
    restrictHomeomorph F G hcont x = restrict F G x := by
  rw [restrictHomeomorph]
  rfl

@[simp]
theorem restrictHomeomorph_symm_apply [t : ∀ j, TopologicalSpace (F.obj j)]
    (hcont : ∀ {i j} (g : i ⟶ j), Continuous (F.map g).hom)
    (y : RingCat.sectionsSubring (G ⋙ F)) :
    @DFunLike.coe (@Homeomorph (RingCat.sectionsSubring (G ⋙ F)) (RingCat.sectionsSubring F)
        (@instTopologicalSpaceSubtype (∀ k, (G ⋙ F).obj k)
          (· ∈ RingCat.sectionsSubring (G ⋙ F))
          (@Pi.topologicalSpace K (fun k ↦ (G ⋙ F).obj k) fun k ↦ t (G.obj k)))
        inferInstance)
      (RingCat.sectionsSubring (G ⋙ F)) (fun _ ↦ RingCat.sectionsSubring F) _
      (@Homeomorph.symm _ _ inferInstance
        (@instTopologicalSpaceSubtype (∀ k, (G ⋙ F).obj k)
          (· ∈ RingCat.sectionsSubring (G ⋙ F))
          (@Pi.topologicalSpace K (fun k ↦ (G ⋙ F).obj k) fun k ↦ t (G.obj k)))
        (restrictHomeomorph F G hcont)) y =
      (restrictEquiv F G).symm y := by
  rw [restrictHomeomorph]
  rfl

end Initial

end TauCeti.SectionsSubring
