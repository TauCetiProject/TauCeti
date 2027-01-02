/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced
public import TauCeti.RepresentationTheory.Smooth.Category
public import TauCeti.RepresentationTheory.Smooth.Res
import TauCeti.RepresentationTheory.Coinduced.Spherical
import TauCeti.RepresentationTheory.Subrepresentation.Comap

/-!
# Smooth induction and Frobenius reciprocity

Let `G` be a topological group, `H` a subgroup of `G` and `σ` a smooth representation of `H` over
a ring `A`. The *smooth induction* `Ind_H^G σ` is the smooth part of Mathlib's
algebraic coinduction `Representation.coind H.subtype σ`: the functions `f : G → V` with
`f (h * g) = σ h (f g)` for `h ∈ H` that are right invariant under some open subgroup of `G`, with
`G` acting by right translation, `(g' • f) g = f (g * g')`. No modulus character enters; this is
unnormalized induction.

Over a commutative ring, smooth induction satisfies **Frobenius reciprocity**: for a smooth
representation `π` of `G`, an `H`-map `f : π|_H → σ` corresponds to the `G`-map `π → Ind_H^G σ`
sending `v` to `g ↦ f (π g v)`, and conversely a `G`-map into `Ind_H^G σ` corresponds to its
composite with evaluation at `1`, naturally in `π` and `σ`. This is Mathlib's reciprocity between
restriction and coinduction in `Rep`, followed by corestriction to the smooth vectors, through
which every map from a smooth representation factors.

Evaluation at `1` is an `H`-map `Ind_H^G σ → σ`. It vanishes on no nonzero
`G`-subrepresentation of `Ind_H^G σ`, since `(g • f) 1 = f g`. When `G` has a basis of open
subgroups at `1` (a nonarchimedean group, such as a locally profinite group), it is surjective: a
vector `v` of `σ` fixed by `H ∩ K` for an open subgroup `K` of `G` is the value at `1` of the
function supported on `H * K` with value `σ h v` on `h * K`.

## Main definitions

* `TauCeti.SmoothRep.indFunctor A H`: smooth induction `SmoothRep A H ⥤ SmoothRep A G`, the smooth
  part of coinduction along the inclusion of `H`. It is additive, and `A`-linear for commutative
  `A` (`TauCeti.SmoothRep.linear_indFunctor`).
* `TauCeti.SmoothRep.resIndHomEquiv π σ`: Frobenius reciprocity
  `Hom_H(π|_H, σ) ≃ Hom_G(π, Ind_H^G σ)`.
* `TauCeti.SmoothRep.indEval H σ g`: evaluation at `g`, a linear map `Ind_H^G σ → σ`.
* `TauCeti.SmoothRep.indEvalOne H σ`: evaluation at `1`, the `H`-map `Ind_H^G σ → σ`.
* `TauCeti.SmoothRep.resIndAdjunction A H`: Frobenius reciprocity as the adjunction
  `Res_H^G ⊣ Ind_H^G`, whose counit is evaluation at `1`
  (`TauCeti.SmoothRep.resIndAdjunction_counit_app_hom`) and whose unit is `x ↦ (g ↦ π g x)`
  (`TauCeti.SmoothRep.resIndAdjunction_unit_app_hom_hom_apply_val_val`).

## Main results

* `TauCeti.SmoothRep.resIndHomEquiv_apply_hom_hom_apply_val_val` and
  `TauCeti.SmoothRep.resIndHomEquiv_symm_apply`: the two directions of Frobenius reciprocity,
  `f ↦ (v ↦ (g ↦ f (π g v)))` and composition with evaluation at `1`.
* `TauCeti.SmoothRep.hom_hom_apply_val_val_eq_hom_hom_ρ_apply_val_val_one`: a morphism to
  `Ind_H^G σ` is determined by its values at `1`.
* `TauCeti.SmoothRep.resIndHomEquiv_apply_eq_zero_iff`: only the zero map corresponds to the zero
  map.
* `TauCeti.SmoothRep.resIndHomEquiv_apply_injective_of_ne_zero`: a nonzero `H`-map from an
  irreducible representation `π` to `σ` corresponds to an embedding of `π` into `Ind_H^G σ`.
* `TauCeti.SmoothRep.resIndHomEquiv_symm_comp` and `TauCeti.SmoothRep.resIndHomEquiv_comp`:
  naturality of Frobenius reciprocity in `π` and in `σ`.
* `TauCeti.SmoothRep.eq_bot_of_forall_mem_indEvalOne_eq_zero`: evaluation at `1` vanishes on no
  nonzero subrepresentation of `Ind_H^G σ`.
* `Representation.exists_mem_smoothVectors_coind_val_one_eq` and
  `TauCeti.SmoothRep.indEvalOne_surjective`: for a nonarchimedean group, evaluation at `1` is
  surjective.

## References

* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups*, §2.4, Theorem 2.4.1.
* C. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §2.4.
-/

public section

open CategoryTheory

namespace Representation

variable {A G V : Type*} [Semiring A] [Group G] [AddCommMonoid V] [Module A V]
  {H : Subgroup G} (σ : Representation A H V)

section Surjective

variable [TopologicalSpace G] [NonarchimedeanGroup G]

/-- **Evaluation at `1` on smooth coinduction is surjective onto the smooth vectors.** If `G` is
nonarchimedean and the stabilizer of `v` in `H` is open, then `v` is the value at `1` of a smooth
vector of the coinduction from `H`: the function supported on `H * K`, with value `σ h v` on
`h * K`, for an open subgroup `K` of `G` with `H ∩ K` fixing `v`. -/
theorem exists_mem_smoothVectors_coind_val_one_eq {v : V}
    (hv : IsOpen (σ.stabilizer v : Set H)) :
    ∃ f ∈ (σ.coind H.subtype).smoothVectors, f.val 1 = v := by
  -- An open subgroup `K` of `G` with `H ∩ K` in the stabilizer of `v`.
  obtain ⟨U, hU, hUv⟩ := exists_mem_nhds_one_forall_apply_eq hv 1
  obtain ⟨K, hKU⟩ := NonarchimedeanGroup.is_nonarchimedean U hU
  have hK : ∀ h : H, (h : G) ∈ K → σ h v = v := fun h hh ↦ hUv h (by simpa using hKU hh)
  obtain ⟨f, hf, h1⟩ := σ.exists_coindV_le_stabilizer_val_one_eq hK
  exact ⟨f, mem_smoothVectors_iff_exists_openSubgroup.2 ⟨K, hf⟩, h1⟩

end Surjective

end Representation

namespace TauCeti.SmoothRep

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

section Induction

variable (A : Type u) [Ring A] (H : Subgroup G)

/-- **Smooth induction** `Ind_H^G`, the functor `SmoothRep A H ⥤ SmoothRep A G` taking a smooth
representation `σ` of `H` to the smooth part of its coinduction to `G`: the left
`H`-covariant functions `G → σ` with open stabilizer under right translation. On morphisms it is
postcomposition. -/
-- An abbreviation, so that the object reduces to the smooth vectors of coinduction.
noncomputable abbrev indFunctor : SmoothRep.{max v w} A H ⥤ SmoothRep.{max v w} A G where
  obj X := SmoothRep.of (V := (X.obj.ρ.coind H.subtype).smoothVectors.toSubmodule)
    (X.obj.ρ.coind H.subtype).smoothVectors.toRepresentation
  map f := ObjectProperty.homMk <| Rep.ofHom <|
    (Representation.coindMap H.subtype f.hom.hom).restrictSmoothVectors
  map_id X := ObjectProperty.hom_ext _ <| Rep.hom_ext <| by
    ext
    simp
  map_comp f g := ObjectProperty.hom_ext _ <| Rep.hom_ext <| by
    ext
    simp

variable {A H}

-- The evaluation lemmas below are not `@[simp]`: `simp` first normalizes the functor objects in
-- the types of their left-hand sides, after which they no longer match.

/-- Smooth induction acts on morphisms by postcomposition. -/
theorem indFunctor_map_hom_hom_apply_val_val {X Y : SmoothRep.{max v w} A H} (f : X ⟶ Y)
    (x : ((indFunctor A H).obj X).obj) (g : G) :
    (((indFunctor A H).map f).hom.hom x).val.val g = f.hom.hom (x.val.val g) := by
  simp

/-- The group acts on smooth induction by right translation. -/
theorem indFunctor_obj_ρ_apply_val_val (X : SmoothRep.{max v w} A H) (g : G)
    (f : ((indFunctor A H).obj X).obj) (x : G) :
    ((((indFunctor A H).obj X).obj.ρ g) f).val.val x = f.val.val (x * g) := (rfl)

/-- The vectors of `Ind_H^G σ` are equivariant for left multiplication by `H`. -/
theorem indFunctor_obj_apply_mul (X : SmoothRep.{max v w} A H) (f : ((indFunctor A H).obj X).obj)
    (h : H) (g : G) : f.val.val (h * g) = X.obj.ρ h (f.val.val g) :=
  Representation.mem_coindV.1 f.val.property h g

/-- A vector `f` of `Ind_H^G σ` with `f 1 = 0` vanishes on `H`. -/
theorem indFunctor_obj_apply_eq_zero_of_mem {X : SmoothRep.{max v w} A H}
    {f : ((indFunctor A H).obj X).obj} (hf : f.val.val 1 = 0) {g : G} (hg : g ∈ H) :
    f.val.val g = 0 := by
  simpa [hf] using indFunctor_obj_apply_mul X f ⟨g, hg⟩ 1

/-- A morphism `φ` to a smooth induction is determined by its values at `1`: the value of `φ x` at
`g` is the value of `φ (π g x)` at `1`. -/
theorem hom_hom_apply_val_val_eq_hom_hom_ρ_apply_val_val_one {X : SmoothRep.{max v w} A G}
    {Y : SmoothRep.{max v w} A H} (φ : X ⟶ (indFunctor A H).obj Y) (x : X.obj) (g : G) :
    (φ.hom.hom x).val.val g = (φ.hom.hom (X.obj.ρ g x)).val.val 1 := by
  rw [Rep.hom_comm_apply, indFunctor_obj_ρ_apply_val_val, one_mul]

/-- Two vectors of `Ind_H^G σ` are equal if they are equal as functions on `G`. -/
@[ext]
theorem indFunctor_obj_ext {X : SmoothRep.{max v w} A H} {f f' : ((indFunctor A H).obj X).obj}
    (h : ∀ g, f.val.val g = f'.val.val g) : f = f' :=
  Subtype.ext (Subtype.ext (funext h))

variable (H) in
/-- **Evaluation at `g`** on `Ind_H^G σ`, as a linear map. For `g = 1` it is the `H`-map
`indEvalOne`. -/
noncomputable def indEval (X : SmoothRep.{max v w} A H) (g : G) :
    ((indFunctor A H).obj X).obj →ₗ[A] X.obj where
  toFun f := f.val.val g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation at `g` sends `f` to `f g`. -/
@[simp]
theorem indEval_apply (X : SmoothRep.{max v w} A H) (g : G) (f : ((indFunctor A H).obj X).obj) :
    indEval H X g f = f.val.val g :=
  (rfl)

variable (A H)

/-- Smooth induction preserves addition of morphisms. -/
instance additive_indFunctor : (indFunctor.{u, v, w} A H).Additive where
  map_add {_ _ f k} := by
    have h : (f + k).hom = f.hom + k.hom := (ι A H).map_add
    apply (ι A G).map_injective
    rw [(ι A G).map_add (f := (indFunctor A H).map f) (g := (indFunctor A H).map k)]
    apply Rep.hom_ext
    ext x
    refine indFunctor_obj_ext fun g ↦ ?_
    simp [h, Rep.add_hom]

variable {A} in
/-- **Evaluation at `1`**, the `H`-map `Ind_H^G σ → σ`. Over a commutative ring it corresponds to
the identity of `Ind_H^G σ` under Frobenius reciprocity (`resIndHomEquiv_symm_apply`). -/
noncomputable def indEvalOne (Y : SmoothRep.{max v w} A H) :
    Rep.res H.subtype ((indFunctor A H).obj Y).obj ⟶ Y.obj :=
  Rep.ofHom ((Y.obj.ρ.coindEvalOne H.subtype).comp
    ((Y.obj.ρ.coind H.subtype).smoothVectors.subtype.res H.subtype))

variable {A H}

/-- Evaluation at `1` sends `f` to `f 1`. -/
theorem indEvalOne_hom_apply (Y : SmoothRep.{max v w} A H)
    (f : ((indFunctor A H).obj Y).obj) : (indEvalOne H Y).hom f = f.val.val 1 := by
  simp [indEvalOne]

/-- The linear map underlying evaluation at `1` is `indEval H Y 1`. -/
theorem indEvalOne_hom_toLinearMap (Y : SmoothRep.{max v w} A H) :
    (indEvalOne H Y).hom.toLinearMap = indEval H Y 1 :=
  LinearMap.ext (indEvalOne_hom_apply Y)

/-- **Evaluation at `1` is nonzero on every nonzero subrepresentation of `Ind_H^G σ`.** -/
theorem eq_bot_of_forall_mem_indEvalOne_eq_zero (Y : SmoothRep.{max v w} A H)
    (P : Subrepresentation ((indFunctor A H).obj Y).obj.ρ)
    (hP : ∀ f ∈ P, (indEvalOne H Y).hom f = 0) : P = ⊥ :=
  Representation.eq_bot_of_forall_mem_coindEvalOne_eq_zero
    (Φ := (Y.obj.ρ.coind H.subtype).smoothVectors.subtype)
    (Subrepresentation.subtype_injective _) hP

/-- **Evaluation at `1` on `Ind_H^G σ` is surjective** when `G` is nonarchimedean. -/
theorem indEvalOne_surjective [NonarchimedeanGroup G] (Y : SmoothRep.{max v w} A H) :
    Function.Surjective (indEvalOne H Y).hom := fun v ↦ by
  obtain ⟨f, hf, hf1⟩ := Y.obj.ρ.exists_mem_smoothVectors_coind_val_one_eq
    (Representation.IsSmooth.isOpen_stabilizer v)
  exact ⟨⟨f, hf⟩, (indEvalOne_hom_apply Y _).trans hf1⟩

end Induction

section Frobenius

variable (A : Type u) [CommRing A] (H : Subgroup G)

/-- Smooth induction is linear over a commutative coefficient ring. -/
instance linear_indFunctor : (indFunctor.{u, v, w} A H).Linear A where
  map_smul f r := by
    have h : (r • f).hom = r • f.hom := (ι A H).map_smul r f
    apply (ι A G).map_injective
    rw [(ι A G).map_smul r ((indFunctor A H).map f)]
    apply Rep.hom_ext
    ext x
    refine indFunctor_obj_ext fun g ↦ ?_
    simp [h, Rep.smul_hom]

variable {A H}

/-- **Frobenius reciprocity for smooth induction.** For a smooth representation `π` of `G` and a
smooth representation `σ` of `H`, an `H`-map `f : π|_H → σ` corresponds to the `G`-map
`v ↦ (g ↦ f (π g v))` into `Ind_H^G σ`; conversely a `G`-map `F` into `Ind_H^G σ` corresponds to
`v ↦ F v 1`. It is the restriction–coinduction reciprocity `Rep.resCoindHomEquiv`, followed by
the adjunction `smoothPartAdjunction` between the inclusion of smooth representations and the
smooth part. -/
noncomputable def resIndHomEquiv (X : SmoothRep.{max v w} A G) (Y : SmoothRep.{max v w} A H) :
    (Rep.res H.subtype X.obj ⟶ Y.obj) ≃ (X ⟶ (indFunctor A H).obj Y) :=
  (Rep.resCoindHomEquiv.{w} H.subtype X.obj Y.obj).toEquiv.trans
    ((smoothPartAdjunction A G).homEquiv X (Rep.coind H.subtype Y.obj))

/-- Frobenius reciprocity sends an `H`-map `f : π|_H → σ` to `v ↦ (g ↦ f (π g v))`. -/
theorem resIndHomEquiv_apply_hom_hom_apply_val_val {X : SmoothRep.{max v w} A G}
    {Y : SmoothRep.{max v w} A H} (f : Rep.res H.subtype X.obj ⟶ Y.obj) (x : X.obj) (g : G) :
    ((resIndHomEquiv X Y f).hom.hom x).val.val g = f.hom (X.obj.ρ g x) := by
  rw [resIndHomEquiv, Equiv.trans_apply, Adjunction.homEquiv_unit]
  simp [Rep.resCoindHomEquiv_apply.{w}, Rep.resCoindToHom_hom_apply_coe.{u, v, v, w}]

/-- Inverse Frobenius reciprocity evaluates at `1`: a `G`-map `F : π → Ind_H^G σ` corresponds
to the `H`-map `v ↦ F v 1`. -/
theorem resIndHomEquiv_symm_apply_hom_apply {X : SmoothRep.{max v w} A G}
    {Y : SmoothRep.{max v w} A H} (F : X ⟶ (indFunctor A H).obj Y) (x : X.obj) :
    ((resIndHomEquiv X Y).symm F).hom x = (F.hom.hom x).val.val 1 := by
  rw [resIndHomEquiv, Equiv.symm_trans_apply, Adjunction.homEquiv_counit]
  simp

/-- Frobenius reciprocity sends only the zero map to the zero map. -/
@[simp]
theorem resIndHomEquiv_apply_eq_zero_iff {X : SmoothRep.{max v w} A G}
    {Y : SmoothRep.{max v w} A H} {f : Rep.res H.subtype X.obj ⟶ Y.obj} :
    resIndHomEquiv X Y f = 0 ↔ f = 0 := by
  have h : (resIndHomEquiv X Y).symm 0 = 0 := by
    ext x
    exact (resIndHomEquiv_symm_apply_hom_apply 0 x).trans (by simp)
  rw [← Equiv.eq_symm_apply, h]

/-- **Embeddings into induced representations.** If `π` is irreducible and `f : π|_H → σ` is not
zero, then the `G`-map `π → Ind_H^G σ` corresponding to `f` under Frobenius reciprocity is
injective. -/
theorem resIndHomEquiv_apply_injective_of_ne_zero {X : SmoothRep.{max v w} A G}
    {Y : SmoothRep.{max v w} A H} [IsSimpleOrder (Subrepresentation X.obj.ρ)]
    {f : Rep.res H.subtype X.obj ⟶ Y.obj} (hf : f ≠ 0) :
    Function.Injective (resIndHomEquiv X Y f).hom.hom :=
  Representation.IntertwiningMap.injective_of_ne_zero fun h ↦
    hf <| resIndHomEquiv_apply_eq_zero_iff.mp <| ObjectProperty.hom_ext _ <| Rep.hom_ext h

/-- Frobenius reciprocity is natural in the representation `π` of `G`. -/
theorem resIndHomEquiv_symm_comp {X' X : SmoothRep.{max v w} A G} {Y : SmoothRep.{max v w} A H}
    (f : X' ⟶ X) (F : X ⟶ (indFunctor A H).obj Y) :
    (resIndHomEquiv X' Y).symm (f ≫ F) =
      Rep.resMap H.subtype f.hom ≫ (resIndHomEquiv X Y).symm F := by
  rw [resIndHomEquiv, resIndHomEquiv, Equiv.symm_trans_apply, Equiv.symm_trans_apply,
    Adjunction.homEquiv_naturality_left_symm]
  exact (Rep.resCoindAdjunction.{w} A H.subtype).homEquiv_naturality_left_symm _ _

/-- Frobenius reciprocity is natural in the representation `σ` of `H`. -/
theorem resIndHomEquiv_comp {X : SmoothRep.{max v w} A G} {Y Y' : SmoothRep.{max v w} A H}
    (f : Rep.res H.subtype X.obj ⟶ Y.obj) (g : Y ⟶ Y') :
    resIndHomEquiv X Y' (f ≫ g.hom) = resIndHomEquiv X Y f ≫ (indFunctor A H).map g := by
  simp only [resIndHomEquiv, Equiv.trans_apply]
  refine (congrArg _ ((Rep.resCoindAdjunction.{w} A H.subtype).homEquiv_naturality_right
    f g.hom)).trans <| ((smoothPartAdjunction A G).homEquiv_naturality_right _ _).trans ?_
  -- The smooth part of postcomposition with `g` is smooth induction of `g`.
  congr 1
  apply ObjectProperty.hom_ext
  ext
  simp

/-- Inverse Frobenius reciprocity is composition with evaluation at `1`. -/
theorem resIndHomEquiv_symm_apply {X : SmoothRep.{max v w} A G} {Y : SmoothRep.{max v w} A H}
    (F : X ⟶ (indFunctor A H).obj Y) :
    (resIndHomEquiv X Y).symm F = Rep.resMap H.subtype F.hom ≫ indEvalOne H Y := by
  ext x
  exact (resIndHomEquiv_symm_apply_hom_apply F x).trans (indEvalOne_hom_apply Y (F.hom.hom x)).symm

variable (A H) in
/-- **Frobenius reciprocity for smooth induction**, as an adjunction: restriction from `G` to `H`
is left adjoint to smooth induction `Ind_H^G : SmoothRep A H ⥤ SmoothRep A G`. Its bijection on
morphisms is `resIndHomEquiv` (`resIndAdjunction_homEquiv_apply`). -/
noncomputable def resIndAdjunction :
    resFunctor A (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G) ⊣ indFunctor.{u, v, w} A H :=
  Adjunction.mkOfHomEquiv
    { homEquiv X Y := (ObjectProperty.fullyFaithfulι _).homEquiv.trans (resIndHomEquiv X Y)
      homEquiv_naturality_left_symm f g := ObjectProperty.hom_ext _ (resIndHomEquiv_symm_comp f g)
      homEquiv_naturality_right f g := resIndHomEquiv_comp f.hom g }

/-- The bijection on morphisms of `resIndAdjunction` is `resIndHomEquiv`. -/
@[simp]
theorem resIndAdjunction_homEquiv_apply {X : SmoothRep.{max v w} A G}
    {Y : SmoothRep.{max v w} A H}
    (f : (resFunctor A (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G)).obj X ⟶ Y) :
    (resIndAdjunction A H).homEquiv X Y f = resIndHomEquiv X Y f.hom := by
  simp only [resIndAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact (Equiv.trans_apply _ _ f).trans (congrArg _
    (((ObjectProperty.fullyFaithfulι _).homEquiv_apply f).trans (ObjectProperty.ι_map _)))

/-- The inverse bijection on morphisms of `resIndAdjunction` is the inverse of
`resIndHomEquiv`. -/
@[simp]
theorem resIndAdjunction_homEquiv_symm_apply_hom {X : SmoothRep.{max v w} A G}
    {Y : SmoothRep.{max v w} A H} (F : X ⟶ (indFunctor A H).obj Y) :
    (((resIndAdjunction A H).homEquiv X Y).symm F).hom = (resIndHomEquiv X Y).symm F := by
  apply (resIndHomEquiv X Y).injective
  rw [← resIndAdjunction_homEquiv_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The counit of `resIndAdjunction` is evaluation at `1`. -/
@[simp]
theorem resIndAdjunction_counit_app_hom (Y : SmoothRep.{max v w} A H) :
    ((resIndAdjunction A H).counit.app Y).hom = indEvalOne H Y := by
  rw [← Adjunction.homEquiv_symm_id]
  ext x
  exact (resIndHomEquiv_symm_apply_hom_apply (𝟙 _) x).trans (indEvalOne_hom_apply Y x).symm

/-- The counit of `resIndAdjunction` sends `f` to `f 1`. -/
theorem resIndAdjunction_counit_app_hom_hom_apply (Y : SmoothRep.{max v w} A H)
    (f : ((indFunctor A H).obj Y).obj) :
    ((resIndAdjunction A H).counit.app Y).hom.hom f = f.val.val 1 := by
  rw [resIndAdjunction_counit_app_hom]
  exact indEvalOne_hom_apply Y f

/-- The unit of `resIndAdjunction` sends a vector `x` of `π` to the function `g ↦ π g x`. -/
theorem resIndAdjunction_unit_app_hom_hom_apply_val_val (X : SmoothRep.{max v w} A G) (x : X.obj)
    (g : G) :
    (((resIndAdjunction A H).unit.app X).hom.hom x).val.val g = X.obj.ρ g x := by
  rw [← Adjunction.homEquiv_id, resIndAdjunction_homEquiv_apply]
  exact resIndHomEquiv_apply_hom_hom_apply_val_val _ x g

end Frobenius

end TauCeti.SmoothRep
