/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.Algebra.Category.FGModuleCat.Vertex
public import TauCeti.CategoryTheory.Skeletal
import TauCeti.Algebra.Category.FGModuleCat.DivisionRing
import TauCeti.Algebra.Category.FGModuleCat.Zero
import TauCeti.CategoryTheory.Preadditive.Indecomposable.Split

/-!
# The dimension vectors of indecomposable representations

For an additive functor between categories of finite-dimensional spaces over division rings,
the dimension vectors lie in the nonnegative quadrant and meet each axis in its unit vector.
This gives the two endpoints for ordering the dimension vectors by slope.
-/

public section

open CategoryTheory Limits ZeroObject Comma FGModuleCat

universe u w

namespace TauCeti.Species

variable {D : Type u} {E : Type w} [DivisionRing D] [DivisionRing E]
    (F : FGModuleCat.{u} D ⥤ FGModuleCat.{w} E) [F.Additive]

/-- The set of dimension vectors of indecomposables, without multiplicities. -/
def indecomposableVectors : Set (ℤ × ℤ) :=
  {v | ∃ X : Comma F (𝟭 _), Indecomposable X ∧ X.dimensionVector = v}

/-- The regular module at the sink realizes the vertical unit vector. -/
theorem sink_mem_indecomposableVectors : (0, 1) ∈ indecomposableVectors F :=
  ⟨_, indecomposable_atSink (F := F), dimensionVector_atSink⟩

/-- The regular module at the source realizes the horizontal unit vector. -/
theorem source_mem_indecomposableVectors : (1, 0) ∈ indecomposableVectors F :=
  ⟨_, indecomposable_regularAtSource F, dimensionVector_regularAtSource F⟩

variable {F} {v : ℤ × ℤ}

/-- The dimension multiplier gives the sink dimension of the source projective. -/
theorem projective_mem_indecomposableVectors (F : FGModuleCat.{u} D ⥤ FGModuleCat.{w} E)
    [F.Additive] : (1, (Module.finrank E (F.obj (of D D)) : ℤ)) ∈ indecomposableVectors F :=
  ⟨_, indecomposable_freeObj F, dimensionVector_freeObj F⟩

/-- Membership is witnessed by an actual indecomposable representation. -/
theorem mem_indecomposableVectors_iff :
    v ∈ indecomposableVectors F ↔
      ∃ X : Comma F (𝟭 _), Indecomposable X ∧ X.dimensionVector = v := Iff.rfl

private theorem exists_surjective_indecomposableVectors
    (F : FGModuleCat.{u} D ⥤ FGModuleCat.{w} E) [F.Additive] :
    ∃ f : Skeleton (ObjectProperty.FullSubcategory (Indecomposable (C := Comma F (𝟭 _)))) →
      indecomposableVectors F, Function.Surjective f := by
  let P : ObjectProperty (Comma F (𝟭 _)) := Indecomposable
  let f : P.FullSubcategory → indecomposableVectors F := fun X ↦
    ⟨X.obj.dimensionVector, mem_indecomposableVectors_iff.mpr ⟨X.obj, X.property, rfl⟩⟩
  have he : ∀ X Y : P.FullSubcategory, Nonempty (X.obj ≅ Y.obj) → f X = f Y :=
    fun _ _ ⟨e⟩ ↦ Subtype.ext (dimensionVector_eq_of_iso e)
  refine ⟨P.skeletonLift f he, ?_⟩
  rintro ⟨v, hv⟩
  obtain ⟨X, hX, rfl⟩ := mem_indecomposableVectors_iff.mp hv
  exact ⟨toSkeleton (⟨X, hX⟩ : P.FullSubcategory), by
    rw [ObjectProperty.skeletonLift_toSkeleton]⟩

/-- Finite representation type implies finiteness of the set of indecomposable dimensions. -/
theorem finite_indecomposableVectors
    (hf : Finite (Skeleton (ObjectProperty.FullSubcategory
      (Indecomposable (C := Comma F (𝟭 _)))))) :
    (indecomposableVectors F).Finite := by
  obtain ⟨f, hs⟩ := exists_surjective_indecomposableVectors F
  exact Set.finite_coe_iff.mp (Finite.of_surjective f hs)

/-- In finite representation type the number of indecomposable dimensions is bounded by
the number of isomorphism classes of indecomposables. -/
theorem ncard_indecomposableVectors_le_card
    (hf : Finite (Skeleton (ObjectProperty.FullSubcategory
      (Indecomposable (C := Comma F (𝟭 _)))))) :
    (indecomposableVectors F).ncard ≤
      Nat.card (Skeleton (ObjectProperty.FullSubcategory
        (Indecomposable (C := Comma F (𝟭 _))))) := by
  obtain ⟨f, hs⟩ := exists_surjective_indecomposableVectors F
  exact Nat.card_le_card_of_surjective f hs

/-- Both coordinates of a dimension vector are nonnegative. -/
theorem nonneg_of_mem_indecomposableVectors (hv : v ∈ indecomposableVectors F) : 0 ≤ v := by
  obtain ⟨X, _, rfl⟩ := hv
  exact ⟨by simp, by simp⟩

/-- An indecomposable supported at the sink has dimension one there. -/
theorem eq_sink_of_fst_eq_zero (hv : v ∈ indecomposableVectors F) (h : v.1 = 0) :
    v = (0, 1) := by
  obtain ⟨X, hX, rfl⟩ := hv
  have hz : IsZero X.left := by
    simpa [isZero_iff_subsingleton, Module.finrank_eq_zero_iff_of_free] using h
  by_contra hn
  have := hX.epi_of_dimensionVector_ne hn
  exact hX.1 ((Comma.isZero_iff _).mpr
    ⟨hz, IsZero.of_epi_eq_zero X.hom ((F.map_isZero hz).eq_of_src _ _)⟩)

/-- Away from the sink simple the source coordinate is positive. -/
theorem fst_pos_of_ne_sink {v : ℤ × ℤ} (hv : v ∈ indecomposableVectors F)
    (hne : v ≠ (0, 1)) : 0 < v.1 :=
  lt_of_le_of_ne (nonneg_of_mem_indecomposableVectors hv).1
    fun e ↦ hne (eq_sink_of_fst_eq_zero hv e.symm)

/-- An indecomposable supported at the source has dimension one there. -/
theorem eq_source_of_snd_eq_zero (hv : v ∈ indecomposableVectors F) (h : v.2 = 0) :
    v = (1, 0) := by
  obtain ⟨X, hX, rfl⟩ := hv
  have hz : IsZero X.right := by
    simpa [isZero_iff_subsingleton, Module.finrank_eq_zero_iff_of_free] using h
  have hn : 𝟙 X.left ≠ 0 := fun he ↦
    hX.1 ((Comma.isZero_iff _).mpr ⟨(IsZero.iff_id_eq_zero _).mpr he, hz⟩)
  obtain ⟨i, p, hip⟩ := exists_comp_eq_id_of_ne_zero _ hn
  have hz' := isZero_regularAtSource_right F
  rw [Category.id_comp] at hip
  let e := eqToIso (regularAtSource_left F)
  have he : (e.hom ≫ i) ≫ p ≫ e.inv = 𝟙 _ := by
    rw [Category.assoc, ← Category.assoc i, hip, Category.id_comp, Iso.hom_inv_id]
  let r : Retract (regularAtSource F) X :=
    ⟨⟨e.hom ≫ i, 0, hz.eq_of_tgt _ _⟩, ⟨p ≫ e.inv, 0, hz'.eq_of_tgt _ _⟩,
      Comma.hom_ext _ _ he (hz'.eq_of_src _ _)⟩
  have : IsSplitEpi r.r := ⟨⟨r.splitEpi⟩⟩
  have := hX.isIso_of_isSplitEpi r.r fun hy ↦
    not_subsingleton D (isZero_iff_subsingleton.mp
      (((Comma.isZero_iff _).mp hy).1.of_iso e.symm))
  rw [dimensionVector_eq_of_iso (asIso r.r), dimensionVector_regularAtSource]

end TauCeti.Species
