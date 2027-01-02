/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardCofiber

/-!
# Transporting a Nygaard image calculation to the derived category

An image calculation may describe the reduction as a set or as a span over a coefficient
ring. For the derived comparison we need the action of the entire ring through Frobenius.
Taking the span for this action gives a target independent of the proof of the calculation.
-/

public section

open CategoryTheory DerivedCategory Ideal

universe u w

namespace TauCeti.Prismatic.Nygaard

variable {B : Type u} [CommRing B] (φ : B →+* B) {d : B} (hd : IsRegular d) (i : ℕ)

/-- The span of a subset of the reduction for the action through `φ`. -/
noncomputable def frobeniusSpan (s : Set (B ⧸ span {d})) :
    Submodule B ((ModuleCat.restrictScalars φ).obj (ModuleCat.of B (B ⧸ span {d}))) :=
  Submodule.span B s

variable {s : Set (B ⧸ span {d})} (h : Set.range (grDividedFrobenius φ hd i) = s)

include h in
/-- The span of the computed image is precisely the linear range for the twisted action. -/
theorem range_grDividedFrobeniusHom_eq_span :
    (grDividedFrobeniusHom φ hd i).hom.range = frobeniusSpan φ s := by
  have he : s = SetLike.coe (grDividedFrobeniusHom φ hd i).hom.range := by
    rw [← h]
    exact Set.ext fun y ↦ (mem_range_grDividedFrobeniusHom_iff φ hd i y).symm
  rw [he]
  exact (Submodule.span_eq (grDividedFrobeniusHom φ hd i).hom.range).symm

include h in
/-- Taking the span for the twisted action adds no elements to the computed image. -/
theorem mem_frobeniusSpan_iff (x : B ⧸ span {d}) :
    x ∈ frobeniusSpan φ s ↔ x ∈ s := by
  rw [← range_grDividedFrobeniusHom_eq_span φ hd i h, mem_range_grDividedFrobeniusHom_iff, h]

variable [HasDerivedCategory.{w} (ModuleCat.{u} B)]

local notation "D" => DerivedCategory.singleFunctor (ModuleCat B) 0

/-- A calculation of the image of divided Frobenius identifies the cofiber with the
computed submodule, with the scalar action through Frobenius. -/
noncomputable def grCofiberSpanIso :
    Q.obj (grCofiber φ (span {d}) i) ≅ (D).obj (ModuleCat.of B (frobeniusSpan φ s)) :=
  grCofiberImageIso φ hd i ≪≫ (D).mapIso
    (LinearEquiv.ofEq _ _ (range_grDividedFrobeniusHom_eq_span φ hd i h)).toModuleIso

/-- The inclusion of the computed submodule recovers the divided Frobenius comparison. -/
@[reassoc]
theorem grCofiberSpanIso_hom_subtype :
    (grCofiberSpanIso φ hd i h).hom ≫ (D).map (ModuleCat.ofHom (frobeniusSpan φ s).subtype) =
      (grCofiberIso φ (span {d}) i).hom ≫ (D).map (grDividedFrobeniusHom φ hd i) := by
  rw [← grCofiberImageIso_hom_subtype, grCofiberSpanIso, Iso.trans_hom, Category.assoc,
    Functor.mapIso_hom, ← Functor.map_comp]
  rfl

end TauCeti.Prismatic.Nygaard
