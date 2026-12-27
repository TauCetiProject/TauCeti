/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.Algebra.Module.Torsion.Localization
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import TauCeti.Algebra.Module.Torsion.Basic

/-!
# Tensoring with a principal localization

For a nonunit `f`, the module `R ⧸ (f)` is nonzero and vanishes after tensoring
with the localization away from `f`. Thus tensoring with the localization does
not reflect isomorphisms. This is the module obstruction for a proper principal
open in the h-descent check of EnhancedDerivedSheaves E2.8.
-/

public section

open CategoryTheory Limits MonoidalCategory TensorProduct
open scoped ZeroObject

namespace IsLocalization.Away

universe u v

variable {R : Type u} [CommRing R] {f : R}
  (S : Type v) [CommRing S] [Algebra R S] [IsLocalization.Away f S]

/-- The quotient by a nonunit is a nonzero module killed by localization away from it. -/
theorem nontrivial_quotient_and_subsingleton_tensorProduct (hf : ¬ IsUnit f) :
    Nontrivial (R ⧸ Ideal.span {f}) ∧ Subsingleton (S ⊗[R] (R ⧸ Ideal.span {f})) := by
  refine ⟨Ideal.Quotient.nontrivial_iff.mpr (mt Ideal.span_singleton_eq_top.mp hf), ?_⟩
  apply ((Submonoid.powers f).isTorsion'_iff_subsingleton_tensorProduct S).mp
  have h : Module.IsTorsionBy R (R ⧸ Ideal.span {f}) f :=
    Module.isTorsionBy_quotient_span_singleton f
  exact Module.isTorsion'_iff.mpr fun x ↦ ⟨f, Submonoid.mem_powers f, h (x := x)⟩

/-- Tensoring with a localization away from a nonunit sends the map from the
zero module to the quotient by that nonunit to an isomorphism. -/
theorem not_reflectsIsomorphisms_tensorLeft (A : Type u) [CommRing A] [Algebra R A]
    [IsLocalization.Away f A] (hf : ¬ IsUnit f) :
    ¬ (tensorLeft (ModuleCat.of R A)).ReflectsIsomorphisms := by
  intro h
  let X := ModuleCat.of R (R ⧸ Ideal.span {f})
  let F := tensorLeft (ModuleCat.of R A)
  have : F.ReflectsIsomorphisms := h
  obtain ⟨hX, hFX⟩ := nontrivial_quotient_and_subsingleton_tensorProduct A hf
  have hz : IsZero (F.obj X) := ModuleCat.isZero_iff_subsingleton.mpr hFX
  let g : (0 : ModuleCat.{u} R) ⟶ X := 0
  have : IsIso (F.map g) := (F.map_isZero (isZero_zero _)).isIso hz _
  have : IsIso g := isIso_of_reflects_iso g F
  have : Nontrivial (R ⧸ Ideal.span {f}) := hX
  exact not_subsingleton _ (ModuleCat.isZero_iff_subsingleton.mp
    ((isZero_zero _).of_iso (asIso g).symm))

end IsLocalization.Away
