/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import TauCeti.Algebra.Module.Torsion.Localization
import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact

/-!
# Failure of conservativity after inverting a nonunit

If an algebra inverts a nonunit `f`, the nonzero module `R ⧸ (f)` vanishes after tensoring
with that algebra. In particular, restriction to a proper principal open does not reflect
isomorphisms of modules.
-/

public section

open CategoryTheory Limits MonoidalCategory

namespace IsLocalization.Away

universe u

/-- Tensoring with an algebra inverting a nonunit does not reflect isomorphisms of modules.
In particular this applies to localization away from that nonunit. -/
theorem not_reflectsIsomorphisms_tensorLeft {R : Type u} [CommRing R] {f : R}
    (A : Type u) [CommRing A] [Algebra R A] (hu : IsUnit (algebraMap R A f)) (hf : ¬ IsUnit f) :
    ¬ (tensorLeft (ModuleCat.of R A)).ReflectsIsomorphisms := by
  intro h
  let X := ModuleCat.of R (R ⧸ Ideal.span {f})
  let F := tensorLeft (ModuleCat.of R A)
  have : F.ReflectsIsomorphisms := h
  have hF : JointlyReflectIsomorphisms (fun _ : Unit ↦ F) :=
    ⟨fun f hf ↦ (isIso_iff_of_reflects_iso f F).mp (hf ())⟩
  have hz : IsZero (F.obj X) := ModuleCat.isZero_iff_subsingleton.mpr
    (subsingleton_tensorProduct_quotient_span_singleton hu)
  have hX : IsZero X := hF.isZero_iff.mpr (fun _ ↦ hz)
  have : Nontrivial (R ⧸ Ideal.span {f}) :=
    Ideal.Quotient.nontrivial_iff.mpr (Ideal.span_singleton_ne_top hf)
  exact not_subsingleton (R ⧸ Ideal.span {f}) (ModuleCat.isZero_iff_subsingleton.mp hX)

end IsLocalization.Away
