/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.Colon
import TauCeti.RingTheory.Support.BaseChange

/-!
# The obstruction to submodule containment after flat base change

Containment of `P` in `Q` is detected by the image of `P` in `M ⧸ Q`. When `P` is finitely
generated this image is a finite module, so its support is cut out by its annihilator,
the colon ideal `Q : P`. Flatness ensures that the image still embeds in the quotient after
base change.
-/

public section

open TensorProduct LinearMap

namespace Submodule

/-- After flat scalar extension to `A`, a finitely generated submodule `P` is contained in the
extension of `Q` exactly when the colon ideal `Q : P` generates the unit ideal of `A`. -/
theorem baseChange_le_iff_map_colon_eq_top {R A M : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Module.Flat R A] [AddCommGroup M] [Module R M]
    {P Q : Submodule R M} (hP : P.FG) :
    P.baseChange A ≤ Q.baseChange A ↔ (Q.colon (P : Set M)).map (algebraMap R A) = ⊤ := by
  let f := Q.mkQ ∘ₗ P.subtype
  have hrange : LinearMap.range f = P.map Q.mkQ := by simp [f, LinearMap.range_comp]
  have hfinite : Module.Finite R (LinearMap.range f) := by
    rw [hrange, Module.Finite.iff_fg]
    exact hP.map _
  have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := A)
    (LinearMap.range f).subtype Subtype.val_injective
  have hAnn : Module.annihilator R (LinearMap.range f) = Q.colon (P : Set M) := by
    rw [hrange]
    exact annihilator_map_mkQ_eq_colon
  have hle : P.baseChange A ≤ Q.baseChange A ↔ f.lTensor A = 0 := by
    dsimp only [f]
    rw [lTensor_comp, ← range_le_ker_iff, lTensor_mkQ, ← restrictScalars_le R]
    rfl
  rw [hle, ← hAnn, TauCeti.Module.annihilator_map_eq_top_iff_subsingleton_tensorProduct,
    ← range_eq_bot, lTensor_range, range_eq_bot]
  exact ⟨fun h ↦ ⟨fun x y ↦ hinj (by rw [h]; rfl)⟩,
    fun h ↦ LinearMap.ext fun x ↦ by simp only [Subsingleton.elim x 0, map_zero]⟩

end Submodule
