/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Associated.Circle.Character.Basic
public import TauCeti.Topology.VectorBundle.Orientation.Complex.Basic
import TauCeti.Analysis.Complex.Inner
import TauCeti.Topology.VectorBundle.Orientation.Complex.OrthonormalFrame

/-!
# The complex orientation of the line of a character

Let `P → B` be a principal `G`-bundle and `χ : G → U(1)` a continuous character. A principal frame
identifies each fibre of the line `P ×_χ ℂ` (`TauCeti.CharacterLineBundle P χ`) with `ℂ`, so the
fibre has an orthonormal basis `(e, i e)` positive for the orientation underlying the complex
structure.

## Main results

* `TauCeti.AssociatedBundle.exists_orthonormalBasis_orientation_eq_complex_characterLineBundle`: the
  orientation of `P ×_χ ℂ` underlying its complex structure has orthonormal frames `(e, i e)`.
-/

public section

noncomputable section

open Bundle Module MulOpposite

namespace TauCeti

namespace AssociatedBundle

variable {G : Type*} [Group G] [TopologicalSpace G] {B : Type*} [TopologicalSpace B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] {χ : G →ₜ* Circle}

/-- **The complex orientation of the line of a character has the frames `(e, i e)`.** Every fibre of
`P ×_χ ℂ` has an orthonormal basis `(e, i e)` which is positive for the orientation underlying the
complex structure. -/
theorem exists_orthonormalBasis_orientation_eq_complex_characterLineBundle
    (h : 2 * finrank ℂ ℂ = 2) (x : B) :
    ∃ b : OrthonormalBasis (Fin 2) ℝ (CharacterLineBundle P χ x),
      b.toBasis.orientation = VectorBundleOrientation.reindex (finCongr h)
          (VectorBundleOrientation.complex ℂ (CharacterLineBundle P χ)) x ∧
        b 1 = Complex.I • b 0 := by
  let _ := χ.distribMulActionComplex
  refine VectorBundleOrientation.exists_orthonormalBasis_orientation_eq_complex
    (fun x v w ↦ ?_) h x
  obtain ⟨p⟩ := nonempty_fiber_of_nonempty G P x
  -- A principal frame `p` identifies the fibre with `ℂ`, complex linearly and isometrically.
  let e : ℂ ≃ₗᵢ[ℝ] CharacterLineBundle P χ x := mkLinearIsometryEquiv ℝ G p
  have he (a : ℂ) : e (Complex.I • a) = Complex.I • e a := by
    simpa only [e, mkLinearIsometryEquiv_apply, mkContinuousLinearEquiv_apply] using
      map_smul (mkContinuousLinearEquiv ℂ G p) Complex.I a
  obtain ⟨a, rfl⟩ := e.surjective v
  obtain ⟨b, rfl⟩ := e.surjective w
  rw [← he, ← he, e.inner_map_map, e.inner_map_map, smul_eq_mul, smul_eq_mul,
    Complex.real_inner_I_mul_left, ← mul_assoc, Complex.I_mul_I, neg_one_mul, inner_neg_right,
    neg_neg]

end AssociatedBundle

end TauCeti
