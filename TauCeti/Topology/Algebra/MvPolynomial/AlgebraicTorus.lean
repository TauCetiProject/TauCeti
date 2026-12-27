/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Constructions
public import TauCeti.RingTheory.MvPolynomial.AlgebraicTorus

/-!
# The topology of the algebraic torus

Over a topological commutative ring `R`, the zero locus in `R^(ι ⊕ ι)` of the equations
`xᵢ yᵢ - 1` (`TauCeti.algebraicTorusEquations`), with the subspace topology of the product
topology, is homeomorphic to the algebraic torus `(Rˣ)^ι`, where the units `Rˣ` carry
their usual topology, induced by `u ↦ (u, u⁻¹)`.

## Main declarations

* `TauCeti.algebraicTorusHomeomorph`: the zero locus of `xᵢ yᵢ - 1` is homeomorphic to `(Rˣ)^ι`,
  by sending a point to the units `xᵢ` with inverses `yᵢ`.
-/

public section

namespace TauCeti

variable (R : Type*) [CommRing R] [TopologicalSpace R] (ι : Type*)

/-- Over a topological commutative ring `R`, the zero locus of `xᵢ yᵢ - 1` in `R^(ι ⊕ ι)` is
homeomorphic to the algebraic torus `(Rˣ)^ι`, by sending a point to the units `xᵢ` with inverses
`yᵢ`. -/
def algebraicTorusHomeomorph :
    affineZeroLocus (algebraicTorusEquations R ι) ≃ₜ (ι → Rˣ) where
  toFun z i := ⟨(z : ι ⊕ ι → R) (Sum.inl i), (z : ι ⊕ ι → R) (Sum.inr i),
    mem_affineZeroLocus_algebraicTorusEquations.1 z.property i,
    (mul_comm _ _).trans (mem_affineZeroLocus_algebraicTorusEquations.1 z.property i)⟩
  invFun w := ⟨Sum.elim (fun i ↦ (w i : R)) fun i ↦ ↑(w i)⁻¹,
    mem_affineZeroLocus_algebraicTorusEquations.2 fun i ↦ (w i).mul_inv⟩
  left_inv z := by ext (i | i) <;> rfl
  right_inv w := rfl
  continuous_toFun := continuous_pi fun i ↦ Units.continuous_iff.2
    ⟨(continuous_apply (Sum.inl i)).comp continuous_subtypeVal,
      (continuous_apply (Sum.inr i)).comp continuous_subtypeVal⟩
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun j ↦ ?_) _
    rcases j with i | i
    · exact Units.continuous_val.comp (continuous_apply i)
    · exact Units.continuous_coe_inv.comp (continuous_apply i)

@[simp]
theorem coe_algebraicTorusHomeomorph_apply (z : affineZeroLocus (algebraicTorusEquations R ι))
    (i : ι) : (algebraicTorusHomeomorph R ι z i : R) = (z : ι ⊕ ι → R) (Sum.inl i) :=
  (rfl)

@[simp]
theorem coe_inv_algebraicTorusHomeomorph_apply
    (z : affineZeroLocus (algebraicTorusEquations R ι)) (i : ι) :
    (↑(algebraicTorusHomeomorph R ι z i)⁻¹ : R) = (z : ι ⊕ ι → R) (Sum.inr i) :=
  (rfl)

@[simp]
theorem coe_algebraicTorusHomeomorph_symm_apply_inl (w : ι → Rˣ) (i : ι) :
    ((algebraicTorusHomeomorph R ι).symm w : ι ⊕ ι → R) (Sum.inl i) = w i :=
  (rfl)

@[simp]
theorem coe_algebraicTorusHomeomorph_symm_apply_inr (w : ι → Rˣ) (i : ι) :
    ((algebraicTorusHomeomorph R ι).symm w : ι ⊕ ι → R) (Sum.inr i) = ↑(w i)⁻¹ :=
  (rfl)

end TauCeti
