/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Irreducible.Absolute
import Mathlib.RingTheory.TensorProduct.Free
import TauCeti.LinearAlgebra.LinearIndependent.BaseChange

/-!
# Absolute irreducibility under extension of scalars

Let `ρ` be a representation of a monoid on a finite free module over a commutative ring `A`. If
the fibre of `ρ` over some field `k` is absolutely irreducible, so is its fibre over every field
`K` into which `A` embeds: in coordinates, some `n²` of the matrices `ρ g` have a determinant that
is nonzero in `k`, hence in `K`. Over a field `A = k`, applied to `k` itself, this says that
absolute irreducibility is unchanged by extension of scalars to any field.

## Main results

* `Representation.isAbsolutelyIrreducible_baseChange_of_baseChange`: absolute irreducibility of one
  fibre of a representation on a finite free module passes to every field containing the ring.
* `Representation.isAbsolutelyIrreducible_baseChange_iff`: over a field, a representation is
  absolutely irreducible exactly when its extension of scalars to a field is.
-/

public section

open TensorProduct

namespace Representation

section Ring

variable {A G V : Type*} [CommRing A] [Monoid G] [AddCommGroup V] [Module A V]
  {ρ : Representation A G V}

/-- After extending scalars to a field `L`, the operators `ρ g` span the endomorphisms exactly
when their matrix coordinates in a basis `b`, read in `L`, span the coordinate space. -/
private theorem span_range_baseChange_eq_top_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι A V) (L : Type*) [Field L] [Algebra A L] :
    Submodule.span L (Set.range (baseChange L ρ)) = ⊤ ↔
      Submodule.span L (Set.range fun g ↦ algebraMap A L ∘ fun ij : ι × ι ↦
        LinearMap.toMatrix b b (ρ g) ij.1 ij.2) = ⊤ := by
  -- Coordinates on `End_L(L ⊗ V)` in the basis extended from `b`.
  let Ψ : Module.End L (L ⊗[A] V) ≃ₗ[L] (ι × ι → L) :=
    (LinearMap.toMatrix (Algebra.TensorProduct.basis L b) (Algebra.TensorProduct.basis L b)).trans
      ((Matrix.ofLinearEquiv L).symm.trans (LinearEquiv.curry L L ι ι).symm)
  have hΨ : (Set.range fun g ↦ algebraMap A L ∘ fun ij : ι × ι ↦
      LinearMap.toMatrix b b (ρ g) ij.1 ij.2) = Ψ.toLinearMap '' Set.range (baseChange L ρ) := by
    rw [← Set.range_comp]
    congr 1
    funext g
    ext ⟨i, j⟩
    simp [Ψ, LinearMap.toMatrix_baseChange]
  rw [hΨ, Submodule.span_image, Submodule.map_eq_top_iff]

/-- **Absolute irreducibility spreads from one fibre to the generic fibre.** For a representation
of a monoid on a finite free module over a commutative ring `A`, if the fibre over some field `k`
is absolutely irreducible, then so is the fibre over every field `K` into which `A` embeds. -/
theorem isAbsolutelyIrreducible_baseChange_of_baseChange [Module.Free A V] [Module.Finite A V]
    {k K : Type*} [Field k] [Field K] [Algebra A k] [Algebra A K] [FaithfulSMul A K]
    (h : (baseChange k ρ).IsAbsolutelyIrreducible) : (baseChange K ρ).IsAbsolutelyIrreducible := by
  classical
  have : Nontrivial A := (algebraMap A k).domain_nontrivial
  have hpos := h.finrank_pos
  rw [Module.finrank_baseChange] at hpos
  refine ⟨by rwa [Module.finrank_baseChange], ?_⟩
  have h' := h.span_range_eq_top
  rw [span_range_baseChange_eq_top_iff (Module.Free.chooseBasis A V)] at h' ⊢
  exact TauCeti.span_range_algebraMap_comp_eq_top_of_span_eq_top h'

end Ring

section Field

variable {k K G V : Type*} [Field k] [Field K] [Algebra k K] [Monoid G] [AddCommGroup V]
  [Module k V]

/-- **Absolute irreducibility is invariant under extension of scalars.** A representation over a
field `k` is absolutely irreducible exactly when its extension of scalars to a field `K` is. -/
@[simp]
theorem isAbsolutelyIrreducible_baseChange_iff {ρ : Representation k G V} :
    (baseChange K ρ).IsAbsolutelyIrreducible ↔ ρ.IsAbsolutelyIrreducible := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : FiniteDimensional k V := Module.finite_of_finrank_pos <| by
      simpa only [Module.finrank_baseChange] using h.finrank_pos
    exact ρ.baseChangeSelfEquiv.isAbsolutelyIrreducible_iff.mp
      (isAbsolutelyIrreducible_baseChange_of_baseChange (K := k) h)
  · have := h.finiteDimensional
    exact isAbsolutelyIrreducible_baseChange_of_baseChange (k := k)
      (ρ.baseChangeSelfEquiv.isAbsolutelyIrreducible_iff.mpr h)

end Field

end Representation
