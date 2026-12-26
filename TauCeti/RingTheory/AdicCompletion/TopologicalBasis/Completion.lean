/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Basis
public import TauCeti.RingTheory.AdicCompletion.TopologicalBasis
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# A topological basis of the completion of a free module

Over an adically complete ring, an algebraic basis gives a topological basis of the
completion. The coordinate forms are the completed linear forms of the original basis.
This allows the calculation of Frobenius on normalized monomials before completion
to determine its effect on infinite expansions afterwards.
-/

public section

open AdicCompletion Finsupp Submodule TauCeti

namespace Module.Basis

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (b : Basis ι R M) {I : Ideal R} [IsAdicComplete I R] (hI : I.FG)

/-- Extend a basis to a topological basis on the completion at a finitely generated ideal. -/
noncomputable def adicBasis : AdicBasis ι I (AdicCompletion I M) where
  b := of I M ∘ b
  coord := b.adicCompletionCoord I
  dense := by
    rw [linearCombination_linear_comp, ← LinearMap.range_eq_top, LinearMap.range_comp,
      map_mkQ_eq_top, LinearMap.range_comp, range_linearCombination, b.span_eq,
      Submodule.map_top, sup_comm]
    exact range_of_sup_smul_top_eq_top hI M
  dual i f := by
    rw [← apply_linearCombination, adicCompletionCoord_of, repr_linearCombination]

@[simp]
theorem adicBasis_b (i : ι) : (b.adicBasis hI).b i = of I M (b i) := (rfl)

@[simp]
theorem adicBasis_coord (i : ι) : (b.adicBasis hI).coord i = b.adicCompletionCoord I i := (rfl)

end Module.Basis

namespace TauCeti.AdicBasis

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {I : Ideal R} (c : AdicBasis ι I M) (e : M ≃ₗ[R] N)

/-- A linear equivalence transports a topological basis and its coordinate functionals. -/
noncomputable def map : AdicBasis ι I N where
  b := e ∘ c.b
  coord i := (c.coord i).comp e.symm.toLinearMap
  dense := by
    have hd := c.dense
    rw [← LinearMap.range_eq_top, LinearMap.range_comp, map_mkQ_eq_top] at hd
    have h := congrArg (Submodule.map e.toLinearMap) hd
    rw [Submodule.map_sup, Submodule.map_smul'', Submodule.map_top, LinearEquiv.range] at h
    change Function.Surjective (_ ∘ₗ linearCombination R (e.toLinearMap ∘ c.b))
    rw [← LinearMap.range_eq_top, LinearMap.range_comp, map_mkQ_eq_top,
      linearCombination_linear_comp, LinearMap.range_comp]
    exact h
  dual i f := by
    change c.coord i (e.symm (linearCombination R (e.toLinearMap ∘ c.b) f)) = _
    rw [← apply_linearCombination, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, dual]

@[simp]
theorem map_b (i : ι) : (c.map e).b i = e (c.b i) := (rfl)

@[simp]
theorem map_coord_apply (i : ι) (x : N) : (c.map e).coord i x = c.coord i (e.symm x) := (rfl)

end TauCeti.AdicBasis

namespace Module.Basis

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (b : Basis ι R M)

/-- Every algebraic basis is an adic basis, for any defining ideal. -/
noncomputable def toAdicBasis (I : Ideal R) : AdicBasis ι I M where
  b := b
  coord := b.coord
  dense := (mkQ_surjective _).comp (fun x ↦ ⟨b.repr x, b.linearCombination_repr x⟩)
  dual i f := by rw [b.coord_apply, b.repr_linearCombination]

@[simp]
theorem toAdicBasis_b (I : Ideal R) (i : ι) : (b.toAdicBasis I).b i = b i := (rfl)

@[simp]
theorem toAdicBasis_coord (I : Ideal R) (i : ι) :
    (b.toAdicBasis I).coord i = b.coord i := (rfl)

end Module.Basis
