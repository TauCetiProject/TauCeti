/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.InfinitesimalCharacter.CenterFinite
public import TauCeti.RepresentationTheory.GL2.CompactCartan
import TauCeti.Algebra.Lie.Sl2.Casimir.CenterFinite

/-!
# Finiteness under the enveloping centre from the compact Cartan basis of `𝔤𝔩₂(ℂ)`

A vector of a `𝔤𝔩₂(ℂ)`-module that is an eigenvector of `H_c`, of the Casimir operator `Ω` and of
the identity matrix is an eigenvector of the centre of the enveloping algebra. In particular it is
finite under that centre, which is the third of the conditions defining automorphic forms on
`GL₂`.

## Main results

* `TauCeti.exists_mem_centerEigenspace_of_gl2Casimir_eq_smul`
* `TauCeti.isCenterFinite_of_gl2Casimir_eq_smul`
-/

public section

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule (Matrix (Fin 2) (Fin 2) ℂ) V]
  [LieModule ℂ (Matrix (Fin 2) (Fin 2) ℂ) V] {v : V} {c l u : ℂ}

/-- A vector of a `𝔤𝔩₂(ℂ)`-module that is an eigenvector of `H_c`, of the Casimir operator and of
the identity matrix is an eigenvector of every element of the centre of the enveloping algebra. -/
theorem exists_mem_centerEigenspace_of_gl2Casimir_eq_smul
    (hH : ⁅compactCartanH, v⁆ = c • v) (hC : gl2Casimir V v = l • v)
    (hone : ⁅(1 : Matrix (Fin 2) (Fin 2) ℂ), v⁆ = u • v) :
    ∃ χ, v ∈ UniversalEnvelopingAlgebra.centerEigenspace ℂ (Matrix (Fin 2) (Fin 2) ℂ) V χ := by
  have t := isSl2Triple_compactCartan
  refine t.exists_mem_centerEigenspace_of_sl2Casimir_eq_smul (l := 2 * l)
    (S := ℂ ∙ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ?_ (eq_top_iff.2 fun M _ ↦ ?_) hH ?_ fun z hz ↦ ?_
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 (one_mem_center_matrix ℂ (Fin 2))
  · rw [eq_compactCoord M]
    refine Submodule.add_mem_sup ?_ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    refine (LieSubalgebra.mem_toSubmodule _).2 (IsSl2Triple.mem_toLieSubalgebra_iff.2
      ⟨compactCoordX M, compactCoordY M, compactCoordH M, ?_⟩)
    rw [t.lie_e_f]
    abel
  · rw [mul_smul, ← hC, gl2Casimir_apply, sl2Casimir_apply]
    module
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
    exact ⟨a * u, by rw [smul_lie, hone, smul_smul]⟩

/-- **Centre finiteness from the Casimir equation.** A vector of a `𝔤𝔩₂(ℂ)`-module that is an
eigenvector of `H_c`, of the Casimir operator and of the identity matrix is finite under the centre
of the enveloping algebra. -/
theorem isCenterFinite_of_gl2Casimir_eq_smul
    (hH : ⁅compactCartanH, v⁆ = c • v) (hC : gl2Casimir V v = l • v)
    (hone : ⁅(1 : Matrix (Fin 2) (Fin 2) ℂ), v⁆ = u • v) :
    UniversalEnvelopingAlgebra.IsCenterFinite ℂ (Matrix (Fin 2) (Fin 2) ℂ) v := by
  obtain ⟨χ, hχ⟩ := exists_mem_centerEigenspace_of_gl2Casimir_eq_smul hH hC hone
  exact .of_mem_centerEigenspace hχ

end TauCeti
