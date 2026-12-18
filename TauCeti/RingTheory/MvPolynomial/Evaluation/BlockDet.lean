/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Evaluation.BoundedDegree
public import TauCeti.LinearAlgebra.Determinant.Block

/-!
# Degree of a projected determinant

For each vector `v ∈ D` and linear functional `l` on `D`, suppose the function
`g ↦ l (π (A g v))` has degree at most `d`. Then the projected determinant has
degree at most `finrank 𝕜 D * d`. When `D` has no finite basis, Lean defines
the determinant to be one.
-/

public section

open Module

open TauCeti

namespace LinearMap

variable {E G I 𝕜 : Type*} [CommRing 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- If all projected coefficients `g ↦ l (π (A g v))` on `D` have degree at most `d`,
the block determinant has degree at most `finrank 𝕜 D * d`. -/
theorem blockDet_mem_polynomialsDegLEVia {D : Submodule 𝕜 E} (π : E →ₗ[𝕜] D)
    {c : G → I → 𝕜} {d : ℕ} {A : G → Module.End 𝕜 E}
    (h : ∀ v ∈ D, ∀ l : D →ₗ[𝕜] 𝕜, (fun g ↦ l (π (A g v))) ∈ polynomialsDegLEVia c d) :
    (fun g ↦ π.blockDet (A g)) ∈ polynomialsDegLEVia c (finrank 𝕜 D * d) := by
  classical
  cases subsingleton_or_nontrivial 𝕜
  · exact mem_polynomialsDegLEVia_iff.mpr ⟨0, by simp, fun _ ↦ Subsingleton.elim _ _⟩
  by_cases hb : ∃ s : Finset D, Nonempty (Basis s 𝕜 D)
  · obtain ⟨s, ⟨b⟩⟩ := hb
    simp only [LinearMap.blockDet_def, ← LinearMap.det_toMatrix b, finrank_eq_card_basis b]
    apply det_mem_polynomialsDegLEVia
    intro i j
    simpa only [LinearMap.toMatrix_apply, Basis.coord_apply, LinearMap.comp_apply,
      Submodule.subtype_apply] using
      h _ (b j).property (b.coord i)
  · simp only [LinearMap.blockDet_def, det_eq_one_of_not_exists_basis hb]
    exact const_mem_polynomialsDegLEVia 1

end LinearMap
