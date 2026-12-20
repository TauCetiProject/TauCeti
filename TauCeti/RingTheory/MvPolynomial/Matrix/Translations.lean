/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Evaluation.BoundedDegree
public import TauCeti.RingTheory.MvPolynomial.Matrix.Coordinates
import Mathlib.RingTheory.Noetherian.Basic

/-!
# A finite-dimensional translation space for a polynomial

The right translates of a polynomial in matrix coordinates lie in a fixed
finitely generated module. Restrict the translations to a subgroup on which
the polynomial vanishes. Their span is stable under right translation by
the subgroup, and each function in the span vanishes on the subgroup.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §5, pp. 359–362.
-/

public section

open MvPolynomial Set TauCeti

namespace TauCeti

variable {G ι 𝕜 : Type*} [Group G] [Fintype ι] [DecidableEq ι]

section

variable [CommSemiring 𝕜] {ρ : G →* Matrix.GeneralLinearGroup ι 𝕜} {d : ℕ} {f : G → 𝕜}

/-- Left translation preserves the degree bound in matrix coordinates. -/
theorem leftTranslate_mem_polynomialsDegLEVia
    (hf : f ∈ polynomialsDegLEVia (matrixCoordinates ρ) d) (a : G) :
    (fun g ↦ f (a * g)) ∈ polynomialsDegLEVia (matrixCoordinates ρ) d := by
  simpa only [mul_one] using translate_mem_polynomialsDegLEVia hf a 1

/-- Right translation preserves the degree bound in matrix coordinates. -/
theorem rightTranslate_mem_polynomialsDegLEVia
    (hf : f ∈ polynomialsDegLEVia (matrixCoordinates ρ) d) (b : G) :
    (fun g ↦ f (g * b)) ∈ polynomialsDegLEVia (matrixCoordinates ρ) d := by
  simpa only [one_mul] using translate_mem_polynomialsDegLEVia hf 1 b

/-- Both left and right translates of the polynomial are polynomial in
the same matrix coordinates. -/
theorem exists_polynomial_translate (ρ : G →* Matrix.GeneralLinearGroup ι 𝕜)
    (p : MvPolynomial (ι × ι) 𝕜) (a b : G) :
    ∃ q : MvPolynomial (ι × ι) 𝕜, ∀ x : G,
      eval (matrixCoordinates ρ x) q = eval (matrixCoordinates ρ (a * x * b)) p := by
  obtain ⟨q, -, hq⟩ := mem_polynomialsDegLEVia_iff.mp
    (translate_mem_polynomialsDegLEVia (p.eval_mem_polynomialsDegLEVia (matrixCoordinates ρ)) a b)
  exact ⟨q, hq⟩

end

variable [CommRing 𝕜] [IsNoetherianRing 𝕜] {ρ : G →* Matrix.GeneralLinearGroup ι 𝕜}

/-- The right translates of `p` by `U` span a finite module of functions that vanish on
`U`. It is stable under right translation by `U`, contains a function nonzero at `y`
and has polynomial left translates. -/
theorem exists_vanishing_translation_space {U : Subgroup G} {y : G}
    {p : MvPolynomial (ι × ι) 𝕜}
    (hp : ∀ u ∈ U, eval (matrixCoordinates ρ u) p = 0)
    (hy : eval (matrixCoordinates ρ y) p ≠ 0) :
    ∃ V : Submodule 𝕜 (G → 𝕜), Module.Finite 𝕜 V ∧
      (∃ f : V, f.val y ≠ 0) ∧
      (∀ f : V, ∀ u ∈ U, f.val u = 0) ∧
      (∀ f : V, ∀ u ∈ U, (fun x ↦ f.val (x * u)) ∈ V) ∧
      ∀ (f : V) (a : G), ∃ q : MvPolynomial (ι × ι) 𝕜, ∀ x,
        eval (matrixCoordinates ρ x) q = f.val (a * x) := by
  let R (u : U) := fun x ↦ eval (matrixCoordinates ρ (x * u.val)) p
  let V := Submodule.span 𝕜 (range R)
  have hR (u : U) : R u ∈ V := Submodule.subset_span (mem_range_self u)
  let W := polynomialsDegLEVia (matrixCoordinates ρ) p.totalDegree
  have hle : V ≤ W := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, rfl⟩
    exact rightTranslate_mem_polynomialsDegLEVia
      (p.eval_mem_polynomialsDegLEVia (matrixCoordinates ρ)) u.val
  refine ⟨V, ?_, ⟨⟨_, hR 1⟩, ?_⟩, ?_, ?_, ?_⟩
  · exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  · simpa only [R, OneMemClass.coe_one, mul_one] using hy
  · rintro ⟨f, hf⟩ u hu
    change f u = 0
    induction hf using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨v, rfl⟩ := h
      exact hp _ (U.mul_mem hu v.property)
    | zero => rfl
    | add _ _ _ _ h k => simp only [Pi.add_apply, h, k, add_zero]
    | smul _ _ _ h => simp only [Pi.smul_apply, h, smul_zero]
  · rintro ⟨f, hf⟩ u hu
    change (fun x ↦ f (x * u)) ∈ V
    induction hf using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨v, rfl⟩ := h
      simpa only [R, Subgroup.coe_mul, mul_assoc] using hR (⟨u, hu⟩ * v)
    | zero => exact V.zero_mem
    | add _ _ _ _ h k => exact V.add_mem h k
    | smul r _ _ h => exact V.smul_mem r h
  · intro f a
    obtain ⟨q, -, hq⟩ := mem_polynomialsDegLEVia_iff.mp
      (leftTranslate_mem_polynomialsDegLEVia (hle f.property) a)
    exact ⟨q, hq⟩

end TauCeti
