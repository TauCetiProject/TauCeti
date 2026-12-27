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
# A finitely generated translation module

Suppose a polynomial in matrix coordinates vanishes on a submonoid `U`
and is nonzero at `y`. There is a finitely generated module of functions
that vanish on `U`, with some function nonzero at `y`. The module is stable
under right translation by `U`. Each left translate of a function in this
module has degree at most the total degree of the original polynomial.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §5, pp. 359–362.
-/

public section

open MvPolynomial Set TauCeti

namespace TauCeti

variable {G ι 𝕜 : Type*} [Monoid G] [Fintype ι] [DecidableEq ι]

variable [CommRing 𝕜] [IsNoetherianRing 𝕜] {ρ : G →* Matrix.GeneralLinearGroup ι 𝕜}

/-- There is a finite submodule of functions that vanish on `U`. It is stable under
right translation by `U` and contains a function nonzero at `y`. All left translates
are polynomial of degree at most `p.totalDegree`. -/
theorem exists_vanishing_translation_space {U : Submonoid G} {y : G}
    {p : MvPolynomial (ι × ι) 𝕜}
    (hp : ∀ u ∈ U, eval (matrixCoordinates ρ u) p = 0)
    (hy : eval (matrixCoordinates ρ y) p ≠ 0) :
    ∃ V : Submodule 𝕜 (G → 𝕜), Module.Finite 𝕜 V ∧
      (∃ f : V, f.val y ≠ 0) ∧
      (∀ f : V, ∀ u ∈ U, f.val u = 0) ∧
      (∀ f : V, ∀ u ∈ U, (fun x ↦ f.val (x * u)) ∈ V) ∧
      ∀ (f : V) (a : G), (fun x ↦ f.val (a * x)) ∈
        polynomialsDegLEVia (matrixCoordinates ρ) p.totalDegree := by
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
    dsimp only
    induction hf using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨v, rfl⟩ := h
      exact hp _ (U.mul_mem hu v.property)
    | zero => rfl
    | add _ _ _ _ h k => simp only [Pi.add_apply, h, k, add_zero]
    | smul _ _ _ h => simp only [Pi.smul_apply, h, smul_zero]
  · rintro ⟨f, hf⟩ u hu
    dsimp only
    induction hf using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨v, rfl⟩ := h
      simpa only [R, Submonoid.coe_mul, mul_assoc] using hR (⟨u, hu⟩ * v)
    | zero => exact V.zero_mem
    | add _ _ _ _ h k => simpa only [Pi.add_def] using V.add_mem h k
    | smul r _ _ h => simpa only [Pi.smul_def] using V.smul_mem r h
  · intro f a
    exact leftTranslate_mem_polynomialsDegLEVia (hle f.property) a

end TauCeti
