/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Evaluation.BoundedDegree
public import TauCeti.RingTheory.MvPolynomial.Matrix.Coordinates
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.RepresentationTheory.FunLeft
import TauCeti.RepresentationTheory.Subrepresentation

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
  let F (x : G) := eval (matrixCoordinates ρ x) p
  let π : Representation 𝕜 U (G → 𝕜) := (Representation.rightRegular 𝕜 G 𝕜).comp U.subtype
  have hπ (u : U) (f : G → 𝕜) : π u f = fun x ↦ f (x * u.val) := by
    funext x
    simp only [π, MonoidHom.comp_apply, Submonoid.subtype_apply, Representation.rightRegular_apply]
  let V := Submodule.span 𝕜 (range fun u ↦ π u F)
  have hF : F ∈ V := Submodule.subset_span ⟨1, by simp⟩
  let W := polynomialsDegLEVia (matrixCoordinates ρ) p.totalDegree
  have hle : V ≤ W := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, rfl⟩
    simp only [hπ]
    exact rightTranslate_mem_polynomialsDegLEVia
      (p.eval_mem_polynomialsDegLEVia (matrixCoordinates ρ)) u.val
  refine ⟨V, ?_, ⟨⟨F, hF⟩, hy⟩, ?_, ?_, ?_⟩
  · exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  · intro f u hu
    refine LinearMap.eqOn_span (f := (LinearMap.proj u : (G → 𝕜) →ₗ[𝕜] 𝕜)) (g := 0) ?_ f.property
    rintro _ ⟨v, rfl⟩
    simp only [LinearMap.proj_apply, hπ, LinearMap.zero_apply]
    exact hp _ (U.mul_mem hu v.property)
  · intro f u hu
    have h : π ⟨u, hu⟩ f.val ∈ V := π.apply_mem_span_range_apply F ⟨u, hu⟩ f.property
    rwa [hπ] at h
  · intro f a
    exact leftTranslate_mem_polynomialsDegLEVia (hle f.property) a

end TauCeti
