/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Topology.Algebra.Projectivization
import TauCeti.Analysis.Matrix.GeneralLinearGroup.Connected

/-!
# Projective transformations of complex projective space are homotopic to the identity

An injective linear map `f : V → W` induces the map `[v] ↦ [f v]` of projective spaces
(`Projectivization.map`), which is continuous when `f` is (`Projectivization.continuous_map`).
For a family of injective linear maps `f t` with `f t v` jointly continuous in `t` and `v`, the
induced maps are jointly continuous in `t` and the point
(`Projectivization.continuous_map_family`): on representatives the map is `(t, v) ↦ [f t v]`, and
`T × (V ∖ 0) → T × ℙ K V` is an open quotient map.

The general linear group of a finite-dimensional complex vector space is path connected
(`ContinuousLinearEquiv.exists_continuous_path_refl`), so along a path of automorphisms from the
identity to an automorphism `g` of `V` the induced maps form a homotopy. Hence the projective
transformation of `ℙ ℂ V` induced by `g` is homotopic to the identity
(`ContinuousLinearEquiv.homotopic_id_mapProjectivization`). Over `ℝ` this fails: the reflection
of `ℝ²` induces a map of degree `-1` on the circle `ℙ ℝ ℝ²`.

For instance, every two maps `ℂℙ¹ → ℂℙⁿ` induced by injective linear maps `ℂ² → ℂⁿ⁺¹` differ by
such a transformation, so all lines of `ℂℙⁿ` are homotopic and carry the same homology class.

## Main results

* `Projectivization.continuous_map_family`: the maps induced by a jointly continuous family of
  injective linear maps depend jointly continuously on the parameter and the point.
* `ContinuousLinearEquiv.homotopic_id_mapProjectivization`: the homeomorphism of `ℙ ℂ V` induced
  by an automorphism of a finite-dimensional complex normed space `V` is homotopic to the identity.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 0, on homotopies.
* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, second edition, Springer GTM 222,
  2015, Section 1.3, on the connectedness of the complex general linear group.
-/

public section

open Function
open scoped LinearAlgebra.Projectivization unitInterval

namespace Projectivization

variable {K V W T : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [TopologicalSpace V]
  [ContinuousConstSMul Kˣ V] [AddCommGroup W] [Module K W] [TopologicalSpace W]
  [TopologicalSpace T]

/-- **Families of maps induced on projective spaces.** For injective linear maps `f t : V → W`
such that `f t v` depends jointly continuously on `t` and `v`, the map `(t, [v]) ↦ [f t v]` is
continuous on `T × ℙ K V`, provided scalar multiplication by units of `K` is continuous on `V`. -/
theorem continuous_map_family {f : T → V →ₗ[K] W} (hf : ∀ t, Injective (f t))
    (hc : Continuous fun p : T × V ↦ f p.1 p.2) :
    Continuous fun p : T × ℙ K V ↦ map (f p.1) (hf p.1) p.2 := by
  rw [(IsOpenQuotientMap.id.prodMap isOpenQuotientMap_mk').isQuotientMap.continuous_iff]
  -- On representatives the map is `(t, v) ↦ [f t v]`.
  refine (continuous_mk (hc.comp (continuous_fst.prodMk (continuous_subtypeVal.comp
    continuous_snd))) fun x ↦ (map_ne_zero_iff _ (hf x.1)).2 x.2.property).congr fun x ↦ ?_
  simp [mk'_eq_mk, map_mk]

end Projectivization

namespace ContinuousLinearEquiv

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- **Projective transformations of a complex projective space are homotopic to the identity.**
The homeomorphism of `ℙ ℂ V` induced by an automorphism `g` of a finite-dimensional complex
normed space `V` is homotopic to the identity. -/
theorem homotopic_id_mapProjectivization (g : V ≃L[ℂ] V) :
    (ContinuousMap.id (ℙ ℂ V)).Homotopic g.mapProjectivization.toContinuousMap := by
  -- Follow a path `P` of automorphisms from the identity to `g`.
  obtain ⟨P, hP, hP₀, hP₁⟩ := exists_continuous_path_refl g
  refine ⟨{ toFun := fun p : I × ℙ ℂ V ↦ Projectivization.map
              ((P p.1 : V →L[ℂ] V) : V →ₗ[ℂ] V) (P p.1).injective p.2
            continuous_toFun := Projectivization.continuous_map_family (fun t ↦ (P t).injective)
              ((hP.comp continuous_fst).clm_apply continuous_snd)
            map_zero_left := fun p ↦ ?_
            map_one_left := fun p ↦ ?_ }⟩ <;>
  induction p using Projectivization.ind with | h v hv => simp [hP₀, hP₁, Projectivization.map_mk]

end ContinuousLinearEquiv
