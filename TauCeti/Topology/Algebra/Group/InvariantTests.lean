/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Matrix.Unipotent.Representation
public import TauCeti.Topology.Algebra.Group.MatrixCoordinates
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Continuity of invariant tests

The coordinates of the tests are polynomials in the entries of the original
representation. Along a map into the group, continuity of these entries gives
continuity of the test coordinates. For the action of a subgroup of the normalizer
on the tests, continuity of the representation on this subgroup suffices.
-/

public section

open Matrix Set

namespace TauCeti.InvariantTests

variable {G ι 𝕜 : Type*} [Field 𝕜] [Group G] [Fintype ι] [DecidableEq ι]
  {ρ : G →* GeneralLinearGroup ι 𝕜} {U K : Subgroup G} {d k : ℕ}
  (T : InvariantTests ρ U d k)

variable [TopologicalSpace 𝕜] [IsTopologicalSemiring 𝕜]

/-- Along any map `f` into the group, continuity of the matrix entries of `ρ` gives
continuity of the test coordinates. The group need not carry a topology. -/
theorem continuous_coordinates_comp {X : Type*} [TopologicalSpace X] {f : X → G}
    (h : Continuous (matrixCoordinates ρ ∘ f)) : Continuous (T.coordinates ∘ f) := by
  refine continuous_pi fun i ↦ ?_
  obtain ⟨p, hp⟩ := T.exists_coordinates_eq_eval i
  exact (p.continuous_eval.comp h).congr fun x ↦ (hp (f x)).symm

/-- Continuous matrix entries of `ρ` give continuous test coordinates. -/
theorem continuous_coordinates [TopologicalSpace G]
    (h : Continuous (matrixCoordinates ρ)) : Continuous T.coordinates :=
  T.continuous_coordinates_comp (f := id) h

/-- If `ρ` is continuous on a subgroup `K` of the normalizer of `U`, the representation
of `K` on the tests is continuous. -/
theorem continuous_rep [TopologicalSpace G] (hρ : Continuous fun g : K ↦ ρ g.val)
    (hk : K ≤ Subgroup.normalizer (U : Set G)) : Continuous (T.rep hk) := by
  -- Use inversion in the target of `ρ`. Inversion in `G` need not be continuous.
  have hc (f : K → K) (hf : Continuous fun g ↦ ρ (f g).val) :
      Continuous (fun g ↦ (T.rep hk (f g)).val) := by
    have hm : Continuous (matrixCoordinates ρ ∘ fun g ↦ (f g).val) := by
      refine ((continuous_matrixCoordinates (ρ := MonoidHom.id (GeneralLinearGroup ι 𝕜))
        continuous_id).comp hf).congr
        fun g ↦ ?_
      simp only [Function.comp_apply, matrixCoordinates_def, MonoidHom.id_apply]
    refine continuous_matrix fun i j ↦ ?_
    simpa only [Function.comp_def, rep_val, coordinates_apply] using
      (continuous_apply (i, j)).comp (T.continuous_coordinates_comp hm)
  refine Units.continuous_iff.mpr ⟨hc id hρ, ?_⟩
  simp_rw [← map_inv]
  apply hc (fun g ↦ g⁻¹)
  simpa only [Subgroup.coe_inv, map_inv] using hρ.fun_inv

end TauCeti.InvariantTests
