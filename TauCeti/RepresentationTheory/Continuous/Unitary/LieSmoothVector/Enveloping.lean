/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.LinearPMap
public import TauCeti.Algebra.Lie.CompactRealForm.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.Antipode
public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Enveloping
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Enveloping algebra operators of a unitary representation are closable

Let `π` be a unitary representation of a real Lie group `G` on a complex inner product space `V`,
and let `𝔤 = ℂ ⊗ Lie(G)`. The enveloping algebra `U(𝔤)` acts on the space of smooth vectors of `π`.
This file shows that the operator of `u ∈ U(𝔤)`, as the unbounded operator
`ContRepresentation.envelopingPMap I π u` on `V` whose domain is the space of smooth vectors, is
closable.

The derived action of `X ∈ Lie(G)` is skew-adjoint, so the operator of `u` has a formal adjoint
which is the operator of another element of `U(𝔤)`, also defined on the smooth vectors. If `vₙ → 0`
and `u vₙ → y` for smooth vectors `vₙ`, then `y` is therefore orthogonal to all smooth vectors. As
it is a limit of smooth vectors, `y = 0`, so the operator of `u` is closable. This uses neither
strong continuity nor completeness. As a consequence, an element of `U(𝔤)` that kills a dense set of
smooth vectors kills all of them.

## Main results

* `ContRepresentation.IsUnitary.inner_lieDerivative_left`: the derived action is skew-adjoint.
* `ContRepresentation.IsUnitary.inner_representation_left`: the formal adjoint of the operator of
  `u ∈ U(𝔤)` is the operator of the complex conjugate of the antipode of `u`.
* `ContRepresentation.IsUnitary.isClosable_envelopingPMap`: the operator of `u` is closable.
* `ContRepresentation.IsUnitary.representation_eq_zero_of_dense`: if `u` kills a dense set of smooth
  vectors, then it kills all smooth vectors.

## References

* A. W. Knapp, *Representation Theory of Semisimple Groups*, Princeton University Press (1986),
  Chapter III, §§3–4.
* N. R. Wallach, *Real Reductive Groups I*, Academic Press (1988), §1.6.
-/

public section

noncomputable section

open Manifold TauCeti TauCeti.UniversalEnvelopingAlgebra
open scoped ContDiff InnerProductSpace Manifold TensorProduct

namespace ContRepresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [BoundarylessManifold I G]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : ContRepresentation ℂ G V}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **The derived action of a unitary representation is skew-adjoint** on the smooth vectors:
`⟪dπ(X) v, w⟫ = -⟪v, dπ(X) w⟫`. -/
theorem IsUnitary.inner_lieDerivative_left (hu : π.IsUnitary) {v w : V}
    (hv : IsLieSmoothVector I π v) (hw : IsLieSmoothVector I π w)
    (X : LeftInvariantDerivation I G) :
    ⟪lieDerivative π X v, w⟫_ℂ = -⟪v, lieDerivative π X w⟫_ℂ := by
  have h := HasDerivAt.inner ℂ (hv.hasDerivAt_lieDerivative X) (hw.hasDerivAt_lieDerivative X)
  simp only [hu.inner_map_map, zero_smul, lieExp_zero, map_one,
    one_apply_eq_self] at h
  exact eq_neg_of_add_eq_zero_right (h.unique (hasDerivAt_const _ _))

/-- **The formal adjoint of an enveloping algebra operator of a unitary representation**: on the
smooth vectors, the adjoint of the operator of `u ∈ U(ℂ ⊗ 𝔤)` is the operator of the complex
conjugate of the antipode of `u`. -/
theorem IsUnitary.inner_representation_left (hu : π.IsUnitary)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G))
    (v w : lieSmoothVectors I π) :
    ⟪(representation ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G) (lieSmoothVectors I π) u v : V),
        (w : V)⟫_ℂ =
      ⟪(v : V), representation ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G) (lieSmoothVectors I π)
        (UniversalEnvelopingAlgebra.mapSemilinear (tmulConj (LeftInvariantDerivation I G))
          (isLieConjugation_tmulConj _).map_lie
          (UniversalEnvelopingAlgebra.antipode ℂ u)) w⟫_ℂ := by
  let P : lieSmoothVectors I π →ₗ⋆[ℂ] lieSmoothVectors I π →ₗ[ℂ] ℂ :=
    (innerₛₗ ℂ).domRestrict₁₂ (lieSmoothVectors I π) (lieSmoothVectors I π)
  have hP_apply (v w : lieSmoothVectors I π) : P v w = ⟪(v : V), (w : V)⟫_ℂ := by
    rw [LinearMap.domRestrict₁₂_apply, innerₛₗ_apply_apply]
  have hP (X : LeftInvariantDerivation I G) (v w : lieSmoothVectors I π) :
      P ⁅(1 : ℂ) ⊗ₜ[ℝ] X, v⁆ w = -P v ⁅(1 : ℂ) ⊗ₜ[ℝ] X, w⁆ := by
    simpa [hP_apply] using hu.inner_lieDerivative_left ((mem_lieSmoothVectors I π).1 v.property)
      ((mem_lieSmoothVectors I π).1 w.property) X
  have h := UniversalEnvelopingAlgebra.apply_representation_mapSemilinear _
    (isLieConjugation_tmulConj _).map_lie P (apply_tmulConj_lie hP)
    (UniversalEnvelopingAlgebra.antipode ℂ u) w v
  rw [UniversalEnvelopingAlgebra.antipode_antipode, hP_apply, hP_apply] at h
  rw [← inner_conj_symm, ← h, inner_conj_symm]

variable {u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G)}

/-- If `(v, y)` is a limit of pairs `(vₙ, u vₙ)` with all `vₙ` smooth, and `v` is smooth, then
`u v = y`, for a unitary representation. -/
theorem IsUnitary.representation_eq_of_mem_topologicalClosure_graph (hu : π.IsUnitary)
    {v : lieSmoothVectors I π} {y : V}
    (h : ((v : V), y) ∈ (envelopingPMap I π u).graph.topologicalClosure) :
    (representation ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G) (lieSmoothVectors I π) u v : V) = y := by
  -- `y - u v` is a limit of smooth vectors and, by the formal adjoint, orthogonal to all of them.
  have hy : y ∈ (lieSmoothVectors I π).topologicalClosure :=
    map_mem_closure continuous_snd h fun p hp ↦ by
      obtain ⟨x, -, hx⟩ := mem_graph_envelopingPMap_iff.1 hp
      rw [← hx]
      exact Subtype.property _
  have horth : y - representation ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G) (lieSmoothVectors I π) u v
      ∈ (lieSmoothVectors I π).topologicalClosureᗮ := by
    rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal']
    intro w hw
    have hadj (x : lieSmoothVectors I π) := hu.inner_representation_left u x ⟨w, hw⟩
    have hyw := closure_minimal (fun p hp ↦ by
      obtain ⟨x, hx, hxp⟩ := mem_graph_envelopingPMap_iff.1 hp
      rw [Set.mem_ofPred_eq, ← hx, ← hxp]
      exact hadj x) (isClosed_eq (f := fun p : V × V ↦ ⟪p.2, w⟫_ℂ) (g := fun p ↦ ⟪p.1, _⟫_ℂ)
        (by fun_prop) (by fun_prop)) h
    rw [inner_sub_left, hadj v, sub_eq_zero]
    exact hyw
  exact (sub_eq_zero.1 (inner_self_eq_zero.1 (horth _
    (sub_mem hy (Submodule.le_topologicalClosure _ (Subtype.property _)))))).symm

/-- **Enveloping algebra operators of a unitary representation are closable**: the operator of `u`
on the smooth vectors has a closed extension. The representation need not be strongly continuous,
nor the space complete. -/
theorem IsUnitary.isClosable_envelopingPMap (hu : π.IsUnitary) :
    (envelopingPMap I π u).IsClosable :=
  ⟨_, (Submodule.toLinearPMap_graph_eq _ fun p hp hp1 ↦ by
    have h := hu.representation_eq_of_mem_topologicalClosure_graph (v := 0) (y := p.2)
      (by rwa [Submodule.coe_zero, ← hp1])
    rw [← h, map_zero, Submodule.coe_zero]).symm⟩

/-- In a unitary representation, an element of the enveloping algebra that kills a dense set of
smooth vectors kills all smooth vectors. -/
theorem IsUnitary.representation_eq_zero_of_dense (hu : π.IsUnitary)
    {s : Set (lieSmoothVectors I π)} (hs : Dense ((↑) '' s : Set V))
    (h : ∀ v ∈ s, representation ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G)
      (lieSmoothVectors I π) u v = 0) :
    representation ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G) (lieSmoothVectors I π) u = 0 := by
  ext v
  refine hu.representation_eq_of_mem_topologicalClosure_graph ?_
  refine map_mem_closure (f := fun x : V ↦ (x, (0 : V))) (by fun_prop) (hs v) ?_
  rintro _ ⟨w, hw, rfl⟩
  have hw' := mem_graph_envelopingPMap (u := u) w
  rwa [h w hw] at hw'

end ContRepresentation
