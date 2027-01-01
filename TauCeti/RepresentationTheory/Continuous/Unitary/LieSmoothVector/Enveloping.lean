/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Enveloping
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.RepresentationTheory.Continuous.Integrated.Garding

/-!
# Enveloping algebra operators of a unitary representation are closable

Let `π` be a unitary representation of a real Lie group `G` on a complex Hilbert space `V`, and let
`𝔤 = ℂ ⊗ Lie(G)`. The enveloping algebra `U(𝔤)` acts on the space of smooth vectors of `π`. This
file regards the operator of `u ∈ U(𝔤)` as an unbounded operator on `V` whose domain is the space
of smooth vectors, and shows that it is closable if `π` is strongly continuous.

The derived action of `X ∈ Lie(G)` is skew-adjoint, so the operator of `u` has a formal adjoint
which is the operator of another element of `U(𝔤)`. It is therefore densely defined, by Gårding's
theorem, and an operator with a densely defined formal adjoint is closable. As a consequence, an
element of `U(𝔤)` that kills a dense set of smooth vectors kills all of them.

## Main definitions

* `ContRepresentation.envelopingPMap I π u`: the operator of `u` on the smooth vectors, as an
  unbounded operator on `V`.

## Main results

* `ContRepresentation.IsUnitary.inner_lieDerivative_left`: the derived action is skew-adjoint.
* `ContRepresentation.IsUnitary.exists_forall_inner_representation_eq`: each element of `U(𝔤)` has a
  formal adjoint in `U(𝔤)`.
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

open Manifold TauCeti.UniversalEnvelopingAlgebra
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

/-- Every element `u` of the enveloping algebra of `ℂ ⊗ 𝔤` has a formal adjoint for a unitary
representation: an element `u'` with `⟪u v, w⟫ = ⟪v, u' w⟫` for all smooth vectors `v` and `w`. -/
theorem IsUnitary.exists_forall_inner_representation_eq (hu : π.IsUnitary)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G)) :
    ∃ u' : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G),
      ∀ v w : lieSmoothVectors I π,
        ⟪(representation ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G) (lieSmoothVectors I π) u v : V),
            (w : V)⟫_ℂ =
          ⟪(v : V), representation ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G)
            (lieSmoothVectors I π) u' w⟫_ℂ := by
  induction u using induction_ι with
  | ι x =>
    induction x with
    | tmul a X =>
      refine ⟨.ι ℂ ((-star a) ⊗ₜ X), fun v w ↦ ?_⟩
      have h := hu.inner_lieDerivative_left ((mem_lieSmoothVectors I π).1 v.property)
        ((mem_lieSmoothVectors I π).1 w.property) X
      simp only [representation_ι_apply, tmul_lie_lieSmoothVectors, Submodule.coe_smul,
        coe_lieSmoothVectorsDerivative_apply, inner_smul_left, inner_smul_right, h]
      simp
    | add x y hx hy =>
      obtain ⟨u', hu'⟩ := hx
      obtain ⟨v', hv'⟩ := hy
      exact ⟨u' + v', fun v w ↦ by
        simp only [map_add, LinearMap.add_apply, Submodule.coe_add, inner_add_left,
          inner_add_right, hu', hv']⟩
  | algebraMap c =>
    refine ⟨algebraMap ℂ _ (star c), fun v w ↦ ?_⟩
    simp [inner_smul_left, inner_smul_right]
  | add a b ha hb =>
    obtain ⟨a', ha'⟩ := ha
    obtain ⟨b', hb'⟩ := hb
    exact ⟨a' + b', fun v w ↦ by
      simp only [map_add, LinearMap.add_apply, Submodule.coe_add, inner_add_left,
        inner_add_right, ha', hb']⟩
  | mul a b ha hb =>
    obtain ⟨a', ha'⟩ := ha
    obtain ⟨b', hb'⟩ := hb
    exact ⟨b' * a', fun v w ↦ by simp only [map_mul, mul_apply_eq_comp, ha', hb']⟩

variable (I π) in
/-- The operator of an element `u` of the enveloping algebra of `ℂ ⊗ 𝔤` in a representation `π`,
as an unbounded operator on the representation space whose domain is the space of smooth
vectors. -/
def envelopingPMap (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G)) :
    V →ₗ.[ℂ] V where
  domain := lieSmoothVectors I π
  toFun := (lieSmoothVectors I π).subtype ∘ₗ representation ℂ _ _ u

variable {u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G)}

@[simp]
theorem envelopingPMap_domain : (envelopingPMap I π u).domain = lieSmoothVectors I π :=
  (rfl)

@[simp]
theorem envelopingPMap_apply (v : (envelopingPMap I π u).domain) :
    envelopingPMap I π u v = (representation ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G)
      (lieSmoothVectors I π) u
        ⟨v, (envelopingPMap_domain (π := π) (u := u)).le v.property⟩ : V) :=
  (rfl)

/-- The pair `(v, u v)` lies in the graph of the operator of `u` for each smooth vector `v`. -/
theorem mem_graph_envelopingPMap (v : lieSmoothVectors I π) :
    ((v : V), (representation ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G)
      (lieSmoothVectors I π) u v : V)) ∈ (envelopingPMap I π u).graph :=
  (envelopingPMap I π u).mem_graph v

/-- The graph of the operator of `u` consists of the pairs `(v, u v)`, for `v` smooth. -/
theorem mem_graph_envelopingPMap_iff {p : V × V} :
    p ∈ (envelopingPMap I π u).graph ↔ ∃ v : lieSmoothVectors I π,
      (v : V) = p.1 ∧ (representation ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G)
        (lieSmoothVectors I π) u v : V) = p.2 :=
  LinearPMap.mem_graph_iff _

/-- **Enveloping algebra operators of a unitary representation are closable**: for a strongly
continuous unitary representation, the operator of `u` on the smooth vectors has a closed
extension. -/
theorem IsUnitary.isClosable_envelopingPMap [CompleteSpace V] (hu : π.IsUnitary)
    (hπ : ∀ v, Continuous fun g ↦ π g v) : (envelopingPMap I π u).IsClosable := by
  obtain ⟨u', hu'⟩ := hu.exists_forall_inner_representation_eq u
  have hd : Dense ((envelopingPMap I π u').domain : Set V) := dense_lieSmoothVectors π hπ
  refine (LinearPMap.adjoint_isClosed hd).isClosable.leIsClosable
    (LinearPMap.IsFormalAdjoint.le_adjoint hd (LinearPMap.IsFormalAdjoint.symm fun v w ↦ ?_))
  rw [envelopingPMap_apply, envelopingPMap_apply]
  exact hu' ⟨v, _⟩ ⟨w, _⟩

/-- If `(v, y)` is a limit of pairs `(vₙ, u vₙ)` with all `vₙ` smooth, and `v` is smooth, then
`u v = y`, for a strongly continuous unitary representation. -/
theorem IsUnitary.representation_eq_of_mem_topologicalClosure_graph [CompleteSpace V]
    (hu : π.IsUnitary) (hπ : ∀ v, Continuous fun g ↦ π g v) {v : lieSmoothVectors I π} {y : V}
    (h : ((v : V), y) ∈ (envelopingPMap I π u).graph.topologicalClosure) :
    (representation ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G) (lieSmoothVectors I π) u v : V) = y := by
  have hc := hu.isClosable_envelopingPMap hπ (u := u)
  rw [hc.graph_closure_eq_closure_graph] at h
  exact LinearPMap.mem_graph_snd_inj _
    (LinearPMap.le_graph_of_le (LinearPMap.le_closure _) (mem_graph_envelopingPMap v)) h rfl

/-- In a strongly continuous unitary representation, an element of the enveloping algebra that
kills a dense set of smooth vectors kills all smooth vectors. -/
theorem IsUnitary.representation_eq_zero_of_dense [CompleteSpace V] (hu : π.IsUnitary)
    (hπ : ∀ v, Continuous fun g ↦ π g v) {s : Set (lieSmoothVectors I π)}
    (hs : Dense ((↑) '' s : Set V))
    (h : ∀ v ∈ s, representation ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G)
      (lieSmoothVectors I π) u v = 0) :
    representation ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G) (lieSmoothVectors I π) u = 0 := by
  ext v
  refine hu.representation_eq_of_mem_topologicalClosure_graph hπ ?_
  refine map_mem_closure (f := fun x : V ↦ (x, (0 : V))) (by fun_prop) (hs v) ?_
  rintro _ ⟨w, hw, rfl⟩
  have hw' := mem_graph_envelopingPMap (u := u) w
  rwa [h w hw] at hw'

end ContRepresentation
