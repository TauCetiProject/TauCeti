/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.KTheory.Ring
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Sigma

/-!
# Ordinary topological K-theory of disjoint unions

Restriction induces a ring isomorphism `TopologicalKZero.sigmaRingEquiv` from the ordinary
`K⁰` of a disjoint union to the product of the `K⁰` rings of its summands. This includes
complex and real K-theory, with no finiteness assumption on the indexing type.

Every family of virtual bundles has a global representative obtained by pasting the two
bundles in each difference separately. Equality of two classes is also detected on the
summands. The key point is that the common stabilizing bundles in
`TauCeti.SplitK0.of_eq_of_iff` can themselves be pasted, even for unbounded ranks.
The resulting stable isomorphisms glue by full faithfulness of
`TauCeti.FiniteRankAtlas.sigmaRestrictFunctor`.

For a discrete space, viewed as a disjoint union of points,
`TopologicalKZero.rankRingEquivOfDiscrete` identifies the ring with all integer-valued
functions, without a boundedness or finite-support condition.
-/

public section

namespace TauCeti.TopologicalKZero

open CategoryTheory CategoryTheory.Limits FiniteRankAtlas
open scoped ContinuousMap

universe u v w

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {ι : Type w} {X : ι → Type u}
  [∀ i, TopologicalSpace (X i)]

/-- Two classes on a disjoint union agree if their restrictions to every summand agree. -/
theorem eq_of_forall_pullback_sigmaMk_eq {a b : TopologicalKZero 𝕜 (Σ i, X i)}
    (h : ∀ i, pullback 𝕜 (ContinuousMap.sigmaMk i) a =
      pullback 𝕜 (ContinuousMap.sigmaMk i) b) : a = b := by
  obtain ⟨A, D, had⟩ := SplitK0.exists_eq_sub (a - b)
  have he (i : ι) : (SplitK0.of (A.pullback (ContinuousMap.sigmaMk i)) :
      TopologicalKZero 𝕜 (X i)) = SplitK0.of (D.pullback (ContinuousMap.sigmaMk i)) := by
    have he := congrArg (pullback 𝕜 (ContinuousMap.sigmaMk i)) had.symm
    simpa only [map_sub, pullback_of, h, sub_self, sub_eq_zero] using he
  choose G e using fun i ↦ SplitK0.of_eq_of_iff.mp (he i)
  rw [← sub_eq_zero, had, sub_eq_zero, SplitK0.of_eq_of_iff]
  refine ⟨sigma G, ⟨fullyFaithfulSigmaRestrictFunctor.preimageIso
    (CategoryTheory.Pi.isoMk fun i ↦ ?_)⟩⟩
  let F := pullbackFunctor 𝕜 (ContinuousMap.sigmaMk (X := X) i)
  have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts F
  refine F.mapBiprod A (sigma G) ≪≫ ?_ ≪≫ (F.mapBiprod D (sigma G)).symm
  have hG : F.obj (sigma G) = G i := pullback_sigma G i
  exact biprod.mapIso (Iso.refl _) (eqToIso hG) ≪≫ (e i).some ≪≫
    biprod.mapIso (Iso.refl _) (eqToIso hG.symm)

variable (𝕜 X) in
/-- Ordinary `K⁰` takes any disjoint union to the full product of the rings of its summands,
by pullback along the inclusions. -/
noncomputable def sigmaRingEquiv :
    TopologicalKZero 𝕜 (Σ i, X i) ≃+* ∀ i, TopologicalKZero 𝕜 (X i) :=
  RingEquiv.ofBijective (RingHom.pi fun i ↦ pullbackRingHom 𝕜 (ContinuousMap.sigmaMk i)) <| by
    constructor
    · intro a b h
      apply eq_of_forall_pullback_sigmaMk_eq
      intro i
      simpa only [RingHom.pi_apply, pullbackRingHom_apply] using congrFun h i
    · intro a
      choose A D h using fun i ↦ SplitK0.exists_eq_sub (a i)
      refine ⟨SplitK0.of (sigma A) - SplitK0.of (sigma D), funext fun i ↦ ?_⟩
      simp only [RingHom.pi_apply, pullbackRingHom_apply, map_sub, pullback_of, pullback_sigma, h]

/-- The component of a class under the product decomposition is its restriction. -/
@[simp] theorem sigmaRingEquiv_apply (a : TopologicalKZero 𝕜 (Σ i, X i)) (i : ι) :
    sigmaRingEquiv 𝕜 X a i = pullback 𝕜 (ContinuousMap.sigmaMk i) a :=
  pullbackRingHom_apply _ _

/-- The inverse product decomposition has the prescribed restrictions. -/
@[simp] theorem pullback_sigmaMk_sigmaRingEquiv_symm (a : ∀ i, TopologicalKZero 𝕜 (X i)) (i : ι) :
    pullback 𝕜 (ContinuousMap.sigmaMk i) ((sigmaRingEquiv 𝕜 X).symm a) = a i := by
  rw [← sigmaRingEquiv_apply, RingEquiv.apply_symm_apply]

/-- Pasting classes of actual bundles amounts to pasting their atlases. -/
@[simp] theorem sigmaRingEquiv_symm_of (A : ∀ i, FiniteRankAtlas 𝕜 (X i)) :
    (sigmaRingEquiv 𝕜 X).symm (fun i ↦ SplitK0.of (A i)) = SplitK0.of (sigma A) := by
  apply eq_of_forall_pullback_sigmaMk_eq
  intro i
  rw [pullback_sigmaMk_sigmaRingEquiv_symm, pullback_of, pullback_sigma]

/-- Compute the pasted virtual class from an arbitrary choice of representatives. -/
@[simp] theorem sigmaRingEquiv_symm_of_sub_of (A D : ∀ i, FiniteRankAtlas 𝕜 (X i)) :
    (sigmaRingEquiv 𝕜 X).symm (fun i ↦ SplitK0.of (A i) - SplitK0.of (D i)) =
      SplitK0.of (sigma A) - SplitK0.of (sigma D) :=
  (map_sub (sigmaRingEquiv 𝕜 X).symm (fun i ↦ SplitK0.of (A i))
    (fun i ↦ SplitK0.of (D i))).trans
      (congrArg₂ (· - ·) (sigmaRingEquiv_symm_of A) (sigmaRingEquiv_symm_of D))

section Discrete

variable {Y : Type u} [TopologicalSpace Y] [DiscreteTopology Y]

/-- On a discrete base the rank at every point determines the virtual bundle. -/
theorem rankHom_injective_of_discreteTopology : Function.Injective (rankHom 𝕜 Y) := by
  intro a b h
  let p : C((Σ _ : Y, Unit), Y) := ⟨Sigma.fst, continuous_of_discreteTopology⟩
  let s : C(Y, Σ _ : Y, Unit) := ⟨fun y ↦ ⟨y, ()⟩, continuous_of_discreteTopology⟩
  have hp : pullback 𝕜 p a = pullback 𝕜 p b := by
    apply eq_of_forall_pullback_sigmaMk_eq
    intro i
    apply rankHom_injective
    simp only [rankHom_pullback, h]
  have hps : p.comp s = ContinuousMap.id Y := rfl
  simpa only [pullback_pullback, hps, pullback_id, AddMonoidHom.id_apply] using
    congrArg (pullback 𝕜 s) hp

variable (𝕜 Y) in
/-- Ordinary `K⁰` of a discrete space is the ring of all integer-valued functions, via rank.
For example, on `ℕ` the ranks `0, 1, 2, …` occur together in a single class. -/
noncomputable def rankRingEquivOfDiscrete : TopologicalKZero 𝕜 Y ≃+* (Y → ℤ) where
  __ := (FunLike.coeRingHom (LocallyConstant Y ℤ)).comp (rankRingHom 𝕜 Y)
  invFun f := trivialHom 𝕜 Y ⟨f, .of_discrete f⟩
  left_inv a := by
    apply rankHom_injective_of_discreteTopology
    rw [rankHom_trivialHom]
    exact rankRingHom_apply a
  right_inv f := congrArg DFunLike.coe ((rankRingHom_apply _).trans
    (rankHom_trivialHom (𝕜 := 𝕜) (X := Y) ⟨f, .of_discrete f⟩))

@[simp] theorem rankRingEquivOfDiscrete_apply (a : TopologicalKZero 𝕜 Y) :
    rankRingEquivOfDiscrete 𝕜 Y a = ⇑(rankHom 𝕜 Y a) :=
  congrArg DFunLike.coe (rankRingHom_apply a)

/-- An integer-valued function on a discrete base gives the difference of the trivial bundles
of its positive and negative ranks. -/
@[simp] theorem rankRingEquivOfDiscrete_symm_apply (f : Y → ℤ) :
    (rankRingEquivOfDiscrete 𝕜 Y).symm f = trivialHom 𝕜 Y ⟨f, .of_discrete f⟩ := (rfl)

end Discrete

end TauCeti.TopologicalKZero
