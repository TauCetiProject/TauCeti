/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Associated.Equiv
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Lift.Pullback
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Lift.VectorFrame

/-!
# Multiplication of associated bundles by vectors of the bundle

Let `s` be a lift of the orthonormal frame bundle of `E → X` along `ρ : G →* GL(ℝⁿ)`
(`TauCeti.OrthonormalFrameLift`), with principal `G`-bundle `P`. Let `V` be a real inner product
space with an orthonormal basis `b` indexed by `Fin n`, on which `G` acts by `ρ` through the
coordinates of `b`, and let `M` and `M'` be representations of `G` over `𝕜`. A model pairing
`β : V → Hom(M, M')` which is equivariant, `g • β(v) m = β(ρ(g) v) (g • m)`, induces a
multiplication of the associated bundles by the vectors of `E`,

`E x → Hom(P ×_G M, P ×_G M')_x`, `v ↦ ([p, m] ↦ [p, β(κ_p v) m])`

(`TauCeti.OrthonormalFrameLift.vectorBilinearMap`), where `κ_p : E x ≃ V` is the vector frame of `p`
(`TauCeti.OrthonormalFrameLift.vectorFrame`). By equivariance the formula holds in every frame `p`
(`TauCeti.OrthonormalFrameLift.vectorBilinearMap_mk`). The multiplication is natural under
equivalences of lifts
(`TauCeti.OrthonormalFrameLift.Equiv.vectorBilinearMap_associatedContinuousLinearEquiv`), pullbacks
(`TauCeti.OrthonormalFrameLift.vectorBilinearMap_pullbackLinearIsometryEquiv`) and transport along
fibrewise isometries (`TauCeti.OrthonormalFrameLift.vectorBilinearMap_map`).

The examples are the Clifford multiplications of the spinor bundles of Spin structures
(`TauCeti.Topology.VectorBundle.SpinStructure.CliffordModule`) and of the half-spinor bundles of
rank-four `Spinᶜ` structures (`TauCeti.Topology.VectorBundle.SpinStructure.Spinor`). Here `E` is not
presented as an associated bundle, and `β` is only real linear in the vector, unlike in
`TauCeti.AssociatedBundle.bilinearMap`.
-/

public section

noncomputable section

open Bundle MulOpposite

universe w

namespace TauCeti

namespace OrthonormalFrameLift

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)] {n : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] {ρ : G →* (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [Algebra ℝ 𝕜]
  {M : Type*} [NormedAddCommGroup M] [NormedSpace 𝕜 M]
  [DistribMulAction G M] [SMulCommClass G 𝕜 M] [ContinuousSMul G M]
  {M' : Type*} [NormedAddCommGroup M'] [NormedSpace 𝕜 M'] [NormedSpace ℝ M']
  [IsScalarTower ℝ 𝕜 M'] [DistribMulAction G M'] [SMulCommClass G 𝕜 M'] [SMulCommClass G ℝ M']
  [ContinuousSMul G M']

/-- **Multiplication of associated bundles by the vectors of `E`** induced by a model pairing
`β : V → Hom(M, M')`: in a frame `p` it is `[p, m] ↦ [p, β(κ_p v) m]` for `v ∈ E x`, where `κ_p` is
the vector frame of `p` (`TauCeti.OrthonormalFrameLift.vectorFrame`). It is defined in a chosen
frame; when `β` is equivariant it does not depend on it
(`TauCeti.OrthonormalFrameLift.vectorBilinearMap_mk`). -/
def vectorBilinearMap (s : OrthonormalFrameLift F E n G ρ) (b : OrthonormalBasis (Fin n) ℝ V)
    (β : V →ₗ[ℝ] M →ₗ[𝕜] M') (x : X) :
    E x →ₗ[ℝ] AssociatedBundle G s.P M x →ₗ[𝕜] AssociatedBundle G s.P M' x :=
  let p : s.P x := Classical.arbitrary _
  ((LinearEquiv.arrowCongr (AssociatedBundle.mkContinuousLinearEquiv 𝕜 G p).toLinearEquiv
      (AssociatedBundle.mkContinuousLinearEquiv 𝕜 G p).toLinearEquiv).toLinearMap.restrictScalars
      ℝ) ∘ₗ β ∘ₗ (s.vectorFrame b p).toLinearEquiv.toLinearMap

variable {b : OrthonormalBasis (Fin n) ℝ V} {β : V →ₗ[ℝ] M →ₗ[𝕜] M'}

/-- **Multiplication by vectors in a frame**: for an equivariant model pairing `β`, multiplication
by `v ∈ E x` is `[p, m] ↦ [p, β(κ_p v) m]` for every point `p` of the principal bundle over `x`. -/
theorem vectorBilinearMap_mk (s : OrthonormalFrameLift F E n G ρ)
    (hβ : ∀ (g : G) v m,
      g • β v m = β (b.repr.symm (WithLp.toLp 2 (ρ g (b.repr v).ofLp))) (g • m))
    {x : X} (p : s.P x) (v : E x) (m : M) :
    s.vectorBilinearMap b β x v (AssociatedBundle.mk G p m) =
      AssociatedBundle.mk G p (β (s.vectorFrame b p v) m) := by
  simp only [vectorBilinearMap, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
    LinearEquiv.coe_toLinearMap, LinearEquiv.arrowCongr_apply,
    LinearIsometryEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.coe_toLinearEquiv,
    AssociatedBundle.mkContinuousLinearEquiv_apply]
  -- Compare the chosen frame `p₀` with `p = p₀ • g`.
  generalize (Classical.arbitrary (s.P x)) = p₀
  set g := PrincipalBundle.division G p₀ p
  have hp : op g • p₀ = p := PrincipalBundle.smul_division p₀ p
  conv_rhs => rw [← hp, AssociatedBundle.mk_smul, hβ, vectorFrame_smul]
  exact congrArg _ (congrArg _ (AssociatedBundle.mkContinuousLinearEquiv_symm_apply_mk p₀ p m))

/-- **Equivalences of lifts intertwine multiplication by vectors**: the isomorphisms
`[p, m] ↦ [φ p, m]` of associated bundles induced by an equivalence `φ : s ≃ t`
(`TauCeti.PrincipalBundle.Equiv.associatedContinuousLinearEquiv`) carry multiplication by `v` for
`s` to multiplication by `v` for `t`. -/
theorem Equiv.vectorBilinearMap_associatedContinuousLinearEquiv
    {s t : OrthonormalFrameLift F E n G ρ} (φ : s.Equiv t)
    (hβ : ∀ (g : G) v m,
      g • β v m = β (b.repr.symm (WithLp.toLp 2 (ρ g (b.repr v).ofLp))) (g • m))
    {x : X} (v : E x) (m : AssociatedBundle G s.P M x) :
    t.vectorBilinearMap b β x v (φ.associatedContinuousLinearEquiv 𝕜 M x m) =
      φ.associatedContinuousLinearEquiv 𝕜 M' x (s.vectorBilinearMap b β x v m) := by
  obtain ⟨p, m, rfl⟩ := AssociatedBundle.exists_mk m
  rw [PrincipalBundle.Equiv.associatedContinuousLinearEquiv_mk, vectorBilinearMap_mk t hβ,
    vectorBilinearMap_mk s hβ, PrincipalBundle.Equiv.associatedContinuousLinearEquiv_mk,
    Equiv.vectorFrame_toEquiv]

/-- **Multiplication by vectors is natural under pullback**: the isometric comparisons
`[p, m] ↦ [p, m]` from the bundles associated to the pullback `f^* s` at `y` to those of `s` at
`f y` (`TauCeti.AssociatedBundle.pullbackLinearIsometryEquiv`) intertwine multiplication by
`v ∈ (f *ᵖ E) y = E (f y)`. -/
theorem vectorBilinearMap_pullbackLinearIsometryEquiv [IsIsometricSMul G M] [IsIsometricSMul G M']
    {Y : Type*} [TopologicalSpace Y] {K : Type*} [FunLike K Y X] [ContinuousMapClass K Y X]
    (s : OrthonormalFrameLift F E n G ρ) (f : K)
    (hβ : ∀ (g : G) v m,
      g • β v m = β (b.repr.symm (WithLp.toLp 2 (ρ g (b.repr v).ofLp))) (g • m))
    {y : Y} (v : E (f y)) (m : AssociatedBundle G (s.pullback f).P M y) :
    s.vectorBilinearMap b β (f y) v (AssociatedBundle.pullbackLinearIsometryEquiv 𝕜 f y m) =
      AssociatedBundle.pullbackLinearIsometryEquiv 𝕜 f y
        ((s.pullback f).vectorBilinearMap b β y v m) := by
  obtain ⟨p⟩ := s.nonempty_P (f y)
  obtain ⟨m, rfl⟩ := (AssociatedBundle.mk_bijective (G := G) (P := (s.pullback f).P) (F := M) p).2 m
  rw [pullbackLinearIsometryEquiv_mk_pullback, vectorBilinearMap_mk s hβ,
    vectorBilinearMap_mk (s.pullback f) hβ (x := y) p v m,
    pullbackLinearIsometryEquiv_mk_pullback, vectorFrame_pullback]
  -- The two sides differ only in the instances of the pullback fibre `(f *ᵖ E) y`.
  rfl

/-- **Multiplication by vectors is natural under isometries**: the transport `s.map Φ hΦ` of `s`
along fibrewise isometries `Φ x : E x ≃ E' x` has the associated bundles of `s`, and on them
multiplication by `Φ x v` is multiplication by `v` for `s`. -/
theorem vectorBilinearMap_map {F' : Type*} {E' : X → Type w} [TopologicalSpace (TotalSpace F' E')]
    [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
    {Φ : ∀ x, E x ≃ₗᵢ[ℝ] E' x}
    {hΦ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, Φ v.proj v.snd⟩ : TotalSpace F' E')}
    (s : OrthonormalFrameLift F E n G ρ)
    (hβ : ∀ (g : G) v m,
      g • β v m = β (b.repr.symm (WithLp.toLp 2 (ρ g (b.repr v).ofLp))) (g • m))
    {x : X} (v : E x) (m : AssociatedBundle G s.P M x) :
    (s.map Φ hΦ).vectorBilinearMap b β x (Φ x v) m = s.vectorBilinearMap b β x v m := by
  obtain ⟨p, m, rfl⟩ := AssociatedBundle.exists_mk m
  -- The principal bundle of `s.map Φ hΦ` is `s.P` only after unfolding `map`, so its frame
  -- formula is applied by unification rather than by `rw`.
  refine (vectorBilinearMap_mk (s.map Φ hΦ) hβ (x := x) p (Φ x v) m).trans ?_
  rw [vectorFrame_map, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply,
    vectorBilinearMap_mk s hβ]
  -- The two sides are the same class, read in `(s.map Φ hΦ).P` and in `s.P`.
  rfl

end OrthonormalFrameLift

end TauCeti
