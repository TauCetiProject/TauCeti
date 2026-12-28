/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Associated.Pullback
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Lift.Basic

/-!
# Associated bundles of pulled-back frame lifts

The principal bundle of the pullback `f^* s` of a lift of the orthonormal frame bundle
(`TauCeti.OrthonormalFrameLift.pullback`) is the pullback `f *ᵖ s.P` of the principal bundle of
`s` only after unfolding the definition, so the isometric comparison of associated bundles
`TauCeti.AssociatedBundle.pullbackLinearIsometryEquiv` does not rewrite its classes directly.
This file restates that comparison on the classes of `(f^* s).P`
(`TauCeti.OrthonormalFrameLift.pullbackLinearIsometryEquiv_mk_pullback`), for every vector bundle
associated to a lift, such as the spinor bundles of Spin and `Spinᶜ` structures.
-/

public section

open Bundle

universe w

namespace TauCeti

namespace OrthonormalFrameLift

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)] {n : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] {ρ : G →* (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)}
  {Y : Type*} [TopologicalSpace Y] {K : Type*} [FunLike K Y X] [ContinuousMapClass K Y X]
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] {M : Type*} [NormedAddCommGroup M] [NormedSpace 𝕜 M]
  [DistribMulAction G M] [SMulCommClass G 𝕜 M] [ContinuousSMul G M] [IsIsometricSMul G M]

/-- The isometric pullback comparison sends `[p, v]` to `[p, v]` on the classes of the principal
bundle of the pullback `f^* s` of a lift. That bundle is `f *ᵖ s.P` only after unfolding
`TauCeti.OrthonormalFrameLift.pullback`, so
`TauCeti.AssociatedBundle.pullbackLinearIsometryEquiv_mk` does not rewrite these classes. -/
@[simp]
theorem pullbackLinearIsometryEquiv_mk_pullback (s : OrthonormalFrameLift F E n G ρ) (f : K)
    {y : Y} (p : s.P (f y)) (v : M) :
    AssociatedBundle.pullbackLinearIsometryEquiv 𝕜 f y
        (AssociatedBundle.mk G (P := (s.pullback f).P) p v) =
      AssociatedBundle.mk G (P := s.P) p v :=
  AssociatedBundle.pullbackLinearIsometryEquiv_mk f y p v

end OrthonormalFrameLift

end TauCeti
