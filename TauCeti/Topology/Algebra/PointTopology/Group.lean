/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Algebra.Equiv
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.Topology.Algebra.PointTopology.Functoriality
import TauCeti.Algebra.Coalgebra.Convolution.Points
import TauCeti.Topology.DenseRange

/-!
# The topological group of points of an affine group scheme

Let `H` be a Hopf algebra over `k` and `R` a commutative topological `k`-algebra. The points
`WithConv (H →ₐ[k] R)` form a group under convolution, with `(f * g)(h) = ∑ f(h₍₁₎) * g(h₍₂₎)` and
`f⁻¹ = f ∘ S` for the antipode `S`. When `H` is commutative, these are the `R`-points of the affine
group scheme `Spec H`. With the point topology, the coarsest topology making every evaluation
continuous, this group is a topological group. Each value of a product is a finite sum of products
of values of the factors, so multiplication is continuous when `R` is a topological semiring; each
value of an inverse is a value of the point itself, so inversion is continuous for every topology
on `R`. The coefficients `R` must be commutative, but `H` need not be, and no finiteness or
separation hypothesis on `H` or `R` is needed.

This is the topology on rational points used for groups of points over local fields and adeles:
for an affine group `G` over a nonarchimedean local field `E`, the group `G(E)` is a topological
group in this way, as is `𝒢(O)` for an affine group `𝒢` over the valuation ring `O` of `E`. When
`G` is of finite type over `E`, the points are locally compact
(`TauCeti.PointTopology.locallyCompactSpace_of_finiteType`), so these topological groups carry
the Haar measures and the open subgroups of local representation theory. Without a finiteness
hypothesis the points need not be locally compact: for a polynomial ring in infinitely many
variables they form an infinite product of copies of `E`.

The group of points is functorial in both variables, and the induced maps are continuous: a
bialgebra map `H₁ → H₂` induces the continuous homomorphism `BialgHom.mapDomain` from the points of
`H₂` to those of `H₁`, and a continuous algebra map `R → R'` of coefficients induces the continuous
homomorphism `AlgHom.mapValue`. Since the group of points carries the point topology of the
underlying homomorphisms, `AlgHom.mapValue ψ` is an embedding or a closed embedding whenever `ψ`
is, and an open embedding when `ψ` is and the coordinate algebra is of finite type. An
isomorphism of topological coefficient algebras induces an isomorphism of topological monoids of
points. No topology on the source of `ψ` is needed to locate its points among those with values in
the target: when `ψ` is injective with closed image, its image on points is closed, and when the
image of `ψ` is discrete and the coordinate algebra is commutative of finite type, its image on
points is discrete. This is how the rational points of an affine group over a number field sit in
its adelic points.

## Main declarations

* `TauCeti.PointTopology.instContinuousMulWithConv`: the convolution product on the points of a
  bialgebra is continuous.
* `TauCeti.PointTopology.instSeparatelyContinuousMulWithConv`: on points with values in the base
  ring it is separately continuous for every topology on that ring.
* `TauCeti.PointTopology.instContinuousInvWithConv`: the convolution inverse on the points of a
  Hopf algebra is continuous.
* `TauCeti.PointTopology.isTopologicalGroup`: the points of a Hopf algebra form a topological
  group.
* `BialgHom.continuous_mapDomain` and `AlgHom.continuous_mapValue`: functoriality of the points is
  continuous in the coordinate algebra and in continuous maps of coefficients.
* `AlgHom.isEmbedding_mapValue`, `AlgHom.isClosedEmbedding_mapValue` and
  `AlgHom.isOpenEmbedding_mapValue`: change of coefficients along an embedding, closed embedding
  or open embedding of coefficient rings.
* `AlgHom.isClosed_range_mapValue` and `AlgHom.isDiscrete_range_mapValue`: change of
  coefficients along an injective map with closed, respectively discrete, image.
* `AlgHom.denseRange_mapValue_of_algEquiv_mvPolynomial`: when the coordinate algebra is a polynomial
  algebra, change of coefficients along a map with dense range has dense range.
* `BialgHom.isEmbedding_mapDomain_of_surjective`: a surjection of coordinate bialgebras induces
  an embedding of point spaces.
* `BialgHom.isOpenMap_mapDomain_iff`: a map of bialgebras is open on groups of points if and only if
  it is open on the underlying algebra homomorphisms.
* `BialgHom.isClosedEmbedding_mapDomain_of_surjective`: a closed immersion of affine groups induces
  a closed embedding of groups of points over a T1 ring.
* `ContinuousAlgEquiv.mapValueContinuousMulEquiv`: change of coefficients along an isomorphism of
  topological coefficient algebras, as an isomorphism of topological monoids of points.
* `BialgEquiv.mapDomainContinuousMulEquiv`: pre-composition with an isomorphism of bialgebras, as
  an isomorphism of topological monoids of points.
* `TauCeti.PointTopology.coe_baseChangeConvHomeomorph_symm`: for a bialgebra, the inverse of the
  base-change homeomorphism of points is the convolution-monoid isomorphism
  `AlgHom.baseChangePointsMulEquiv`.
* `TauCeti.PointTopology.baseChangePointsContinuousMulEquiv`: base change as an equivalence of
  topological monoids of points.
* `TauCeti.AlgHom.continuous_pointsBaseChange`: base change of base-valued points is continuous.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  Prop. 2.1 and the discussion after it, p. 2, and Ex. 2.2–2.3, p. 3.
-/

public section

open Coalgebra WithConv

namespace TauCeti.PointTopology

variable {k H R : Type*} [CommSemiring k] [Semiring H] [CommSemiring R] [Algebra k R]
  [TopologicalSpace R]

section Bialgebra

variable [Bialgebra k H] [IsTopologicalSemiring R]

/-- The convolution product on the points of a bialgebra is continuous for the point topology,
when the coefficients form a topological semiring. -/
instance instContinuousMulWithConv : ContinuousMul (WithConv (H →ₐ[k] R)) where
  continuous_mul := continuous_withConv_iff.2 fun h ↦ by
    -- Writing `Δ h = ∑ i, h₁ i ⊗ h₂ i`, the value of `f * g` at `h` is `∑ i, f (h₁ i) * g (h₂ i)`.
    simp_rw [AlgHom.convMul_apply_eq_sum _ _ (ℛ k h)]
    refine continuous_finsetSum _ fun i _ ↦ .mul ?_ ?_
    · exact (continuous_eval_ofConv _).comp continuous_fst
    · exact (continuous_eval_ofConv _).comp continuous_snd

end Bialgebra

section BaseRing

variable [Bialgebra k H] [TopologicalSpace k]

/-- The convolution product on the points of a bialgebra with values in the base ring `k` is
separately continuous, for every topology on `k`: for fixed `g`, the values of `f * g` and `g * f`
at `h` are values of `f` at elements of `H`. -/
instance instSeparatelyContinuousMulWithConv :
    SeparatelyContinuousMul (WithConv (H →ₐ[k] k)) where
  continuous_const_mul {g} := continuous_withConv_iff.2 fun h ↦ by
    refine (continuous_eval_ofConv
      (∑ i ∈ (ℛ k h).index, g.ofConv ((ℛ k h).left i) • (ℛ k h).right i)).congr fun f ↦ ?_
    simp [AlgHom.convMul_apply_eq_sum _ _ (ℛ k h)]
  continuous_mul_const {g} := continuous_withConv_iff.2 fun h ↦ by
    refine (continuous_eval_ofConv
      (∑ i ∈ (ℛ k h).index, g.ofConv ((ℛ k h).right i) • (ℛ k h).left i)).congr fun f ↦ ?_
    simp [AlgHom.convMul_apply_eq_sum _ _ (ℛ k h), mul_comm]

end BaseRing

section HopfAlgebra

variable [HopfAlgebra k H]

/-- The convolution inverse `f ↦ f ∘ S` on the points of a Hopf algebra is continuous for the
point topology, for every topology on the coefficients. -/
instance instContinuousInvWithConv : ContinuousInv (WithConv (H →ₐ[k] R)) where
  continuous_inv := continuous_withConv_iff.2 fun h ↦ by
    simp_rw [WithConv.algHom_inv_apply]
    exact continuous_eval_ofConv _

/-- The points `WithConv (H →ₐ[k] R)` of a Hopf algebra, with the convolution group structure and
the point topology, form a topological group when the coefficients form a topological semiring. -/
instance isTopologicalGroup [IsTopologicalSemiring R] :
    IsTopologicalGroup (WithConv (H →ₐ[k] R)) where

end HopfAlgebra

end TauCeti.PointTopology

section Functoriality

variable {k H₁ H₂ R R' : Type*} [CommSemiring k] [Semiring H₁] [Bialgebra k H₁] [Semiring H₂]
  [Bialgebra k H₂] [CommSemiring R] [Algebra k R] [TopologicalSpace R] [CommSemiring R']
  [Algebra k R'] [TopologicalSpace R']

open Topology TauCeti.PointTopology

/-- Precomposition with a bialgebra map `φ : H₁ → H₂` is a continuous homomorphism from the points
of `H₂` to those of `H₁`. -/
@[continuity, fun_prop]
theorem BialgHom.continuous_mapDomain (φ : H₁ →ₐc[k] H₂) :
    Continuous (mapDomain (A := R) φ) :=
  continuous_withConv_iff.2 fun h ↦ by
    simp only [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_apply]
    exact continuous_eval_ofConv _

/-- Precomposition with a surjective bialgebra map embeds the points of its codomain into the
points of its domain in the evaluation topology. -/
theorem BialgHom.isEmbedding_mapDomain_of_surjective (φ : H₁ →ₐc[k] H₂)
    (hφ : Function.Surjective φ) : IsEmbedding (mapDomain (A := R) φ) := by
  rw [← isHomeomorph_ofConv.isEmbedding.of_comp_iff, ofConv_comp_mapDomain]
  exact (isEmbedding_comap_of_surjective (φ : H₁ →ₐ[k] H₂) hφ).comp
    isHomeomorph_ofConv.isEmbedding

/-- Precomposition with a bialgebra map is open on convolution points if and only if it is open on
the underlying algebra homomorphisms. -/
theorem BialgHom.isOpenMap_mapDomain_iff (φ : H₁ →ₐc[k] H₂) :
    IsOpenMap (mapDomain (A := R) φ) ↔
      IsOpenMap fun f : H₂ →ₐ[k] R ↦ f.comp (φ : H₁ →ₐ[k] H₂) := by
  let e₁ := (isHomeomorph_ofConv (k := k) (A := H₁) (R := R)).homeomorph _
  let e₂ := (isHomeomorph_ofConv (k := k) (A := H₂) (R := R)).homeomorph _
  have h : e₁ ∘ mapDomain (A := R) φ = (fun f : H₂ →ₐ[k] R ↦ f.comp (φ : H₁ →ₐ[k] H₂)) ∘ e₂ :=
    ofConv_comp_mapDomain φ
  rw [← e₁.comp_isOpenMap_iff, h, e₂.comp_isOpenMap_iff']

/-- Postcomposition with a continuous algebra map `ψ : R → R'` of coefficients is a continuous
homomorphism from the points with values in `R` to those with values in `R'`. -/
@[fun_prop]
theorem AlgHom.continuous_mapValue {ψ : R →ₐ[k] R'} (hψ : Continuous ψ) :
    Continuous (mapValue (H := H₁) ψ) :=
  continuous_withConv_iff.2 fun h ↦ by
    simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]
    exact hψ.comp (continuous_eval_ofConv _)

/-- An embedding of coefficient rings induces an embedding of groups of points. -/
theorem AlgHom.isEmbedding_mapValue {ψ : R →ₐ[k] R'} (hψ : IsEmbedding ψ) :
    IsEmbedding (mapValue (H := H₁) ψ) := by
  rw [← isHomeomorph_ofConv.isEmbedding.of_comp_iff, AlgHom.ofConv_comp_mapValue]
  exact (isEmbedding_map_codomain ψ hψ).comp isHomeomorph_ofConv.isEmbedding

/-- A closed embedding of coefficient rings induces a closed embedding of groups of points. -/
theorem AlgHom.isClosedEmbedding_mapValue {ψ : R →ₐ[k] R'} (hψ : IsClosedEmbedding ψ) :
    IsClosedEmbedding (mapValue (H := H₁) ψ) := by
  rw [← isHomeomorph_ofConv.isClosedEmbedding.of_comp_iff, AlgHom.ofConv_comp_mapValue]
  exact (isClosedEmbedding_map_codomain ψ hψ).comp isHomeomorph_ofConv.isClosedEmbedding

/-- An open embedding of coefficient rings induces an open embedding of groups of points when
the coordinate algebra is of finite type. -/
theorem AlgHom.isOpenEmbedding_mapValue [Algebra.FiniteType k H₁] {ψ : R →ₐ[k] R'}
    (hψ : IsOpenEmbedding ψ) : IsOpenEmbedding (mapValue (H := H₁) ψ) := by
  rw [← IsOpenEmbedding.of_comp_iff _ isHomeomorph_ofConv.isOpenEmbedding,
    AlgHom.ofConv_comp_mapValue]
  exact (isOpenEmbedding_map_codomain ψ hψ).comp isHomeomorph_ofConv.isOpenEmbedding

omit [TopologicalSpace R] in
/-- A map of coefficients `ψ : R → R'` with dense range induces a map with dense range on the points
of an affine monoid whose underlying scheme is isomorphic to an affine space, of any dimension. -/
theorem AlgHom.denseRange_mapValue_of_algEquiv_mvPolynomial {H σ : Type*} [Semiring H]
    [Bialgebra k H] [IsTopologicalSemiring R'] (e : H ≃ₐ[k] MvPolynomial σ k) {ψ : R →ₐ[k] R'}
    (hψ : DenseRange ψ) : DenseRange (mapValue (H := H) ψ) := by
  let c := (isHomeomorph_ofConv (k := k) (A := H) (R := R')).homeomorph
  have hc : ⇑c = ofConv := funext (isHomeomorph_ofConv.homeomorph_apply _)
  rw [← HomeomorphClass.comp_denseRange_iff c, hc, AlgHom.ofConv_comp_mapValue]
  exact (ofConv_surjective.denseRange_comp_iff _).2
    (denseRange_map_codomain_of_algEquiv_mvPolynomial e ψ hψ)

/-- An isomorphism `e : R ≃A[k] R'` of topological coefficient algebras induces, by
post-composition, an isomorphism of topological monoids of points
`WithConv (H₁ →ₐ[k] R) ≃ₜ* WithConv (H₁ →ₐ[k] R')`; it is `AlgEquiv.mapValueMulEquiv` with its
continuity in both directions. -/
noncomputable def ContinuousAlgEquiv.mapValueContinuousMulEquiv (e : R ≃A[k] R') :
    WithConv (H₁ →ₐ[k] R) ≃ₜ* WithConv (H₁ →ₐ[k] R') where
  toMulEquiv := e.toAlgEquiv.mapValueMulEquiv
  continuous_toFun := continuous_withConv_iff.2 fun h ↦ by
    simp only [MulEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe, MulEquiv.coe_toEquiv,
      AlgEquiv.mapValueMulEquiv_apply, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom, ContinuousAlgEquiv.coe_toAlgEquiv]
    exact e.continuous.comp (continuous_eval_ofConv h)
  continuous_invFun := continuous_withConv_iff.2 fun h ↦ by
    simp only [MulEquiv.toEquiv_eq_coe, Equiv.invFun_as_coe, MulEquiv.coe_toEquiv_symm,
      AlgEquiv.mapValueMulEquiv_symm_apply, AlgHom.mapValue_apply, ofConv_toConv,
      AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← ContinuousAlgEquiv.symm_toAlgEquiv,
      ContinuousAlgEquiv.coe_toAlgEquiv]
    exact e.symm.continuous.comp (continuous_eval_ofConv h)

@[simp]
theorem ContinuousAlgEquiv.mapValueContinuousMulEquiv_apply_apply (e : R ≃A[k] R')
    (x : WithConv (H₁ →ₐ[k] R)) (h : H₁) :
    (e.mapValueContinuousMulEquiv x).ofConv h = e (x.ofConv h) := by
  simp [mapValueContinuousMulEquiv]

@[simp]
theorem ContinuousAlgEquiv.mapValueContinuousMulEquiv_symm_apply_apply (e : R ≃A[k] R')
    (x : WithConv (H₁ →ₐ[k] R')) (h : H₁) :
    (e.mapValueContinuousMulEquiv.symm x).ofConv h = e.symm (x.ofConv h) := by
  obtain ⟨y, rfl⟩ := (e.mapValueContinuousMulEquiv (H₁ := H₁)).surjective x
  simp

/-- Forgetting continuity from `ContinuousAlgEquiv.mapValueContinuousMulEquiv` recovers
`AlgEquiv.mapValueMulEquiv`. -/
@[simp]
theorem ContinuousAlgEquiv.toMulEquiv_mapValueContinuousMulEquiv (e : R ≃A[k] R') :
    (e.mapValueContinuousMulEquiv (H₁ := H₁) :
        WithConv (H₁ →ₐ[k] R) ≃* WithConv (H₁ →ₐ[k] R')) =
      e.toAlgEquiv.mapValueMulEquiv := (rfl)

/-- `ContinuousAlgEquiv.mapValueContinuousMulEquiv` acts by `AlgHom.mapValue` in the forward
direction. -/
theorem ContinuousAlgEquiv.mapValueContinuousMulEquiv_apply (e : R ≃A[k] R')
    (f : WithConv (H₁ →ₐ[k] R)) :
    e.mapValueContinuousMulEquiv f = AlgHom.mapValue (e : R →ₐ[k] R') f := by
  have he : (e.toAlgEquiv : R →ₐ[k] R') = (e : R →ₐ[k] R') := AlgHom.ext fun _ ↦ rfl
  exact (e.toAlgEquiv.mapValueMulEquiv_apply f).trans (by rw [he])

/-- Inverting `ContinuousAlgEquiv.mapValueContinuousMulEquiv` is `mapValueContinuousMulEquiv` of
the inverse continuous algebra equivalence. -/
theorem ContinuousAlgEquiv.mapValueContinuousMulEquiv_symm (e : R ≃A[k] R') :
    (e.mapValueContinuousMulEquiv (H₁ := H₁)).symm = e.symm.mapValueContinuousMulEquiv :=
  ContinuousMulEquiv.ext fun f ↦ e.mapValueContinuousMulEquiv.symm_apply_eq.2 <| by
    have hcomp : (e : R →ₐ[k] R').comp (e.symm : R' →ₐ[k] R) = AlgHom.id k R' :=
      AlgHom.ext fun x ↦ e.apply_symm_apply x
    simp only [ContinuousAlgEquiv.mapValueContinuousMulEquiv_apply, ← MonoidHom.comp_apply,
      ← AlgHom.mapValue_comp, hcomp, AlgHom.mapValue_id, MonoidHom.id_apply]

/-- An isomorphism `e : H₁ ≃ₐc[k] H₂` of bialgebras induces, by pre-composition, an isomorphism of
topological monoids of points `WithConv (H₂ →ₐ[k] R) ≃ₜ* WithConv (H₁ →ₐ[k] R)`; it is
`BialgEquiv.mapDomainMulEquiv` with its continuity in both directions. -/
noncomputable def BialgEquiv.mapDomainContinuousMulEquiv (e : H₁ ≃ₐc[k] H₂) :
    WithConv (H₂ →ₐ[k] R) ≃ₜ* WithConv (H₁ →ₐ[k] R) where
  toMulEquiv := e.mapDomainMulEquiv
  continuous_toFun := (BialgHom.continuous_mapDomain _).congr fun x ↦
    (e.mapDomainMulEquiv_apply x).symm
  continuous_invFun := (BialgHom.continuous_mapDomain _).congr fun x ↦
    (e.mapDomainMulEquiv_symm_apply x).symm

/-- As a function, `mapDomainContinuousMulEquiv` is the pre-composition map `BialgHom.mapDomain`. -/
theorem BialgEquiv.coe_mapDomainContinuousMulEquiv (e : H₁ ≃ₐc[k] H₂) :
    ⇑(e.mapDomainContinuousMulEquiv (R := R)) = BialgHom.mapDomain (A := R) e.toBialgHom :=
  funext e.mapDomainMulEquiv_apply

/-- The forward map of `mapDomainContinuousMulEquiv` is pre-composition with `e`. -/
@[simp]
theorem BialgEquiv.mapDomainContinuousMulEquiv_apply (e : H₁ ≃ₐc[k] H₂)
    (x : WithConv (H₂ →ₐ[k] R)) :
    e.mapDomainContinuousMulEquiv x = BialgHom.mapDomain e.toBialgHom x :=
  e.mapDomainMulEquiv_apply x

/-- The inverse map of `mapDomainContinuousMulEquiv` is pre-composition with `e.symm`. -/
@[simp]
theorem BialgEquiv.mapDomainContinuousMulEquiv_symm_apply (e : H₁ ≃ₐc[k] H₂)
    (x : WithConv (H₁ →ₐ[k] R)) :
    (e.mapDomainContinuousMulEquiv (R := R)).symm x =
      BialgHom.mapDomain e.symm.toBialgHom x :=
  e.mapDomainMulEquiv_symm_apply x

/-- Forgetting continuity from `BialgEquiv.mapDomainContinuousMulEquiv` recovers
`BialgEquiv.mapDomainMulEquiv`. -/
@[simp]
theorem BialgEquiv.toMulEquiv_mapDomainContinuousMulEquiv (e : H₁ ≃ₐc[k] H₂) :
    (e.mapDomainContinuousMulEquiv (R := R) :
        WithConv (H₂ →ₐ[k] R) ≃* WithConv (H₁ →ₐ[k] R)) =
      e.mapDomainMulEquiv := (rfl)

/-- Inverting `BialgEquiv.mapDomainContinuousMulEquiv` is `mapDomainContinuousMulEquiv` of the
inverse bialgebra equivalence. -/
theorem BialgEquiv.mapDomainContinuousMulEquiv_symm (e : H₁ ≃ₐc[k] H₂) :
    (e.mapDomainContinuousMulEquiv (R := R)).symm = e.symm.mapDomainContinuousMulEquiv :=
  ContinuousMulEquiv.ext fun f ↦ e.mapDomainContinuousMulEquiv.symm_apply_eq.2 <| by
    simp only [BialgEquiv.mapDomainContinuousMulEquiv_apply, ← MonoidHom.comp_apply,
      ← BialgHom.mapDomain_comp, BialgEquiv.symm_comp, BialgHom.mapDomain_id, MonoidHom.id_apply]

end Functoriality

section Range

variable {k H R R' : Type*} [CommSemiring k] [CommSemiring R] [Algebra k R] [CommSemiring R']
  [Algebra k R'] [TopologicalSpace R']

open TauCeti.PointTopology

/-- If an injective coefficient map `ψ : R → R'` has closed image, then the points with values in
`R` form a closed subset of the convolution monoid of points with values in `R'`, with no topology
on `R` and no finiteness assumption on the bialgebra. -/
theorem AlgHom.isClosed_range_mapValue [Semiring H] [Bialgebra k H] {ψ : R →ₐ[k] R'}
    (hψ : Function.Injective ψ) (hc : IsClosed (Set.range ψ)) :
    IsClosed (Set.range (mapValue (H := H) ψ)) := by
  rw [AlgHom.range_mapValue]
  exact (isClosed_range_map_codomain ψ hψ hc).preimage isHomeomorph_ofConv.continuous

/-- If an injective coefficient map `ψ : R → R'` has discrete image, then the points with values
in `R` of a commutative bialgebra of finite type form a discrete subset of the convolution monoid of
points with values in `R'`. -/
theorem AlgHom.isDiscrete_range_mapValue [CommSemiring H] [Bialgebra k H] [Algebra.FiniteType k H]
    {ψ : R →ₐ[k] R'} (hψ : Function.Injective ψ) (hd : IsDiscrete (Set.range ψ)) :
    IsDiscrete (Set.range (mapValue (H := H) ψ)) := by
  rw [AlgHom.range_mapValue]
  exact (isDiscrete_range_map_codomain ψ hψ hd).preimage
    isHomeomorph_ofConv.continuous.continuousOn WithConv.ofConv_injective

end Range

section ClosedImmersion

variable {k H₁ H₂ R : Type*} [CommSemiring k] [Ring H₁] [Bialgebra k H₁] [Ring H₂]
  [Bialgebra k H₂] [CommRing R] [Algebra k R] [TopologicalSpace R] [T1Space R]

open Topology TauCeti.PointTopology

/-- Over a T1 ring of coefficients, precomposition with a surjective bialgebra map `φ : H₁ → H₂`,
that is, a closed immersion of affine groups, is a closed embedding of groups of points. -/
theorem BialgHom.isClosedEmbedding_mapDomain_of_surjective {φ : H₁ →ₐc[k] H₂}
    (hφ : Function.Surjective φ) : IsClosedEmbedding (mapDomain (A := R) φ) := by
  rw [← isHomeomorph_ofConv.isClosedEmbedding.of_comp_iff, ofConv_comp_mapDomain]
  exact (isClosedEmbedding_comap_of_surjective (φ : H₁ →ₐ[k] H₂) hφ).comp
    (isHomeomorph_ofConv (k := k) (A := H₂) (R := R)).isClosedEmbedding

end ClosedImmersion

namespace TauCeti.PointTopology

section BaseChangeMulEquiv

variable {k K A R : Type*} [CommSemiring k] [CommSemiring K] [Algebra k K]
  [Semiring A] [Bialgebra k A] [CommSemiring R] [Algebra k R] [Algebra K R]
  [IsScalarTower k K R] [TopologicalSpace R]

variable [ContinuousAdd R] [ContinuousConstSMul K R]

/-- For a bialgebra `A`, the inverse of `baseChangeConvHomeomorph` is the convolution-monoid
isomorphism `AlgHom.baseChangePointsMulEquiv`, so base change of points is at once a homeomorphism
and a monoid isomorphism. -/
theorem coe_baseChangeConvHomeomorph_symm :
    ⇑(baseChangeConvHomeomorph k K A R).symm =
      AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := A) (R := R) := by
  funext x
  rw [Homeomorph.symm_apply_eq]
  ext a
  simp

open scoped TensorProduct

/-- Base change identifies the topological monoids of points. The forward map extends a point
of `A` to `K ⊗[k] A` and the inverse restricts along `a ↦ 1 ⊗ a`. -/
noncomputable def baseChangePointsContinuousMulEquiv :
    WithConv (A →ₐ[k] R) ≃ₜ* WithConv (K ⊗[k] A →ₐ[K] R) :=
  AlgHom.baseChangePointsMulEquiv.toContinuousMulEquiv fun s ↦ by
    rw [← coe_baseChangeConvHomeomorph_symm]
    exact Homeomorph.isOpen_preimage _

/-- Extending a point of a bialgebra to the scalar extension is continuous if
addition and multiplication by fixed scalars from `K` are continuous on `R`.
Only finite sums of scalar multiples occur in the evaluation of a tensor. -/
@[fun_prop]
theorem continuous_baseChangePointsMulEquiv :
    Continuous (AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := A) (R := R)) :=
  baseChangePointsContinuousMulEquiv.continuous

/-- Extending a point uses the convolution monoid equivalence. -/
@[simp]
theorem baseChangePointsContinuousMulEquiv_apply (x : WithConv (A →ₐ[k] R)) :
    baseChangePointsContinuousMulEquiv (K := K) x =
      AlgHom.baseChangePointsMulEquiv (K := K) x := by
  simp [baseChangePointsContinuousMulEquiv]

/-- Its inverse restricts a point along the canonical map into the tensor product. -/
@[simp]
theorem baseChangePointsContinuousMulEquiv_symm_apply (x : WithConv (K ⊗[k] A →ₐ[K] R)) :
    (baseChangePointsContinuousMulEquiv (k := k) (K := K) (A := A) (R := R)).symm x =
      (AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := A) (R := R)).symm x := by
  simp [baseChangePointsContinuousMulEquiv]

/-- Forgetting continuity recovers the convolution monoid equivalence. -/
@[simp]
theorem toMulEquiv_baseChangePointsContinuousMulEquiv :
    (baseChangePointsContinuousMulEquiv (k := k) (K := K) (A := A) (R := R) :
      WithConv (A →ₐ[k] R) ≃* WithConv (K ⊗[k] A →ₐ[K] R)) =
      AlgHom.baseChangePointsMulEquiv := by
  simp [baseChangePointsContinuousMulEquiv]

/-- The underlying homeomorphism is the inverse of restriction of points. -/
@[simp]
theorem toHomeomorph_baseChangePointsContinuousMulEquiv :
    (baseChangePointsContinuousMulEquiv (k := k) (K := K) (A := A) (R := R)).toHomeomorph =
      (baseChangeConvHomeomorph k K A R).symm := by
  apply Homeomorph.ext
  intro x
  rw [coe_baseChangeConvHomeomorph_symm]
  exact baseChangePointsContinuousMulEquiv_apply x

/-- Base change of base-valued points to a topological algebra is continuous. -/
@[fun_prop]
theorem _root_.TauCeti.AlgHom.continuous_pointsBaseChange [TopologicalSpace k] [TopologicalSpace K]
    [IsTopologicalSemiring K] [ContinuousSMul k K] :
    Continuous (AlgHom.pointsBaseChange (k := k) (A := A) K) := by
  rw [AlgHom.pointsBaseChange_def]
  exact ((baseChangePointsContinuousMulEquiv (K := K)).continuous.comp
    (AlgHom.continuous_mapValue (continuous_algebraMap k K))).congr fun _ ↦
      baseChangePointsContinuousMulEquiv_apply _

end BaseChangeMulEquiv

end TauCeti.PointTopology
