/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.ComplexDifferential
public import TauCeti.RepresentationTheory.HeckeAlgebra.Archimedean.BalancedTensor
public import TauCeti.RepresentationTheory.HeckeAlgebra.Archimedean.Module
public import TauCeti.RepresentationTheory.HeckeAlgebra.Archimedean.OfTensor
import TauCeti.Algebra.Algebra.Tower
import TauCeti.Algebra.Lie.UniversalEnveloping.Induced.Complement
import TauCeti.Geometry.Lie.Distribution.Transversal
import TauCeti.Geometry.Lie.Subgroup.Differential

/-!
# The balanced tensor product embeds in the archimedean Hecke algebra

Let `K` be a compact subgroup of a real Lie group `G`, with Lie algebras `𝔨` and `𝔤`, and let `R(K)`
be the Hecke algebra of representative functions on `K`. The Hecke algebra `H(𝔤, K)` consists of
distributions on `G`. This file constructs the comparison map

`U(𝔤_ℂ) ⊗_{U(𝔨_ℂ)} R(K) → H(𝔤, K)`, `u ⊗ a ↦ u * (a · dk)`,

out of the balanced tensor product of `TauCeti.HeckeTensor`, and proves that it is injective. So the
only relations between the distributions `u * (a · dk)` are the balancing relations
`u * ι X ⊗ a = u ⊗ X · a` for `X` in `𝔨`. When the model with corners `I` of `G` is boundaryless,
these distributions span `H(𝔤, K)` (`TauCeti.archimedeanHeckeAlgebra.ofTensor_surjective`), and the
comparison map is an isomorphism.

The map is linear over `U(𝔤_ℂ)` and equivariant for right multiplication by `R(K)`. Left
multiplication by the point mass at `k ∈ K` corresponds to `u ⊗ a ↦ Ad(k) u ⊗ k · a`. The map
carries the action of the balanced tensor product on the `(𝔤, K)`-module of a nondegenerate
`H(𝔤, K)`-module to the action of `H(𝔤, K)`.

For the injectivity, choose a basis `X₁, …, Xₙ` of a complement of `𝔨` in `𝔤`. By the
Poincaré–Birkhoff–Witt theorem every element of the balanced tensor product is a sum of elements
`X ^ α ⊗ a_α`, over the ordered monomials `X ^ α`. The distributions `X ^ α * (a_α · dk)` are
independent, by the leading order argument of `TauCeti.Geometry.Lie.Distribution.Transversal`.

The Lie group structure on `K` is an arbitrary one, with any finite-dimensional model. The inclusion
of `K` in `G` is then smooth.

## Main definitions

* `TauCeti.archimedeanHeckeAlgebra.ofHeckeTensor`: the comparison map.
* `TauCeti.archimedeanHeckeAlgebra.tensorEquiv`: the comparison map as a linear equivalence.

## Main results

* `TauCeti.ofEnvelopingAlgebra_map_mul_haarDensity`: `ι u * (a · dk) = (u · a) · dk` for `u` in
  `U(𝔨_ℂ)`.
* `TauCeti.archimedeanHeckeAlgebra.ofHeckeTensor_injective`: the comparison map is injective.
* `TauCeti.archimedeanHeckeAlgebra.range_ofHeckeTensor`: its range is that of
  `TauCeti.archimedeanHeckeAlgebra.ofTensor`.
* `TauCeti.archimedeanHeckeAlgebra.delta_mul_coe_ofHeckeTensor_tmul`: left multiplication by the
  point masses of `K`.
* `TauCeti.archimedeanHeckeAlgebra.heckeTensorAction_gkModule`: compatibility with the actions on
  `(𝔤, K)`-modules.

## References

* D. Flath, *Decomposition of representations into tensor products*, Proc. Sympos. Pure Math. 33,
  Part 1 (1979), 179–183, §3.
* A. W. Knapp and D. A. Vogan, *Cohomological Induction and Unitary Representations*, Princeton
  University Press (1995), Chapter I and Appendix B.
-/

public section

noncomputable section

open Manifold Module
open scoped ContDiff Manifold TensorProduct TauCeti.ManifoldWeakWhitney
  TauCeti.BalancedExtension.LieAction

namespace TauCeti

open CompactlySupportedDistribution CompactHeckeAlgebra

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {K : Subgroup G} [ChartedSpace H' K] [LieGroup J ∞ K]

/-! ### Densities and the Lie algebra of the subgroup -/

variable [IsTopologicalGroup G] [SigmaCompactSpace G] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

/-- **The Lie algebra of `K` acts on densities by differentiating left translation**:
`dι X * (a · dk) = (X · a) · dk`, for `X` in the Lie algebra of `K` and a representative function
`a`. -/
theorem ofLieAlgebra_groupLieAlgebraMap_mul_haarDensity (X : GroupLieAlgebra J K)
    (a : CompactHeckeAlgebra ℂ K) :
    ofLieAlgebra (K.subtype.groupLieAlgebraMap J I X) * haarDensity I K (toContinuousMap ℂ K a) =
      haarDensity I K (toContinuousMap ℂ K ⁅(1 : ℂ) ⊗ₜ[ℝ] X, a⁆) := by
  ext f
  -- The value at `f` is a linear functional `φ` of `a`. On the left translate of `a` by `k` it is
  -- the value at `k` of a smooth function `F` on `G`.
  let φ : Module.Dual ℂ (CompactHeckeAlgebra ℂ K) :=
    eval f ∘ₗ haarDensity I K ∘ₗ toContinuousMap ℂ K
  have hφ (b : CompactHeckeAlgebra ℂ K) : φ b = haarDensity I K (toContinuousMap ℂ K b) f := by
    simp only [φ, LinearMap.comp_apply, eval_apply]
  have hK : ContMDiff J I ∞ K.subtype :=
    Lie.contMDiff_of_continuous_monoidHom _ continuous_subtypeVal
  set F := CompactlySupportedDistribution.convolutionOperator
    (haarDensity I K (toContinuousMap ℂ K a)) f
  have hF : (fun k ↦ φ (leftTranslation ℂ K k a)) = F ∘ K.subtype := by
    ext k
    have : toContinuousMap ℂ K (leftTranslation ℂ K k a) =
        (toContinuousMap ℂ K a).comp (ContinuousMap.mulLeft k⁻¹) := by
      ext x
      simp
    rw [hφ, this, ← delta_mul_haarDensity, CompactlySupportedDistribution.mul_apply, delta_apply,
      Function.comp_apply, Subgroup.subtype_apply]
  rw [← hφ, lie_def, isContinuousGFinite_leftTranslation.dual_derivedAction_tmul_apply, one_mul, hF,
    CompactlySupportedDistribution.mul_apply, ofLieAlgebra_apply,
    MonoidHom.groupLieAlgebraMap_apply]
  exact (mvfderiv_comp_apply_of_eq 1 (F.contMDiff.mdifferentiable (by simp) 1)
    (hK.mdifferentiable (by simp) 1) (map_one K.subtype) X).symm

/-- **The enveloping algebra of the Lie algebra of `K` acts on densities through `U(𝔤_ℂ)`**:
`ι u * (a · dk) = (u · a) · dk`. -/
theorem ofEnvelopingAlgebra_map_mul_haarDensity
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra J K)) (a : CompactHeckeAlgebra ℂ K) :
    ofEnvelopingAlgebra (UniversalEnvelopingAlgebra.map ℂ
        ((complexLieSubtype I J K).liftBaseChange ℂ) u) * haarDensity I K (toContinuousMap ℂ K a) =
      haarDensity I K (toContinuousMap ℂ K (u • a)) := by
  induction u using UniversalEnvelopingAlgebra.induction_ι generalizing a with
  | ι y =>
    rw [UniversalEnvelopingAlgebra.map_ι, ι_smul]
    induction y with
    | tmul c X =>
      have hc : c ⊗ₜ[ℝ] X = c • ((1 : ℂ) ⊗ₜ[ℝ] X) := by simp [TensorProduct.smul_tmul']
      have h := ofLieAlgebra_groupLieAlgebraMap_mul_haarDensity (I := I) X a
      simp only [lie_def] at h
      simp only [hc, map_smul, LieHom.liftBaseChange_tmul, one_smul, complexLieSubtype_apply,
        ofEnvelopingAlgebra_ι_tmul, smul_mul_assoc, h, lie_def, LinearMap.smul_apply]
    | add x y hx hy => simp only [map_add, add_mul, hx, hy, lie_def, LinearMap.add_apply]
  | algebraMap c =>
    rw [AlgHom.commutes, AlgHom.commutes, ← Algebra.smul_def, algebraMap_smul, map_smul, map_smul]
  | add u v hu hv => simp only [map_add, add_mul, hu, hv, add_smul]
  | mul u v hu hv => rw [map_mul, map_mul, mul_assoc, hv, hu, mul_smul]

/-! ### The comparison map -/

namespace archimedeanHeckeAlgebra

/-- The distributions as a left module over the enveloping algebra of the Lie algebra of `G`. -/
@[instance_reducible]
private def envelopingModule : Module (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (CompactlySupportedDistribution I G) :=
  Module.compHom _ (ofEnvelopingAlgebra (I := I) (G := G)).toRingHom

attribute [local instance] envelopingModule

private instance : IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (CompactlySupportedDistribution I G) :=
  (ofEnvelopingAlgebra (I := I) (G := G)).isScalarTower_compHom
    (M := CompactlySupportedDistribution I G)

omit [IsTopologicalGroup G] in
private theorem enveloping_smul_def
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (T : CompactlySupportedDistribution I G) : u • T = ofEnvelopingAlgebra u * T :=
  MulAction.compHom_smul_def ..

variable (I J K) in
/-- The comparison map, with values in all compactly supported distributions. -/
private def toDistribution :
    HeckeTensor ℂ (complexLieSubtype I J K) →ₗ[ℂ] CompactlySupportedDistribution I G :=
  (BalancedExtension.lift
    { toFun a := haarDensity I K (toContinuousMap ℂ K a)
      map_add' _ _ := by simp only [map_add]
      map_smul' u a := by
        rw [← ofEnvelopingAlgebra_map_mul_haarDensity, enveloping_smul_def, RingHom.coe_coe]
        }).restrictScalars ℂ

private theorem toDistribution_tmul
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) (a : CompactHeckeAlgebra ℂ K) :
    toDistribution I J K (.tmul _ u a) =
      ofEnvelopingAlgebra u * haarDensity I K (toContinuousMap ℂ K a) := by
  rw [toDistribution, LinearMap.restrictScalars_apply, BalancedExtension.lift_tmul,
    enveloping_smul_def, LinearMap.coe_mk, AddHom.coe_mk]

variable (I J K) in
/-- **The comparison map** `U(𝔤_ℂ) ⊗_{U(𝔨_ℂ)} R(K) → H(𝔤, K)`, which sends `u ⊗ a` to the
convolution `u * (a · dk)`. It is well defined because `ι X * (a · dk) = (X · a) · dk` for `X` in
the Lie algebra of `K`. -/
def ofHeckeTensor : HeckeTensor ℂ (complexLieSubtype I J K) →ₗ[ℂ] archimedeanHeckeAlgebra I K :=
  (toDistribution I J K).codRestrict (archimedeanHeckeAlgebra I K).toSubmodule fun t ↦ by
    induction t using BalancedExtension.induction_on with
    | tmul u a =>
      rw [toDistribution_tmul]
      exact ofEnvelopingAlgebra_mul_mem_archimedeanHeckeAlgebra u
        (haarDensity_mem_archimedeanHeckeAlgebra a.toContinuousMap_mem)
    | add s t hs ht => rw [map_add]; exact add_mem hs ht

/-- The value of the comparison map on `u ⊗ a` is the convolution `u * (a · dk)`. -/
@[simp]
theorem coe_ofHeckeTensor_tmul (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (a : CompactHeckeAlgebra ℂ K) :
    (ofHeckeTensor I J K (.tmul _ u a) : CompactlySupportedDistribution I G) =
      ofEnvelopingAlgebra u * haarDensity I K (toContinuousMap ℂ K a) := by
  rw [ofHeckeTensor, LinearMap.codRestrict_apply, toDistribution_tmul]

/-- The comparison map is linear over the enveloping algebra of the Lie algebra of `G`. -/
@[simp]
theorem coe_ofHeckeTensor_smul (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (t : HeckeTensor ℂ (complexLieSubtype I J K)) :
    (ofHeckeTensor I J K (u • t) : CompactlySupportedDistribution I G) =
      ofEnvelopingAlgebra u * ofHeckeTensor I J K t := by
  induction t using BalancedExtension.induction_on with
  | tmul v a => simp [mul_assoc]
  | add s t hs ht => simp only [smul_add, map_add, NonUnitalSubalgebra.coe_add, hs, ht, mul_add]

/-- The comparison map is equivariant for the action of the Lie algebra of `G` by left
multiplication. -/
@[simp]
theorem coe_ofHeckeTensor_lie (x : ℂ ⊗[ℝ] GroupLieAlgebra I G)
    (t : HeckeTensor ℂ (complexLieSubtype I J K)) :
    (ofHeckeTensor I J K ⁅x, t⁆ : CompactlySupportedDistribution I G) =
      ofEnvelopingAlgebra (UniversalEnvelopingAlgebra.ι ℂ x) * ofHeckeTensor I J K t := by
  rw [← BalancedExtension.LieAction.ι_smul (R := ℂ), coe_ofHeckeTensor_smul]

/-- **The comparison map is equivariant for `K`**: `δ_k * (u ⊗ a)` is `Ad(k) u ⊗ k · a`, where `k`
acts on `a` by left translation. -/
theorem delta_mul_coe_ofHeckeTensor_tmul (k : K)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) (a : CompactHeckeAlgebra ℂ K) :
    delta (I := I) (k : G) *
        (ofHeckeTensor I J K (.tmul _ u a) : CompactlySupportedDistribution I G) =
      ofHeckeTensor I J K (.tmul _ (UniversalEnvelopingAlgebra.map ℂ
        (Representation.toLieHom ((Lie.complexAd I G).comp K.subtype) k) u)
        (leftTranslation ℂ K k a)) := by
  have hAd : Representation.toLieHom ((Lie.complexAd I G).comp K.subtype) k =
      (Lie.tangentAd (I := I) (k : G)).toLieHom.baseChange ℂ := by
    rw [← Lie.toLieHom_complexAd]
    ext x
    simp only [Representation.toLieHom_apply, MonoidHom.comp_apply, Subgroup.subtype_apply]
  rw [coe_ofHeckeTensor_tmul (J := J), coe_ofHeckeTensor_tmul (J := J), ← mul_assoc,
    delta_mul_ofEnvelopingAlgebra, mul_assoc, delta_mul_haarDensity, hAd]
  congr 2
  ext x
  simp

/-- The comparison map is equivariant for right multiplication by the Hecke algebra of `K`. -/
@[simp]
theorem ofHeckeTensor_mulRight (b : CompactHeckeAlgebra ℂ K)
    (t : HeckeTensor ℂ (complexLieSubtype I J K)) :
    ofHeckeTensor I J K (HeckeTensor.mulRight b t) = ofHeckeTensor I J K t * ofCompact I K b := by
  induction t using BalancedExtension.induction_on with
  | tmul v a =>
    refine Subtype.ext ?_
    simp [mul_assoc, haarDensity_mul_haarDensity]
  | add s t hs ht => simp only [map_add, hs, ht, add_mul]

variable (J) in
/-- The comparison map is induced by the map `TauCeti.archimedeanHeckeAlgebra.ofTensor` on the
tensor product over `ℂ`. -/
theorem ofHeckeTensor_tmul_eq_ofTensor
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) (a : CompactHeckeAlgebra ℂ K) :
    ofHeckeTensor I J K (.tmul _ u a) =
      ofTensor I K (u ⊗ₜ ⟨toContinuousMap ℂ K a, a.toContinuousMap_mem⟩) :=
  Subtype.ext <| by simp

variable (I J K) in
/-- The balanced tensor product and the tensor product over `ℂ` have the same image in
`H(𝔤, K)`. -/
theorem range_ofHeckeTensor :
    LinearMap.range (ofHeckeTensor I J K) = LinearMap.range (ofTensor I K) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨t, rfl⟩
    induction t using BalancedExtension.induction_on with
    | tmul u a => exact ⟨_, (ofHeckeTensor_tmul_eq_ofTensor J u a).symm⟩
    | add s t hs ht => rw [map_add]; exact add_mem hs ht
  · rintro _ ⟨t, rfl⟩
    induction t with
    | tmul u a => exact ⟨.tmul _ u (.toConv a), by simp [ofHeckeTensor_tmul_eq_ofTensor]⟩
    | add s t hs ht => rw [map_add]; exact add_mem hs ht

/-! ### Injectivity -/

variable (I J K) in
/-- **The comparison map is injective**: the only relations between the distributions `u * (a · dk)`
in the Hecke algebra `H(𝔤, K)` are the balancing relations over `U(𝔨_ℂ)`. -/
theorem ofHeckeTensor_injective : Function.Injective (ofHeckeTensor I J K) := by
  refine (injective_iff_map_eq_zero (ofHeckeTensor I J K)).2 fun t ht ↦ ?_
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  -- Choose a basis `X` of a complement `A` of the Lie algebra of `K`.
  obtain ⟨A, hA⟩ := (LinearMap.range (K.subtype.groupLieAlgebraMap J I).toLinearMap).exists_isCompl
  let b := finBasis ℝ A
  let X : Fin (finrank ℝ A) → GroupLieAlgebra I G := A.subtype ∘ b
  have hspan : Submodule.span ℝ (Set.range X) = A := by
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  have hli : LinearIndependent ℝ X := b.linearIndependent.map' A.subtype A.ker_subtype
  -- The elements `1 ⊗ X i` span `𝔤_ℂ` together with the image of `𝔨_ℂ`.
  have hspan' : Submodule.span ℂ (Set.range fun i ↦ (1 : ℂ) ⊗ₜ[ℝ] X i) ⊔
      LinearMap.range ((complexLieSubtype I J K).liftBaseChange ℂ :
        ℂ ⊗[ℝ] GroupLieAlgebra J K →ₗ[ℂ] ℂ ⊗[ℝ] GroupLieAlgebra I G) = ⊤ := by
    have h := congr(Submodule.baseChange ℂ $(hA.symm.sup_eq_top))
    rwa [← hspan, Submodule.baseChange_sup, Submodule.baseChange_span, ← Set.range_comp,
      Submodule.baseChange_top, ← LinearMap.range_baseChange,
      ← coe_liftBaseChange_complexLieSubtype] at h
  obtain ⟨w, rfl⟩ := BalancedExtension.exists_sum_tmul_pbwMonomial_eq _ hspan' t
  -- No nontrivial combination of the basis lies in the Lie algebra of `K`.
  have hX (r : Fin (finrank ℝ A) → ℝ)
      (hr : ∀ t : ℝ, mulInvariantExp (I := I) (t • ∑ i, r i • X i) ∈ K) : r = 0 := by
    have hrA : ∑ i, r i • X i ∈ A :=
      sum_mem fun i _ ↦ A.smul_mem _ (hspan.le (Submodule.subset_span (Set.mem_range_self i)))
    exact funext (Fintype.linearIndependent_iff.1 hli r (Submodule.disjoint_def.1 hA.disjoint _
      ((Lie.mem_range_groupLieAlgebraMap_subtype_iff (I := J)).2 hr) hrA))
  have hw := eq_zero_of_sum_list_prod_mul_haarDensity_eq_zero (K := K) hX
    (l := fun α ↦ α.toMultiset.sort (· ≤ ·)) (fun α ↦ Multiset.sort_eq _ _)
    (a := w.mapRange (toContinuousMap ℂ K) (map_zero _)) ?_
  · have : w = 0 := Finsupp.mapRange_injective _ (map_zero _) toContinuousMap_injective
      (hw.trans Finsupp.mapRange_zero.symm)
    simp [this]
  · rw [Finsupp.sum_mapRange_index (by simp)]
    simpa [Finsupp.sum, ofEnvelopingAlgebra_pbwMonomial] using congr(($ht).val)

variable (I J K) in
/-- **The archimedean Hecke algebra is a balanced tensor product**: the isomorphism
`U(𝔤_ℂ) ⊗_{U(𝔨_ℂ)} R(K) ≃ H(𝔤, K)`, `u ⊗ a ↦ u * (a · dk)`. It is an isomorphism of vector spaces.
The convolution product of `H(𝔤, K)` is not the product of the tensor product of the two
algebras: densities on `K` commute with `U(𝔤_ℂ)` only up to the adjoint action of `K`. -/
def tensorEquiv [I.Boundaryless] :
    HeckeTensor ℂ (complexLieSubtype I J K) ≃ₗ[ℂ] archimedeanHeckeAlgebra I K :=
  LinearEquiv.ofBijective (ofHeckeTensor I J K) ⟨ofHeckeTensor_injective I J K, by
    rw [← LinearMap.range_eq_top, range_ofHeckeTensor, LinearMap.range_eq_top]
    exact ofTensor_surjective I K⟩

@[simp]
theorem tensorEquiv_apply [I.Boundaryless] (t : HeckeTensor ℂ (complexLieSubtype I J K)) :
    tensorEquiv I J K t = ofHeckeTensor I J K t :=
  (rfl)

@[simp]
theorem ofHeckeTensor_tensorEquiv_symm [I.Boundaryless] (T : archimedeanHeckeAlgebra I K) :
    ofHeckeTensor I J K ((tensorEquiv I J K).symm T) = T :=
  (tensorEquiv I J K).apply_symm_apply T

@[simp]
theorem tensorEquiv_symm_ofHeckeTensor [I.Boundaryless]
    (t : HeckeTensor ℂ (complexLieSubtype I J K)) :
    (tensorEquiv I J K).symm (ofHeckeTensor I J K t) = t :=
  (tensorEquiv I J K).symm_apply_apply t

/-- The density `a · dk` corresponds to `1 ⊗ a`. -/
@[simp]
theorem tensorEquiv_symm_ofCompact [I.Boundaryless] (a : CompactHeckeAlgebra ℂ K) :
    (tensorEquiv I J K).symm (ofCompact I K a) = .tmul _ 1 a :=
  (LinearEquiv.symm_apply_eq _).2 <| Subtype.ext <| by simp

/-! ### Compatibility with the actions on modules -/

variable {M : Type*} [AddCommGroup M] [Module (Unitization ℂ (archimedeanHeckeAlgebra I K)) M]
  [Module ℂ M] [IsScalarTower ℂ (Unitization ℂ (archimedeanHeckeAlgebra I K)) M]

/-- **The two actions agree**: `U(𝔤_ℂ) ⊗_{U(𝔨_ℂ)} R(K)` acts on the `(𝔤, K)`-module of a
nondegenerate `H(𝔤, K)`-module through the comparison map. -/
@[simp]
theorem heckeTensorAction_gkModule (hM : IsNondegenerate ℂ (archimedeanHeckeAlgebra I K) M)
    (t : HeckeTensor ℂ (complexLieSubtype I J K)) (v : GKCarrier hM) :
    (isCompatible_gkModule_complexLieSubtype hM J).heckeTensorAction t v =
      ((ofHeckeTensor I J K t : archimedeanHeckeAlgebra I K) :
        Unitization ℂ (archimedeanHeckeAlgebra I K)) • v := by
  induction t using BalancedExtension.induction_on with
  | tmul u a =>
    rw [GKModule.IsCompatible.heckeTensorAction_tmul, heckeAction_gkModule, representation_smul]
    congr 2
    refine Subtype.ext (Eq.trans ?_ (coe_ofHeckeTensor_tmul (J := J) u a).symm)
    rw [← coe_ofCompact]
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht, Unitization.inr_add, add_smul]

end archimedeanHeckeAlgebra

end TauCeti
