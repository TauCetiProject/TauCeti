/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeAlgebra.Archimedean.TensorComparison
import TauCeti.RepresentationTheory.GKModule.InfinitesimalCharacter
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The archimedean Hecke algebra acts on compatible `(𝔤, K)`-modules

Let `K` be a compact subgroup of a real Lie group `G` with Lie algebra `𝔤`, and let `V` be a
`(𝔤, K)`-module which is compatible with the differential of `K → G`. The Hecke algebra `H(𝔤, K)`
of distributions on `G` acts on `V` by `(u * (a · dk)) v = u (a v)`, for `u` in the enveloping
algebra of `𝔤_ℂ` and `a` in the Hecke algebra `R(K)` of `K`. This is well defined because
`H(𝔤, K)` is the balanced tensor product `U(𝔤_ℂ) ⊗_{U(𝔨_ℂ)} R(K)`
(`TauCeti.archimedeanHeckeAlgebra.tensorEquiv`).

The action is multiplicative for the convolution of distributions. Indeed, for a vector `v` the map
`T ↦ T v` from `H(𝔤, K)` to `V` commutes with `𝔤` and `K`, so it is a morphism of
`(𝔤, K)`-modules. The Hecke algebra `H(𝔤, K)` acts on itself by left multiplication, and the action
is natural in the module, so `(S * T) v = S (T v)`.

The results on `H(𝔤, K)`-modules which follow from this, and the equivalence with the category of
compatible `(𝔤, K)`-modules, are in
`TauCeti.RepresentationTheory.HeckeAlgebra.Archimedean.Equivalence`.

## Main definitions

* `TauCeti.GKModule.IsCompatible.heckeAlgebraAction`: the action of `H(𝔤, K)` on a compatible
  `(𝔤, K)`-module, as a homomorphism of non-unital algebras.

## Main results

* `TauCeti.GKModule.IsCompatible.heckeAlgebraAction_ofHeckeTensor`: `(u * (a · dk)) v = u (a v)`.
* `TauCeti.GKModule.IsCompatible.map_heckeAlgebraAction`: naturality in the module.
* `TauCeti.GKModule.IsCompatible.exists_heckeAlgebraAction_eq_self`: every vector is fixed by some
  element of `H(𝔤, K)`.

## References

* D. Flath, *Decomposition of representations into tensor products*, Proc. Sympos. Pure Math. 33,
  Part 1 (1979), 179–183, §3.
* A. W. Knapp and D. A. Vogan, *Cohomological Induction and Unitary Representations*, Princeton
  University Press (1995), Chapter I.
-/

public section

noncomputable section

open Manifold
open scoped ContDiff Manifold TensorProduct TauCeti.ManifoldWeakWhitney
  TauCeti.BalancedExtension.LieAction

namespace TauCeti

open CompactlySupportedDistribution archimedeanHeckeAlgebra

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {K : Subgroup G} [ChartedSpace H' K] [LieGroup J ∞ K]
  [IsTopologicalGroup G] [SigmaCompactSpace G] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

namespace GKModule.IsCompatible

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I G) V]
  [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) V]
  [AddCommGroup W] [Module ℂ W] [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I G) W]
  [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) W]
  {M : GKModule ((Lie.complexAd I G).comp K.subtype) V}
  {N : GKModule ((Lie.complexAd I G).comp K.subtype) W}

/-! ### The action -/

/-- The action of `H(𝔤, K)` on a compatible module, as a linear map. -/
private def linearAction
    (hM : M.IsCompatible (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _)) :
    archimedeanHeckeAlgebra I K →ₗ[ℂ] Module.End ℂ V :=
  hM.heckeTensorAction ∘ₗ (tensorEquiv I J K).symm.toLinearMap

private theorem linearAction_ofHeckeTensor
    (hM : M.IsCompatible (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _))
    (t : HeckeTensor ℂ (complexLieSubtype I J K)) :
    hM.linearAction (ofHeckeTensor I J K t) = hM.heckeTensorAction t :=
  congrArg hM.heckeTensorAction (tensorEquiv_symm_ofHeckeTensor t)

/-- The action intertwines left multiplication by `U(𝔤_ℂ)` with the action of `U(𝔤_ℂ)`. -/
private theorem linearAction_ofEnvelopingAlgebra_mul
    (hM : M.IsCompatible (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _))
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (T : archimedeanHeckeAlgebra I K) (v : V) :
    hM.linearAction ⟨ofEnvelopingAlgebra u * (T : CompactlySupportedDistribution I G),
        ofEnvelopingAlgebra_mul_mem_archimedeanHeckeAlgebra u T.property⟩ v =
      UniversalEnvelopingAlgebra.representation ℂ _ V u (hM.linearAction T v) := by
  obtain ⟨t, rfl⟩ := (tensorEquiv I J K).surjective T
  rw [tensorEquiv_apply, linearAction_ofHeckeTensor, ← heckeTensorAction_smul,
    ← linearAction_ofHeckeTensor]
  congr 2
  exact Subtype.ext (coe_ofHeckeTensor_smul u t).symm

/-- The action intertwines left multiplication by point masses with the action of `K`. -/
private theorem linearAction_delta_mul
    (hM : M.IsCompatible (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _)) (k : K)
    (T : archimedeanHeckeAlgebra I K) (v : V) :
    hM.linearAction ⟨delta (I := I) (k : G) * (T : CompactlySupportedDistribution I G),
        delta_mul_mem_archimedeanHeckeAlgebra k.property T.property⟩ v =
      M.ρ k (hM.linearAction T v) := by
  obtain ⟨t, rfl⟩ := (tensorEquiv I J K).surjective T
  rw [tensorEquiv_apply, linearAction_ofHeckeTensor]
  induction t using BalancedExtension.induction_on with
  | tmul u a =>
    have h : (⟨delta (I := I) (k : G) *
          (ofHeckeTensor I J K (.tmul _ u a) : CompactlySupportedDistribution I G),
        delta_mul_mem_archimedeanHeckeAlgebra k.property (SetLike.coe_mem _)⟩ :
          archimedeanHeckeAlgebra I K) = ofHeckeTensor I J K (.tmul _
        (UniversalEnvelopingAlgebra.map ℂ
          (Representation.toLieHom ((Lie.complexAd I G).comp K.subtype) k) u)
        (CompactHeckeAlgebra.leftTranslation ℂ K k a)) :=
      Subtype.ext (delta_mul_coe_ofHeckeTensor_tmul k u a)
    rw [h, linearAction_ofHeckeTensor, heckeTensorAction_tmul, heckeTensorAction_tmul,
      M.map_representation, hM.isContinuousGFinite.heckeAction_leftTranslation]
  | add s t hs ht =>
    have h : (⟨delta (I := I) (k : G) *
          (ofHeckeTensor I J K (s + t) : CompactlySupportedDistribution I G),
        delta_mul_mem_archimedeanHeckeAlgebra k.property (SetLike.coe_mem _)⟩ :
          archimedeanHeckeAlgebra I K) =
        ⟨delta (I := I) (k : G) * (ofHeckeTensor I J K s : CompactlySupportedDistribution I G),
          delta_mul_mem_archimedeanHeckeAlgebra k.property (SetLike.coe_mem _)⟩ +
        ⟨delta (I := I) (k : G) * (ofHeckeTensor I J K t : CompactlySupportedDistribution I G),
          delta_mul_mem_archimedeanHeckeAlgebra k.property (SetLike.coe_mem _)⟩ :=
      Subtype.ext (by
        have h := congrArg Subtype.val (map_add (ofHeckeTensor I J K) s t)
        exact (congrArg (delta (I := I) (k : G) * ·) h).trans (mul_add _ _ _))
    have h' : hM.heckeTensorAction (s + t) v =
        hM.heckeTensorAction s v + hM.heckeTensorAction t v :=
      LinearMap.congr_fun (hM.heckeTensorAction.map_add s t) v
    rw [h, hM.linearAction.map_add, LinearMap.add_apply, hs, ht]
    exact ((M.ρ k).map_add _ _).symm.trans (congrArg (M.ρ k) h'.symm)

/-! To see that the action is multiplicative, let `R` be a nondegenerate `H(𝔤, K)`-module with a map
`f` to `H(𝔤, K)` which commutes with left multiplication. Then `r ↦ f(r) v` is a morphism of
`(𝔤, K)`-modules from `R` to `V`. At the end `R` is the Hecke algebra itself. -/

section Orbit

variable {R : Type*} [AddCommGroup R] [Module (Unitization ℂ (archimedeanHeckeAlgebra I K)) R]
  [Module ℂ R] [IsScalarTower ℂ (Unitization ℂ (archimedeanHeckeAlgebra I K)) R]
  {hR : IsNondegenerate ℂ (archimedeanHeckeAlgebra I K) R}
  {f : GKCarrier hR →ₗ[ℂ] archimedeanHeckeAlgebra I K}

omit [I.Boundaryless] [IsTopologicalGroup G] [MeasurableSpace K] [BorelSpace K] in
private theorem map_representation_eq
    (hf : ∀ (T : archimedeanHeckeAlgebra I K) (r : GKCarrier hR),
      f ((T : Unitization ℂ (archimedeanHeckeAlgebra I K)) • r) = T * f r)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) (r : GKCarrier hR) :
    f (UniversalEnvelopingAlgebra.representation ℂ _ _ u r) =
      ⟨ofEnvelopingAlgebra u * (f r : CompactlySupportedDistribution I G),
        ofEnvelopingAlgebra_mul_mem_archimedeanHeckeAlgebra u (f r).property⟩ := by
  obtain ⟨S, -, hS⟩ := isNondegenerate_iff.1 (isNondegenerate_gkCarrier hR) r
  refine Subtype.ext ?_
  rw [← hS, representation_smul, hf, hf, NonUnitalSubalgebra.coe_mul]
  dsimp only
  rw [NonUnitalSubalgebra.coe_mul, mul_assoc]

omit [I.Boundaryless] [IsTopologicalGroup G] [MeasurableSpace K] [BorelSpace K] in
private theorem map_gkModule_ρ_eq
    (hf : ∀ (T : archimedeanHeckeAlgebra I K) (r : GKCarrier hR),
      f ((T : Unitization ℂ (archimedeanHeckeAlgebra I K)) • r) = T * f r)
    (k : K) (r : GKCarrier hR) :
    f ((gkModule hR).ρ k r) =
      ⟨delta (I := I) (k : G) * (f r : CompactlySupportedDistribution I G),
        delta_mul_mem_archimedeanHeckeAlgebra k.property (f r).property⟩ := by
  obtain ⟨S, -, hS⟩ := isNondegenerate_iff.1 (isNondegenerate_gkCarrier hR) r
  refine Subtype.ext ?_
  rw [← hS, gkModule_ρ_apply_smul, hf, hf, NonUnitalSubalgebra.coe_mul]
  dsimp only
  rw [NonUnitalSubalgebra.coe_mul, mul_assoc]

/-- The map `r ↦ f(r) v` to a compatible module, as a morphism of `(𝔤, K)`-modules. -/
private def orbitHom
    (hM : M.IsCompatible (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _))
    (hf : ∀ (T : archimedeanHeckeAlgebra I K) (r : GKCarrier hR),
      f ((T : Unitization ℂ (archimedeanHeckeAlgebra I K)) • r) = T * f r)
    (v : V) : (gkModule hR).Hom M where
  toLinearMap := hM.linearAction.flip v ∘ₗ f
  map_lie' {x r} := by
    have h := hM.linearAction_ofEnvelopingAlgebra_mul (UniversalEnvelopingAlgebra.ι ℂ x) (f r) v
    rw [← map_representation_eq hf, UniversalEnvelopingAlgebra.representation_ι_apply,
      UniversalEnvelopingAlgebra.representation_ι_apply] at h
    exact h
  map_ρ k r := by
    have h := hM.linearAction_delta_mul k (f r) v
    rw [← map_gkModule_ρ_eq hf] at h
    exact h

private theorem linearAction_mul_map
    (hM : M.IsCompatible (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _))
    (hf : ∀ (T : archimedeanHeckeAlgebra I K) (r : GKCarrier hR),
      f ((T : Unitization ℂ (archimedeanHeckeAlgebra I K)) • r) = T * f r)
    (S : archimedeanHeckeAlgebra I K) (r : GKCarrier hR) (v : V) :
    hM.linearAction (S * f r) v = hM.linearAction S (hM.linearAction (f r) v) := by
  have h := map_heckeTensorAction (isCompatible_gkModule_complexLieSubtype hR J) hM
    (hM.orbitHom hf v) ((tensorEquiv I J K).symm S) r
  rw [heckeTensorAction_gkModule, ofHeckeTensor_tensorEquiv_symm] at h
  rw [← hf]
  exact h

end Orbit

omit [I.Boundaryless] [IsTopologicalGroup G] [MeasurableSpace K] [BorelSpace K] in
/-- An element `T` of the unitization `ℂ ⊕ H(𝔤, K)` which lies in its nondegenerate part lies in
`H(𝔤, K)`, so that `S T` is computed in `H(𝔤, K)`. -/
private theorem snd_inr_smul_eq (S : archimedeanHeckeAlgebra I K)
    {x : Unitization ℂ (archimedeanHeckeAlgebra I K)}
    (hx : x ∈ nondegeneratePart ℂ (archimedeanHeckeAlgebra I K)
      (Unitization ℂ (archimedeanHeckeAlgebra I K))) :
    ((S : Unitization ℂ (archimedeanHeckeAlgebra I K)) • x).snd = S * x.snd := by
  rw [← inr_snd_eq_of_mem_nondegeneratePart hx, smul_eq_mul, ← Unitization.inr_mul,
    Unitization.snd_inr, Unitization.snd_inr]

/-- The action is multiplicative: `(S * T) v = S (T v)`. The Hecke algebra is used as a module over
itself, in the form of the nondegenerate part of its unitization. -/
private theorem linearAction_mul
    (hM : M.IsCompatible (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _))
    (S T : archimedeanHeckeAlgebra I K) :
    hM.linearAction (S * T) = hM.linearAction S * hM.linearAction T := by
  let R := nondegeneratePart ℂ (archimedeanHeckeAlgebra I K)
    (Unitization ℂ (archimedeanHeckeAlgebra I K))
  have hR : IsNondegenerate ℂ (archimedeanHeckeAlgebra I K) R := isNondegenerate_nondegeneratePart
  let f : GKCarrier (M := R) hR →ₗ[ℂ] archimedeanHeckeAlgebra I K :=
    { toFun r := (r.val : Unitization ℂ (archimedeanHeckeAlgebra I K)).snd
      map_add' r s := by rw [GKCarrier.val_add]; rfl
      map_smul' c r := by
        rw [← algebraMap_smul (Unitization ℂ (archimedeanHeckeAlgebra I K)) c r,
          GKCarrier.val_smul, algebraMap_smul]
        rfl }
  have hf_apply (r : GKCarrier (M := R) hR) :
      f r = (r.val : Unitization ℂ (archimedeanHeckeAlgebra I K)).snd := rfl
  have hf (T : archimedeanHeckeAlgebra I K) (r : GKCarrier hR) :
      f ((T : Unitization ℂ (archimedeanHeckeAlgebra I K)) • r) = T * f r := by
    rw [hf_apply, hf_apply, GKCarrier.val_smul, Submodule.coe_smul,
      snd_inr_smul_eq T r.val.property]
  obtain ⟨r, rfl⟩ : ∃ r, f r = T := by
    obtain ⟨S, -, hS⟩ := IsIdempotented.exists_isIdempotentElem {T}
    have hT : (T : Unitization ℂ (archimedeanHeckeAlgebra I K)) ∈ R := by
      rw [← (hS T (Finset.mem_singleton_self T)).1, Unitization.inr_mul]
      exact inr_smul_mem_nondegeneratePart S _
    exact ⟨toGKCarrier hR ⟨T, hT⟩, by rw [hf_apply, val_toGKCarrier, Unitization.snd_inr]⟩
  exact LinearMap.ext (hM.linearAction_mul_map hf S r)

/-- **The action of the archimedean Hecke algebra on a compatible `(𝔤, K)`-module**,
`(u * (a · dk)) v = u (a v)`. -/
def heckeAlgebraAction
    (hM : M.IsCompatible (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _)) :
    archimedeanHeckeAlgebra I K →ₙₐ[ℂ] Module.End ℂ V where
  toFun := hM.linearAction
  map_smul' c T := hM.linearAction.map_smul c T
  map_zero' := hM.linearAction.map_zero
  map_add' := hM.linearAction.map_add
  map_mul' := hM.linearAction_mul

/-- **The Hecke algebra acts through the balanced tensor product.** With
`TauCeti.GKModule.IsCompatible.heckeTensorAction_tmul` this says that `u * (a · dk)` acts by
`v ↦ u (a v)`. -/
@[simp]
theorem heckeAlgebraAction_ofHeckeTensor
    (hM : M.IsCompatible (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _))
    (t : HeckeTensor ℂ (complexLieSubtype I J K)) :
    hM.heckeAlgebraAction (ofHeckeTensor I J K t) = hM.heckeTensorAction t :=
  hM.linearAction_ofHeckeTensor t

/-- The density `a · dk` acts by integrating the action of `K` against `a`. -/
@[simp]
theorem heckeAlgebraAction_ofCompact
    (hM : M.IsCompatible (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _))
    (a : CompactHeckeAlgebra ℂ K) :
    hM.heckeAlgebraAction (ofCompact I K a) = hM.isContinuousGFinite.heckeAction a := by
  rw [← ofHeckeTensor_tensorEquiv_symm (J := J) (ofCompact I K a), tensorEquiv_symm_ofCompact,
    heckeAlgebraAction_ofHeckeTensor]
  ext v
  simp

/-- `(u * T) v = u (T v)` for `u` in the enveloping algebra of `𝔤_ℂ`. -/
theorem heckeAlgebraAction_ofEnvelopingAlgebra_mul
    (hM : M.IsCompatible (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _))
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (T : archimedeanHeckeAlgebra I K) (v : V) :
    hM.heckeAlgebraAction ⟨ofEnvelopingAlgebra u * (T : CompactlySupportedDistribution I G),
        ofEnvelopingAlgebra_mul_mem_archimedeanHeckeAlgebra u T.property⟩ v =
      UniversalEnvelopingAlgebra.representation ℂ _ V u (hM.heckeAlgebraAction T v) :=
  hM.linearAction_ofEnvelopingAlgebra_mul u T v

/-- `(δ_k * T) v = k (T v)` for `k` in `K`. -/
theorem heckeAlgebraAction_delta_mul
    (hM : M.IsCompatible (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _)) (k : K)
    (T : archimedeanHeckeAlgebra I K) (v : V) :
    hM.heckeAlgebraAction ⟨delta (I := I) (k : G) * (T : CompactlySupportedDistribution I G),
        delta_mul_mem_archimedeanHeckeAlgebra k.property T.property⟩ v =
      M.ρ k (hM.heckeAlgebraAction T v) :=
  hM.linearAction_delta_mul k T v

/-- **Naturality**: morphisms of compatible `(𝔤, K)`-modules commute with the action. -/
theorem map_heckeAlgebraAction
    (hM : M.IsCompatible (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _))
    (hN : N.IsCompatible (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _)) (φ : M.Hom N)
    (T : archimedeanHeckeAlgebra I K) (v : V) :
    φ (hM.heckeAlgebraAction T v) = hN.heckeAlgebraAction T (φ v) := by
  obtain ⟨t, rfl⟩ := (tensorEquiv I J K).surjective T
  rw [tensorEquiv_apply, hM.heckeAlgebraAction_ofHeckeTensor, hN.heckeAlgebraAction_ofHeckeTensor]
  exact map_heckeTensorAction hM hN φ t v

/-- Every vector of a compatible module is fixed by some element of the Hecke algebra. -/
theorem exists_heckeAlgebraAction_eq_self
    (hM : M.IsCompatible (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _)) (v : V) :
    ∃ T, hM.heckeAlgebraAction T v = v := by
  obtain ⟨S, hS⟩ := hM.exists_heckeTensorAction_eq_self (isIrrepSkeleton_model ℂ K) v
  exact ⟨_, (DFunLike.congr_fun (hM.heckeAlgebraAction_ofHeckeTensor _) v).trans hS⟩

end GKModule.IsCompatible

end TauCeti
