/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Precomp

/-!
# Continuous bilinear maps and their underlying bilinear maps, and maps on finite products

`ContinuousLinearMap.toLinearMap₁₂` sends a continuous bilinear map `L : E →L F →L G` to the
underlying bilinear map `E →ₗ F →ₗ G`. This file records how it commutes with the topology-level
operations on continuous bilinear maps, so that algebraic results stated for bilinear maps (such
as the metric trace `LinearMap.BilinMap.metricTrace`) apply to converted continuous maps without
reproving the conversion pointwise:

* `ContinuousLinearMap.toLinearMap₁₂_comp`: precomposition in the first argument,
  `(L.comp g).toLinearMap₁₂ = L.toLinearMap₁₂.comp g`;
* `ContinuousLinearMap.toLinearMap₁₂_smulRight`: rank-one maps, `(f.smulRight A).toLinearMap₁₂ =
  (f : E →ₗ 𝕜).smulRight (A : F →ₛₗ G)`, also for a semilinear `A`.

The corresponding lemmas for the normed-space operations `flip` and `bilinearComp` live in
`TauCeti.Analysis.Normed.Operator.Bilinear`.

Conversely to `ContinuousLinearMap.toLinearMap₁₂`, a jointly continuous bilinear map can be bundled
as a continuous one:

* `LinearMap.mkContinuousOfUncurry`: a bilinear map `E₁ →ₗ E₂ →ₗ F` that is jointly continuous, as
  an element of `E₁ →L E₂ →L F`.

The file also records the finite-product analogue of `ContinuousLinearMap.coprodEquivL`:

* `ContinuousLinearMap.piDomainEquivL`: continuous linear maps on a finite product are families
  of continuous linear maps on the factors.

Finally, a continuous family of continuous linear maps restricts to a continuous family of maps
between submodules:

* `Continuous.clm_restrict`: if `f a` maps `p` into `q` for every `a`, then `a ↦ (f a).restrict _`
  is continuous when `f` is.
-/

public section

namespace LinearMap

variable {𝕜 E₁ E₂ F : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E₁] [Module 𝕜 E₁]
  [TopologicalSpace E₁] [IsTopologicalAddGroup E₁] [ContinuousConstSMul 𝕜 E₁] [AddCommGroup E₂]
  [Module 𝕜 E₂] [TopologicalSpace E₂] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜 F]

/-- A jointly continuous bilinear map, as a continuous linear map into the continuous linear maps
with the topology of uniform convergence on bounded sets. -/
def mkContinuousOfUncurry (B : E₁ →ₗ[𝕜] E₂ →ₗ[𝕜] F)
    (hB : Continuous fun z : E₁ × E₂ ↦ B z.1 z.2) : E₁ →L[𝕜] E₂ →L[𝕜] F :=
  let L : E₁ →ₗ[𝕜] E₂ →L[𝕜] F :=
    { toFun x := ⟨B x, hB.comp (Continuous.prodMk_right x)⟩
      map_add' x y := ContinuousLinearMap.ext fun z ↦ by simp
      map_smul' c x := ContinuousLinearMap.ext fun z ↦ by simp }
  ⟨L, ContinuousLinearMap.continuous_of_continuous_uncurry L hB⟩

@[simp]
theorem mkContinuousOfUncurry_apply (B : E₁ →ₗ[𝕜] E₂ →ₗ[𝕜] F)
    (hB : Continuous fun z : E₁ × E₂ ↦ B z.1 z.2) (x : E₁) (y : E₂) :
    B.mkContinuousOfUncurry hB x y = B x y := (rfl)

end LinearMap

namespace ContinuousLinearMap

section Comp

variable {R₀ R₁ 𝕜₂ 𝕜₃ : Type*} [Semiring R₀] [Semiring R₁] [NormedField 𝕜₂] [NormedField 𝕜₃]
  {D E F G : Type*} [AddCommMonoid D] [Module R₀ D] [TopologicalSpace D]
  [AddCommMonoid E] [Module R₁ E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜₂ F] [TopologicalSpace F]
  [AddCommGroup G] [Module 𝕜₃ G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousConstSMul 𝕜₃ G]
  {σ₀₁ : R₀ →+* R₁} {σ₁₃ : R₁ →+* 𝕜₃} {σ₀₃ : R₀ →+* 𝕜₃} [RingHomCompTriple σ₀₁ σ₁₃ σ₀₃]
  {σ₂₃ : 𝕜₂ →+* 𝕜₃}

/-- Forgetting continuity commutes with precomposition in the first argument. -/
@[simp]
theorem toLinearMap₁₂_comp (L : E →SL[σ₁₃] F →SL[σ₂₃] G) (g : D →SL[σ₀₁] E) :
    toLinearMap₁₂ (L.comp g) = (toLinearMap₁₂ L).comp (g : D →ₛₗ[σ₀₁] E) :=
  LinearMap.ext₂ fun _ _ ↦ by
    simp only [toLinearMap₁₂_apply_apply_apply, LinearMap.comp_apply, coe_comp, Function.comp_apply,
      coe_coe]

end Comp

section SMulRight

variable {𝕜 𝕜₂ : Type*} [NormedField 𝕜] [NormedField 𝕜₂] {σ : 𝕜₂ →+* 𝕜} [RingHomSurjective σ]
  [RingHomIsometric σ]
  {E F G : Type*} [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜₂ F] [TopologicalSpace F]
  [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousSMul 𝕜 G]

/-- Forgetting continuity sends the rank-one map `(v, w) ↦ f v • A w` to the rank-one bilinear map
of the underlying maps. The second slot may be semilinear, as for the conjugate-linear slot of a
sesquilinear map. -/
@[simp]
theorem toLinearMap₁₂_smulRight (f : E →L[𝕜] 𝕜) (A : F →SL[σ] G) :
    toLinearMap₁₂ (f.smulRight A) = (f : E →ₗ[𝕜] 𝕜).smulRight (A : F →ₛₗ[σ] G) :=
  LinearMap.ext₂ fun _ _ ↦ by
    simp only [toLinearMap₁₂_apply_apply_apply, LinearMap.smulRight_apply, smulRight_apply,
      LinearMap.smul_apply, smul_apply, coe_coe]

end SMulRight

section Pi

variable {S 𝕜 ι : Type*} [Semiring S] [NormedField 𝕜] [Fintype ι] [DecidableEq ι]
  {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]
  {G : Type*} [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousConstSMul 𝕜 G] [Module S G] [SMulCommClass 𝕜 S G] [ContinuousConstSMul S G]

variable (S 𝕜 E G) in
/-- Continuous linear maps on a finite product of topological modules correspond to families of
continuous linear maps on the factors: a map corresponds to the family of its restrictions to the
factors. This is the inverse direction of the finite-product analogue of
`ContinuousLinearMap.coprodEquivL`, and like it the equivalence is linear over any ring `S` of
scalars on `G` commuting with `𝕜`. -/
noncomputable def piDomainEquivL : ((∀ i, E i) →L[𝕜] G) ≃L[S] ∀ i, E i →L[𝕜] G where
  toFun f i := f.comp (.single 𝕜 E i)
  invFun := ⇑(∑ i, (ContinuousLinearMap.precomp G (.proj i)).comp (.proj i) :
    (∀ i, E i →L[𝕜] G) →L[𝕜] (∀ i, E i) →L[𝕜] G)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    ext x
    simpa using ContinuousLinearMap.sum_comp_single (L := f) (v := x)
  right_inv g := by
    ext i x
    simpa using LinearMap.lsum_piSingle 𝕜 E 𝕜 (fun j ↦ (g j : E j →ₗ[𝕜] G)) i x
  continuous_toFun := (ContinuousLinearMap.pi fun i ↦ .precomp G (.single 𝕜 E i)).continuous
  continuous_invFun := ContinuousLinearMap.continuous _

/-- The `i`-th component of a map on a product is its restriction to the `i`-th factor. -/
@[simp]
theorem piDomainEquivL_apply (f : (∀ i, E i) →L[𝕜] G) (i : ι) (x : E i) :
    piDomainEquivL S 𝕜 E G f i x = f (Pi.single i x) :=
  (rfl)

/-- A family of maps acts on a product by the sum of the coordinate values. -/
@[simp]
theorem piDomainEquivL_symm_apply (g : ∀ i, E i →L[𝕜] G) (x : ∀ i, E i) :
    (piDomainEquivL S 𝕜 E G).symm g x = ∑ i, g i (x i) := by
  obtain ⟨f, rfl⟩ := (piDomainEquivL S 𝕜 E G).surjective g
  simpa using (ContinuousLinearMap.sum_comp_single (L := f) (v := x)).symm

end Pi

end ContinuousLinearMap

/-- A continuous family of continuous (semi)linear maps, each of which maps the submodule `p` into
the submodule `q`, restricts to a continuous family of maps from `p` to `q`. -/
theorem Continuous.clm_restrict {α 𝕜 𝕜₂ E F : Type*} [TopologicalSpace α] [NormedField 𝕜]
    [NormedField 𝕜₂] {σ : 𝕜 →+* 𝕜₂} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜₂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    {f : α → E →SL[σ] F} (hf : Continuous f) {p : Submodule 𝕜 E} {q : Submodule 𝕜₂ F}
    (h : ∀ a, ∀ x ∈ p, f a x ∈ q) : Continuous fun a ↦ (f a).restrict (h a) := by
  refine (ContinuousLinearMap.isInducing_postcomp q.subtypeL .subtypeVal).continuous_iff.2 ?_
  simp only [Function.comp_def, ContinuousLinearMap.subtypeL_comp_restrict,
    ContinuousLinearMap.domRestrict]
  exact (ContinuousLinearMap.continuous_precomp p.subtypeL).comp hf
