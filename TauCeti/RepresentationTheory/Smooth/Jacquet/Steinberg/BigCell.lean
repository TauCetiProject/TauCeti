/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.TitsSystem
public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Convolution
public import TauCeti.NumberTheory.LocalField.Haar.ParabolicModulus
public import TauCeti.NumberTheory.LocalField.ParabolicQuotient
public import TauCeti.RepresentationTheory.Smooth.CompactSupport
public import TauCeti.RepresentationTheory.Smooth.GeneralizedSteinberg
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.InvariantDistribution
import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Pushforward
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ProjectiveLine
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
import TauCeti.Topology.LocallyConstant.CompactSupport.Puncture

/-!
# The Steinberg representation of `GL₂` on the big cell

Let `F` be a nonarchimedean local field, `B = T N` the upper triangular subgroup of `GL₂(F)`, with
unipotent radical `N` and diagonal torus `T`, and `w` the Weyl element. The Steinberg representation
`St` with coefficients in an `R`-module `M` is the space of locally constant functions on the
projective line `GL₂(F) ⧸ B` modulo the constant functions. The projective line is the one-point
compactification of its big cell `N w B`, so

`f ↦ (n ↦ f(n w B) - f(B))`

is an isomorphism of `St` with the test functions `C_c^∞(N, M)`. It carries the action of `N` to
left translation and that of `t ∈ T` to `φ ↦ φ(t⁻¹ · t)`.

Composing with integration against a Haar measure `μ` on `N` gives a linear form `λ : St → M`,

`λ(f) = ∫_N (f(n w B) - f(B)) dμ(n)`.

If `μ` takes an invertible value on some compact open subgroup of `N`, then `λ` is surjective and
its kernel is the span of the vectors `n v - v` for `n ∈ N`. The torus acts by `λ(t v) =
δ_B(t) λ(v)`, where `δ_B` is the modulus character of `B`. So `λ` computes the Jacquet module of
`St`: it is `M`, on which `T` acts by `δ_B`.

## Main definitions

* `TauCeti.GL2.steinbergBigCellEquiv R F M`: the isomorphism of the restriction of `St` to `N` with
  the representation of `N` on `C_c^∞(N, M)` by left translation.
* `TauCeti.GL2.steinbergIntegral μ`: the linear form `λ`.

## Main results

* `TauCeti.GL2.steinbergBigCellEquiv_apply_of_mem_leviSubgroup`: the action of the torus on
  `C_c^∞(N, M)`.
* `TauCeti.GL2.steinbergIntegral_surjective`, `TauCeti.GL2.ker_steinbergIntegral`: `λ` identifies
  the `N`-coinvariants of `St` with `M`.
* `TauCeti.GL2.steinbergIntegral_apply_of_mem_leviSubgroup`: `λ(t v) = δ_B(t) λ(v)`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §8.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §9.
-/

public section

noncomputable section

open LocallyConstant Matrix Representation ValuativeRel

namespace TauCeti.GL2

variable (R F M : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The upper unitriangular subgroup of `GL₂(F)`. -/
local notation "𝓝" => unitriangularSubgroup (id : Fin 2 → Fin 2) F

/-- The Steinberg representation of `GL₂(F)` with coefficients in `M`, the locally constant
functions on the projective line modulo the constant functions. -/
local notation "𝓢t" => TitsSystem.generalizedSteinberg (glTitsSystem F 1) R M ∅

/-- The space of the Steinberg representation of `GL₂(F)` with coefficients in `M`. -/
local notation "𝓥" =>
  LocallyConstant (GL (Fin 2) F ⧸ TitsSystem.standardParabolic (glTitsSystem F 1) ∅) M ⧸
    TitsSystem.steinbergRelations (glTitsSystem F 1) R M ∅

section Ring

variable [Ring R] [AddCommGroup M] [Module R M]

variable {F} in
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem standardParabolic_empty_eq :
    (glTitsSystem F 1).standardParabolic ∅ = GL2Borel F :=
  Subgroup.ext fun _ ↦ mem_glTitsSystem_one_standardParabolic_empty_iff.trans GL2Borel.mem_iff.symm

variable {R F M} in
omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- The scalar matrices act trivially on the Steinberg representation of `GL₂(F)`. -/
@[simp]
theorem generalizedSteinberg_empty_scalar_apply [IsTopologicalRing F] (z : Fˣ) (v : 𝓥) :
    𝓢t (GeneralLinearGroup.scalar (Fin 2) z) v = v := by
  refine TitsSystem.generalizedSteinberg_apply_of_mem_normalCore (fun g ↦ ?_) v
  rw [Subgroup.mem_center_iff.1 (GeneralLinearGroup.center_eq_range_scalar.ge ⟨z, rfl⟩) g,
    mul_inv_cancel_right, mem_glTitsSystem_one_standardParabolic_empty_iff]
  simp

/-- The parametrization `n ↦ n w B` of the big cell of `GL₂(F) ⧸ B`. -/
private def bigCell (n : 𝓝) : GL (Fin 2) F ⧸ (glTitsSystem F 1).standardParabolic ∅ :=
  ((n * GL2WeylElement F : GL (Fin 2) F) : GL (Fin 2) F ⧸ _)

private theorem isOpenEmbedding_bigCell : Topology.IsOpenEmbedding (bigCell F) := by
  unfold bigCell
  rw [standardParabolic_empty_eq]
  exact GL2Borel.isOpenEmbedding_mk_mul_weyl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem range_bigCell : Set.range (bigCell F) =
    {((1 : GL (Fin 2) F) : GL (Fin 2) F ⧸ (glTitsSystem F 1).standardParabolic ∅)}ᶜ := by
  unfold bigCell
  rw [standardParabolic_empty_eq]
  exact GL2Borel.range_mk_mul_weyl

private instance compactSpace_quotient_standardParabolic_empty :
    CompactSpace (GL (Fin 2) F ⧸ (glTitsSystem F 1).standardParabolic ∅) :=
  Subgroup.compactSpace_quotient_of_le ((glTitsSystem F 1).subgroupB_le_standardParabolic ∅)

private theorem t2Space_quotient_standardParabolic_empty :
    T2Space (GL (Fin 2) F ⧸ (glTitsSystem F 1).standardParabolic ∅) := by
  have : IsClosed ((glTitsSystem F 1).standardParabolic ∅ : Set (GL (Fin 2) F)) := by
    rw [standardParabolic_empty_eq]
    exact isClosed_upperTriangularGroup (Fin 2) F
  infer_instance

/-- The linear map `f ↦ (n ↦ f(n w B) - f(B))` from locally constant functions on the projective
line to test functions on `N`. -/
private def bigCellRestrict :
    LocallyConstant (GL (Fin 2) F ⧸ (glTitsSystem F 1).standardParabolic ∅) M →ₗ[R]
      compactlySupported R 𝓝 M :=
  punctureₗ R M (isOpenEmbedding_bigCell F) (range_bigCell F)

private theorem ker_bigCellRestrict :
    LinearMap.ker (bigCellRestrict R F M) = (glTitsSystem F 1).steinbergRelations R M ∅ := by
  ext f
  rw [LinearMap.mem_ker, bigCellRestrict, punctureₗ_eq_zero_iff,
    ← TitsSystem.generalizedSteinbergMk_empty_eq_zero_iff (R := R),
    TitsSystem.generalizedSteinbergMk_apply, Submodule.Quotient.mk_eq_zero]

private theorem bigCellRestrict_apply
    (f : LocallyConstant (GL (Fin 2) F ⧸ (glTitsSystem F 1).standardParabolic ∅) M) (n : 𝓝) :
    (bigCellRestrict R F M f).val n = f ((n * GL2WeylElement F : GL (Fin 2) F) : GL (Fin 2) F ⧸ _) -
      f ((1 : GL (Fin 2) F) : GL (Fin 2) F ⧸ _) :=
  punctureₗ_apply _ _ f n

/-- An upper triangular `g` fixes the base point of the projective line. So it acts on the test
function `n ↦ f(n w B) - f(B)` through its action on the big cell. -/
private theorem bigCellRestrict_locallyConstantRep {g : GL (Fin 2) F} (hg : g 1 0 = 0)
    (f : LocallyConstant (GL (Fin 2) F ⧸ (glTitsSystem F 1).standardParabolic ∅) M) {n n' : 𝓝}
    (h : ((g⁻¹ * (n * GL2WeylElement F) : GL (Fin 2) F) :
        GL (Fin 2) F ⧸ (glTitsSystem F 1).standardParabolic ∅) =
      (n' * GL2WeylElement F : GL (Fin 2) F)) :
    (bigCellRestrict R F M (locallyConstantRep R _ _ M g f)).val n =
      (bigCellRestrict R F M f).val n' := by
  rw [bigCellRestrict_apply, bigCellRestrict_apply, locallyConstantRep_apply_mk, h,
    locallyConstantRep_apply_mk_one_of_mem (mem_glTitsSystem_one_standardParabolic_empty_iff.2 hg)]

private theorem bigCellRestrict_surjective : Function.Surjective (bigCellRestrict R F M) :=
  have := t2Space_quotient_standardParabolic_empty F
  punctureₗ_surjective (isOpenEmbedding_bigCell F) (range_bigCell F)

/-- The linear equivalence underlying `TauCeti.GL2.steinbergBigCellEquiv`. -/
private def bigCellLinearEquiv : 𝓥 ≃ₗ[R] compactlySupported R 𝓝 M :=
  (Submodule.mkQ _).equivOfSurjectiveOfKerEq (bigCellRestrict R F M) (Submodule.mkQ_surjective _)
    (bigCellRestrict_surjective R F M)
    ((Submodule.ker_mkQ _).trans (ker_bigCellRestrict R F M).symm)

private theorem bigCellLinearEquiv_mk
    (f : LocallyConstant (GL (Fin 2) F ⧸ (glTitsSystem F 1).standardParabolic ∅) M) :
    bigCellLinearEquiv R F M (Submodule.Quotient.mk f) = bigCellRestrict R F M f :=
  LinearMap.equivOfSurjectiveOfKerEq_apply (Submodule.mkQ _) _ _ _ _ f

/-- **The Steinberg representation of `GL₂(F)` on the big cell.** The class of a locally constant
function `f` on the projective line `GL₂(F) ⧸ B` goes to the test function `n ↦ f(n w B) - f(B)` on
the upper unitriangular subgroup `N`, for the Weyl element `w`. This is an isomorphism of the
restriction of the Steinberg representation to `N` with left translation on `C_c^∞(N, M)`. -/
def steinbergBigCellEquiv :
    Representation.Equiv ((𝓢t).comp (𝓝).subtype) (compactlySupportedRep R 𝓝 𝓝 M) :=
  .mk (bigCellLinearEquiv R F M) fun n ↦ LinearMap.ext fun v ↦ by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    have hn : (n : GL (Fin 2) F) 1 0 = 0 := blockUnitriangular_iff_forall_le.1
      ((mem_unitriangularSubgroup _).1 n.property) 1 0 zero_le_one
    ext x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      MonoidHom.comp_apply, Subgroup.subtype_apply, TitsSystem.generalizedSteinberg_apply_mk,
      bigCellLinearEquiv_mk, bigCellLinearEquiv_mk, compactlySupportedRep_apply_coe,
      bigCellRestrict_locallyConstantRep R F M hn f (n' := n⁻¹ • x) (by simp [mul_assoc])]

variable {R F M}

private theorem steinbergBigCellEquiv_mk
    (f : LocallyConstant (GL (Fin 2) F ⧸ (glTitsSystem F 1).standardParabolic ∅) M) :
    steinbergBigCellEquiv R F M (Submodule.Quotient.mk f) = bigCellRestrict R F M f :=
  bigCellLinearEquiv_mk R F M f

/-- The value of `steinbergBigCellEquiv` on the class of `f` is `n ↦ f(n w B) - f(B)`. -/
@[simp]
theorem steinbergBigCellEquiv_apply_mk
    (f : LocallyConstant (GL (Fin 2) F ⧸ (glTitsSystem F 1).standardParabolic ∅) M) (n : 𝓝) :
    (steinbergBigCellEquiv R F M (Submodule.Quotient.mk f)).val n =
      f ((n * GL2WeylElement F : GL (Fin 2) F) : GL (Fin 2) F ⧸ _) -
        f ((1 : GL (Fin 2) F) : GL (Fin 2) F ⧸ _) := by
  rw [steinbergBigCellEquiv_mk, bigCellRestrict_apply]

/-- **The action of the torus on the big cell**: under `steinbergBigCellEquiv`, a diagonal matrix
`t` acts on `C_c^∞(N, M)` by `φ ↦ (n ↦ φ(t⁻¹ n t))`. -/
theorem steinbergBigCellEquiv_apply_of_mem_leviSubgroup
    (t : leviSubgroup (id : Fin 2 → Fin 2) F)
    (v : 𝓥) (n : 𝓝) :
    (steinbergBigCellEquiv R F M (𝓢t t v)).val n = (steinbergBigCellEquiv R F M v).val
      (((𝓝).normalizerConj (Subgroup.inclusion
        (leviSubgroup_le_normalizer_unitriangularSubgroup (τ := id) F) t)).symm n) := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  have ht {i j : Fin 2} (hij : i ≠ j) : (t : GL (Fin 2) F) i j = 0 :=
    (mem_leviSubgroup _).1 t.property i j hij
  rw [TitsSystem.generalizedSteinberg_apply_mk, steinbergBigCellEquiv_mk, steinbergBigCellEquiv_mk]
  refine bigCellRestrict_locallyConstantRep R F M (ht one_ne_zero) f ?_
  have hn : ((((𝓝).normalizerConj (Subgroup.inclusion
      (leviSubgroup_le_normalizer_unitriangularSubgroup (τ := id) F) t)).symm n : 𝓝) :
        GL (Fin 2) F) = (t : GL (Fin 2) F)⁻¹ * n * t :=
    Subgroup.coe_normalizerConj_symm_apply _ _ _
  -- Both sides are `t⁻¹ n w B`, since `w⁻¹ t w` is diagonal.
  have hw : ((t : GL (Fin 2) F)⁻¹ * (n * GL2WeylElement F))⁻¹ *
      ((t : GL (Fin 2) F)⁻¹ * n * t * GL2WeylElement F) =
      (GL2WeylElement F)⁻¹ * t * GL2WeylElement F := by
    group
  rw [QuotientGroup.eq, mem_glTitsSystem_one_standardParabolic_empty_iff, hn, hw,
    gl2WeylElement_inv]
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, ht]

end Ring

section Integral

variable {R F M} [CommRing R] [AddCommGroup M] [Module R M]

variable (M) in
/-- The linear form `λ(f) = ∫_N (f(n w B) - f(B)) dμ(n)` on the Steinberg representation of
`GL₂(F)`, for a Haar measure `μ` on the upper unitriangular subgroup `N`. -/
def steinbergIntegral (μ : HaarMeasureWithValues R 𝓝) :
    𝓥 →ₗ[R] M :=
  μ.integral ∘ₗ (steinbergBigCellEquiv R F M).toLinearEquiv.toLinearMap

/-- Unfolding of `TauCeti.GL2.steinbergIntegral`. -/
theorem steinbergIntegral_apply (μ : HaarMeasureWithValues R 𝓝) (v : 𝓥) :
    steinbergIntegral M μ v = μ.integral (steinbergBigCellEquiv R F M v) :=
  (rfl)

/-- The linear form `λ` on the Steinberg representation is surjective if `μ` takes an invertible
value on a compact open subgroup. -/
theorem steinbergIntegral_surjective {μ : HaarMeasureWithValues R 𝓝} {U : OpenSubgroup 𝓝}
    (hU : IsCompact (U : Set 𝓝)) (hμ : IsUnit (μ (U.toCompactOpens hU))) :
    Function.Surjective (steinbergIntegral M μ) := fun m ↦ by
  obtain ⟨c, hc⟩ := hμ
  obtain ⟨v, hv⟩ := (steinbergBigCellEquiv R F M).toLinearEquiv.surjective
    ⟨compactOpenIndicator (U.toCompactOpens hU) ((c⁻¹ : Rˣ) • m),
      compactOpenIndicator_mem_compactlySupported _ _⟩
  refine ⟨v, (congrArg μ.integral hv).trans ?_⟩
  rw [CompactOpensAddContent.integral_compactOpenIndicator, ← hc, ← Units.smul_def, smul_inv_smul]

/-- **The coinvariants of the Steinberg representation of `GL₂(F)` under the unipotent radical.**
If `μ` takes an invertible value on a compact open subgroup, the kernel of the linear form `λ` is
the span of the vectors `n v - v` for `n ∈ N`. -/
theorem ker_steinbergIntegral {μ : HaarMeasureWithValues R 𝓝} {U : OpenSubgroup 𝓝}
    (hU : IsCompact (U : Set 𝓝)) (hμ : IsUnit (μ (U.toCompactOpens hU))) :
    LinearMap.ker (steinbergIntegral M μ) = Coinvariants.ker ((𝓢t).comp (𝓝).subtype) := by
  let e := steinbergBigCellEquiv R F M
  rw [← e.symm.toIntertwiningMap.map_coinvariantsKer_of_surjective e.symm.surjective,
    ← μ.ker_integral_eq_coinvariantsKer hU hμ]
  -- Both sides are the preimage of the kernel of the integral under `e`.
  exact (LinearMap.ker_comp _ _).trans
    (Submodule.map_equiv_eq_comap_symm e.toLinearEquiv.symm _).symm

/-- **The torus acts on the coinvariants of the Steinberg representation by the modulus
character**: `λ(t v) = δ_B(t) λ(v)` for a diagonal matrix `t`. Here `q` is the order of the residue
field, a unit of `R`. -/
theorem steinbergIntegral_apply_of_mem_leviSubgroup (μ : HaarMeasureWithValues R 𝓝) {q : Rˣ}
    (hq : (q : R) = Nat.card 𝓀[F]) (t : leviSubgroup (id : Fin 2 → Fin 2) F) (v : 𝓥) :
    steinbergIntegral M μ (𝓢t t v) =
      (blockModulusChar F id q (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup t) : R) •
        steinbergIntegral M μ v := by
  let p := Subgroup.inclusion leviSubgroup_le_blockTriangularGroup t
  let φ : ContinuousAut 𝓝 := (𝓝).normalizerConj
    (Subgroup.inclusion (blockTriangularGroup_le_normalizer_unitriangularSubgroup F id) p)
  have hφ : ContinuousAut.modulus 𝓝 φ⁻¹ = (Nat.card 𝓀[F] : ℚ≥0) ^
      (normalizedValuation F (blockRadicalAdDet F id p)).toAdd := by
    rw [map_inv, ← Subgroup.conjModulus_apply, conjModulus_unitriangularSubgroup_eq_zpow,
      ← _root_.zpow_neg, neg_neg]
  have key : steinbergBigCellEquiv R F M (𝓢t t v) = compactlySupported.comapₗ R M
      φ⁻¹.toHomeomorph.toCocompactMap (steinbergBigCellEquiv R F M v) :=
    compactlySupported.ext fun n ↦ by
      rw [compactlySupported.comapₗ_apply]
      exact steinbergBigCellEquiv_apply_of_mem_leviSubgroup t v n
  rw [steinbergIntegral_apply, key, ← HaarMeasureWithValues.integral_pushforward,
    μ.pushforward_eq_smul_of_modulus_eq_zpow hq hφ, Units.blockModulusChar_apply,
    HaarMeasureWithValues.toCompactOpensAddContent_smul,
    CompactOpensAddContent.integral_smul_measure, steinbergIntegral_apply]

end Integral

end TauCeti.GL2
