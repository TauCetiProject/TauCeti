/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Integral
public import TauCeti.NumberTheory.LocalField.Haar.Parabolic.Modulus
public import TauCeti.NumberTheory.LocalField.ParabolicQuotient
public import TauCeti.RepresentationTheory.Smooth.CompactSupport
public import TauCeti.RepresentationTheory.Smooth.GeneralizedSteinberg
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjectiveLine
import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.AutModulus
import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.InvariantDistribution
import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Pushforward
import TauCeti.NumberTheory.LocalField.Haar.UnipotentRadical
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ProjectiveLine
import TauCeti.Topology.LocallyConstant.CompactSupport.Puncture

/-!
# The Steinberg representation of `GL₂` on the big cell

Let `F` be a Hausdorff topological field for which the projective line `GL₂(F) ⧸ B` is compact, for
instance a nonarchimedean local field or a finite discrete field. Here `B = T N` is the upper
triangular subgroup of `GL₂(F)`, with unipotent radical `N` and diagonal torus `T`. Let `w` be the
Weyl element. The Steinberg representation `St` with coefficients in an `R`-module `M` is the space
of locally constant functions on the projective line `GL₂(F) ⧸ B` modulo the constant functions. The
projective line is the one-point compactification of its big cell `N w B`, so

`f ↦ (n ↦ f(n w B) - f(B))`

is an isomorphism of `St` with the test functions `C_c^∞(N, M)`. It carries the action of `N` to
left translation and that of `t ∈ T` to `φ ↦ φ(t⁻¹ · t)`.

Composing with integration against a Haar measure `μ` on `N` gives a linear form `λ : St → M`,

`λ(f) = ∫_N (f(n w B) - f(B)) dμ(n)`.

If `μ` takes an invertible value on some compact open subgroup of `N`, then `λ` is surjective and
its kernel is the span of the vectors `n v - v` for `n ∈ N`. If `F` is a nonarchimedean local field,
the torus acts by `λ(t v) = δ_B(t) λ(v)`, where `δ_B` is the modulus character of `B`. So `λ`
computes the Jacquet module of `St`: it is `M`, on which `T` acts by `δ_B`.

## Main definitions

* `TauCeti.GL2.steinbergBigCellEquiv R F M`: the isomorphism of the restriction of `St` to `N` with
  the representation of `N` on `C_c^∞(N, M)` by left translation.
* `TauCeti.GL2.steinbergIntegral μ`: the linear form `λ`.

## Main results

* `TauCeti.GL2.steinbergBigCellEquiv_generalizedSteinberg_apply`: the action of the torus on
  `C_c^∞(N, M)`.
* `TauCeti.GL2.steinbergIntegral_surjective`, `TauCeti.GL2.ker_steinbergIntegral`: `λ` identifies
  the `N`-coinvariants of `St` with `M`.
* `TauCeti.GL2.steinbergIntegral_generalizedSteinberg_apply`: `λ(t v) = δ_B(t) λ(v)`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §8.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §9.
-/

public section

noncomputable section

open LocallyConstant Matrix Representation TopologicalSpace ValuativeRel

namespace TauCeti.GL2

variable (R F M : Type*) [Field F] [TopologicalSpace F]

/-- The upper unitriangular subgroup of `GL₂(F)`. -/
local notation "N" => unitriangularSubgroup (id : Fin 2 → Fin 2) F

/-- The Steinberg representation of `GL₂(F)` with coefficients in `M`, the locally constant
functions on the projective line modulo the constant functions. -/
local notation "𝓢t" => TitsSystem.generalizedSteinberg (glTitsSystem F 1) R M ∅

/-- The space of the Steinberg representation of `GL₂(F)` with coefficients in `M`. -/
local notation "𝓥" =>
  LocallyConstant (GL (Fin 2) F ⧸ TitsSystem.standardParabolic (glTitsSystem F 1) ∅) M ⧸
    TitsSystem.steinbergRelations (glTitsSystem F 1) R M ∅

section Ring

variable [IsTopologicalDivisionRing F] [T1Space F] [Ring R] [AddCommGroup M] [Module R M]

/-- The parametrization `n ↦ n w B` of the big cell of `GL₂(F) ⧸ B`. -/
private def bigCell (n : N) : GL (Fin 2) F ⧸ (glTitsSystem F 1).standardParabolic ∅ :=
  ((n * GL2WeylElement F : GL (Fin 2) F) : GL (Fin 2) F ⧸ _)

private theorem isOpenEmbedding_bigCell : Topology.IsOpenEmbedding (bigCell F) := by
  unfold bigCell
  rw [glTitsSystem_one_standardParabolic_empty]
  exact GL2Borel.isOpenEmbedding_quotientMk_mul_gl2WeylElement

omit [TopologicalSpace F] [IsTopologicalDivisionRing F] [T1Space F] in
private theorem range_bigCell : Set.range (bigCell F) =
    {((1 : GL (Fin 2) F) : GL (Fin 2) F ⧸ (glTitsSystem F 1).standardParabolic ∅)}ᶜ := by
  unfold bigCell
  rw [glTitsSystem_one_standardParabolic_empty]
  exact GL2Borel.range_quotientMk_mul_gl2WeylElement

variable [CompactSpace (GL (Fin 2) F ⧸ (glTitsSystem F 1).subgroupB)]

/-- The linear map `f ↦ (n ↦ f(n w B) - f(B))` from locally constant functions on the projective
line to test functions on `N`. -/
private def bigCellRestrict :
    LocallyConstant (GL (Fin 2) F ⧸ (glTitsSystem F 1).standardParabolic ∅) M →ₗ[R]
      compactlySupported R N M :=
  punctureₗ R M (isOpenEmbedding_bigCell F).isEmbedding (range_bigCell F)

private theorem bigCellRestrict_apply
    (f : LocallyConstant (GL (Fin 2) F ⧸ (glTitsSystem F 1).standardParabolic ∅) M) (n : N) :
    (bigCellRestrict R F M f).val n = f ((n * GL2WeylElement F : GL (Fin 2) F) : GL (Fin 2) F ⧸ _) -
      f ((1 : GL (Fin 2) F) : GL (Fin 2) F ⧸ _) :=
  punctureₗ_apply _ _ f n

/-- An upper triangular `g` fixes the base point of the projective line. So it acts on the test
function `n ↦ f(n w B) - f(B)` through its action on the big cell. -/
private theorem bigCellRestrict_locallyConstantRep {g : GL (Fin 2) F} (hg : g 1 0 = 0)
    (f : LocallyConstant (GL (Fin 2) F ⧸ (glTitsSystem F 1).standardParabolic ∅) M) {n n' : N}
    (h : ((g⁻¹ * (n * GL2WeylElement F) : GL (Fin 2) F) :
        GL (Fin 2) F ⧸ (glTitsSystem F 1).standardParabolic ∅) =
      (n' * GL2WeylElement F : GL (Fin 2) F)) :
    (bigCellRestrict R F M (locallyConstantRep R _ _ M g f)).val n =
      (bigCellRestrict R F M f).val n' := by
  rw [bigCellRestrict_apply, bigCellRestrict_apply, locallyConstantRep_apply_mk, h,
    locallyConstantRep_apply_mk_one_of_mem (mem_glTitsSystem_one_standardParabolic_empty_iff.2 hg)]

private theorem bigCellRestrict_surjective : Function.Surjective (bigCellRestrict R F M) :=
  punctureₗ_surjective (isOpenEmbedding_bigCell F).isEmbedding (range_bigCell F)

/-- The map `bigCellRestrict` intertwines the actions of `N`. -/
private def bigCellIntertwiningMap :
    IntertwiningMap ((locallyConstantRep R (GL (Fin 2) F)
      (GL (Fin 2) F ⧸ (glTitsSystem F 1).standardParabolic ∅) M).comp (N).subtype)
        (compactlySupportedRep R N N M) where
  toLinearMap := bigCellRestrict R F M
  isIntertwining' n := LinearMap.ext fun f ↦ by
    have hn : (n : GL (Fin 2) F) 1 0 = 0 := blockUnitriangular_iff_forall_le.1
      ((mem_unitriangularSubgroup _).1 n.property) 1 0 zero_le_one
    ext x
    simp only [LinearMap.comp_apply, MonoidHom.comp_apply, Subgroup.subtype_apply,
      compactlySupportedRep_apply_coe]
    exact bigCellRestrict_locallyConstantRep R F M hn f (n' := n⁻¹ • x) (by simp [mul_assoc])

private theorem bigCellIntertwiningMap_apply
    (f : LocallyConstant (GL (Fin 2) F ⧸ (glTitsSystem F 1).standardParabolic ∅) M) :
    bigCellIntertwiningMap R F M f = bigCellRestrict R F M f :=
  rfl

omit [IsTopologicalDivisionRing F] [T1Space F]
  [CompactSpace (GL (Fin 2) F ⧸ (glTitsSystem F 1).subgroupB)] in
private theorem generalizedSteinbergMk_res_surjective [IsTopologicalRing F] : Function.Surjective
    (((glTitsSystem F 1).generalizedSteinbergMk R M ∅).res (N).subtype) := by
  rw [IntertwiningMap.coe_res]
  exact TitsSystem.generalizedSteinbergMk_surjective ∅

private theorem ker_generalizedSteinbergMk_res :
    (((glTitsSystem F 1).generalizedSteinbergMk R M ∅).res (N).subtype).ker =
      (bigCellIntertwiningMap R F M).ker :=
  SetLike.ext fun f ↦ by
    rw [IntertwiningMap.mem_ker, IntertwiningMap.mem_ker, IntertwiningMap.coe_res,
      bigCellIntertwiningMap_apply, bigCellRestrict, punctureₗ_eq_zero_iff,
      TitsSystem.generalizedSteinbergMk_empty_eq_zero_iff]

/-- **The Steinberg representation of `GL₂(F)` on the big cell.** The class of a locally constant
function `f` on the projective line `GL₂(F) ⧸ B` goes to the test function `n ↦ f(n w B) - f(B)` on
the upper unitriangular subgroup `N`, for the Weyl element `w`. This is an isomorphism of the
restriction of the Steinberg representation to `N` with left translation on `C_c^∞(N, M)`. -/
def steinbergBigCellEquiv :
    Representation.Equiv ((𝓢t).comp (N).subtype) (compactlySupportedRep R N N M) :=
  IntertwiningMap.equivOfSurjectiveOfKerEq
    (((glTitsSystem F 1).generalizedSteinbergMk R M ∅).res (N).subtype)
    (bigCellIntertwiningMap R F M) (generalizedSteinbergMk_res_surjective R F M)
    (bigCellRestrict_surjective R F M) (ker_generalizedSteinbergMk_res R F M)

variable {R F M}

private theorem steinbergBigCellEquiv_mk
    (f : LocallyConstant (GL (Fin 2) F ⧸ (glTitsSystem F 1).standardParabolic ∅) M) :
    steinbergBigCellEquiv R F M (Submodule.Quotient.mk f) = bigCellRestrict R F M f := by
  have h := IntertwiningMap.equivOfSurjectiveOfKerEq_apply
    (((glTitsSystem F 1).generalizedSteinbergMk R M ∅).res (N).subtype)
    (bigCellIntertwiningMap R F M) (generalizedSteinbergMk_res_surjective R F M)
    (bigCellRestrict_surjective R F M) (ker_generalizedSteinbergMk_res R F M) f
  rwa [IntertwiningMap.coe_res, TitsSystem.generalizedSteinbergMk_apply,
    bigCellIntertwiningMap_apply] at h

/-- The value of `steinbergBigCellEquiv` on the class of `f` is `n ↦ f(n w B) - f(B)`. -/
@[simp]
theorem steinbergBigCellEquiv_apply_mk
    (f : LocallyConstant (GL (Fin 2) F ⧸ (glTitsSystem F 1).standardParabolic ∅) M) (n : N) :
    (steinbergBigCellEquiv R F M (Submodule.Quotient.mk f)).val n =
      f ((n * GL2WeylElement F : GL (Fin 2) F) : GL (Fin 2) F ⧸ _) -
        f ((1 : GL (Fin 2) F) : GL (Fin 2) F ⧸ _) := by
  rw [steinbergBigCellEquiv_mk, bigCellRestrict_apply]

/-- **The action of the torus on the big cell**: under `steinbergBigCellEquiv`, a diagonal matrix
`t` acts on `C_c^∞(N, M)` by `φ ↦ (n ↦ φ(t⁻¹ n t))`. -/
theorem steinbergBigCellEquiv_generalizedSteinberg_apply
    (t : leviSubgroup (id : Fin 2 → Fin 2) F)
    (v : 𝓥) (n : N) :
    (steinbergBigCellEquiv R F M (𝓢t t v)).val n = (steinbergBigCellEquiv R F M v).val
      (((N).normalizerConj (Subgroup.inclusion
        (leviSubgroup_le_normalizer_unitriangularSubgroup (τ := id) F) t)).symm n) := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  have ht {i j : Fin 2} (hij : i ≠ j) : (t : GL (Fin 2) F) i j = 0 :=
    (mem_leviSubgroup _).1 t.property i j hij
  rw [TitsSystem.generalizedSteinberg_apply_mk, steinbergBigCellEquiv_mk, steinbergBigCellEquiv_mk]
  refine bigCellRestrict_locallyConstantRep R F M (ht one_ne_zero) f ?_
  have hn : ((((N).normalizerConj (Subgroup.inclusion
      (leviSubgroup_le_normalizer_unitriangularSubgroup (τ := id) F) t)).symm n : N) :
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

section Compact

variable [IsTopologicalDivisionRing F] [T1Space F]
  [CompactSpace (GL (Fin 2) F ⧸ (glTitsSystem F 1).subgroupB)]

variable (M) in
/-- The linear form `λ(f) = ∫_N (f(n w B) - f(B)) dμ(n)` on the Steinberg representation of
`GL₂(F)`, for a Haar measure `μ` on the upper unitriangular subgroup `N`. -/
def steinbergIntegral (μ : HaarMeasureWithValues R N) :
    𝓥 →ₗ[R] M :=
  μ.integral ∘ₗ (steinbergBigCellEquiv R F M).toLinearEquiv.toLinearMap

/-- Unfolding of `TauCeti.GL2.steinbergIntegral`. -/
theorem steinbergIntegral_apply (μ : HaarMeasureWithValues R N) (v : 𝓥) :
    steinbergIntegral M μ v = μ.integral (steinbergBigCellEquiv R F M v) :=
  (rfl)

/-- The linear form `λ` on the Steinberg representation is surjective if `μ` takes an invertible
value on a compact open subgroup. -/
theorem steinbergIntegral_surjective {μ : HaarMeasureWithValues R N} {U : OpenSubgroup N}
    (hU : IsCompact (U : Set N)) (hμ : IsUnit (μ (U.toCompactOpens hU))) :
    Function.Surjective (steinbergIntegral M μ) :=
  (μ.toCompactOpensAddContent.integral_surjective_of_isUnit hμ).comp
    (steinbergBigCellEquiv R F M).surjective

/-- **The coinvariants of the Steinberg representation of `GL₂(F)` under the unipotent radical.**
If `μ` takes an invertible value on a compact open subgroup, the kernel of the linear form `λ` is
the span of the vectors `n v - v` for `n ∈ N`. -/
theorem ker_steinbergIntegral {μ : HaarMeasureWithValues R N} {U : OpenSubgroup N}
    (hU : IsCompact (U : Set N)) (hμ : IsUnit (μ (U.toCompactOpens hU))) :
    LinearMap.ker (steinbergIntegral M μ) = Coinvariants.ker ((𝓢t).comp (N).subtype) := by
  let e := steinbergBigCellEquiv R F M
  -- Both sides are the preimage of the kernel of the integral under `e`.
  rw [← e.symm.toIntertwiningMap.map_coinvariantsKer_of_surjective e.symm.surjective,
    ← μ.ker_integral_eq_coinvariantsKer hU hμ, steinbergIntegral, LinearMap.ker_comp,
    Representation.Equiv.toLinearMap_symm, Submodule.map_equiv_eq_comap_symm,
    LinearEquiv.symm_symm]

end Compact

/-- **The torus acts on the coinvariants of the Steinberg representation by the modulus
character**: `λ(t v) = δ_B(t) λ(v)` for a diagonal matrix `t`. Here `q` is the order of the residue
field, a unit of `R`. -/
theorem steinbergIntegral_generalizedSteinberg_apply [ValuativeRel F]
    [IsNonarchimedeanLocalField F] (μ : HaarMeasureWithValues R N) {q : Rˣ}
    (hq : (q : R) = Nat.card 𝓀[F]) (t : leviSubgroup (id : Fin 2 → Fin 2) F) (v : 𝓥) :
    steinbergIntegral M μ (𝓢t t v) =
      (blockModulusChar F id q (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup t) : R) •
        steinbergIntegral M μ v := by
  let p := Subgroup.inclusion leviSubgroup_le_blockTriangularGroup t
  let φ : ContinuousAut N := (N).normalizerConj
    (Subgroup.inclusion (blockTriangularGroup_le_normalizer_unitriangularSubgroup F id) p)
  have hφ : ContinuousAut.modulus N φ = (Nat.card 𝓀[F] : ℚ≥0) ^
      (-(normalizedValuation F (blockRadicalAdDet F id p)).toAdd) := by
    rw [← Subgroup.conjModulus_apply, conjModulus_unitriangularSubgroup_eq_zpow]
  -- `N` has a compact open subgroup of invertible pro-order, so the modulus scales the volumes.
  obtain ⟨ν, U, hU, hν⟩ :=
    HaarMeasureWithValues.exists_unitriangularSubgroup_apply_eq_one (F := F) (id : Fin 2 → _)
      (hq ▸ q.isUnit)
  have hμ : μ.pushforward φ⁻¹ = ((q ^ (-(normalizedValuation F
      (blockRadicalAdDet F id p)).toAdd) : Rˣ) : R) • μ := HaarMeasureWithValues.ext fun K ↦ by
    have h := ν.hasUnitProOrder_of_isUnit U hU (hν ▸ isUnit_one)
    rw [HaarMeasureWithValues.pushforward_apply,
      HaarMeasureWithValues.toCompactOpensAddContent_smul, CompactOpensAddContent.smul_apply,
      smul_eq_mul,
      ← HaarMeasureWithValues.autModulus_apply_eq_zpow hU h hq hφ,
      ← HaarMeasureWithValues.apply_map hU h φ]
    refine congrArg μ (SetLike.ext fun x ↦ ?_)
    rw [CompactOpens.mem_comap, ContinuousAut.compactOpens_map_eq_smul,
      CompactOpens.mem_smul_iff_inv_smul_mem, ContinuousAut.smul_def]
    simp
  have key : steinbergBigCellEquiv R F M (𝓢t t v) = compactlySupported.comapₗ R M
      φ⁻¹.toHomeomorph.toCocompactMap (steinbergBigCellEquiv R F M v) :=
    compactlySupported.ext fun n ↦ by
      have hn : φ⁻¹.toHomeomorph.toCocompactMap n = ((N).normalizerConj (Subgroup.inclusion
          (leviSubgroup_le_normalizer_unitriangularSubgroup (τ := id) F) t)).symm n :=
        Subtype.ext (by simp [φ, p])
      rw [compactlySupported.comapₗ_apply, hn, steinbergBigCellEquiv_generalizedSteinberg_apply]
  rw [steinbergIntegral_apply, key, ← HaarMeasureWithValues.integral_pushforward,
    hμ, Units.blockModulusChar_apply,
    HaarMeasureWithValues.toCompactOpensAddContent_smul,
    CompactOpensAddContent.integral_smul_measure, steinbergIntegral_apply]

end Integral

end TauCeti.GL2
