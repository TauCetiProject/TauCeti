/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.TitsSystem
public import TauCeti.NumberTheory.LocalField.Haar.Parabolic.Modulus
public import TauCeti.RepresentationTheory.Smooth.GeneralizedSteinberg
public import TauCeti.RepresentationTheory.Smooth.Jacquet.BlockExponent
import TauCeti.NumberTheory.LocalField.Haar.UnipotentRadical
import TauCeti.RepresentationTheory.Coinvariants.Restriction
import TauCeti.RepresentationTheory.Smooth.GeneralizedSteinberg.GeneralLinear
import TauCeti.RepresentationTheory.Smooth.Jacquet.Steinberg.BigCell

/-!
# The exponents of the Steinberg representation of `GL₂`

Let `F` be a nonarchimedean local field whose residue field has order `q`, let `B = T N` be the
upper triangular subgroup of `GL₂(F)`, and let `St` be the Steinberg representation with
coefficients in an `R`-module `M`, the space of locally constant functions on the projective line
`GL₂(F) ⧸ B` modulo the constant functions. Assume that `q` is a unit of `R`. Integration over the
big cell identifies the `N`-coinvariants of `St` with `M`, and `T` acts on them by the modulus
character `δ_B` (`TauCeti.GL2.steinbergIntegral_generalizedSteinberg_apply`). So if `M ≠ 0` is
torsion-free over the domain `R`, then along every parabolic subgroup `P` which contains `T` the
only exponent of `St` is the modulus character `δ_P`.

## Main results

* `TauCeti.GL2.isBlockExponent_generalizedSteinberg_empty_iff`: the exponents of `St`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §8.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §9.
-/

public section

open Matrix Representation ValuativeRel

namespace TauCeti.GL2

variable {R F M : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CommRing R] [AddCommGroup M] [Module R M]

/-- The upper unitriangular subgroup of `GL₂(F)`. -/
local notation "N" => unitriangularSubgroup (id : Fin 2 → Fin 2) F

/-- The Steinberg representation of `GL₂(F)` with coefficients in `M`, the locally constant
functions on the projective line modulo the constant functions. -/
local notation "𝓢t" => TitsSystem.generalizedSteinberg (glTitsSystem F 1) R M ∅

/-- The linear map `λ(f) = ∫_N (f(n w⁻¹ B) - f(B)) dμ(n)` on the Steinberg representation. -/
local notation "λSt" => TitsSystem.steinbergIntegral
  (hasOpenBigCell_glTitsSystem_one_standardParabolic_empty (F := F)) M

/-- The linear form `λ` identifies the unnormalized Jacquet module for a ranking `b` which defines
the upper triangular subgroup, and the block-scalar matrices act on it by the modulus character. So
the exponents along `b` are determined by this action. -/
private theorem isBlockExponent_iff_of_strictMono [IsDomain R] [Module.IsTorsionFree R M]
    [Nontrivial M] {α : Type*} [LinearOrder α] {b : Fin 2 → α} (hb : StrictMono b) {q : Rˣ}
    (hq : (q : R) = Nat.card 𝓀[F]) {χ : (α → Fˣ) →* Rˣ} :
    IsBlockExponent 𝓢t b χ ↔
      χ = (blockModulusChar F b q).comp (BlockTriangularGroup.blockScalar b) := by
  obtain ⟨μ, U, hU, hμ⟩ := HaarMeasureWithValues.exists_unitriangularSubgroup_apply_eq_one
    (F := F) (id : Fin 2 → _) (hq ▸ q.isUnit)
  have hN : unitriangularSubgroup b F = N :=
    (unitriangularSubgroup_eq_upperUnitriangularGroup hb).trans
      (unitriangularSubgroup_eq_upperUnitriangularGroup strictMono_id).symm
  have hker : Coinvariants.ker (((𝓢t).comp (blockTriangularGroup F b).subtype).comp
      (BlockTriangularGroup.diagBlocks F b).ker.subtype) =
        LinearMap.ker (λSt μ) := by
    rw [TitsSystem.ker_steinbergIntegral _ hU (hμ ▸ isUnit_one),
      BlockTriangularGroup.ker_diagBlocks,
      coinvariantsKer_comp_subtype_subgroupOf _ (unitriangularSubgroup_le_blockTriangularGroup b),
      hN]
  -- `λ(a v) = δ_B(a) λ(v)` for a block-scalar matrix `a`.
  have hact (a : α → Fˣ) (v) : λSt μ
      (((𝓢t).comp (blockTriangularGroup F b).subtype) (BlockTriangularGroup.blockScalar b a) v) =
        (blockModulusChar F b q (BlockTriangularGroup.blockScalar b a) : R) •
          λSt μ v := by
    let t : leviSubgroup (id : Fin 2 → Fin 2) F := ⟨_, diagGL_mem_leviSubgroup id (a ∘ b)⟩
    have h := steinbergIntegral_generalizedSteinberg_apply μ hq t v
    have h' : Subgroup.inclusion leviSubgroup_le_blockTriangularGroup t =
        BlockTriangularGroup.blockScalar id (a ∘ b) :=
      Subtype.ext (BlockTriangularGroup.coe_blockScalar _).symm
    have h'' : ((BlockTriangularGroup.blockScalar b a : blockTriangularGroup F b) :
        GL (Fin 2) F) = t := BlockTriangularGroup.coe_blockScalar _
    rw [MonoidHom.comp_apply, Subgroup.subtype_apply, h'', h, h']
    simp only [Units.blockModulusChar_apply, blockRadicalAdDet_blockScalar, hb.lt_iff_lt, id,
      Function.comp_apply]
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  obtain ⟨v, rfl⟩ := TitsSystem.steinbergIntegral_surjective
    hasOpenBigCell_glTitsSystem_one_standardParabolic_empty hU (hμ ▸ isUnit_one) m
  rw [isBlockExponent_def]
  exact isJacquetExponent_iff_eq_of_ker_eq (DFunLike.ne_iff.2 ⟨v, hm⟩) hker.symm hact

/-- **The exponents of the Steinberg representation of `GL₂(F)`**: if `M ≠ 0` is torsion-free over
the domain `R`, then along every ranking `b` of the two indices there is exactly one, the modulus
character `δ_P` of the parabolic subgroup `P` which `b` defines. Here `q` is the order of the
residue field, a unit of `R`. If `b` is constant, `P` is `GL₂(F)` and the exponent is trivial. -/
theorem isBlockExponent_generalizedSteinberg_empty_iff [IsDomain R] [Module.IsTorsionFree R M]
    [Nontrivial M] {α : Type*} [LinearOrder α] {b : Fin 2 → α} {q : Rˣ}
    (hq : (q : R) = Nat.card 𝓀[F]) {χ : (α → Fˣ) →* Rˣ} :
    IsBlockExponent 𝓢t b χ ↔
      χ = (blockModulusChar F b q).comp (BlockTriangularGroup.blockScalar b) := by
  rcases lt_trichotomy (b 0) (b 1) with h | h | h
  · exact isBlockExponent_iff_of_strictMono (Fin.strictMono_iff_lt_succ.2 <| by simpa) hq
  · obtain ⟨x, rfl⟩ : ∃ x, b = fun _ ↦ x := ⟨b 0, funext <| Fin.forall_fin_two.2 ⟨rfl, h.symm⟩⟩
    obtain ⟨μ, U, hU, hμ⟩ := HaarMeasureWithValues.exists_unitriangularSubgroup_apply_eq_one
      (F := F) (id : Fin 2 → _) (hq ▸ q.isUnit)
    have := (TitsSystem.steinbergIntegral_surjective (M := M)
      hasOpenBigCell_glTitsSystem_one_standardParabolic_empty hU (hμ ▸ isUnit_one)).nontrivial
    -- The scalar matrices act trivially.
    rw [isBlockExponent_const_iff (ω := 1) (by simp) x, MonoidHom.one_comp]
    refine Eq.congr_right (MonoidHom.ext fun a ↦ ?_)
    simp [Units.blockModulusChar_apply, blockRadicalAdDet_blockScalar]
  · -- Exchanging the two indices reduces to the first case.
    rw [← isBlockExponent_comp_symm_iff (Equiv.swap 0 1), isBlockExponent_iff_of_strictMono
      (Fin.strictMono_iff_lt_succ.2 <| by simpa) hq]
    refine Eq.congr_right (MonoidHom.ext fun a ↦ ?_)
    simp only [MonoidHom.comp_apply, Units.blockModulusChar_apply,
      ← BlockTriangularGroup.reindex_blockScalar, blockRadicalAdDet_reindex]

end TauCeti.GL2
