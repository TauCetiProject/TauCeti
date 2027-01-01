/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Smooth.Jacquet.BlockExponent
public import TauCeti.RepresentationTheory.Smooth.Jacquet.Normalized.GeneralLinear
public import TauCeti.RepresentationTheory.Smooth.Jacquet.Steinberg.BigCell
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Unipotent
import TauCeti.NumberTheory.LocalField.Haar.UnipotentRadical
import TauCeti.RepresentationTheory.Smooth.GeneralizedSteinberg.GeneralLinear

/-!
# The Jacquet module of the Steinberg representation of `GL₂`

Let `F` be a nonarchimedean local field whose residue field has order `q`, let `B = T N` be the
upper triangular subgroup of `GL₂(F)`, and let `St` be the Steinberg representation with
coefficients in an `R`-module `M`, the space of locally constant functions on the projective line
`GL₂(F) ⧸ B` modulo the constant functions. Assume that `q` is a unit of `R`. Integration over the
big cell identifies the `N`-coinvariants of `St` with `M`, and `T` acts on them by the modulus
character `δ_B` (`TauCeti.GL2.steinbergIntegral`). This file draws three consequences.

* If `M ≠ 0` is torsion-free over the domain `R`, then along every parabolic subgroup `P` which
  contains `T` the only exponent of `St` is the modulus character `δ_P`.
* If `r² = q` in `R`, the normalized Jacquet module `r_B(St)` is `M`, on which `T` acts by the
  square root `δ_B^{1/2}` of the modulus character defined by `r`.
* If `R = M = k` is a field and `St` is irreducible, for instance if `k` has characteristic `0`,
  then by Frobenius reciprocity `St` embeds into the normalized parabolic induction
  `i_B(δ_B^{1/2})`.

## Main definitions

* `TauCeti.GL2.normalizedJacquetSteinbergEquiv μ`: the isomorphism of `r_B(St)` with `M`, for a
  Haar measure `μ` on `N`.

## Main results

* `TauCeti.GL2.isBlockExponent_generalizedSteinberg_empty_iff`: the exponents of `St`.
* `TauCeti.GL2.nonempty_normalizedJacquetSteinbergEquiv`: `r_B(St)` is isomorphic to `M` with the
  action of `T` by `δ_B^{1/2}`.
* `TauCeti.GL2.exists_injective_hom_generalizedSteinberg_empty_normalizedParabolicIndGL`: `St`
  embeds into `i_B(δ_B^{1/2})`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §8.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §9.
-/

public section

noncomputable section

open CategoryTheory Matrix Representation ValuativeRel

namespace TauCeti.GL2

universe u v w

section Coefficients

variable {R : Type u} {F : Type v} {M : Type w} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CommRing R] [AddCommGroup M] [Module R M]

/-- The upper unitriangular subgroup of `GL₂(F)`. -/
local notation "N" => unitriangularSubgroup (id : Fin 2 → Fin 2) F

/-- The Steinberg representation of `GL₂(F)` with coefficients in `M`, the locally constant
functions on the projective line modulo the constant functions. -/
local notation "𝓢t" => TitsSystem.generalizedSteinberg (glTitsSystem F 1) R M ∅

/-- The character `δ_B^{1/2}` of the diagonal torus of `GL₂(F)`, for a square root `r` of `q`. -/
local notation "δ½" r => MonoidHom.comp (blockModulusChar F (id : Fin 2 → Fin 2) r)
  (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup)

section Exponent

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
    (unitriangularSubgroup_eq_upperUnitriangularGroup_of_strictMono hb).trans
      (unitriangularSubgroup_eq_upperUnitriangularGroup_of_strictMono strictMono_id).symm
  have hker : Coinvariants.ker (((𝓢t).comp (blockTriangularGroup F b).subtype).comp
      (BlockTriangularGroup.diagBlocks F b).ker.subtype) =
        LinearMap.ker (steinbergIntegral M μ) := by
    rw [ker_steinbergIntegral hU (hμ ▸ isUnit_one), BlockTriangularGroup.ker_diagBlocks,
      coinvariantsKer_comp_subtype_subgroupOf _ (unitriangularSubgroup_le_blockTriangularGroup b),
      hN]
  -- `λ(a v) = δ_B(a) λ(v)` for a block-scalar matrix `a`.
  have hact (a : α → Fˣ) (v) : steinbergIntegral M μ
      (((𝓢t).comp (blockTriangularGroup F b).subtype) (BlockTriangularGroup.blockScalar b a) v) =
        (blockModulusChar F b q (BlockTriangularGroup.blockScalar b a) : R) •
          steinbergIntegral M μ v := by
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
  obtain ⟨v, rfl⟩ := steinbergIntegral_surjective hU (hμ ▸ isUnit_one) m
  rw [isBlockExponent_def]
  exact isJacquetExponent_iff_eq_of_ker_eq (DFunLike.ne_iff.2 ⟨v, hm⟩) hker.symm hact

/-- The Steinberg representation is torsion-free if the module of coefficients is. -/
private theorem isTorsionFree_steinberg [Module.IsTorsionFree R M] :
    Module.IsTorsionFree R
      (LocallyConstant (GL (Fin 2) F ⧸ (glTitsSystem F 1).standardParabolic ∅) M ⧸
        (glTitsSystem F 1).steinbergRelations R M ∅) :=
  Function.Injective.moduleIsTorsionFree (fun v n ↦ (steinbergBigCellEquiv R F M v).val n)
    (fun _ _ h ↦ (steinbergBigCellEquiv R F M).injective
      (LocallyConstant.compactlySupported.ext (congrFun h)))
    fun c v ↦ funext fun n ↦ by simp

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
    have := (steinbergIntegral_surjective (M := M) hU (hμ ▸ isUnit_one)).nontrivial
    have := isTorsionFree_steinberg (R := R) (F := F) (M := M)
    -- The scalar matrices act trivially.
    rw [isBlockExponent_const_iff (ω := 1) (by simp) x, MonoidHom.one_comp]
    refine Eq.congr_right (MonoidHom.ext fun a ↦ ?_)
    simp [Units.blockModulusChar_apply, blockRadicalAdDet_blockScalar]
  · -- Exchanging the two indices reduces to the first case.
    rw [← isBlockExponent_comp_symm_iff (Equiv.swap 0 1), isBlockExponent_iff_of_strictMono
      (Fin.strictMono_iff_lt_succ.2 <| by simpa) hq]
    refine Eq.congr_right (MonoidHom.ext fun a ↦ ?_)
    simp only [MonoidHom.comp_apply, Units.blockModulusChar_apply,
      blockRadicalAdDet_blockScalar_comp_symm]

end Exponent

section Normalized

/-- The linear form `λ` induces an isomorphism of the coinvariants of the Steinberg representation
under `N`, as a subgroup of the upper triangular subgroup, with `M`. The restriction of `St` to the
upper triangular subgroup is written in the form in which it occurs in the Jacquet functor. -/
private def coinvariantsLinearEquiv (μ : HaarMeasureWithValues R N)
    {U : OpenSubgroup N} (hU : IsCompact (U : Set N)) (hμ : IsUnit (μ (U.toCompactOpens hU))) :
    Coinvariants (((SmoothRep.resBlockTriangular R id).obj (SmoothRep.of 𝓢t)).obj.ρ.comp
      ((N).subgroupOf (blockTriangularGroup F id)).subtype) ≃ₗ[R] M :=
  (Coinvariants.mk _).equivOfSurjectiveOfKerEq (steinbergIntegral M μ)
    (Coinvariants.mk_surjective _) (steinbergIntegral_surjective hU hμ) <|
      -- The functor `resBlockTriangular` composes a representation with the inclusion of the
      -- subgroup, by definition, so `coinvariantsKer_comp_subtype_subgroupOf` applies to `St`.
      (Coinvariants.ker_mk _).trans <| (coinvariantsKer_comp_subtype_subgroupOf 𝓢t
        (unitriangularSubgroup_le_blockTriangularGroup id)).trans (ker_steinbergIntegral hU hμ).symm

private theorem coinvariantsLinearEquiv_mk (μ : HaarMeasureWithValues R N)
    {U : OpenSubgroup N} (hU : IsCompact (U : Set N)) (hμ : IsUnit (μ (U.toCompactOpens hU))) (v) :
    coinvariantsLinearEquiv (M := M) μ hU hμ (Coinvariants.mk _ v) = steinbergIntegral M μ v :=
  LinearMap.equivOfSurjectiveOfKerEq_apply _ _ _ _ _ v

/-- **The normalized Jacquet module of the Steinberg representation of `GL₂(F)`** is the module `M`
of coefficients, on which the diagonal torus acts by `δ_B^{1/2}`. Here `r` is a unit of `R` with
`r² = q`, where `q` is the order of the residue field, and `δ_B^{1/2}` is the square root of `δ_B`
defined by `r`. The isomorphism sends the class of `v` to `∫_N (v(n w B) - v(B)) dμ(n)`, for a Haar
measure `μ` on `N` which takes an invertible value on a compact open subgroup. -/
def normalizedJacquetSteinbergEquiv (μ : HaarMeasureWithValues R N)
    {U : OpenSubgroup N} (hU : IsCompact (U : Set N))
    (hμ : IsUnit (μ (U.toCompactOpens hU))) {r : Rˣ} (hr : (r : R) ^ 2 = Nat.card 𝓀[F]) :
    Representation.Equiv
      ((SmoothRep.normalizedJacquetFunctorGL R id r).obj (SmoothRep.of 𝓢t)).obj.ρ
      (charTwist (δ½ r) (trivial R _ M)) :=
  .mk (coinvariantsLinearEquiv μ hU hμ) fun g ↦ LinearMap.ext fun x ↦ by
    obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective
      (((SmoothRep.resBlockTriangular R id).obj (SmoothRep.of 𝓢t)).obj.ρ.comp
        ((N).subgroupOf (blockTriangularGroup F id)).subtype) x
    have hq : ((r ^ 2 : Rˣ) : R) = Nat.card 𝓀[F] := by rw [Units.val_pow_eq_pow_val, hr]
    -- The space of the normalized Jacquet module is the space of coinvariants by definition only,
    -- so `rw` cannot rewrite under `coinvariantsLinearEquiv`. Apply it to both sides instead.
    have h := congrArg (coinvariantsLinearEquiv μ hU hμ)
      (SmoothRep.normalizedJacquetFunctorGL_obj_obj_ρ_apply_mk r (SmoothRep.of 𝓢t) g v)
    rw [Units.smul_def, map_smul] at h
    -- `δ_B^{-1/2} δ_B = δ_B^{1/2}`
    have hδ (m : M) : (((blockModulusChar F id r (Subgroup.inclusion
        leviSubgroup_le_blockTriangularGroup g))⁻¹ : Rˣ) : R) • (blockModulusChar F id (r ^ 2)
          (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup g) : R) • m =
            charTwist (δ½ r) (trivial R _ M) g m := by
      rw [charTwist_apply_apply, trivial_apply, Units.blockModulusChar_pow, smul_smul]
      simp [sq]
    exact (h.trans (congrArg _ ((coinvariantsLinearEquiv_mk μ hU hμ _).trans
      (steinbergIntegral_generalizedSteinberg_apply μ hq g v)))).trans
        ((hδ _).trans (congrArg _ (coinvariantsLinearEquiv_mk μ hU hμ v).symm))

/-- The isomorphism `normalizedJacquetSteinbergEquiv` sends the class of `v` to
`∫_N (v(n w B) - v(B)) dμ(n)`. This is not a `simp` lemma, because `simp` rewrites the restriction
of `St` to `B` in the left side. -/
theorem normalizedJacquetSteinbergEquiv_apply_mk (μ : HaarMeasureWithValues R N)
    {U : OpenSubgroup N} (hU : IsCompact (U : Set N))
    (hμ : IsUnit (μ (U.toCompactOpens hU))) {r : Rˣ} (hr : (r : R) ^ 2 = Nat.card 𝓀[F]) (v) :
    normalizedJacquetSteinbergEquiv (M := M) μ hU hμ hr (Coinvariants.mk
      (((SmoothRep.resBlockTriangular R id).obj (SmoothRep.of 𝓢t)).obj.ρ.comp
        ((N).subgroupOf (blockTriangularGroup F id)).subtype) v) = steinbergIntegral M μ v :=
  coinvariantsLinearEquiv_mk μ hU hμ v

/-- **`r_B(St) ≅ δ_B^{1/2}`**: the normalized Jacquet module of the Steinberg representation of
`GL₂(F)` is isomorphic to the module `M` of coefficients, on which the diagonal torus acts by
`δ_B^{1/2}`. Here `r` is a unit of `R` with `r² = q`, where `q` is the order of the residue field,
and `δ_B^{1/2}` is the square root of `δ_B` defined by `r`. -/
theorem nonempty_normalizedJacquetSteinbergEquiv {r : Rˣ} (hr : (r : R) ^ 2 = Nat.card 𝓀[F]) :
    Nonempty (Representation.Equiv
      ((SmoothRep.normalizedJacquetFunctorGL R id r).obj (SmoothRep.of 𝓢t)).obj.ρ
      (charTwist (δ½ r) (trivial R _ M))) := by
  obtain ⟨μ, U, hU, hμ⟩ := HaarMeasureWithValues.exists_unitriangularSubgroup_apply_eq_one
    (F := F) (id : Fin 2 → _) (hr ▸ r.isUnit.pow 2)
  exact ⟨normalizedJacquetSteinbergEquiv μ hU (hμ ▸ isUnit_one) hr⟩

end Normalized

end Coefficients

section Embedding

variable {F : Type v} {k : Type (max v w)} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field k]

/-- **The Steinberg representation of `GL₂(F)` embeds into `i_B(δ_B^{1/2})`**, the normalized
parabolic induction of the square root of the modulus character of the upper triangular
subgroup `B`, for a square root `r` of the order `q` of the residue field, if it is irreducible. By
`TauCeti.GL2.isIrreducible_generalizedSteinberg_empty` it is irreducible if the pro-order of
`GL₂(𝒪)` is invertible in `k`, for instance if `k` has characteristic `0`. -/
theorem exists_injective_hom_generalizedSteinberg_empty_normalizedParabolicIndGL
    [(TitsSystem.generalizedSteinberg (glTitsSystem F 1) k k ∅).IsIrreducible]
    {r : kˣ} (hr : (r : k) ^ 2 = Nat.card 𝓀[F]) :
    ∃ f : SmoothRep.of (TitsSystem.generalizedSteinberg (glTitsSystem F 1) k k ∅) ⟶
      (SmoothRep.normalizedParabolicIndGL.{max v w, v, 0, w} k (id : Fin 2 → Fin 2) r).obj
        (Units.isSmoothCharacter_blockModulusChar_comp_inclusion r).smoothRep,
      Function.Injective f.hom.hom := by
  -- The space of a smooth character `IsSmoothCharacter.smoothRep` is `k` by definition. The type
  -- ascriptions `@Eq k` below state equations between its vectors in `k`.
  obtain ⟨e⟩ := nonempty_normalizedJacquetSteinbergEquiv (M := k) hr
  let e' : (SmoothRep.normalizedJacquetFunctorGL.{max v w, v, 0, max v w} k id r).obj
      (SmoothRep.of (TitsSystem.generalizedSteinberg (glTitsSystem F 1) k k ∅)) ≅
        (Units.isSmoothCharacter_blockModulusChar_comp_inclusion r).smoothRep :=
    SmoothRep.mkIso e.toLinearEquiv fun g ↦ by
      rw [IsSmoothCharacter.smoothRep_obj_ρ, ← charTwist_trivial]
      exact e.toIntertwiningMap.isIntertwining' g
  let adj := SmoothRep.normalizedJacquetAdjunctionGL.{max v w, v, 0, w} k (F := F)
    (id : Fin 2 → Fin 2) r
  refine ⟨adj.homEquiv _ _ e'.hom, (IsIrreducible.injective_or_eq_zero _).resolve_right fun h0 ↦ ?_⟩
  obtain ⟨x, hx⟩ := e.surjective 1
  obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective _ x
  have he (y) : @Eq k (e'.hom.hom.hom y) (e y) := SmoothRep.mkIso_hom_hom_hom_apply _ _ y
  -- At `v` and `1 ∈ GL₂(F)`, the map takes the value `e [v] = 1`.
  have h1 : @Eq k (((adj.homEquiv _ _ e'.hom).hom.hom v).val.val 1) 1 := by
    refine (SmoothRep.normalizedJacquetAdjunctionGL_homEquiv_apply_hom_hom_apply_val_val.{
      max v w, v, 0, w} r e'.hom v 1).trans ((he _).trans ?_)
    rw [map_one]
    exact (congrArg (fun y ↦ e (Coinvariants.mk _ y)) (one_apply_eq_self v)).trans hx
  -- So it is not the zero map, which takes the value `0`.
  have h2 (x : (SmoothRep.of (TitsSystem.generalizedSteinberg (glTitsSystem F 1) k k ∅)).obj) :
      ((adj.homEquiv _ _ e'.hom).hom.hom x).val.val 1 = 0 := by
    rw [h0, IntertwiningMap.coe_zero, Pi.zero_apply, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero,
      Pi.zero_apply]
  exact one_ne_zero (α := k) (h1.symm.trans (h2 v))

end Embedding

end TauCeti.GL2
