/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Jacquet.Normalized.GeneralLinear
public import TauCeti.RepresentationTheory.Smooth.Jacquet.Steinberg.BigCell
import TauCeti.NumberTheory.LocalField.Haar.UnipotentRadical
import TauCeti.RepresentationTheory.Smooth.Irreducible

/-!
# The normalized Jacquet module of the Steinberg representation of `GL₂`

Let `F` be a nonarchimedean local field whose residue field has order `q`, let `B = T N` be the
upper triangular subgroup of `GL₂(F)`, and let `St` be the Steinberg representation with
coefficients in an `R`-module `M`, the space of locally constant functions on the projective line
`GL₂(F) ⧸ B` modulo the constant functions. Assume that `q` is a unit of `R`. Integration over the
big cell identifies the `N`-coinvariants of `St` with `M`, and `T` acts on them by the modulus
character `δ_B` (`TauCeti.GL2.steinbergIntegral_generalizedSteinberg_apply`). This file draws two
consequences.

* If `r² = q` in `R`, the normalized Jacquet module `r_B(St)` is `M`, on which `T` acts by the
  square root `δ_B^{1/2}` of the modulus character defined by `r`.
* If `R = M = k` is a field and `St` is irreducible, for instance if `k` has characteristic `0`,
  then by Frobenius reciprocity `St` embeds into the normalized parabolic induction
  `i_B(δ_B^{1/2})`.

## Main definitions

* `TauCeti.GL2.normalizedJacquetSteinbergEquiv μ`: the isomorphism of `r_B(St)` with `M`, for a
  Haar measure `μ` on `N`.

## Main results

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

/-- The linear map `λ(f) = ∫_N (f(n w⁻¹ B) - f(B)) dμ(n)` on the Steinberg representation. -/
local notation "λSt" => TitsSystem.steinbergIntegral
  (hasOpenBigCell_glTitsSystem_one_standardParabolic_empty (F := F)) M

/-- The character `δ_B^{1/2}` of the diagonal torus of `GL₂(F)`, for a square root `r` of `q`. -/
local notation "δ½" r => MonoidHom.comp (blockModulusChar F (id : Fin 2 → Fin 2) r)
  (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup)

section Normalized

/-- The inclusion of the diagonal torus in the upper triangular subgroup. -/
local notation "ιT" => (ContinuousMonoidHom.subgroupInclusion leviSubgroup_le_blockTriangularGroup :
  leviSubgroup (id : Fin 2 → Fin 2) F →ₜ* blockTriangularGroup F (id : Fin 2 → Fin 2))

/-- The linear form `λ` commutes with the action of the torus, by `δ_B^{-1/2} δ_B = δ_B^{1/2}`. The
source is that of the projection `SmoothRep.normalizedJacquetMk`. -/
private def twistedSteinbergIntegral (μ : HaarMeasureWithValues R N) {r : Rˣ}
    (hr : (r : R) ^ 2 = Nat.card 𝓀[F]) :
    IntertwiningMap
      (charTwist (((N).modulusChar
        (blockTriangularGroup_le_normalizer_unitriangularSubgroup F id)
        (one_lt_natCard_residueField (K := F) (R := ℕ))
        (fun p ↦ ⟨_, conjModulus_unitriangularSubgroup_eq_zpow p⟩) r).comp
          (ιT : leviSubgroup (id : Fin 2 → Fin 2) F →* _))⁻¹
        (((SmoothRep.resBlockTriangular R id).obj (SmoothRep.of 𝓢t)).obj.ρ.comp
          (ιT : leviSubgroup (id : Fin 2 → Fin 2) F →* _)))
      (charTwist (δ½ r) (trivial R _ M)) where
  toLinearMap := λSt μ
  isIntertwining' g := LinearMap.ext fun v ↦ by
    have hq : ((r ^ 2 : Rˣ) : R) = Nat.card 𝓀[F] := by rw [Units.val_pow_eq_pow_val, hr]
    have key (v) : λSt μ ((((δ½ r)⁻¹ g : Rˣ) : R) • (𝓢t) g v) =
        (((δ½ r) g : Rˣ) : R) • λSt μ v := by
      simp [steinbergIntegral_generalizedSteinberg_apply μ hq, smul_smul, sq]
    -- The functor `resBlockTriangular` composes a representation with the inclusion of the
    -- subgroup, by definition, so `key` is the equation for the action of `g` on both sides.
    rw [← Units.blockModulusChar_def]
    exact (congrArg (λSt μ) (charTwist_apply_apply _ _ g v)).trans <|
      (key v).trans (charTwist_apply_apply _ (trivial R _ M) g _).symm

private theorem twistedSteinbergIntegral_apply (μ : HaarMeasureWithValues R N) {r : Rˣ}
    (hr : (r : R) ^ 2 = Nat.card 𝓀[F]) (v) :
    twistedSteinbergIntegral (M := M) μ hr v = λSt μ v :=
  rfl

private theorem twistedSteinbergIntegral_surjective {μ : HaarMeasureWithValues R N}
    {U : OpenSubgroup N} (hU : IsCompact (U : Set N)) (hμ : IsUnit (μ (U.toCompactOpens hU)))
    {r : Rˣ} (hr : (r : R) ^ 2 = Nat.card 𝓀[F]) :
    Function.Surjective (twistedSteinbergIntegral (M := M) μ hr) := fun m ↦
  (TitsSystem.steinbergIntegral_surjective _ hU hμ m).imp fun v hv ↦
    (twistedSteinbergIntegral_apply μ hr v).trans hv

private theorem ker_normalizedJacquetMk (μ : HaarMeasureWithValues R N) {U : OpenSubgroup N}
    (hU : IsCompact (U : Set N)) (hμ : IsUnit (μ (U.toCompactOpens hU))) {r : Rˣ}
    (hr : (r : R) ^ 2 = Nat.card 𝓀[F]) :
    (SmoothRep.normalizedJacquetMk _ _ _ r _ ((SmoothRep.resBlockTriangular R id).obj
      (SmoothRep.of 𝓢t))).ker = (twistedSteinbergIntegral (M := M) μ hr).ker := by
  have h (v) : v ∈ Coinvariants.ker (((𝓢t).comp (blockTriangularGroup F id).subtype).comp
      ((N).subgroupOf (blockTriangularGroup F id)).subtype) ↔ λSt μ v = 0 := by
    rw [coinvariantsKer_comp_subtype_subgroupOf 𝓢t
      (unitriangularSubgroup_le_blockTriangularGroup id),
      ← TitsSystem.ker_steinbergIntegral _ hU hμ, LinearMap.mem_ker]
  refine SetLike.ext fun v ↦ ?_
  rw [IntertwiningMap.mem_ker, IntertwiningMap.mem_ker, twistedSteinbergIntegral_apply,
    SmoothRep.normalizedJacquetMk_eq_zero_iff]
  -- The functor `resBlockTriangular` composes a representation with the inclusion of the subgroup,
  -- by definition, so this is `h`.
  exact h v

/-- **The normalized Jacquet module of the Steinberg representation of `GL₂(F)`** is the module `M`
of coefficients, on which the diagonal torus acts by `δ_B^{1/2}`. Here `r` is a unit of `R` with
`r² = q`, where `q` is the order of the residue field, and `δ_B^{1/2}` is the square root of `δ_B`
defined by `r`. The isomorphism sends the class of `v` to `∫_N (v(n w⁻¹ B) - v(B)) dμ(n)`, for a
Haar measure `μ` on `N` which takes an invertible value on a compact open subgroup. -/
def normalizedJacquetSteinbergEquiv (μ : HaarMeasureWithValues R N)
    {U : OpenSubgroup N} (hU : IsCompact (U : Set N))
    (hμ : IsUnit (μ (U.toCompactOpens hU))) {r : Rˣ} (hr : (r : R) ^ 2 = Nat.card 𝓀[F]) :
    Representation.Equiv
      ((SmoothRep.normalizedJacquetFunctorGL R id r).obj (SmoothRep.of 𝓢t)).obj.ρ
      (charTwist (δ½ r) (trivial R _ M)) :=
  (SmoothRep.normalizedJacquetMk _ _ _ r _ _).equivOfSurjectiveOfKerEq
    (twistedSteinbergIntegral μ hr) (SmoothRep.normalizedJacquetMk_surjective _ _ _ r _ _)
    (twistedSteinbergIntegral_surjective hU hμ hr) (ker_normalizedJacquetMk μ hU hμ hr)

/-- The isomorphism `normalizedJacquetSteinbergEquiv` sends the class of `v` to
`∫_N (v(n w⁻¹ B) - v(B)) dμ(n)`. This is not a `simp` lemma, because `simp` rewrites the restriction
of `St` to `B` in the left side. -/
theorem normalizedJacquetSteinbergEquiv_apply_mk (μ : HaarMeasureWithValues R N)
    {U : OpenSubgroup N} (hU : IsCompact (U : Set N))
    (hμ : IsUnit (μ (U.toCompactOpens hU))) {r : Rˣ} (hr : (r : R) ^ 2 = Nat.card 𝓀[F]) (v) :
    normalizedJacquetSteinbergEquiv (M := M) μ hU hμ hr (Coinvariants.mk
      (((SmoothRep.resBlockTriangular R id).obj (SmoothRep.of 𝓢t)).obj.ρ.comp
        ((N).subgroupOf (blockTriangularGroup F id)).subtype) v) = λSt μ v :=
  (congrArg _ (SmoothRep.normalizedJacquetMk_apply _ _ _ r ιT _ v).symm).trans <|
    IntertwiningMap.equivOfSurjectiveOfKerEq_apply (SmoothRep.normalizedJacquetMk _ _ _ r ιT _)
      (twistedSteinbergIntegral (M := M) μ hr)
      (SmoothRep.normalizedJacquetMk_surjective _ _ _ r _ _)
      (twistedSteinbergIntegral_surjective hU hμ hr) (ker_normalizedJacquetMk μ hU hμ hr) v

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
  -- ascription `@Eq k` below states an equation between its vectors in `k`.
  obtain ⟨e⟩ := nonempty_normalizedJacquetSteinbergEquiv (M := k) hr
  let e' : (SmoothRep.normalizedJacquetFunctorGL.{max v w, v, 0, max v w} k id r).obj
      (SmoothRep.of (TitsSystem.generalizedSteinberg (glTitsSystem F 1) k k ∅)) ≅
        (Units.isSmoothCharacter_blockModulusChar_comp_inclusion r).smoothRep :=
    SmoothRep.mkIso e.toLinearEquiv fun g ↦ by
      rw [IsSmoothCharacter.smoothRep_obj_ρ, ← charTwist_trivial]
      exact e.toIntertwiningMap.isIntertwining' g
  let adj := SmoothRep.normalizedJacquetAdjunctionGL.{max v w, v, 0, w} k
    (F := F) (id : Fin 2 → _) r
  refine ⟨adj.homEquiv _ _ e'.hom,
    adj.injective_homEquiv_of_isIrreducible_of_ne_zero fun h0 ↦ ?_⟩
  obtain ⟨x, hx⟩ := e.surjective 1
  have he : @Eq k (e'.hom.hom.hom x) (e x) := SmoothRep.mkIso_hom_hom_hom_apply _ _ x
  rw [h0, SmoothRep.zero_hom_hom_apply] at he
  exact zero_ne_one (he.trans hx)

end Embedding

end TauCeti.GL2
