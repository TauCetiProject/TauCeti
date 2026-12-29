/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.RingTheory.LambdaRing.NonUnital.Gamma
public import TauCeti.RingTheory.LambdaRing.NonUnital.SquareZero
public import TauCeti.RingTheory.LambdaRing.Weight.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Module.Submodule.Lattice
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.RingTheory.LambdaRing.Gamma.Adams
import TauCeti.RingTheory.LambdaRing.Gamma.ZerothQuotient

/-!
# The weight decomposition of a special λ-ring

Let `R` be a special λ-ring with an augmentation `ε : R → H` onto a λ-ring on which the Adams
operations `ψᵏ`, `k ≥ 1`, are the identity, such as the rank on `K₀`. The γ-filtration `Fⁿ` of
`ker ε` is an Adams weight filtration (`TauCeti.IsAdamsWeightFiltration`): `ψᵏ` acts on `Fⁿ / Fⁿ⁺¹`
as `kⁿ`. Hence, if some `Fᵇ` is torsion, `R_ℚ = ℚ ⊗ R` is the direct sum of the subspaces of weight
`i < b`, on which `ψᵏ` acts as `kⁱ`, and `Fⁿ_ℚ` is the sum of those of weight at least `n`. The same
holds for the filtration induced on a subgroup stable under the Adams operations
(`TauCeti.IsAdamsWeightFiltration.comap`), and for a nonunital λ-algebra on whose unitization every
`ψᵏ`, `k ≥ 1`, is the identity modulo `F¹`, such as the higher `K`-groups with their auxiliary
product.

Products add weights, in a special λ-ring `R` as well as in a nonunital λ-algebra `I` over `R`, and
so does the action of `R` on `I`. If some `Fᵇ` is torsion, a section `σ : H → R` of `ε` that
commutes with the λ-operations identifies `H_ℚ` with the subspace of weight `0`. The subspace of
weight `i` of `I_ℚ` is the preimage of that of the rationalized unitization `R ⊕ I`.

## Main results

* `TauCeti.PreLambdaStructure.IsSpecial.isAdamsWeightFiltration_gammaFiltration`,
`TauCeti.NonUnitalPreLambdaStructure.IsSpecialOver.isAdamsWeightFiltration_nonUnitalGammaFiltration`
  and `TauCeti.PreLambdaHom.isAdamsWeightFiltration_gammaFiltration`: γ-filtrations are Adams
  weight filtrations. The weight decomposition is then
  `TauCeti.IsAdamsWeightFiltration.isInternal_adamsWeightSpace`.
* `TauCeti.PreLambdaStructure.IsSpecial.gradedMonoid_adamsWeightSpace`,
  `TauCeti.NonUnitalPreLambdaStructure.IsSpecialOver.gradedMul_adamsWeightSpace` and
  `TauCeti.NonUnitalPreLambdaStructure.IsSpecialOver.smul_mem_adamsWeightSpace_add`: products add
  weights.
* `TauCeti.PreLambdaStructure.comap_inr_adamsWeightSpace_unitization`: the subspace of weight `i` of
  a nonunital λ-algebra is the preimage of that of its unitization.
* `TauCeti.PreLambdaHom.ker_baseChange_eq_iSup_adamsWeightSpace` and
  `TauCeti.PreLambdaHom.range_baseChange_eq_adamsWeightSpace_zero`: if `ψᵏ = 1` on `H` for `k ≥ 1`
  and some `Fᵇ` is torsion, the rationalized kernel of the augmentation is the part of positive
  weight, and the rationalized image of a section is the part of weight zero.
* `TauCeti.adamsWeightSpace_binomial_zero_eq_top` and
  `TauCeti.adamsWeightSpace_weightOne_one_eq_top`: binomial rings have weight `0`, and the
  weight-one structure on a square-zero algebra has weight `1`.

## References

* C. A. Weibel, *The K-book*, Theorem II.4.10 and Theorem IV.5.11.
* C. Soulé, *Opérations en K-théorie algébrique*, Canad. J. Math. 37 (1985), §1.5.
-/

public section

open scoped TensorProduct

namespace TauCeti

/-! ### γ-filtrations are Adams weight filtrations -/

section Filtration

variable {R H I : Type*} [CommRing R] [CommRing H] {Λ : PreLambdaStructure R}
  {Λ' : PreLambdaStructure H}

/-- In a special λ-ring, the γ-filtration of an ideal `I` is an Adams weight filtration, if every
`ψᵏ`, `k ≥ 1`, is the identity modulo `F¹`. -/
theorem PreLambdaStructure.IsSpecial.isAdamsWeightFiltration_gammaFiltration (hΛ : Λ.IsSpecial)
    {I : Ideal R} (hI : ∀ k ≠ 0, ∀ r, Λ.adams k r - r ∈ Λ.gammaFiltration I 1) :
    IsAdamsWeightFiltration Λ.adams fun n ↦ (Λ.gammaFiltration I n).toAddSubgroup where
  antitone _ _ hmn := Submodule.toAddSubgroup_mono (PreLambdaStructure.gammaFiltration_antitone hmn)
  zero_eq_top := by simp
  apply_comm _ _ x := by rw [hΛ.adams_adams, hΛ.adams_adams, mul_comm]
  apply_sub_pow_smul_mem hk x hx := by
    simpa [nsmul_eq_mul] using hΛ.adams_sub_pow_mul_mem_gammaFiltration (hI _ hk) hx

/-- **The γ-filtration of an augmentation is an Adams weight filtration.** Here `ε : R → H` is a
morphism from a special λ-ring to one on which `ψᵏ` is the identity for `k ≥ 1`, such as a binomial
ring. -/
theorem PreLambdaHom.isAdamsWeightFiltration_gammaFiltration (ε : PreLambdaHom Λ Λ')
    (hΛ : Λ.IsSpecial) (hψ : ∀ k ≠ 0, ∀ h, Λ'.adams k h = h) :
    IsAdamsWeightFiltration Λ.adams fun n ↦
      (Λ.gammaFiltration (RingHom.ker (ε : R →+* H)) n).toAddSubgroup :=
  hΛ.isAdamsWeightFiltration_gammaFiltration fun k hk ↦
    ε.adams_sub_mem_gammaFiltration_one (hψ k hk)

variable [NonUnitalCommRing I] [Module R I] [IsScalarTower R I I] [SMulCommClass R I I]

/-- **The γ-filtration of a nonunital λ-algebra is an Adams weight filtration**, if every `ψᵏ`,
`k ≥ 1`, is the identity of the unitization modulo `F¹`. -/
theorem NonUnitalPreLambdaStructure.IsSpecialOver.isAdamsWeightFiltration_nonUnitalGammaFiltration
    {N : NonUnitalPreLambdaStructure I} (h : N.IsSpecialOver Λ) {K : Ideal (Unitization R I)}
    (hK : ∀ k ≠ 0, ∀ z,
      (Λ.unitization N).adams k z - z ∈ (Λ.unitization N).gammaFiltration K 1) :
    IsAdamsWeightFiltration N.adams fun n ↦ (Λ.nonUnitalGammaFiltration N K n).toAddSubgroup where
  antitone _ _ hmn :=
    Submodule.toAddSubgroup_mono (PreLambdaStructure.nonUnitalGammaFiltration_antitone hmn)
  zero_eq_top := by simp
  apply_comm _ _ x := by rw [h.adams_adams, h.adams_adams, mul_comm]
  apply_sub_pow_smul_mem hk x hx :=
    h.adams_sub_pow_smul_mem_nonUnitalGammaFiltration (hK _ hk) hx

/-- The subspace of weight `i` of a nonunital λ-algebra `I` over `R` is the preimage of that of the
unitization `R ⊕ I`. -/
theorem PreLambdaStructure.comap_inr_adamsWeightSpace_unitization (Λ : PreLambdaStructure R)
    (N : NonUnitalPreLambdaStructure I) (i : ℕ) :
    (adamsWeightSpace (Λ.unitization N).adams i).comap
        ((Unitization.inrHom R R I).toAddMonoidHom.toIntLinearMap.baseChange ℚ) =
      adamsWeightSpace N.adams i :=
  comap_adamsWeightSpace (fun k _ x ↦ (Λ.unitization_adams_inr N k x).symm)
    Unitization.inr_injective i

end Filtration

/-! ### Products -/

/-- **Products add weights** in the rationalization of a special λ-ring. -/
theorem PreLambdaStructure.IsSpecial.gradedMonoid_adamsWeightSpace {R : Type*} [CommRing R]
    {Λ : PreLambdaStructure R} (hΛ : Λ.IsSpecial) :
    SetLike.GradedMonoid (adamsWeightSpace Λ.adams) where
  one_mem := tmul_mem_adamsWeightSpace 1 fun k hk ↦ by simp [hΛ.adams_apply_one hk]
  mul_mem _ _ _ _ hx hy := apply_mem_adamsWeightSpace_add (β := LinearMap.mul ℚ (ℚ ⊗[ℤ] R))
    (μ := (· * ·)) (fun a b ↦ by simp) (fun k _ ↦ hΛ.adams_mul k) hx hy

namespace NonUnitalPreLambdaStructure.IsSpecialOver

variable {R I : Type*} [CommRing R] [NonUnitalCommRing I] [Module R I] [IsScalarTower R I I]
  [SMulCommClass R I I] {Λ : PreLambdaStructure R} {N : NonUnitalPreLambdaStructure I}

/-- **Products add weights** in the rationalization of a nonunital λ-algebra. -/
theorem gradedMul_adamsWeightSpace (h : N.IsSpecialOver Λ) :
    SetLike.GradedMul (adamsWeightSpace N.adams) where
  mul_mem _ _ _ _ hx hy := apply_mem_adamsWeightSpace_add (β := LinearMap.mul ℚ (ℚ ⊗[ℤ] I))
    (μ := (· * ·)) (fun a b ↦ by simp) (fun k _ ↦ h.adams_mul k) hx hy

/-- **The action of the base adds weights**: for a nonunital λ-algebra `I` over `R`, the
`ℚ`-bilinear extension `ℚ ⊗ R × ℚ ⊗ I → ℚ ⊗ I` of the scalar multiplication sends elements of
weights `i` and `j` to an element of weight `i + j`. -/
theorem smul_mem_adamsWeightSpace_add (h : N.IsSpecialOver Λ) {i j : ℕ} {x : ℚ ⊗[ℤ] R}
    {y : ℚ ⊗[ℤ] I} (hx : x ∈ adamsWeightSpace Λ.adams i) (hy : y ∈ adamsWeightSpace N.adams j) :
    (LinearMap.baseChangeHom ℤ ℚ I I ∘ₗ (Algebra.lsmul ℤ ℤ I).toLinearMap).liftBaseChange ℚ x y ∈
      adamsWeightSpace N.adams (i + j) :=
  apply_mem_adamsWeightSpace_add (μ := (· • ·)) (fun a x ↦ by simp) (fun k _ ↦ h.adams_smul k) hx hy

end NonUnitalPreLambdaStructure.IsSpecialOver

/-! ### The augmentation -/

namespace PreLambdaHom

variable {R H : Type*} [CommRing R] [CommRing H] {Λ : PreLambdaStructure R}
  {Λ' : PreLambdaStructure H} (ε : PreLambdaHom Λ Λ') (hΛ : Λ.IsSpecial)
  (hψ : ∀ k ≠ 0, ∀ h, Λ'.adams k h = h) {b : ℕ}
  (hb : ∀ x ∈ Λ.gammaFiltration (RingHom.ker (ε : R →+* H)) b, IsOfFinAddOrder x)
include hΛ hψ hb

/-- Let `ε : R → H` be a morphism from a special λ-ring to one on which `ψᵏ` is the identity for
`k ≥ 1`. If some step `Fᵇ` of the γ-filtration of `ker ε` is torsion, the rationalized kernel of `ε`
is the sum of the subspaces of positive weight. -/
theorem ker_baseChange_eq_iSup_adamsWeightSpace :
    LinearMap.ker ((ε : R →+* H).toAddMonoidHom.toIntLinearMap.baseChange ℚ) =
      ⨆ i ≥ 1, adamsWeightSpace Λ.adams i := by
  have hker : LinearMap.ker (ε : R →+* H).toAddMonoidHom.toIntLinearMap =
      AddSubgroup.toIntSubmodule (RingHom.ker (ε : R →+* H)).toAddSubgroup := by
    ext x
    simp [AddSubgroup.mem_toIntSubmodule, RingHom.mem_ker]
  rw [LinearMap.ker_baseChange_of_flat, hker,
    ← (ε.isAdamsWeightFiltration_gammaFiltration hΛ hψ).baseChange_eq_iSup_adamsWeightSpace hb 1,
    PreLambdaStructure.gammaFiltration_one ε.isLambdaIdeal_ker]

/-- **The part of weight zero.** Let `ε : R → H` be a morphism from a special λ-ring to one on which
`ψᵏ` is the identity for `k ≥ 1`, and let some step `Fᵇ` of the γ-filtration of `ker ε` be torsion.
If `ε` has a section `σ` that commutes with the λ-operations, the rationalized image of `σ` is the
subspace of weight `0`. -/
theorem range_baseChange_eq_adamsWeightSpace_zero {σ : PreLambdaHom Λ' Λ}
    (hσ : Function.RightInverse σ ε) :
    LinearMap.range ((σ : H →+* R).toAddMonoidHom.toIntLinearMap.baseChange ℚ) =
      adamsWeightSpace Λ.adams 0 := by
  have hσ' : (ε : R →+* H).toAddMonoidHom.toIntLinearMap ∘ₗ
      (σ : H →+* R).toAddMonoidHom.toIntLinearMap = LinearMap.id := by
    ext h
    simpa using hσ h
  have hle : LinearMap.range ((σ : H →+* R).toAddMonoidHom.toIntLinearMap.baseChange ℚ) ≤
      adamsWeightSpace Λ.adams 0 := by
    have hH : adamsWeightSpace Λ'.adams 0 = ⊤ :=
      adamsWeightSpace_eq_top fun k hk h ↦ by simp [hψ k hk h]
    rw [LinearMap.range_eq_map, Submodule.map_le_iff_le_comap, ← hH]
    exact adamsWeightSpace_le_comap (fun k _ h ↦ by simp) 0
  refine le_antisymm hle fun x hx ↦ ?_
  -- `x - σ (ε x)` has weight `0` and lies in the kernel of `ε`, which has positive weights
  set y := (ε : R →+* H).toAddMonoidHom.toIntLinearMap.baseChange ℚ x with hy
  refine ⟨y, (sub_eq_zero.1 (Submodule.disjoint_def.1 (iSupIndep_adamsWeightSpace Λ.adams 0) _
    (sub_mem hx (hle ⟨y, rfl⟩)) ?_)).symm⟩
  have hker : x - (σ : H →+* R).toAddMonoidHom.toIntLinearMap.baseChange ℚ y ∈
      ⨆ i ≥ 1, adamsWeightSpace Λ.adams i := by
    rw [← ε.ker_baseChange_eq_iSup_adamsWeightSpace hΛ hψ hb, LinearMap.mem_ker, map_sub, ← hy,
      ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hσ', LinearMap.baseChange_id,
      LinearMap.id_apply, sub_self]
  simpa only [ge_iff_le, Nat.one_le_iff_ne_zero] using hker

end PreLambdaHom

/-! ### Examples -/

/-- The rationalization of a binomial ring has weight `0`. -/
@[simp]
theorem adamsWeightSpace_binomial_zero_eq_top (R : Type*) [CommRing R] [BinomialRing R] :
    adamsWeightSpace (PreLambdaStructure.binomial R).adams 0 = ⊤ :=
  adamsWeightSpace_eq_top fun k hk a ↦ by simp [PreLambdaStructure.binomial_adams_apply hk]

/-- The rationalization of a square-zero algebra with its weight-one structure has weight `1`. -/
@[simp]
theorem adamsWeightSpace_weightOne_one_eq_top {I : Type*} [NonUnitalCommRing I]
    (h : ∀ x y : I, x * y = 0) :
    adamsWeightSpace (NonUnitalPreLambdaStructure.weightOne h).adams 1 = ⊤ :=
  adamsWeightSpace_eq_top fun k _ x ↦ by simp [NonUnitalPreLambdaStructure.weightOne_adams]

end TauCeti
