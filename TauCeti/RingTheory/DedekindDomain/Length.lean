/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import TauCeti.RingTheory.Length.Localization
public import TauCeti.RingTheory.Length.SMulTop
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.DedekindDomain.ModuleDecomposition
import TauCeti.RingTheory.Length

/-!
# Lengths of quotients over Dedekind domains

This file relates quotient lengths to the factorization of a nonzero ideal `J` in a Dedekind
domain `B` and gives length bounds for quotients of finite torsion-free modules.

* For a prime `P` of `B`, the localization `B_P` is a discrete valuation ring (or the fraction
  field), and `length_{B_P} (B_P ⧸ J B_P)` is the exponent of `P` in the factorization of `J`.
* If `B` is integral over a local ring `A`, the local length formula of
  `Ideal.length_quotient_eq_finsum_length_localization` becomes
  `length_A (B ⧸ J) = Σ_m v_m(J) · length_A (B ⧸ m)`, the sum over the maximal ideals `m` of `B`,
  where `length_A (B ⧸ m)` is the residue degree `[κ(m) : κ(A)]`.
* Over a Dedekind domain `O`, for a finite torsion-free module `E` and an ideal `I`,
  `length_O (E / IE) = rank_O E · length_O (O / I)`. The resulting bound applies to the colength
  of a submodule of `N` containing both the kernel of a map `N →ₗ[O] E` and `I • N`.
  This form is used for the support filtration in
  `TauCeti/RingTheory/CongruenceModule/RelativeLength.lean`.

## Main results

* `Ideal.length_localization_quotient_map_eq_count_normalizedFactors`: for a nonzero ideal `J` and
  a prime `P` of a Dedekind domain, `length_{B_P} (B_P ⧸ J B_P)` is the multiplicity of `P` in the
  factorization of `J`. The proof adapts Mathlib's
  `Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count` (the case `J = pB`).
* `Ideal.length_quotient_eq_finsum_count_normalizedFactors_mul`: over a local ring `A`,
  `length_A (B ⧸ J) = Σ_m v_m(J) · length_A (B ⧸ m)`.
* `Ideal.length_quotient_smul_top_eq`: over a Dedekind domain, the length of `J / IJ` equals the
  length of `O / I` for a nonzero ideal `J`.
* `TauCeti.length_quotient_smul_top_eq_finrank_mul`: the length of `E / IE` is the rank of a
  finite torsion-free module `E` times the length of `O / I`.
* `LinearMap.length_quotient_le_finrank_mul_length_of_ker_le`: this rank bound also applies to
  the colength of `K` when `K` contains `ker f` and `I • N` for a map `f : N →ₗ[O] E`.

## References

* W. Fulton, *Intersection Theory*, Appendix A.3.
-/

public section

namespace Ideal

open UniqueFactorizationMonoid

section Dedekind

variable {B : Type*} [CommRing B] [IsDedekindDomain B]

/-- **The local length of a quotient of a Dedekind domain is a multiplicity.** For a nonzero ideal
`J` and a prime `P` of a Dedekind domain `B`, `B_P ⧸ J B_P` has length over `B_P` equal to the
multiplicity of `P` in the factorization of `J`. The proof adapts the one of Mathlib's
`Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count`, the case `J = pB`. -/
theorem length_localization_quotient_map_eq_count_normalizedFactors {J : Ideal B} (hJ : J ≠ ⊥)
    (P : Ideal B) [P.IsPrime] :
    Module.length (Localization.AtPrime P)
        (Localization.AtPrime P ⧸ J.map (algebraMap B (Localization.AtPrime P))) =
      (normalizedFactors J).count P := by
  by_cases hJP : J ≤ P
  · have hP0 : P ≠ ⊥ := ne_bot_of_le_ne_bot hJ hJP
    have : P.IsMaximal := IsPrime.isMaximal ‹_› hP0
    have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hP0
      (Localization.AtPrime P)
    -- `J = P ^ v * Q` with `Q` prime to `P`, so `J B_P` is the `v`-th power of the maximal ideal.
    obtain ⟨Q, hPQ, hJQ⟩ := eq_prime_pow_mul_coprime hJ P
    have hQP : ¬ Q ≤ P := fun h ↦ IsMaximal.ne_top ‹_› (by rwa [sup_of_le_left h] at hPQ)
    have hmap : J.map (algebraMap B (Localization.AtPrime P)) =
        IsLocalRing.maximalIdeal _ ^ (normalizedFactors J).count P := by
      conv_lhs => rw [hJQ]
      rw [Ideal.map_mul, Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal,
        IsLocalization.AtPrime.map_eq_top_of_not_le _ hQP, mul_top]
    rw [hmap, IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
  · -- Away from the primes containing `J`, both sides vanish.
    have hcount : (normalizedFactors J).count P = 0 :=
      Multiset.count_eq_zero.2 fun h ↦ hJP (le_of_dvd (dvd_of_mem_normalizedFactors h))
    rw [hcount, Nat.cast_zero, Module.length_eq_zero_iff, Submodule.Quotient.subsingleton_iff]
    exact IsLocalization.AtPrime.map_eq_top_of_not_le _ hJP

/-- **The length of `B ⧸ J` over a local base, for a Dedekind domain `B`.** If the Dedekind domain
`B` is integral over a local ring `A` and `J ≠ ⊥`, then
`length_A (B ⧸ J) = Σ_m v_m(J) · length_A (B ⧸ m)`, the sum over the maximal ideals `m` of `B`,
where `v_m(J)` is the multiplicity of `m` in the factorization of `J` and `length_A (B ⧸ m)` is
the residue degree `[κ(m) : κ(A)]` read as a length. -/
theorem length_quotient_eq_finsum_count_normalizedFactors_mul {A : Type*} [CommRing A]
    [IsLocalRing A] [Algebra A B] [Algebra.IsIntegral A B] {J : Ideal B} (hJ : J ≠ ⊥) :
    Module.length A (B ⧸ J) =
      ∑ᶠ m : MaximalSpectrum B,
        (normalizedFactors J).count m.asIdeal * Module.length A (B ⧸ m.asIdeal) := by
  -- A nonzero ideal of a Dedekind domain has Artinian quotient.
  obtain ⟨x, hxJ, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  have : IsArtinian B (B ⧸ J) := (isFiniteLength_iff_isNoetherian_isArtinian.1
    (TauCeti.isFiniteLength_quotient_of_nonZeroDivisor_mem J hxJ
      (mem_nonZeroDivisors_of_ne_zero hx0))).2
  have : IsArtinianRing (B ⧸ J) := isArtinian_of_tower B inferInstance
  rw [length_quotient_eq_finsum_length_localization J]
  refine finsum_congr fun m ↦ ?_
  rw [length_localization_quotient_map_eq_count_normalizedFactors hJ,
    MaximalSpectrum.length_residueField_localization_eq]

end Dedekind

end Ideal

open scoped nonZeroDivisors in
open Submodule in
/-- Over a Dedekind domain, for a nonzero ideal `J`, the length of `J / IJ` is the length of
`O / I`. -/
theorem Ideal.length_quotient_smul_top_eq {O : Type*} [CommRing O] [IsDedekindDomain O]
    {J : Ideal O} (hJ : J ≠ ⊥) (I : Ideal O) :
    Module.length O (↥J ⧸ I • (⊤ : Submodule O J)) = Module.length O (O ⧸ I) := by
  rcases eq_or_ne I ⊥ with rfl | hI
  · rw [bot_smul, (quotEquivOfEqBot (⊥ : Submodule O J) rfl).length_eq,
      (quotEquivOfEqBot (⊥ : Submodule O O) rfl).length_eq]
    -- `O` embeds in `J` as `r ↦ r • x` for a nonzero `x ∈ J`, and `J` embeds in `O`.
    obtain ⟨x, hxJ, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
    refine le_antisymm (Module.length_le_of_injective J.subtype J.injective_subtype)
      (Module.length_le_of_injective (LinearMap.toSpanSingleton O J ⟨x, hxJ⟩) fun r s h ↦ ?_)
    have h' : r * x = s * x := by simpa using congrArg Subtype.val h
    exact mul_right_cancel₀ hx0 h'
  let F := FractionalIdeal O⁰ (FractionRing O)
  have hle (L : Ideal O) : (↑(I * L) : F) ≤ (L : F) := by
    simpa only [FractionalIdeal.coeIdeal_le_coeIdeal] using (Ideal.mul_le_right : I * L ≤ L)
  -- Transport the quotient along the embedding of an integral ideal in the fraction field.
  have hlength (L : Ideal O) :
      Module.length O (↥L ⧸ I • (⊤ : Submodule O L)) =
        Module.length O ((L : F) ⧸
          (↑(I * L) : F).coeToSubmodule.comap (L : F).coeToSubmodule.subtype) := by
    let e : L ≃ₗ[O] (L : F) :=
      equivMapOfInjective (Algebra.linearMap O (FractionRing O))
        (IsFractionRing.injective O (FractionRing O)) L
    refine (Submodule.Quotient.equiv _ _ e ?_).length_eq
    rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]
    apply map_injective_of_injective (injective_subtype _)
    have hsub : (↑(I * L) : F).coeToSubmodule ≤ (L : F).coeToSubmodule :=
      FractionalIdeal.coeToSubmodule_le_coeToSubmodule.mpr (hle L)
    rw [Submodule.map_smul'', Submodule.map_top, range_subtype, map_comap_subtype,
      inf_of_le_right hsub]
    simp only [FractionalIdeal.coeToSubmodule_coeIdeal, IsLocalization.coeSubmodule,
      ← map_smul'', Ideal.smul_eq_mul]
  have he := (FractionalIdeal.quotientEquiv (J : F) (↑(I * J) : F) (1 : F) (I : F)
    (by rw [one_mul, FractionalIdeal.coeIdeal_mul, mul_comm])
    (hle J) FractionalIdeal.coeIdeal_le_one
    (FractionalIdeal.coeIdeal_ne_zero.mpr hI) (FractionalIdeal.coeIdeal_ne_zero.mpr hJ)).length_eq
  rw [← FractionalIdeal.coeIdeal_top] at he
  have htop := hlength (⊤ : Ideal O)
  rw [Ideal.mul_top I] at htop
  rw [hlength J, he, ← htop,
    TauCeti.length_quotient_smul_top_congr (LinearEquiv.ofTop _ rfl) I,
    Ideal.smul_eq_mul]
  rw [Ideal.mul_top I]

namespace TauCeti

/-- Over a Dedekind domain, the length of `E / IE` for a finite torsion-free module is
the rank of `E` times the length of `O / I`. -/
theorem length_quotient_smul_top_eq_finrank_mul {O E : Type*} [CommRing O]
    [IsDedekindDomain O] [AddCommGroup E] [Module O E] [Module.Finite O E]
    [Module.IsTorsionFree O E] (I : Ideal O) :
    Module.length O (E ⧸ I • (⊤ : Submodule O E)) =
      (Module.finrank O E : ℕ∞) * Module.length O (O ⧸ I) := by
  classical
  obtain ⟨J, hJ, ⟨e⟩⟩ := Module.exists_linearEquiv_pi_ideal O (FractionRing O) E
  rw [length_quotient_smul_top_congr e I, length_pi_quotient_smul_top,
    Finset.sum_congr rfl fun i _ ↦ Ideal.length_quotient_smul_top_eq (hJ i) I,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    (TensorProduct.isBaseChange O E (FractionRing O)).finrank_eq]

end TauCeti

namespace LinearMap

/-- Over a Dedekind domain, if `ker f ≤ K` and `I • N ≤ K`, then the colength of `K` is at most
the colength of `I` times the rank of the finite torsion-free codomain of `f`. -/
theorem length_quotient_le_finrank_mul_length_of_ker_le
    {O N E : Type*} [CommRing O] [IsDedekindDomain O] [AddCommGroup N] [Module O N]
    [AddCommGroup E] [Module O E] [Module.Finite O E] [Module.IsTorsionFree O E]
    (f : N →ₗ[O] E) (K : Submodule O N) (hker : f.ker ≤ K) (I : Ideal O)
    (hK : I • (⊤ : Submodule O N) ≤ K) :
    Module.length O (N ⧸ K) ≤ (Module.finrank O E : ℕ∞) * Module.length O (O ⧸ I) := by
  let e := f.quotKerEquivRange
  let g := f.range.subtype.comp e.toLinearMap
  have hg : Function.Injective g := f.range.injective_subtype.comp e.injective
  have := Module.Finite.of_injective g hg
  have := hg.moduleIsTorsionFree g (map_smul g)
  rw [← (f.ker.quotientQuotientEquivQuotient K hker).length_eq]
  have hmap : I • (⊤ : Submodule O (N ⧸ f.ker)) ≤ K.map f.ker.mkQ := by
    simpa only [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ] using
      Submodule.map_mono (f := f.ker.mkQ) hK
  refine (Module.length_le_of_surjective _ (Submodule.factor_surjective hmap)).trans ?_
  refine (TauCeti.length_quotient_smul_top_eq_finrank_mul I).le.trans ?_
  gcongr
  exact g.finrank_le_finrank_of_injective hg

end LinearMap
