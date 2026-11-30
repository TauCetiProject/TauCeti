/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.RingTheory.Length
public import TauCeti.RingTheory.KrullDimension.Module
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Localization.Finiteness
import TauCeti.RingTheory.Artinian.FiniteLength

/-!
# Finite length on the support of a module

A finite module over a Noetherian ring has finite length precisely when its support has
dimension at most zero (`Module.isFiniteLength_iff_supportDim_le_zero`). Localizing at a minimal
prime of its support therefore gives a finite length, the multiplicity of that irreducible component
in the module cycle. Over a local ring, an ideal `I ≤ 𝔪` for which `M ⧸ I • ⊤` has finite length
pushes forward to an ideal of definition in `R ⧸ annihilator R M`
(`Module.radical_map_quotientAnnihilator_eq_maximalIdeal`).
See [Stacks Project, Section 42.10](https://stacks.math.columbia.edu/tag/02QV).
-/

public section

namespace Module

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- A finite module of finite length has support of dimension at most zero. -/
theorem supportDim_le_zero_of_isFiniteLength (hfl : IsFiniteLength R M) : supportDim R M ≤ 0 := by
  have : IsArtinianRing (R ⧸ annihilator R M) := TauCeti.isArtinianRing_quotient_annihilator hfl
  rw [supportDim_eq_ringKrullDim_quotient_annihilator, ← Nat.cast_zero (R := WithBot ℕ∞),
    ← Ring.krullDimLE_iff, ← isArtinianRing_iff_krullDimLE_zero]
  infer_instance

/-- Over a local ring, if `M` is finite and `M / I M` has finite length for an ideal `I ≤ 𝔪`
such that `R / Ann(M)` is local, then the image of `I` in `R / Ann(M)` has radical the maximal
ideal. -/
theorem radical_map_quotientAnnihilator_eq_maximalIdeal [IsLocalRing R]
    [IsLocalRing (R ⧸ annihilator R M)] {I : Ideal R} (hI : I ≤ IsLocalRing.maximalIdeal R)
    (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M)))) :
    (I.map (Ideal.Quotient.mk (annihilator R M))).radical =
      IsLocalRing.maximalIdeal (R ⧸ annihilator R M) := by
  have hne : annihilator R M ≠ ⊤ := fun htop ↦
    not_subsingleton (R ⧸ annihilator R M) ((Ideal.Quotient.subsingleton_iff).mpr htop)
  have : Nontrivial M :=
    not_subsingleton_iff_nontrivial.mp (annihilator_eq_top_iff.not.mp hne)
  let π := Ideal.Quotient.mk (annihilator R M)
  have hI_le : I.map π ≤ IsLocalRing.maximalIdeal (R ⧸ annihilator R M) := by
    rw [← IsLocalRing.map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective]
    exact Ideal.map_mono hI
  refine le_antisymm
    ((IsLocalRing.maximalIdeal.isMaximal _).isPrime.radical_le_iff.mpr hI_le) ?_
  rw [Ideal.radical_eq_sInf, le_sInf_iff]
  intro P ⟨hIP, hP⟩
  have hp : (P.comap π).IsPrime := hP.comap π
  have hann_p : annihilator R M ≤ P.comap π :=
    (Ideal.mk_ker (I := annihilator R M)).symm.trans_le (Ideal.ker_le_comap π)
  have hp_supp : (⟨P.comap π, hp⟩ : PrimeSpectrum R) ∈
      support R (M ⧸ (I • (⊤ : Submodule R M))) := by
    rw [support_quotient]
    exact ⟨mem_support_iff_of_finite.mpr hann_p,
      (PrimeSpectrum.mem_zeroLocus _ _).mpr (Ideal.map_le_iff_le_comap.mp hIP)⟩
  have hm_supp : IsLocalRing.closedPoint R ∈ support R (M ⧸ (I • (⊤ : Submodule R M))) := by
    rw [support_quotient]
    exact ⟨IsLocalRing.closedPoint_mem_support R M, (PrimeSpectrum.mem_zeroLocus _ _).mpr hI⟩
  have hmax := Order.krullDim_nonpos_iff_forall_isMax.mp
    (supportDim_le_zero_of_isFiniteLength hM) ⟨⟨P.comap π, hp⟩, hp_supp⟩
  have hp_eq : P.comap π = IsLocalRing.maximalIdeal R :=
    le_antisymm (IsLocalRing.le_maximalIdeal hp.ne_top)
      (hmax (b := ⟨IsLocalRing.closedPoint R, hm_supp⟩) (IsLocalRing.le_maximalIdeal hp.ne_top))
  rw [← Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective P, hp_eq,
    IsLocalRing.map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective]

section Noetherian

variable [IsNoetherianRing R]

/-- A finite module over a Noetherian ring has finite length exactly when its support has
dimension at most zero. This includes the zero module, whose support is empty. -/
theorem isFiniteLength_iff_supportDim_le_zero : IsFiniteLength R M ↔ supportDim R M ≤ 0 := by
  refine ⟨supportDim_le_zero_of_isFiniteLength, fun h ↦ ?_⟩
  rw [supportDim_eq_ringKrullDim_quotient_annihilator, ← Nat.cast_zero (R := WithBot ℕ∞),
    ← Ring.krullDimLE_iff,
    ← isArtinianRing_iff_krullDimLE_zero (R := R ⧸ annihilator R M)] at h
  let _ := quotientAnnihilator (R := R) (M := M)
  have : Module.Finite (R ⧸ annihilator R M) M := .of_restrictScalars_finite R _ M
  rw [← length_ne_top_iff, length_eq_of_surjective (R := R ⧸ annihilator R M)
    Ideal.Quotient.mk_surjective]
  exact length_ne_top

/-- At a minimal prime of its support a finite module has finite length over the local ring. -/
theorem isFiniteLength_localizedModule_of_mem_minimalPrimes {p : Ideal R}
    (hp : p ∈ (annihilator R M).minimalPrimes) :
    let _ := hp.isPrime
    IsFiniteLength (Localization.AtPrime p) (LocalizedModule.AtPrime p M) := by
  intro hpPrime
  exact isFiniteLength_iff_supportDim_le_zero.2
    ((supportDim_localizedModule_nonpos_iff hp.1.2).2 hp)

/-- Under a finite bound on the support dimension, all local lengths in that dimension are
finite, including the zero lengths off the support. -/
theorem isFiniteLength_localizedModule_of_ringKrullDim_quotient_eq {d : ℕ}
    (hM : supportDim R M ≤ d) {p : PrimeSpectrum R} (hd : ringKrullDim (R ⧸ p.asIdeal) = d) :
    IsFiniteLength (Localization.AtPrime p.asIdeal) (LocalizedModule.AtPrime p.asIdeal M) := by
  by_cases hp : p ∈ support R M
  · exact isFiniteLength_localizedModule_of_mem_minimalPrimes
      (mem_minimalPrimes_annihilator_of_ringKrullDim_quotient_eq hM hp hd)
  · have := notMem_support_iff.mp hp
    simp [← length_ne_top_iff]

end Noetherian

end Module
