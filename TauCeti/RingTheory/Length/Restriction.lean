/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Spectrum.Maximal.Defs
import Mathlib.Algebra.GroupWithZero.Indicator
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.Data.ENat.BigOperators
import Mathlib.RingTheory.Support
import TauCeti.RingTheory.Artinian.FiniteLength
import TauCeti.RingTheory.Ideal.Quotient.Semilocal
import TauCeti.RingTheory.Length

/-!
# Length under restriction of scalars as a sum of local lengths

For a finite-length module over a commutative ring, each simple factor contributes
at a single maximal ideal. Its weight is the length of the residue field over the base.
For quotients of a Dedekind domain by a nonzero ideal the local lengths are the exponents
in its factorization. For a finite algebra over a local ring the weights are residue degrees,
as in the pushforward of cycles.

Adapted under Apache 2.0 from the GromovWitten contributors’
[`Algebra/OrderSemilocal.lean`](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/Algebra/OrderSemilocal.lean#L366-L432).
The base ring acting through the scalar tower need not be commutative or local.
The weights may be infinite.
-/

public section

variable {B M : Type*} [CommRing B] [AddCommGroup M] [Module B M]

/-- A finite-length module has nonzero local length at only finitely many maximal ideals. -/
theorem IsFiniteLength.finite_support_length_localizedModule (h : IsFiniteLength B M) :
    (Function.support fun m : MaximalSpectrum B ↦ Module.length
      (Localization.AtPrime m.asIdeal) (LocalizedModule.AtPrime m.asIdeal M)).Finite := by
  have := TauCeti.isArtinianRing_quotient_annihilator h
  refine ((Module.annihilator B M).finite_setOfPred_isMaximal_and_le.preimage
    (f := MaximalSpectrum.asIdeal) (fun _ _ _ _ ↦ MaximalSpectrum.ext)).subset fun m hm ↦ ?_
  exact ⟨m.isMaximal, Module.annihilator_le_of_mem_support (p := ⟨m.asIdeal, inferInstance⟩)
    (Module.mem_support_iff.mpr (Module.length_pos_iff.mp (pos_of_ne_zero hm)))⟩

variable (A : Type*) [Ring A] [Module A B] [IsScalarTower A B B]

/-- For a module of finite length over `B`, its length over `A` is the sum of its local
lengths weighted by the lengths of the residue fields over `A`. -/
theorem IsFiniteLength.length_eq_finsum_length_localizedModule (h : IsFiniteLength B M)
    [modA : Module A M] [IsScalarTower A B M] :
    Module.length A M = ∑ᶠ m : MaximalSpectrum B,
      Module.length (Localization.AtPrime m.asIdeal) (LocalizedModule.AtPrime m.asIdeal M) *
        Module.length A (B ⧸ m.asIdeal) := by
  revert modA
  induction h using IsFiniteLength.rec with
  | of_subsingleton =>
    intro _ _
    rw [Module.length_eq_zero]
    exact (finsum_eq_zero_of_forall_eq_zero fun m ↦ by rw [Module.length_eq_zero, zero_mul]).symm
  | @of_simple_quotient M _ _ T hs ht ih =>
    intro _ _
    obtain ⟨p, hp, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hs
    let q : MaximalSpectrum B := ⟨p, hp⟩
    have hQ : IsFiniteLength B (M ⧸ T) := Module.length_ne_top_iff.mp Module.length_ne_top
    -- The simple quotient is supported at the single maximal ideal `q`.
    have he (m : MaximalSpectrum B) :
        Module.length (Localization.AtPrime m.asIdeal) (LocalizedModule.AtPrime m.asIdeal (M ⧸ T)) =
          Module.length (Localization.AtPrime m.asIdeal)
            (LocalizedModule.AtPrime m.asIdeal (B ⧸ p)) :=
      -- Comapping along the identity leaves the prime complement unchanged.
      e.length_localizedModule_comap m.asIdeal
    have hsimple : Module.length A (M ⧸ T) = ∑ᶠ m : MaximalSpectrum B,
        Module.length (Localization.AtPrime m.asIdeal) (LocalizedModule.AtPrime m.asIdeal (M ⧸ T)) *
          Module.length A (B ⧸ m.asIdeal) := by
      rw [finsum_eq_single _ q, he, (e.restrictScalars A).length_eq]
      · rw [Ideal.length_localizedModule_quotient_eq_one, one_mul]
      intro m hm
      rw [he, Ideal.length_localizedModule_quotient_eq_zero _ fun hle ↦
        hm (MaximalSpectrum.ext (hp.eq_of_le m.isMaximal.ne_top hle).symm), zero_mul]
    rw [(T.restrictScalars A).length_eq_length_add_length_quotient,
      ((Submodule.restrictScalarsEquiv A B M T).restrictScalars A).length_eq,
      (Submodule.Quotient.restrictScalarsEquiv A T).length_eq, ih, hsimple,
      ← finsum_add_distrib
        (ht.finite_support_length_localizedModule.subset (Function.support_mul_subset_left _ _))
        (hQ.finite_support_length_localizedModule.subset (Function.support_mul_subset_left _ _))]
    refine finsum_congr fun m ↦ ?_
    rw [← add_mul, (T.localized m.asIdeal.primeCompl).length_eq_length_add_length_quotient,
      (T.localizedEquiv m.asIdeal.primeCompl).length_eq,
      (localizedQuotientEquiv m.asIdeal.primeCompl T).length_eq]

section

variable (k : Type*) [DivisionRing k] [Module k B] [IsScalarTower k B B]
  [Module k M] [IsScalarTower k B M] [Module.Finite k M]

/-- The dimension of a finite-dimensional module over a division ring is the sum of its
local lengths over the intermediate commutative ring, weighted by the dimensions of the
residue fields. Only finitely many local lengths are nonzero. -/
theorem TauCeti.Module.finrank_eq_finsum_length_localizedModule :
    Module.finrank k M = ∑ᶠ m : MaximalSpectrum B,
      (Module.length (Localization.AtPrime m.asIdeal)
        (LocalizedModule.AtPrime m.asIdeal M)).toNat * Module.finrank k (B ⧸ m.asIdeal) := by
  classical
  have h : IsFiniteLength B M :=
    TauCeti.isFiniteLength_of_tower k (TauCeti.isFiniteLength_of_finite k M)
  let s := h.finite_support_length_localizedModule.toFinset
  have hs := h.length_eq_finsum_length_localizedModule k
  rw [Module.length_eq_finrank, finsum_eq_sum_of_support_subset _ (s := s) (by
    intro m hm
    exact h.finite_support_length_localizedModule.mem_toFinset.mpr (left_ne_zero_of_mul hm))] at hs
  rw [finsum_eq_sum_of_support_subset _ (s := s) (by
    intro m hm
    exact h.finite_support_length_localizedModule.mem_toFinset.mpr (fun he ↦ hm (by simp [he])))]
  have hfin := ENat.sum_ne_top.mp (hs ▸ ENat.natCast_ne_top _)
  simpa only [ENat.toNat_natCast, ENat.toNat_mul, Module.length_eq_rank, Cardinal.toNat_toENat,
    Module.finrank] using (congrArg ENat.toNat hs).trans (ENat.toNat_sum hfin)

end
