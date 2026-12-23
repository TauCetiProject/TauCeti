/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Teichmuller
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.Algebra.Ring.Frobenius.Lift
import TauCeti.GroupTheory.Perm.Semiconj
import TauCeti.RingTheory.LocalRing.ResidueField.Map
import TauCeti.RingTheory.RootsOfUnity.MinimalPeriod

/-!
# Teichmüller lifts and the inverse of reduction on perfection

The inverse of `Perfection.quotientMulEquiv` commutes with shifting compatible root sequences.
Its `n`-th coordinate is therefore the Teichmüller map applied after `n` shifts. These formulas
extend Mathlib's zeroth-coordinate formula `Perfection.coeff_zero_symm_quotientMulEquiv`.

The Teichmüller map is natural (`Perfection.teichmuller₀_map`): a ring homomorphism `f : R →+* S`
carrying `I` into `J`, between `I`-adically and `J`-adically complete rings, intertwines
`teichmuller₀ p I` and `teichmuller₀ p J` with the induced map of perfections, because `f`
preserves the congruences characterising the Teichmüller lifts.

In particular, an endomorphism of a complete local ring which lifts a power of the Frobenius of an
algebraically closed residue field has elements of every minimal period `n ≥ 1`, namely Teichmüller
lifts (`TauCeti.IsLocalRing.exists_minimalPeriod_eq`).
-/

public section

namespace Perfection

variable {p : ℕ} {R : Type*} [CommRing R] [Fact p.Prime] {I : Ideal R}
  [CharP (R ⧸ I) p] [IsAdicComplete I R]

/-- Reduction on perfection commutes with shifting the root sequence. -/
@[simp]
theorem quotientMulEquiv_symm_powMulEquiv (z : Perfection R p) :
    quotientMulEquiv p I ((powMulEquiv (Perfection R p) p).symm z) =
      (powMulEquiv (Perfection (R ⧸ I) p) p).symm (quotientMulEquiv p I z) := by
  apply Perfection.ext
  intro n
  simp only [← coeffMonoidHom_eq_coeff, coeffMonoidHom_symm_powMulEquiv,
    coeff_quotientMulEquiv]
  exact (coeff_quotientMulEquiv z (n + 1)).symm

/-- The inverse of reduction on perfection commutes with shifting the root sequence. -/
theorem semiconj_symm_quotientMulEquiv_pthRootMonoidHom :
    Function.Semiconj (quotientMulEquiv p I).symm
      (pthRootMonoidHom (R ⧸ I) p) (pthRootMonoidHom R p) := by
  intro y
  apply (quotientMulEquiv p I).injective
  simp only [coe_pthRootMonoidHom_eq_powMulEquiv_symm,
    quotientMulEquiv_symm_powMulEquiv, MulEquiv.apply_symm_apply]

/-- The `n`-th coordinate of inverse reduction is Teichmüller after `n` shifts. -/
@[simp]
theorem coeffMonoidHom_symm_quotientMulEquiv (x : Perfection (R ⧸ I) p) (n : ℕ) :
    coeffMonoidHom R p n ((quotientMulEquiv p I).symm x) =
      teichmuller₀ p I ((pthRootMonoidHom (R ⧸ I) p)^[n] x) := by
  have hc := coeffMonoidHom_iterate_symm_powMulEquiv
    ((quotientMulEquiv p I).symm x) 0 n
  rw [Nat.zero_add, ← coe_pthRootMonoidHom_eq_powMulEquiv_symm,
    ← semiconj_symm_quotientMulEquiv_pthRootMonoidHom.iterate_right n x,
    coeff_zero_symm_quotientMulEquiv] at hc
  exact hc.symm

variable {S : Type*} [CommRing S] {J : Ideal S} [CharP (S ⧸ J) p] [IsAdicComplete J S]

/-- **Naturality of the Teichmüller map**: a ring homomorphism `f : R →+* S` carrying `I` into `J`
satisfies `teichmuller₀ p J (Perfection.map p (Ideal.quotientMap J f h) x) =
f (teichmuller₀ p I x)`. -/
theorem teichmuller₀_map (f : R →+* S) (h : I ≤ J.comap f) (x : Perfection (R ⧸ I) p) :
    teichmuller₀ p J (map p (Ideal.quotientMap J f h) x) = f (teichmuller₀ p I x) := by
  refine teichmuller₀_spec fun n ↦ ⟨f (coeff _ p n x).out, ?_, ?_⟩
  · rw [coeff_map, ← Ideal.Quotient.mk_out (coeff _ p n x), Ideal.quotientMap_mk,
      Ideal.Quotient.mk_out]
  · have hI := SModEq.sub_mem.mp
      (teichmuller₀_sModEq (x := x) (n := n) (Ideal.Quotient.mk_out _)).symm
    rw [SModEq.sub_mem, ← map_pow, ← map_sub]
    -- `f` carries `I ^ (n + 1)` into `(I.map f) ^ (n + 1) ≤ J ^ (n + 1)`
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr h) _ <|
      Ideal.map_pow f I _ ▸ Ideal.mem_map_of_mem f hI

end Perfection

open Function IsLocalRing in
/-- **Elements of every period.** Let `O` be a complete local ring with algebraically closed residue
field of characteristic `p`, and let `φ` be an endomorphism of `O` which lifts the `p ^ f`-power
Frobenius, with `f ≠ 0`. Then `φ` has an element of minimal period `n` for every `n ≠ 0`. -/
theorem TauCeti.IsLocalRing.exists_minimalPeriod_eq {O : Type*} [CommRing O] [IsLocalRing O]
    {p f : ℕ} [Fact p.Prime] [CharP (ResidueField O) p] [IsAlgClosed (ResidueField O)]
    [IsAdicComplete (maximalIdeal O) O] {φ : O →+* O} (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) {n : ℕ} (hn : n ≠ 0) :
    ∃ x, minimalPeriod φ x = n := by
  obtain ⟨ξ, hξ⟩ := IsSepClosed.exists_minimalPeriod_pow_eq (ResidueField O)
    (Nat.one_lt_pow hf (Fact.out : p.Prime).one_lt) (by simp [hf]) hn
  have hφn (x : O) : residue O ((φ ^ n) x) = residue O x ^ p ^ (f * n) := by
    rw [(residue O).map_pow_endomorphism_apply hφ, ← pow_mul]
  have h𝔪 : maximalIdeal O ≤ (maximalIdeal O).comap (φ ^ n) :=
    Ideal.map_le_iff_le_comap.1 <| map_maximalIdeal_le_of_residue_eq
      (τ := iterateFrobenius (ResidueField O) p (f * n)) fun x ↦ by rw [hφn, iterateFrobenius_def]
  -- the sequence `x` of the `p ^ m`-th roots of `ξ`, whose Teichmüller lift has period `n`.
  -- `Perfection.teichmuller₀` is stated for quotients by ideals, so here `ξ`, and
  -- below `hφn w` and `hξ'`, are read in `O ⧸ maximalIdeal O`, which is `ResidueField O` by
  -- definition
  have : CharP (O ⧸ maximalIdeal O) p := inferInstanceAs (CharP (ResidueField O) p)
  have : PerfectRing (O ⧸ maximalIdeal O) p := inferInstanceAs (PerfectRing (ResidueField O) p)
  obtain ⟨x, hx⟩ := Perfection.coeff_surjective (surjective_frobenius (O ⧸ maximalIdeal O) p) 0 ξ
  have hT : residue O (Perfection.teichmuller₀ p (maximalIdeal O) x) = ξ := by
    rw [residue_def, Perfection.mk_teichmuller₀, hx]
  have hξ' : ξ ^ p ^ (f * n) = ξ := by
    simpa [hξ, IsPeriodicPt, IsFixedPt, pow_iterate, ← pow_mul] using
      isPeriodicPt_minimalPeriod (· ^ p ^ f) ξ
  have hmap : Perfection.map p (Ideal.quotientMap (maximalIdeal O) (φ ^ n) h𝔪) x = x := by
    refine Perfection.ext fun m ↦ (bijective_iterateFrobenius (O ⧸ maximalIdeal O) p m).injective ?_
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (Perfection.coeff _ p m x)
    have hw' : Ideal.quotientMap (maximalIdeal O) (φ ^ n) h𝔪 (Perfection.coeff _ p m x) =
        Perfection.coeff _ p m x ^ p ^ (f * n) := by
      rw [← hw, Ideal.quotientMap_mk]
      exact hφn w
    rw [iterateFrobenius_def, iterateFrobenius_def, Perfection.coeff_map, hw', pow_right_comm,
      ← Perfection.coeffMonoidHom_eq_coeff, Perfection.coeffMonoidHom_pow_p_pow_self,
      Perfection.coeffMonoidHom_eq_coeff, hx]
    exact hξ'
  have hper := Perfection.teichmuller₀_map (φ ^ n) h𝔪 x
  rw [hmap, RingHom.coe_pow] at hper
  refine ⟨_, Nat.dvd_antisymm (IsPeriodicPt.minimalPeriod_dvd hper.symm) ?_⟩
  have hsemi : Semiconj (residue O) φ (· ^ p ^ f) := hφ
  rw [← hξ, ← hT]
  exact hsemi.minimalPeriod_dvd _
