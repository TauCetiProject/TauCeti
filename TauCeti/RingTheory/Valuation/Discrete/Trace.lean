/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.Discrete.HasExtension
public import TauCeti.RingTheory.DedekindDomain.Different.FractionalTrace
public import TauCeti.RingTheory.Valuation.Henselian
import TauCeti.RingTheory.Valuation.ValuationSubring
public import TauCeti.RingTheory.Valuation.Spectral
import Mathlib.RingTheory.Polynomial.Subring
import Mathlib.RingTheory.Polynomial.Tower

/-!
# Trace preimages for rank-one discrete valuations

The trace of a fractional power of the maximal ideal is characterized by the
normalized integer valuations on a finite separable extension. The different
exponent and ramification index give the exact rounded exponent, including
negative powers. The resulting valuation inequality applies without restricting
the residue field to be finite.

For a finite separable extension of a complete discretely normed ultrametric field,
the spectral valuation subring is the integral closure and is a finite module
over the base valuation subring. The general trace statements therefore apply
to the spectral valuation without additional finiteness hypotheses.
-/

open scoped nonZeroDivisors NNReal
open IsLocalRing FractionalIdeal

public section

namespace Valuation

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ) [v.IsRankOneDiscrete]

/-- Membership in a fractional power of the maximal ideal is equivalent to a lower bound
on the integer-normalized additive valuation, with zero allowed. -/
theorem mem_maximalIdeal_zpow_iff_normalizedRealAddVal {x : K} {n : ℤ} :
    x ∈ (maximalIdeal v.valuationSubring : FractionalIdeal v.valuationSubring⁰ K) ^ n ↔
      ((n : ℝ) : WithTop ℝ) ≤ v.normalizedRealAddVal x := by
  obtain ⟨π, hπ⟩ := exists_isUniformizer_of_isCyclic_of_nontrivial v
  have hP : (maximalIdeal v.valuationSubring : FractionalIdeal v.valuationSubring⁰ K) ^ n =
      spanSingleton v.valuationSubring⁰ ((π : K) ^ n) := by
    rw [hπ.is_generator, coeIdeal_span_singleton]
    rcases Int.eq_nat_or_neg n with ⟨m, hm | hm⟩ <;> rw [hm]
    · rw [zpow_natCast, zpow_natCast, map_pow]
      rfl
    · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, map_inv₀, map_pow]
      rfl
  have hπ0 : (π : K) ≠ 0 := by
    intro hz
    have := hπ.discreteNormalization_eq_exp_neg_one
    rw [hz, map_zero] at this
    exact WithZero.exp_ne_zero this.symm
  have hpow : v.normalizedRealAddVal ((π : K) ^ n) = ((n : ℝ) : WithTop ℝ) :=
    v.normalizedRealAddVal_eq_intCast_iff.mpr (by rw [map_zpow₀, hπ.val])
  rw [hP, ← hpow, v.normalizedRealAddVal_le_normalizedRealAddVal_iff, mem_spanSingleton]
  constructor
  · rintro ⟨z, rfl⟩
    rw [Subring.smul_def, smul_eq_mul, map_mul]
    exact mul_le_of_le_one_left' z.property
  · intro hx
    refine ⟨⟨x / (π : K) ^ n, ?_⟩, ?_⟩
    · rw [mem_valuationSubring_iff, map_div₀]
      exact div_le_one_of_le₀ hx zero_le
    · rw [Subring.smul_def, smul_eq_mul, div_mul_cancel₀ _ (zpow_ne_zero _ hπ0)]

section TorsionFree

variable {L Δ : Type*} [Field L] [LinearOrderedCommGroupWithZero Δ]
  [Algebra K L] (w : Valuation L Δ) [v.HasExtension w]

omit [v.IsRankOneDiscrete] in
/-- The extension of valuation rings inside a field extension is torsion-free. -/
theorem isTorsionFree_valuationSubring :
    Module.IsTorsionFree v.valuationSubring w.valuationSubring :=
  Module.IsTorsionFree.of_smul_eq_zero fun a b hab ↦ by
    rw [Algebra.smul_def] at hab
    rcases mul_eq_zero.mp hab with ha | hb
    · left
      apply Subtype.ext
      have ha' := congrArg Subtype.val ha
      rw [HasExtension.coe_algebraMap_valuationSubring_eq] at ha'
      exact (algebraMap K L).injective (by simpa using ha')
    · exact Or.inr hb

end TorsionFree

section Trace

variable {L Δ : Type*} [Field L] [LinearOrderedCommGroupWithZero Δ]
  [Algebra K L] (w : Valuation L Δ) [w.IsRankOneDiscrete] [v.HasExtension w]
  [Module.Finite v.valuationSubring w.valuationSubring]
  [Algebra.IsSeparable K L]

local instance : Module.IsTorsionFree v.valuationSubring w.valuationSubring :=
  isTorsionFree_valuationSubring v w

local notation "d" => multiplicity (maximalIdeal w.valuationSubring)
  (differentIdeal v.valuationSubring w.valuationSubring)
local notation "e" => w.ramificationIdx K

/-- An element of the base has an exact trace preimage with an assigned lower valuation
bound if and only if its own valuation is at least the rounded trace-ideal exponent. -/
theorem exists_trace_eq_iff_normalizedRealAddVal (m : ℤ) (y : K) :
    (∃ x : L, ((m : ℝ) : WithTop ℝ) ≤ w.normalizedRealAddVal x ∧
      Algebra.trace K L x = y) ↔
      (((((m + d) / e : ℤ) : ℝ) : WithTop ℝ)) ≤ v.normalizedRealAddVal y := by
  simp only [← mem_maximalIdeal_zpow_iff_normalizedRealAddVal]
  rw [← FractionalIdeal.mem_trace (A := v.valuationSubring),
    TauCeti.trace_maximalIdeal_zpow, ramificationIdx_eq_ideal_ramificationIdx v w]

/-- In the extension's integer normalization a trace gains at least the different exponent
with a rounding loss of at most the ramification index minus one. -/
theorem normalizedRealAddVal_add_different_le_trace_add (x : L) :
    w.normalizedRealAddVal x + d ≤
      w.normalizedRealAddVal (algebraMap K L (Algebra.trace K L x)) + (e - 1 : ℕ) := by
  rcases eq_or_ne (Algebra.trace K L x) 0 with ht | ht
  · simp [ht]
  have hx : x ≠ 0 := fun h ↦ ht (h ▸ map_zero _)
  obtain ⟨m, hm⟩ := w.exists_int_normalizedRealAddVal (w.ne_zero_iff.mpr hx)
  obtain ⟨n, hn⟩ := v.exists_int_normalizedRealAddVal (v.ne_zero_iff.mpr ht)
  have h := (exists_trace_eq_iff_normalizedRealAddVal v w m _).mp ⟨x, hm.ge, rfl⟩
  rw [hn, WithTop.coe_le_coe] at h
  have he : (0 : ℤ) < e := by exact_mod_cast HasExtension.ramificationIdx_pos v w
  have hdiv : (m + d) / e ≤ n := by exact_mod_cast h
  have hlt := (Int.ediv_lt_iff_lt_mul he).mp (Int.lt_add_one_iff.mpr hdiv)
  rw [hm, normalizedRealAddVal_algebraMap v w, hn]
  norm_cast
  rw [Nat.cast_sub (by omega : 1 ≤ e)]
  push_cast
  rw [nsmul_eq_mul]
  have hle : m + (d : ℤ) ≤ (n + 1) * (e : ℤ) - 1 := by omega
  rw [add_mul, one_mul] at hle
  have hleR : (m : ℝ) + d ≤ (n : ℝ) * e + e - 1 := by exact_mod_cast hle
  linarith

end Trace

section Henselian

variable {L Δ : Type*} [Field L] [LinearOrderedCommGroupWithZero Δ]
  [Algebra K L] (w : Valuation L Δ) [v.HasExtension w]
  [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]

/-- Over a henselian discretely valued field, the valuation ring in a finite separable
extension is finite over the base valuation ring. -/
theorem moduleFinite_valuationSubring_of_henselian :
    Module.Finite v.valuationSubring w.valuationSubring := by
  have hc : w.valuationSubring.comap (algebraMap K L) = v.valuationSubring := by
    rw [← valuationSubring_comap, ← isEquiv_iff_valuationSubring]
    exact (HasExtension.val_isEquiv_comap (vR := v) (vA := w)).symm
  have : IsIntegralClosure w.valuationSubring v.valuationSubring L :=
    { algebraMap_injective := Subtype.val_injective
      isIntegral_iff := by
        intro x
        rw [← ValuationSubring.mem_iff_isIntegral_of_comap_eq hc
          (Algebra.IsAlgebraic.isAlgebraic x)]
        exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.property⟩ }
  exact IsIntegralClosure.finite v.valuationSubring K L w.valuationSubring

end Henselian

end Valuation

namespace TauCeti

section Spectral

variable (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

local notation "v" => (NormedField.valuation (K := K))
local notation "w" => spectralValuation K L

/-- The valuation subring of the spectral valuation consists of the elements integral
over the valuation subring of the complete base. -/
theorem spectralValuation_valuationSubring_isIntegralClosure :
    IsIntegralClosure (w).valuationSubring (v).valuationSubring L := by
  refine ⟨Subtype.val_injective, fun {x} ↦ ?_⟩
  have hc : (w).valuationSubring.comap (algebraMap K L) = (v).valuationSubring := by
    rw [← Valuation.valuationSubring_comap, comap_spectralValuation]
  constructor
  · intro hx
    have hm : x ∈ (w).valuationSubring :=
      ((w).valuationSubring.mem_toSubring x).mp
        (((w).valuationSubring.integralClosure_toSubring_le_iff.mpr hc.ge)
          (Subalgebra.mem_toSubring.mpr ((mem_integralClosure_iff _ _).mpr hx)))
    exact ⟨⟨x, hm⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    have hP : (minpoly K (a : L)).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral (a : L))
    have hnorm : spectralNorm K L (a : L) ≤ 1 := by
      have ha := a.property
      rw [Valuation.mem_valuationSubring_iff] at ha
      rw [← coe_spectralValuation, ← NNReal.coe_one, NNReal.coe_le_coe]
      exact ha
    have hcoeff := (spectralValue_le_one_iff hP).mp hnorm
    have hsub : ((minpoly K (a : L)).coeffs : Set K) ⊆ (v).valuationSubring.toSubring := by
      intro c hc
      obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc
      exact_mod_cast hcoeff n
    refine ⟨_, (Polynomial.monic_toSubring _ _ hsub).mpr hP, ?_⟩
    have hh := congrArg (Polynomial.aeval (a : L)) (Polynomial.map_toSubring _ _ hsub)
    change Polynomial.aeval (a : L) (Polynomial.map (algebraMap (v).valuationSubring K)
      ((minpoly K (a : L)).toSubring (v).valuationSubring.toSubring hsub)) = _ at hh
    rw [Polynomial.aeval_map_algebraMap, minpoly.aeval] at hh
    exact hh

/-- In a finite separable extension of a complete discretely normed ultrametric field,
the spectral valuation subring is finite over the base valuation subring. -/
theorem spectralValuation_valuationSubring_moduleFinite
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [(NormedField.valuation (K := K)).IsRankOneDiscrete] :
    Module.Finite (v).valuationSubring (w).valuationSubring := by
  have := spectralValuation_valuationSubring_isIntegralClosure K L
  exact IsIntegralClosure.finite (v).valuationSubring K L (w).valuationSubring

variable [FiniteDimensional K L] [Algebra.IsSeparable K L]
  [(NormedField.valuation (K := K)).IsRankOneDiscrete]

local instance : Module.Finite (v).valuationSubring (w).valuationSubring :=
  spectralValuation_valuationSubring_moduleFinite K L
local instance : Module.IsTorsionFree (v).valuationSubring (w).valuationSubring :=
  Valuation.isTorsionFree_valuationSubring v w

local notation "d" =>
  multiplicity (maximalIdeal (Valuation.valuationSubring (spectralValuation K L)))
    (differentIdeal (Valuation.valuationSubring (NormedField.valuation (K := K)))
      (Valuation.valuationSubring (spectralValuation K L)))
local notation "e" => Valuation.ramificationIdx (spectralValuation K L) K

/-- Exact trace preimages for a finite separable extension of a complete discretely normed
ultrametric field, in the integer normalization of the two spectral valuations. -/
theorem exists_trace_eq_iff_spectral_normalizedRealAddVal (m : ℤ) (y : K) :
    (∃ x : L, ((m : ℝ) : WithTop ℝ) ≤ (w).normalizedRealAddVal x ∧
      Algebra.trace K L x = y) ↔
      (((((m + d) / e : ℤ) : ℝ) : WithTop ℝ)) ≤ (v).normalizedRealAddVal y := by
  exact Valuation.exists_trace_eq_iff_normalizedRealAddVal v w m y

/-- The different and rounding bound for the trace, expressed using the extension's
spectral valuation. -/
theorem spectral_normalizedRealAddVal_add_different_le_trace_add (x : L) :
    (w).normalizedRealAddVal x + d ≤
      (w).normalizedRealAddVal (algebraMap K L (Algebra.trace K L x)) + (e - 1 : ℕ) := by
  exact Valuation.normalizedRealAddVal_add_different_le_trace_add v w x

end Spectral

end TauCeti
