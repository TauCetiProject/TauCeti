/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.LinearAlgebra.Submodule.Zeta
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.RingTheory.DiscreteValuationRing.SubmoduleCount
import TauCeti.RingTheory.LocalRing.SubmoduleZeta

/-!
# The submodule zeta function over a discrete valuation ring

Let `O` be a discrete valuation ring whose residue field is finite with `q` elements. Sorted by
colength (`Module.submoduleZeta_eq_tsum_length`), the submodule zeta function
`ζ_M(s) = ∑_L [M : L]^(-s)` of an `O`-module `M` is `∑_e s_M(e) q^(-e s)`, where `s_M(e)` is the
number of submodules of colength `e`. For `M = O` there is exactly one ideal of each colength,
so `ζ_O(s) = ∑_e q^(-e s) = (1 - q^(-s))⁻¹`. For `M` free of rank `r`, the bound
`s_M(e) ≤ q^(e r)` (`TauCeti.IsDiscreteValuationRing.card_submodule_length_quotient_le_pow`)
compares the series termwise and gives `ζ_M(r + μ) ≤ ζ_O(μ)`.

## Main results

* `Module.submoduleZeta_self_eq_tsum`: `ζ_O(s) = ∑_e q^(-e s)`.
* `Module.submoduleZeta_self_eq_inv`: `ζ_O(s) = (1 - q^(-s))⁻¹`.
* `Module.submoduleZeta_finrank_add_le`: for a free `O`-module `M` of finite rank `r` and every
  `μ`, `ζ_M(r + μ) ≤ ζ_O(μ)`, over any discrete valuation ring (if the residue field is
  infinite, both sides are `1`).

## References

* Compare `Module.submoduleZeta_pi_le` (`TauCeti.LinearAlgebra.Submodule.Zeta`), which bounds
  `ζ_{R^r}(r + μ) ≤ ζ_R(μ)^r` by induction on the rank when every left ideal of finite index of
  `R` is principal; the bound `ζ_M(r + μ) ≤ ζ_O(μ)` here is the local one, by colength.
-/

public section

open IsLocalRing TauCeti.IsDiscreteValuationRing
open scoped ENNReal

namespace Module

variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

section Finite

variable [Finite (ResidueField O)]

/-- **The submodule zeta function of a discrete valuation ring.** If the residue field of the
discrete valuation ring `O` is finite with `q` elements, then `ζ_O(s) = ∑_e q^(-e s)`: there is
exactly one ideal of each colength `e`. -/
theorem submoduleZeta_self_eq_tsum (s : ℕ) :
    submoduleZeta O O s = ∑' e : ℕ, (Nat.card (ResidueField O) : ℝ≥0∞)⁻¹ ^ (e * s) := by
  rw [submoduleZeta_eq_tsum_length]
  refine tsum_congr fun e ↦ ?_
  -- The ideals of colength `e` are counted by `[e + 0, 0]_q = 1`.
  have h_card : Nat.card {I : Submodule O O // length O (O ⧸ I) = e} = 1 := by
    rw [card_submodule_length_quotient_eq_gaussianBinomial (finrank_self O),
      TauCeti.gaussianBinomial_zero_right]
  have := Nat.finite_of_card_ne_zero (h_card ▸ one_ne_zero)
  simp [ENat.card_eq_coe_natCard, h_card]

/-- If the residue field of the discrete valuation ring `O` is finite with `q` elements, then
`ζ_O(s) = (1 - q^(-s))⁻¹`; for `s = 0` both sides are `∞`. -/
theorem submoduleZeta_self_eq_inv (s : ℕ) :
    submoduleZeta O O s = (1 - (Nat.card (ResidueField O) : ℝ≥0∞)⁻¹ ^ s)⁻¹ := by
  simp_rw [submoduleZeta_self_eq_tsum, mul_comm _ s, pow_mul, ENNReal.tsum_geometric]

end Finite

variable {O} {M : Type*} [AddCommGroup M] [Module O M] [Module.Free O M] [Module.Finite O M]

/-- **The zeta function of a free module over a discrete valuation ring.** Let `O` be a discrete
valuation ring and `M` a free `O`-module of finite rank `r`. Then `ζ_M(r + μ) ≤ ζ_O(μ)` for every
`μ`. If the residue field is infinite, both sides are `1`. -/
theorem submoduleZeta_finrank_add_le (μ : ℕ) :
    submoduleZeta O M (finrank O M + μ) ≤ submoduleZeta O O μ := by
  cases finite_or_infinite (ResidueField O) with
  | inr _ => rw [submoduleZeta_eq_one_of_infinite, submoduleZeta_eq_one_of_infinite]
  | inl _ =>
  rw [submoduleZeta_eq_tsum_length, submoduleZeta_self_eq_tsum]
  refine tsum_le_tsum fun e ↦ ?_
  -- There are at most `q ^ (e r)` submodules of colength `e`.
  have h_card : (ENat.card {L : Submodule O M // length O (M ⧸ L) = e} : ℝ≥0∞) ≤
      (Nat.card (ResidueField O) : ℝ≥0∞) ^ (e * finrank O M) := by
    by_cases h : finrank O M = 0
    · have : Subsingleton M := (finrank_eq_zero_iff_of_free O M).1 h
      simpa [h] using (ENat.card_le_one_iff_subsingleton
        {L : Submodule O M // length O (M ⧸ L) = e}).2 inferInstance
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_one_of_ne_zero h
    have := finite_submodule_length_quotient_eq (O := O) (M := M) e
    rw [ENat.card_eq_coe_natCard, hj]
    exact_mod_cast card_submodule_length_quotient_le_pow hj e
  set q : ℝ≥0∞ := (Nat.card (ResidueField O) : ℝ≥0∞)
  have hq : q ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  calc _ ≤ q ^ (e * finrank O M) * q⁻¹ ^ (e * (finrank O M + μ)) := by gcongr
    _ = q⁻¹ ^ (e * μ) := by
      rw [mul_add, pow_add, ← mul_assoc, ← mul_pow,
        ENNReal.mul_inv_cancel hq (ENNReal.natCast_ne_top _)]
      simp

end Module
