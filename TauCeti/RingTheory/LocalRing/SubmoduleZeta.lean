/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import TauCeti.LinearAlgebra.Submodule.Zeta
import TauCeti.RingTheory.Length.Card.Quot

/-!
# The submodule zeta function over a local ring, sorted by colength

Let `A` be a local ring whose residue field is finite with `q` elements, and `M` an `A`-module.
A submodule `L` of `M` has finite index exactly when `M ⧸ L` has finite length `e`, and then its
index is `q ^ e`. Sorting the submodules of finite index by this colength writes the submodule
zeta function `ζ_M(s) = ∑_L [M : L]^(-s)` as the series `∑_e s_M(e) q^(-e s)`, where `s_M(e)` is
the number of submodules of colength `e`, read in `ℕ∞` since it may be infinite.

If the residue field is infinite, a finite quotient of `M` has length `0`, so `M` is its only
submodule of finite index and `ζ_M(s) = 1`.

## Main results

* `Module.submoduleZeta_eq_tsum_length`: over a local ring whose residue field is finite with `q`
  elements, `ζ_M(s) = ∑_e s_M(e) q^(-e s)`.
* `Module.submoduleZeta_eq_one_of_infinite`: over a local ring whose residue field is infinite,
  `ζ_M(s) = 1`.

## References

* Compare `Module.submoduleZeta_pi_le` (`TauCeti.LinearAlgebra.Submodule.Zeta`), which bounds
  `ζ_{R^r}(r + μ) ≤ ζ_R(μ)^r` by induction on the rank when every left ideal of finite index of
  `R` is principal; the series here sorts the same sum by colength instead.
-/

public section

open IsLocalRing
open scoped ENNReal

namespace Module

variable {A M : Type*} [CommRing A] [IsLocalRing A] [AddCommGroup M] [Module A M]

variable (A M) in
/-- Over a local ring whose residue field is infinite, the only submodule of finite index of `M`
is `M` itself, so `ζ_M(s) = 1`. -/
theorem submoduleZeta_eq_one_of_infinite [Infinite (ResidueField A)] (s : ℕ) :
    submoduleZeta A M s = 1 := by
  -- A finite quotient has `q ^ ℓ` elements with `q = 0`, so it has length `0`.
  have h_top (L : {L : Submodule A M // L.cardQuot ≠ 0}) : L.val = ⊤ := by
    have h := Submodule.cardQuot_eq_pow_length L.property
    rw [Nat.card_eq_zero_of_infinite] at h
    have hn : (length A (M ⧸ L.val)).toNat = 0 :=
      not_ne_iff.1 fun hn ↦ L.property (h.trans (zero_pow_eq_zero.2 hn))
    rw [← Submodule.cardQuot_eq_one_iff, h, hn, pow_zero]
  have : Unique {L : Submodule A M // L.cardQuot ≠ 0} :=
    { default := ⟨⊤, by simp⟩, uniq := fun L ↦ Subtype.ext (h_top L) }
  simp [submoduleZeta_def, tsum_fintype, h_top]

variable (A M) in
/-- **The submodule zeta function by colength.** Let `A` be a local ring whose residue field is
finite with `q` elements and `M` an `A`-module. Then
`ζ_M(s) = ∑_e s_M(e) q^(-e s)`, where `s_M(e)`, in `ℕ∞`, is the number of submodules `L` of `M`
with `M ⧸ L` of length `e`. -/
theorem submoduleZeta_eq_tsum_length [Finite (ResidueField A)] (s : ℕ) :
    submoduleZeta A M s = ∑' e : ℕ,
      (ENat.card {L : Submodule A M // length A (M ⧸ L) = e} : ℝ≥0∞) *
        (Nat.card (ResidueField A) : ℝ≥0∞)⁻¹ ^ (e * s) := by
  rw [submoduleZeta_def, ← (Submodule.sigmaLengthQuotientEquiv A M).tsum_eq, tsum_sigma']
  refine tsum_congr fun e ↦ ?_
  rw [← ENNReal.tsum_const]
  refine tsum_congr fun L ↦ ?_
  -- The submodule `L` of colength `e` has index `q ^ e`.
  simp [Submodule.cardQuot_eq_pow_of_length_eq L.property, ENNReal.inv_pow, pow_mul]

end Module
