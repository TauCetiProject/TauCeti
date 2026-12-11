/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.Height.Basic
public import TauCeti.RingTheory.PowerSeries.Weierstrass.Charpoly
import TauCeti.RingTheory.CanonicalSubmonoid.PowerSeries
import TauCeti.RingTheory.FormalGroup.BaseChange
import TauCeti.RingTheory.FormalGroup.NSMul.BaseChange
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# The quotient of a power series ring by a multiplication series

Let `A` be a complete local ring whose residue field `k` has characteristic `p`, and let `F` be a
commutative formal group law over `A`. Over a field of characteristic `p`, the series
`[p ^ k]_F = [p]_F ∘ ⋯ ∘ [p]_F` has order `(p ^ h) ^ k` when `F` has height `h`, since orders
multiply under substitution. More generally, writing `m = p ^ v * u` with `p ∤ u`, the series
`[m]_F = [p ^ v]_F ∘ [u]_F` has order `p ^ (h * v)`, since `[u]_F = u X + ⋯` has order one. So,
if the reduction of `F` to `k` has finite height `h` and `m ≠ 0`, then the reduction of `[m]_F`
is nonzero of order `p ^ (h * v)`, and Weierstrass preparation makes

  `A⟦X⟧ ⧸ ([m]_F(X))`

a free `A`-module of rank `p ^ (h * v)`; for `m = p ^ k` the rank is `p ^ (h * k)`. If instead
the reduction has infinite height, then `[m]_F` reduces to zero whenever `p ∣ m`, and the quotient
is not even finitely generated over `A`.

In chromatic homotopy theory this computes `E⁰(B C_m) = E⁰⟦z⟧ ⧸ ([m](z))` for a complex-oriented
theory `E` with complete local coefficient ring `E⁰` and formal group law `F`. For a Morava
`E`-theory `E_n` of height `n` it is free of rank `p ^ n` at `m = p`, the dimension of `B C_p` in
`K(n)`-local `E_n`-modules. For the multiplicative law `[p ^ k](X) = (1 + X) ^ (p ^ k) - 1`, of
height one, it gives the rank `p ^ k` of `KU_p⁰(B C_{p ^ k})` over `ℤ_p`, which is also the rank of
the group algebra `ℤ_p[ℤ ⧸ p ^ k]` in `TauCeti.Iwasawa.levelEquiv`.

The finiteness criterion and the rank formula for an arbitrary power series are
`PowerSeries.mem_canonicalSubmonoid_iff_map_residue_ne_zero` and
`PowerSeries.finrank_quotient_eq_toNat_order_map`.

## Main results

* `FormalGroup.order_nsmulSeries_pow_of_height_eq` and `FormalGroup.order_nsmulSeries_of_height_eq`:
  over a field, at height `h`, the series `[p ^ k]_F` has order `p ^ (h * k)`, and `[m]_F` has
  order `p ^ (h * v)` for `m ≠ 0`.
* `FormalGroup.nsmulSeries_eq_zero_of_height_eq_top`: at infinite height, `[m]_F = 0` for
  `p ∣ m`.
* `FormalGroup.finite_quotient_nsmulSeries_iff`: over a complete local ring and for `m ≠ 0`,
  `A⟦X⟧ ⧸ ([m]_F)` is finitely generated over `A` exactly when `p ∣ m` implies that the
  reduction of `F` has finite height.
* `FormalGroup.free_quotient_nsmulSeries`: whenever it is finitely generated, `A⟦X⟧ ⧸ ([m]_F)`
  is free over `A`.
* `FormalGroup.finrank_quotient_nsmulSeries_of_height_eq`: if the reduction has height `h` and
  `m ≠ 0`, the quotient `A⟦X⟧ ⧸ ([m]_F)` has rank `p ^ (h * v)`.

## References

* S. Carmeli, T. M. Schlank, L. Yanovski, *Ambidexterity in chromatic homotopy theory*,
  Invent. Math. 228 (2022), §5.1.
* L. Washington, *Introduction to Cyclotomic Fields*, second edition, GTM 83, Theorem 7.3.
-/

public section

open IsLocalRing

open scoped PowerSeries

namespace FormalGroup

section Field

variable {K : Type*} [Field K] {p : ℕ} [CharP K p] (F : FormalGroup K) [F.IsComm]

/-- Over a field of characteristic `p`, if `F` has height `h`, then `[p ^ k]_F` has order
`p ^ (h * k)`. -/
theorem order_nsmulSeries_pow_of_height_eq {h : ℕ} (hF : F.height p = h) (k : ℕ) :
    (F.nsmulSeries (p ^ k)).order = (p ^ (h * k) : ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, nsmulSeries_mul, PowerSeries.order_subst (F.constantCoeff_nsmulSeries p), ih,
      F.height_eq_natCast_iff.mp hF, ← Nat.cast_mul, ← pow_add, mul_add_one, add_comm]

/-- Over a field of characteristic `p`, if `F` has height `h`, then for `m ≠ 0` the series `[m]_F`
has order `p ^ (h * v)`, where `p ^ v` is the largest power of `p` dividing `m`. -/
theorem order_nsmulSeries_of_height_eq {h : ℕ} (hF : F.height p = h) {m : ℕ} (hm : m ≠ 0) :
    (F.nsmulSeries m).order = (p ^ (h * m.factorization p) : ℕ) := by
  rcases CharP.char_is_prime_or_zero K p with hp | rfl
  swap
  · simp at hF
  have hu : (F.nsmulSeries (ordCompl[p] m)).order = (1 : ℕ) := by
    refine PowerSeries.order_eq_nat.mpr ⟨?_, fun i hi ↦ ?_⟩
    · rw [coeff_one_nsmulSeries, Ne, CharP.cast_eq_zero_iff K p]
      exact Nat.not_dvd_ordCompl hp hm
    · obtain rfl : i = 0 := by omega
      simp
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self m p]
  rw [nsmulSeries_mul, PowerSeries.order_subst (F.constantCoeff_nsmulSeries _), hu,
    order_nsmulSeries_pow_of_height_eq F hF, ← Nat.cast_mul, one_mul]

omit [CharP K p] [F.IsComm] in
/-- Over a field, if `F` has infinite height, then `[m]_F = 0` whenever `p ∣ m`. -/
theorem nsmulSeries_eq_zero_of_height_eq_top (hF : F.height p = ⊤) {m : ℕ} (hm : p ∣ m) :
    F.nsmulSeries m = 0 := by
  obtain ⟨j, rfl⟩ := hm
  rw [nsmulSeries_mul, F.height_eq_top_iff.mp hF, PowerSeries.subst_zero]

end Field

section IsLocalRing

variable {A : Type*} [CommRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] {p : ℕ}
  [CharP (ResidueField A) p] (F : FormalGroup A) [F.IsComm]

omit [IsAdicComplete (maximalIdeal A) A] in
/-- Over a local ring whose residue field has characteristic `p`, if the reduction of `F` has
finite height `h`, then the reduction of `[m]_F` is nonzero for `m ≠ 0`. -/
private theorem map_residue_nsmulSeries_ne_zero {h : ℕ}
    (hF : (F.map (residue A)).height p = h) {m : ℕ} (hm : m ≠ 0) :
    (F.nsmulSeries m).map (residue A) ≠ 0 := by
  intro h0
  have := order_nsmulSeries_of_height_eq _ hF hm
  rw [← map_nsmulSeries, h0, PowerSeries.order_zero] at this
  exact ENat.top_ne_natCast _ this

/-- Over a complete local ring whose residue field has characteristic `p`, and for `m ≠ 0`, the
quotient `A⟦X⟧ ⧸ ([m]_F)` is a finitely generated `A`-module exactly when the reduction of `F` to
the residue field has finite height or `p ∤ m`. -/
theorem finite_quotient_nsmulSeries_iff {m : ℕ} (hm : m ≠ 0) :
    Module.Finite A (A⟦X⟧ ⧸ Ideal.span {F.nsmulSeries m}) ↔
      (p ∣ m → (F.map (residue A)).height p ≠ ⊤) := by
  refine TauCeti.mem_canonicalSubmonoid.symm.trans ?_
  rw [PowerSeries.mem_canonicalSubmonoid_iff_map_residue_ne_zero, map_nsmulSeries]
  refine ⟨fun h hpm htop ↦ h (nsmulSeries_eq_zero_of_height_eq_top _ htop hpm), fun h h0 ↦ ?_⟩
  by_cases hpm : p ∣ m
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (h hpm)
    exact F.map_residue_nsmulSeries_ne_zero hn.symm hm (by rwa [map_nsmulSeries])
  · have h1 := congrArg (PowerSeries.coeff 1) h0
    rw [coeff_one_nsmulSeries, map_zero, CharP.cast_eq_zero_iff _ p] at h1
    exact hpm h1

/-- Over a complete local ring whose residue field has characteristic `p`, if `m ≠ 0` and either
`p ∤ m` or the reduction of `F` to the residue field has finite height, then `A⟦X⟧ ⧸ ([m]_F)` is a
free `A`-module. -/
theorem free_quotient_nsmulSeries {m : ℕ} (hm : m ≠ 0)
    (hF : p ∣ m → (F.map (residue A)).height p ≠ ⊤) :
    Module.Free A (A⟦X⟧ ⧸ Ideal.span {F.nsmulSeries m}) :=
  PowerSeries.free_quotient_of_map_residue_ne_zero <|
    PowerSeries.mem_canonicalSubmonoid_iff_map_residue_ne_zero.mp
      (TauCeti.mem_canonicalSubmonoid.mpr ((F.finite_quotient_nsmulSeries_iff hm).mpr hF))

/-- Over a complete local ring whose residue field has characteristic `p`, if the reduction of `F`
has finite height `h`, then for `m ≠ 0` the quotient `A⟦X⟧ ⧸ ([m]_F)` is free over `A` of rank
`p ^ (h * v)`, where `p ^ v` is the largest power of `p` dividing `m`. For `m = p ^ k` the rank is
`p ^ (h * k)`. -/
theorem finrank_quotient_nsmulSeries_of_height_eq {h : ℕ}
    (hF : (F.map (residue A)).height p = h) {m : ℕ} (hm : m ≠ 0) :
    Module.finrank A (A⟦X⟧ ⧸ Ideal.span {F.nsmulSeries m}) = p ^ (h * m.factorization p) := by
  rw [PowerSeries.finrank_quotient_eq_toNat_order_map (F.map_residue_nsmulSeries_ne_zero hF hm),
    map_nsmulSeries, order_nsmulSeries_of_height_eq _ hF hm, ENat.toNat_natCast]

end IsLocalRing

end FormalGroup
