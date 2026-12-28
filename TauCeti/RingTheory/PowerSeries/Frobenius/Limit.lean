/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.RingTheory.PowerSeries.Frobenius.Norm

import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.PowerSeries.Adic.Complete
import TauCeti.RingTheory.PowerSeries.Dvd
import TauCeti.RingTheory.PowerSeries.Frobenius.Congruence
import TauCeti.RingTheory.PowerSeries.Frobenius.Trace
import TauCeti.RingTheory.PowerSeries.PiTopology
import TauCeti.Topology.Algebra.Ring.Compact

/-!
# Coleman's norm limit

Write `Y = 1 + X`, let `φ` substitute `Y ^ p - 1` for `X`, and let `N` be Coleman's norm on
`R⟦X⟧`, the determinant norm of `R⟦X⟧` as an algebra over itself through `φ`. Suppose that `p` is
a prime, that `R` is `p`-adically complete, that `p` is a nonzerodivisor in `R`, and that
`p ∣ r ^ p - r` for every `r : R`, as for `R = ℤ_[p]`. Coleman's iteration congruence says that
`p ^ (k₁ + 1)` divides `N^[k₂] u - N^[k₁] u` for a unit `u` and `k₁ ≤ k₂`. So the iterates
`N^[k] u` converge `p`-adically, uniformly in the coefficients, to a series `L u`, the
**norm limit** of `u`.

The norm limit is the unique series with `p ^ (k + 1) ∣ L u - N^[k] u` for every `k`. It is fixed
by `N`, multiplicative, the identity on norm-fixed units, and a unit with inverse `L u⁻¹`. Hence
`L` is a retraction of the units of `R⟦X⟧` onto the subgroup `PowerSeries.frobeniusNormFixedUnits`
of norm-fixed units, the codomain of Coleman's interpolation of norm-compatible systems of local
units. When `R` is moreover a compact Hausdorff topological ring, for instance `ℤ_[p]`, the
iterates converge to `L u` coefficientwise and `L` is continuous.

At `p = 2` the sign of the norm survives in the limit: `N (-1) = 1`, so `L (-1) = 1`, and
`N Y = -Y`, so `L Y = -Y`. For odd `p` both `-1` and `Y` are norm-fixed.

## Main definitions

* `PowerSeries.frobeniusNormLimit p u`: the norm limit of a unit `u` of `R⟦X⟧`.
* `PowerSeries.frobeniusNormLimitHom p hp hF`: the norm limit as a homomorphism from the units of
  `R⟦X⟧` onto the norm-fixed units.

## Main results

* `PowerSeries.natCast_pow_succ_dvd_frobeniusNormLimit_sub_iterate`: `p ^ (k + 1)` divides
  `L u - N^[k] u`.
* `PowerSeries.frobeniusNormLimit_eq_iff`: this uniform precision characterizes `L u`; uniqueness
  only needs `R` to be `p`-adically Hausdorff (`PowerSeries.frobeniusNormLimit_eq_of_forall_dvd`).
* `PowerSeries.norm_frobeniusAlgebra_frobeniusNormLimit`: `N (L u) = L u`.
* `PowerSeries.frobeniusNormLimit_mul`: `L (u * v) = L u * L v`.
* `PowerSeries.frobeniusNormLimit_of_norm_frobeniusAlgebra_eq`: `L u = u` when `N u = u`.
* `PowerSeries.frobeniusNormLimit_mul_frobeniusNormLimit_inv`: `L u * L u⁻¹ = 1`.
* `PowerSeries.frobeniusNormLimit_eq_norm_frobeniusAlgebra`: `L u = N u` when `N u` is norm-fixed
  and `N u ≡ u` modulo `p`; this only needs `R` to be `p`-adically Hausdorff.
* `PowerSeries.frobeniusNormLimit_neg_one`, `PowerSeries.frobeniusNormLimit_of_coe_eq_one_add_X`:
  `L (-1) = (-1) ^ p` and `L Y = (-1) ^ (p - 1) * Y`.
* `PowerSeries.tendsto_iterate_norm_frobeniusAlgebra_frobeniusNormLimit`: `N^[k] u` tends to `L u`
  coefficientwise.
* `PowerSeries.continuous_frobeniusNormLimit`: `L` is continuous.
* `PowerSeries.isCompact_correctedNormFixedUnits`: for a continuous automorphism `σ` of `R`, the
  units with `N u = map σ u` form a compact subgroup.
* `PowerSeries.isCompact_frobeniusNormFixedUnits`: the norm-fixed units form a compact subgroup.

## References

* R. F. Coleman, *Division values in local fields*, Invent. Math. 53 (1979), 91–116, §2.
* J. Coates and R. Sujatha, *Cyclotomic Fields and Zeta Values*, Corollary 2.3.4 and its proof.
* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, Essential Number
  Theory 4 (2025), Lemma 10.11 and Proposition 10.12.
-/

public section

open Filter Topology

namespace PowerSeries

variable {R : Type*} [CommRing R] (p : ℕ)

-- Keep the Frobenius algebra explicit throughout, since the ordinary self-algebra has rank one.
local notation "N" => @Algebra.norm R⟦X⟧ R⟦X⟧ _ _ (frobeniusAlgebra R p)

open Classical in
/-- **Coleman's norm limit** of a unit `u` of `R⟦X⟧`: the series `L u` with
`p ^ (k + 1) ∣ L u - N^[k] u` for every `k`, the `p`-adic limit of the iterated norms `N^[k] u`.
It exists and is unique when `p` is prime, `R` is `p`-adically complete, `p` is a nonzerodivisor
in `R`, and `p ∣ r ^ p - r` for every `r : R` (`PowerSeries.frobeniusNormLimit_eq_iff`). In
general the definition chooses one such series if there is any, and is `u` if there is none. -/
noncomputable def frobeniusNormLimit (u : R⟦X⟧ˣ) : R⟦X⟧ :=
  if h : ∃ L : R⟦X⟧, ∀ k, (p : R⟦X⟧) ^ (k + 1) ∣ L - (⇑N)^[k] u then h.choose else u

/-- **Uniqueness of the norm limit.** If `R` is `p`-adically Hausdorff and
`p ^ (k + 1) ∣ L - N^[k] u` for every `k`, then `L` is the norm limit of `u`. -/
theorem frobeniusNormLimit_eq_of_forall_dvd [IsHausdorff (Ideal.span {(p : R)}) R] {u : R⟦X⟧ˣ}
    {L : R⟦X⟧} (h : ∀ k, (p : R⟦X⟧) ^ (k + 1) ∣ L - (⇑N)^[k] u) : frobeniusNormLimit p u = L := by
  have hex : ∃ L : R⟦X⟧, ∀ k, (p : R⟦X⟧) ^ (k + 1) ∣ L - (⇑N)^[k] u := ⟨L, h⟩
  simp only [frobeniusNormLimit, hex, ↓reduceDIte]
  -- The difference of two such limits is divisible by every power of `p`.
  have := isHausdorff_span_natCast (R := R) (n := p)
  refine sub_eq_zero.mp (IsHausdorff.eq_zero_of_forall_pow_dvd (p : R⟦X⟧) fun n ↦
    (pow_dvd_pow _ n.le_succ).trans ?_)
  rw [← sub_sub_sub_cancel_right _ _ ((⇑N)^[n] u)]
  exact dvd_sub (hex.choose_spec n) (h n)

/-- **The norm limit on a norm-fixed unit.** If `R` is `p`-adically Hausdorff and `N u = u`, then
`L u = u`. -/
theorem frobeniusNormLimit_of_norm_frobeniusAlgebra_eq [IsHausdorff (Ideal.span {(p : R)}) R]
    {u : R⟦X⟧ˣ} (h : N u = u) : frobeniusNormLimit p u = u :=
  frobeniusNormLimit_eq_of_forall_dvd p fun k ↦ by
    rw [Function.iterate_fixed h, sub_self]
    exact dvd_zero _

/-- The norm limit of `1` is `1`. -/
@[simp]
theorem frobeniusNormLimit_one [IsHausdorff (Ideal.span {(p : R)}) R] :
    frobeniusNormLimit p (1 : R⟦X⟧ˣ) = 1 :=
  frobeniusNormLimit_of_norm_frobeniusAlgebra_eq p (by simp)

/-- **The norm limit of a unit whose norm is norm-fixed.** If `R` is `p`-adically Hausdorff,
`N (N u) = N u` and `N u ≡ u` modulo `p`, then `L u = N u`: the iterates `N^[k] u` are constant
from `k = 1` on. -/
theorem frobeniusNormLimit_eq_norm_frobeniusAlgebra [IsHausdorff (Ideal.span {(p : R)}) R]
    {u : R⟦X⟧ˣ} (h : N (N u) = N u) (hu : (p : R⟦X⟧) ∣ N u - u) :
    frobeniusNormLimit p u = N u :=
  frobeniusNormLimit_eq_of_forall_dvd p fun
    | 0 => by simpa using hu
    | k + 1 => by
      rw [Function.iterate_succ_apply, Function.iterate_fixed h, sub_self]
      exact dvd_zero _

section Limit

variable [Fact p.Prime] [IsAdicComplete (Ideal.span {(p : R)}) R]
  (hp : IsSMulRegular R (p : R)) (hF : ∀ r : R, (p : R) ∣ r ^ p - r)

include hp hF in
/-- The iterated norms of a unit have a limit with uniform precision `p ^ (k + 1)`. -/
private theorem exists_forall_natCast_pow_succ_dvd_sub_iterate (u : R⟦X⟧ˣ) :
    ∃ L : R⟦X⟧, ∀ k, (p : R⟦X⟧) ^ (k + 1) ∣ L - (⇑N)^[k] u := by
  have hcong {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :=
    natCast_pow_succ_dvd_iterate_norm_frobeniusAlgebra_sub_iterate p hp hF u h
  have := isPrecomplete_span_natCast (R := R) (n := p)
  obtain ⟨L, hL⟩ := IsPrecomplete.prec this (f := fun k ↦ (⇑N)^[k] u) fun {m n} hmn ↦
    (TauCeti.sModEq_span_singleton_pow_iff _ _ _ _).mpr <| dvd_sub_comm.mp <|
      (pow_dvd_pow _ m.le_succ).trans (hcong hmn)
  -- `L - N^[k] u = (L - N^[k + 1] u) + (N^[k + 1] u - N^[k] u)`.
  refine ⟨L, fun k ↦ ?_⟩
  rw [← sub_add_sub_cancel L ((⇑N)^[k + 1] u)]
  exact dvd_add (dvd_sub_comm.mp ((TauCeti.sModEq_span_singleton_pow_iff _ _ _ _).mp (hL (k + 1))))
    (hcong k.le_succ)

include hp hF in
/-- **Uniform precision of the norm limit.** For every unit `u` and every `k`, `p ^ (k + 1)`
divides `L u - N^[k] u`. In particular `L u ≡ u` modulo `p`. -/
theorem natCast_pow_succ_dvd_frobeniusNormLimit_sub_iterate (u : R⟦X⟧ˣ) (k : ℕ) :
    (p : R⟦X⟧) ^ (k + 1) ∣ frobeniusNormLimit p u - (⇑N)^[k] u := by
  have h := exists_forall_natCast_pow_succ_dvd_sub_iterate p hp hF u
  simp only [frobeniusNormLimit, h, ↓reduceDIte]
  exact h.choose_spec k

include hp hF in
/-- **Characterization of the norm limit.** `L u` is the unique series `L` with
`p ^ (k + 1) ∣ L - N^[k] u` for every `k`. -/
theorem frobeniusNormLimit_eq_iff {u : R⟦X⟧ˣ} {L : R⟦X⟧} :
    frobeniusNormLimit p u = L ↔ ∀ k, (p : R⟦X⟧) ^ (k + 1) ∣ L - (⇑N)^[k] u :=
  ⟨fun h ↦ h ▸ natCast_pow_succ_dvd_frobeniusNormLimit_sub_iterate p hp hF u,
    frobeniusNormLimit_eq_of_forall_dvd p⟩

include hp hF in
/-- **The norm limit is norm-fixed.** `N (L u) = L u`. -/
@[simp]
theorem norm_frobeniusAlgebra_frobeniusNormLimit (u : R⟦X⟧ˣ) :
    N (frobeniusNormLimit p u) = frobeniusNormLimit p u := by
  -- `N (L u) ≡ N (N^[k] u) = N^[k + 1] u ≡ N^[k] u` modulo `p ^ (k + 1)`.
  refine ((frobeniusNormLimit_eq_iff p hp hF).mpr fun k ↦ ?_).symm
  rw [← sub_add_sub_cancel _ ((⇑N)^[k + 1] u), Function.iterate_succ_apply']
  exact dvd_add (natCast_pow_dvd_norm_frobeniusAlgebra_sub_norm p
      (natCast_pow_succ_dvd_frobeniusNormLimit_sub_iterate p hp hF u k))
    (by simpa only [Function.iterate_succ_apply'] using
      natCast_pow_succ_dvd_iterate_norm_frobeniusAlgebra_sub_iterate p hp hF u k.le_succ)

include hp hF in
/-- **The norm limit is multiplicative.** `L (u * v) = L u * L v`. -/
@[simp]
theorem frobeniusNormLimit_mul (u v : R⟦X⟧ˣ) :
    frobeniusNormLimit p (u * v) = frobeniusNormLimit p u * frobeniusNormLimit p v := by
  refine (frobeniusNormLimit_eq_iff p hp hF).mpr fun k ↦ ?_
  -- `L u * L v - N^[k] u * N^[k] v = (L u - N^[k] u) * L v + N^[k] u * (L v - N^[k] v)`.
  rw [Units.val_mul, iterate_map_mul,
    show frobeniusNormLimit p u * frobeniusNormLimit p v - (⇑N)^[k] u * (⇑N)^[k] v =
      (frobeniusNormLimit p u - (⇑N)^[k] u) * frobeniusNormLimit p v +
        (⇑N)^[k] u * (frobeniusNormLimit p v - (⇑N)^[k] v) by ring]
  exact dvd_add (dvd_mul_of_dvd_left
      (natCast_pow_succ_dvd_frobeniusNormLimit_sub_iterate p hp hF u k) _)
    (dvd_mul_of_dvd_right (natCast_pow_succ_dvd_frobeniusNormLimit_sub_iterate p hp hF v k) _)

include hp hF in
/-- **Invariance under the norm.** The norm limit of `N u` is the norm limit of `u`. -/
@[simp]
theorem frobeniusNormLimit_map_norm_frobeniusAlgebra (u : R⟦X⟧ˣ) :
    frobeniusNormLimit p (Units.map N u) = frobeniusNormLimit p u := by
  refine (frobeniusNormLimit_eq_iff p hp hF).mpr fun k ↦ ?_
  rw [Units.coe_map, ← Function.iterate_succ_apply]
  exact (pow_dvd_pow _ k.succ.le_succ).trans
    (natCast_pow_succ_dvd_frobeniusNormLimit_sub_iterate p hp hF u (k + 1))

include hp hF in
/-- **Invertibility of the norm limit.** `L u` is a unit, with inverse `L u⁻¹`. -/
@[simp]
theorem frobeniusNormLimit_mul_frobeniusNormLimit_inv (u : R⟦X⟧ˣ) :
    frobeniusNormLimit p u * frobeniusNormLimit p u⁻¹ = 1 := by
  rw [← frobeniusNormLimit_mul p hp hF, mul_inv_cancel, frobeniusNormLimit_one p]

include hp hF in
/-- **Invertibility of the norm limit.** `L u⁻¹ * L u = 1`. -/
@[simp]
theorem frobeniusNormLimit_inv_mul_frobeniusNormLimit (u : R⟦X⟧ˣ) :
    frobeniusNormLimit p u⁻¹ * frobeniusNormLimit p u = 1 := by
  rw [mul_comm, frobeniusNormLimit_mul_frobeniusNormLimit_inv p hp hF]

/-- **The norm limit as a retraction onto the norm-fixed units.** The homomorphism sending a unit
`u` of `R⟦X⟧` to its norm limit, a norm-fixed unit with inverse the norm limit of `u⁻¹`. It is the
identity on norm-fixed units (`PowerSeries.frobeniusNormLimitHom_coe`). -/
noncomputable def frobeniusNormLimitHom : R⟦X⟧ˣ →* frobeniusNormFixedUnits R p where
  toFun u := ⟨⟨frobeniusNormLimit p u, frobeniusNormLimit p u⁻¹,
    frobeniusNormLimit_mul_frobeniusNormLimit_inv p hp hF u,
    frobeniusNormLimit_inv_mul_frobeniusNormLimit p hp hF u⟩,
    (mem_frobeniusNormFixedUnits p).mpr (norm_frobeniusAlgebra_frobeniusNormLimit p hp hF u)⟩
  map_one' := by ext; simp [frobeniusNormLimit_one p]
  map_mul' u v := by ext; simp [frobeniusNormLimit_mul p hp hF]

/-- The underlying series of `PowerSeries.frobeniusNormLimitHom p hp hF u` is the norm limit
of `u`. -/
@[simp]
theorem coe_frobeniusNormLimitHom (u : R⟦X⟧ˣ) :
    ((frobeniusNormLimitHom p hp hF u : R⟦X⟧ˣ) : R⟦X⟧) = frobeniusNormLimit p u :=
  (rfl)

/-- The norm limit restricts to the identity on norm-fixed units. -/
@[simp]
theorem frobeniusNormLimitHom_coe (u : frobeniusNormFixedUnits R p) :
    frobeniusNormLimitHom p hp hF u = u :=
  Subtype.ext <| Units.ext <|
    frobeniusNormLimit_of_norm_frobeniusAlgebra_eq p ((mem_frobeniusNormFixedUnits p).mp u.property)

/-! ### Values at `-1` and `1 + X` -/

/-- The sign `(-1) ^ (p - 1)` is `1` modulo `p`: it is `1` for odd `p`, and `-1 ≡ 1` modulo `2`. -/
private theorem natCast_dvd_neg_one_pow_pred_sub_one {S : Type*} [CommRing S] :
    (p : S) ∣ (-1) ^ (p - 1) - 1 := by
  rcases (Fact.out : p.Prime).eq_two_or_odd' with rfl | h
  · norm_num
  · rw [(Nat.Odd.sub_odd h odd_one).neg_one_pow, sub_self]
    exact dvd_zero _

include hp in
/-- Coleman's norm of the sign `(-1) ^ (p - 1)` is `1`. -/
private theorem norm_frobeniusAlgebra_neg_one_pow_pred : N ((-1) ^ (p - 1)) = 1 := by
  rw [map_pow, norm_frobeniusAlgebra_neg_one p hp, ← pow_mul,
    (Nat.even_mul_pred_self p).neg_one_pow]

include hp in
/-- The norm limit of `-1` is `(-1) ^ p`: it is `-1` for odd `p`, where `-1` is norm-fixed, and
`1` at `p = 2`, where `N (-1) = 1`. -/
@[simp]
theorem frobeniusNormLimit_neg_one : frobeniusNormLimit p (-1 : R⟦X⟧ˣ) = (-1) ^ p := by
  have hN : N ((-1 : R⟦X⟧ˣ) : R⟦X⟧) = (-1) ^ p := by
    rw [Units.val_neg, Units.val_one, norm_frobeniusAlgebra_neg_one p hp]
  have hpow : (-1 : R⟦X⟧) ^ p = (-1) ^ (p - 1) * -1 := by
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_le]
  refine (frobeniusNormLimit_eq_norm_frobeniusAlgebra p ?h ?hu).trans hN
  · -- `N ((-1) ^ p) = N ((-1) ^ (p - 1)) * N (-1) = N (-1)`.
    rw [hN, hpow, map_mul, norm_frobeniusAlgebra_neg_one_pow_pred p hp, one_mul,
      norm_frobeniusAlgebra_neg_one p hp, hpow]
  · -- `N (-1) - (-1) = ((-1) ^ (p - 1) - 1) * (-1)`, and `p ∣ (-1) ^ (p - 1) - 1`.
    rw [hN, Units.val_neg, Units.val_one, hpow, ← sub_one_mul]
    exact dvd_mul_of_dvd_left (natCast_dvd_neg_one_pow_pred_sub_one p) _

include hp in
/-- The norm limit of a unit with underlying series `1 + X` is `(-1) ^ (p - 1) * (1 + X)`: it is
`1 + X` for odd `p` and `-(1 + X)` at `p = 2`. -/
theorem frobeniusNormLimit_of_coe_eq_one_add_X {u : R⟦X⟧ˣ} (hu : (u : R⟦X⟧) = 1 + X) :
    frobeniusNormLimit p u = (-1) ^ (p - 1) * (1 + X) := by
  have hN : N u = (-1) ^ (p - 1) * (1 + X) := by
    rw [hu, norm_frobeniusAlgebra_one_add_X p hp]
  refine (frobeniusNormLimit_eq_norm_frobeniusAlgebra p ?h ?hu).trans hN
  · rw [hN, map_mul, norm_frobeniusAlgebra_neg_one_pow_pred p hp, one_mul,
      norm_frobeniusAlgebra_one_add_X p hp]
  · -- `N u - u = ((-1) ^ (p - 1) - 1) * (1 + X)`, and `p ∣ (-1) ^ (p - 1) - 1`.
    rw [hN, hu, ← sub_one_mul]
    exact dvd_mul_of_dvd_left (natCast_dvd_neg_one_pow_pred_sub_one p) _

/-! ### Convergence and continuity -/

include hp hF in
/-- The uniform precision of the norm limit, coefficientwise: `p ^ (k + 1)` divides every
coefficient of `L u - N^[k] u`. -/
private theorem natCast_pow_succ_dvd_coeff_frobeniusNormLimit_sub_iterate (u : R⟦X⟧ˣ)
    (k n : ℕ) : (p : R) ^ (k + 1) ∣ coeff n (frobeniusNormLimit p u - (⇑N)^[k] u) := by
  have h := natCast_pow_succ_dvd_frobeniusNormLimit_sub_iterate p hp hF u k
  rw [← map_natCast C, ← map_pow, C_dvd_iff_dvd_coeff] at h
  exact h n

open scoped WithPiTopology

variable [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]

include hp hF in
/-- **Convergence to the norm limit.** The iterated norms `N^[k] u` of a unit `u` tend to its norm
limit `L u` coefficientwise. -/
theorem tendsto_iterate_norm_frobeniusAlgebra_frobeniusNormLimit (u : R⟦X⟧ˣ) :
    Tendsto (fun k ↦ (⇑N)^[k] u) atTop (𝓝 (frobeniusNormLimit p u)) := by
  rw [WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  rw [← tendsto_sub_nhds_zero_iff, tendsto_def]
  intro s hs
  obtain ⟨m, hm⟩ := (Ideal.span {(p : R)}).exists_pow_subset_of_mem_nhds_zero
    (Submodule.fg_span_singleton _) hs
  refine mem_atTop_sets.mpr ⟨m, fun k hk ↦ hm ?_⟩
  have h := natCast_pow_succ_dvd_coeff_frobeniusNormLimit_sub_iterate p hp hF u k n
  rw [map_sub, dvd_sub_comm] at h
  simpa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] using
    (pow_dvd_pow _ (hk.trans k.le_succ)).trans h

include hp hF in
/-- **Continuity of the norm limit.** The norm limit is continuous from the units of `R⟦X⟧`, with
their usual topology, to `R⟦X⟧` with the coefficientwise topology. -/
theorem continuous_frobeniusNormLimit : Continuous (frobeniusNormLimit p : R⟦X⟧ˣ → R⟦X⟧) := by
  refine continuous_iff_continuousAt.mpr fun u₀ ↦ ?_
  rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  rw [← tendsto_sub_nhds_zero_iff, tendsto_def]
  intro s hs
  obtain ⟨V, hV, hVs⟩ := exists_nhds_zero_half hs
  obtain ⟨m, hm⟩ := (Ideal.span {(p : R)}).exists_pow_subset_of_mem_nhds_zero
    (Submodule.fg_span_singleton _) hV
  -- `L u` is approximated by the continuous map `N^[m]` modulo `p ^ (m + 1)`, uniformly in `u`.
  have hc : Continuous fun u : R⟦X⟧ˣ ↦ coeff n ((⇑N)^[m] u) :=
    (WithPiTopology.continuous_coeff R n).comp
      (((continuous_norm_frobeniusAlgebra p hp).iterate m).comp Units.continuous_val)
  have hnear : ∀ᶠ u : R⟦X⟧ˣ in 𝓝 u₀,
      coeff n ((⇑N)^[m] (u : R⟦X⟧)) - coeff n ((⇑N)^[m] u₀) ∈ V := by
    have h := (hc.tendsto u₀).sub_const (coeff n ((⇑N)^[m] u₀))
    rw [sub_self] at h
    exact h hV
  filter_upwards [hnear] with u hu
  have hdvd (v : R⟦X⟧ˣ) : (p : R) ^ m ∣ coeff n (frobeniusNormLimit p v - (⇑N)^[m] v) :=
    (pow_dvd_pow _ m.le_succ).trans
      (natCast_pow_succ_dvd_coeff_frobeniusNormLimit_sub_iterate p hp hF v m n)
  have hmem : coeff n (frobeniusNormLimit p u - (⇑N)^[m] u) -
      coeff n (frobeniusNormLimit p u₀ - (⇑N)^[m] u₀) ∈ Ideal.span {(p : R)} ^ m := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact dvd_sub (hdvd u) (hdvd u₀)
  have h := hVs _ (hm hmem) _ hu
  simp only [map_sub] at h
  simp only [Set.mem_preimage]
  convert h using 1
  ring

end Limit

/-! ### Topology of the norm-fixed units -/

section Topology

open scoped WithPiTopology

variable [Fact p.Prime] [IsAdicComplete (Ideal.span {(p : R)}) R] [TopologicalSpace R]
  [IsTopologicalRing R] [CompactSpace R] [T2Space R]

/-- **The corrected norm-fixed units are closed.** For a continuous automorphism `σ` of a compact
Hausdorff ring `R`, the units `u` with `N u = map σ u` are closed in the units of `R⟦X⟧`, for the
coefficientwise topology. -/
theorem isClosed_correctedNormFixedUnits (hp : IsSMulRegular R (p : R)) {σ : R ≃+* R}
    (hσ : Continuous σ) : IsClosed (correctedNormFixedUnits p σ : Set R⟦X⟧ˣ) := by
  have h : (correctedNormFixedUnits p σ : Set R⟦X⟧ˣ) =
      {u : R⟦X⟧ˣ | N u = map (σ : R →+* R) u} :=
    Set.ext fun _ ↦ mem_correctedNormFixedUnits p σ
  rw [h]
  exact isClosed_eq ((continuous_norm_frobeniusAlgebra p hp).comp Units.continuous_val)
    ((WithPiTopology.continuous_map hσ).comp Units.continuous_val)

/-- **The corrected norm-fixed units are compact.** For a continuous automorphism `σ` of a compact
Hausdorff ring `R`, the units `u` with `N u = map σ u` are compact for the coefficientwise
topology. -/
theorem isCompact_correctedNormFixedUnits (hp : IsSMulRegular R (p : R)) {σ : R ≃+* R}
    (hσ : Continuous σ) : IsCompact (correctedNormFixedUnits p σ : Set R⟦X⟧ˣ) := by
  have : CompactSpace R⟦X⟧ := inferInstanceAs (CompactSpace ((Unit →₀ ℕ) → R))
  exact (isClosed_correctedNormFixedUnits p hp hσ).isCompact

/-- **The norm-fixed units are closed** in the units of `R⟦X⟧`, for the coefficientwise topology
over a compact Hausdorff ring `R`. -/
theorem isClosed_frobeniusNormFixedUnits (hp : IsSMulRegular R (p : R)) :
    IsClosed (frobeniusNormFixedUnits R p : Set R⟦X⟧ˣ) := by
  rw [← correctedNormFixedUnits_refl]
  exact isClosed_correctedNormFixedUnits p hp continuous_id

/-- **The norm-fixed units are compact** for the coefficientwise topology over a compact Hausdorff
ring `R`. -/
theorem isCompact_frobeniusNormFixedUnits (hp : IsSMulRegular R (p : R)) :
    IsCompact (frobeniusNormFixedUnits R p : Set R⟦X⟧ˣ) := by
  rw [← correctedNormFixedUnits_refl]
  exact isCompact_correctedNormFixedUnits p hp continuous_id

end Topology

end PowerSeries
