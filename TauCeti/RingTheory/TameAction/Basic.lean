/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.Ideal.Prime
public import TauCeti.Algebra.Group.Hom.TwistedNorm
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Interval
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.LinearCombination

/-!
# Tame ring endomorphisms at a level and prime-level Galois descent

A ring endomorphism `σ : R →+* R` of a commutative ring is **tame at level `m` with exponent `p`**
(`RingHom.IsTameAtLevel σ p m`) if `σ m = m`, `0 < p`, `σ ^ p = 1`, some element has trace
`∑ i ∈ Finset.range p, (σ ^ i) e` congruent to `1` modulo `m`, and no `σ ^ i` with `0 < i < p`
acts trivially modulo a prime ideal not containing `m`.

## Main definitions and results

* `RingHom.IsTameAtLevel`: tameness of a ring endomorphism at a level `m` with exponent `p`.
* `RingHom.IsTameAtLevel.of_algEquiv`: every finite-order field automorphism is tame at level `1`.
* `RingHom.IsTameAtLevel.of_sq_eq_one_of_isUnit_sub`: an involution `σ` fixing `m` with `x - σ x`
  a unit is tame at level `m` with exponent `2`.
* `RingHom.IsTameAtLevel.of_semiconj`: tameness transfers along a semiconjugating ring hom.
* `RingHom.IsTameAtLevel.exists_smul_mem_span_fixedPoints`: Galois descent at a prime `P` not
  containing `m` for a `σ`-semilinear endomorphism of period `p`.
* `RingHom.IsTameAtLevel.exists_fixed_eq_one_add_smul`: a matrix cocycle `c = 1 + m • Y` of
  twisted norm `1` fixes some matrix `g = 1 + m • W`.

## Provenance

Adapted and generalized from `New.IsTameAtLevel`, `New.isTameAtLevel_gal`,
`New.IsTameAtLevel.of_sq_eq_one_of_isUnit_sub`, `New.IsTameAtLevel.of_semiconj`,
`New.IsTameAtLevel.exists_smul_mem_span_fixedPoints`, and
`New.IsTameAtLevel.exists_fixed_eq_one_add_smul` in `src/Lib/GaloisRep/BaseChange/Defs.lean` and
`src/Lib/GaloisRep/Hilbert90/TameActions.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Finset Function

namespace RingHom

variable {R B V n : Type*} [CommRing R] [CommRing B] [AddCommGroup V] [Module R V]
  [Fintype n] [DecidableEq n] {σ : R →+* R} {p : ℕ} {m : R}

/-- A ring endomorphism `σ : R →+* R` is **tame at level `m` with exponent `p`** if `σ m = m`,
some element has trace congruent to `1` modulo `m`, `σ ^ p = 1` with `0 < p`, and for every
`0 < i < p` any prime ideal modulo which `σ ^ i` acts trivially contains `m`. -/
structure IsTameAtLevel (σ : R →+* R) (p : ℕ) (m : R) : Prop where
  map_level : σ m = m
  exists_dvd_sum_sub_one : ∃ e : R, m ∣ ∑ i ∈ Finset.range p, (σ ^ i) e - 1
  pow_eq_one : σ ^ p = 1
  pos : 0 < p
  mem_of_forall_sub_mem : ∀ {i : ℕ}, i ∈ Set.Ioo 0 p → ∀ (P : Ideal R) [P.IsPrime],
    (∀ x : R, (σ ^ i) x - x ∈ P) → m ∈ P

/-- Every finite-order `K`-automorphism of a field `L` is tame at level `1` with exponent equal to
its order. -/
theorem IsTameAtLevel.of_algEquiv {K L : Type*} [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (hσ : IsOfFinOrder σ) :
    IsTameAtLevel (σ : L →+* L) (orderOf σ) 1 where
  map_level := map_one _
  exists_dvd_sum_sub_one := ⟨0, one_dvd _⟩
  pow_eq_one := by ext y; simp [← AlgEquiv.coe_pow, pow_orderOf_eq_one]
  pos := hσ.orderOf_pos
  mem_of_forall_sub_mem {i} hi P _ htriv := by
    rcases hi with ⟨hi_pos, hi_lt⟩
    have hid : σ ^ i = 1 := by
      ext y; simpa [Ideal.eq_bot_of_prime P, sub_eq_zero, ← AlgEquiv.coe_pow] using htriv y
    exact absurd hid (pow_ne_one_of_lt_orderOf hi_pos.ne' hi_lt)

/-- An involution `σ` fixing `m` such that `x - σ x` is a unit for some `x` is tame at level `m`
with exponent `2`. -/
theorem IsTameAtLevel.of_sq_eq_one_of_isUnit_sub {x : R} (hσ : σ ^ 2 = 1) (hx : IsUnit (x - σ x))
    (hm : σ m = m) : IsTameAtLevel σ 2 m := by
  obtain ⟨z, hz⟩ := hx.exists_right_inv
  have hσσ (y : R) : σ (σ y) = y := by simpa [sq] using RingHom.congr_fun hσ y
  have hmap : (σ x - x) * σ z = 1 := by simpa [hσσ] using congrArg σ hz
  have hσz : σ z = -z := by linear_combination (-σ z) * hz - z * hmap
  refine ⟨hm, ⟨x * z, ?_⟩, hσ, two_pos, fun {i} hi P _ htriv ↦ ?_⟩
  · have htr : x * z + σ x * σ z = 1 := by linear_combination σ x * hσz + hz
    simp [sum_range_succ, htr]
  · rcases hi with ⟨hi_pos, hi_lt⟩; obtain rfl : i = 1 := by omega
    exact P.mem_of_dvd hx.dvd (sub_mem_comm_iff.mp (by simpa using htriv x))

/-- Tameness transfers along a ring homomorphism `f : R →+* B` semiconjugating `σ` to an
endomorphism `θ` of `B` with `θ ^ p = 1`. -/
theorem IsTameAtLevel.of_semiconj (h : IsTameAtLevel σ p m) {θ : B →+* B} (f : R →+* B)
    (hf : Semiconj f σ θ) (hθ : θ ^ p = 1) : IsTameAtLevel θ p (f m) := by
  obtain ⟨e, he⟩ := h.exists_dvd_sum_sub_one
  have hpow (i : ℕ) (y : R) : (θ ^ i) (f y) = f ((σ ^ i) y) := by
    rw [RingHom.coe_pow, RingHom.coe_pow, (hf.iterate_right i).eq]
  refine ⟨IsFixedPt.map h.map_level hf, ⟨f e, by simpa [hpow] using map_dvd f he⟩, hθ, h.pos,
    fun {i} hi P _ htriv ↦ ?_⟩
  exact h.mem_of_forall_sub_mem hi (Ideal.comap f P) fun y ↦ by simpa [hpow] using htriv (f y)

/-- Galois descent at a prime not containing the level: if `σ` is tame at level `m` with exponent
`p`, `τ : V →ₛₗ[σ] V` has period `p`, and `P` is a prime ideal with `m ∉ P`, then some `r ∉ P`
multiplies every vector of `V` into the `R`-span of the fixed points of `τ`. -/
theorem IsTameAtLevel.exists_smul_mem_span_fixedPoints (h : IsTameAtLevel σ p m)
    (τ : V →ₛₗ[σ] V) (hτ : ∀ v : V, τ^[p] v = v) (P : Ideal R) [hP : P.IsPrime] (hm : m ∉ P) :
    ∃ r ∉ P, ∀ v : V, r • v ∈ Submodule.span R (fixedPoints τ) := by
  have hmove (i : ℕ) (hi : i ∈ Set.Ioo 0 p) : ∃ a : R, (σ ^ i) a - a ∉ P := by
    by_contra! htriv; exact hm (h.mem_of_forall_sub_mem hi P htriv)
  choose! u hu using hmove
  let orbit : R →+* ℕ → R := RingHom.pi fun i : ℕ ↦ σ ^ i
  let w : ℕ → R := ∏ i ∈ Ioo 0 p, ((σ ^ i) (u i) • 1 - orbit (u i))
  have hw_mem : w ∈ Submodule.span R (orbit.range : Set (ℕ → R)) := by
    have hadj : w ∈ Algebra.adjoin R (orbit.range : Set (ℕ → R)) := prod_mem fun i _ ↦
      sub_mem (Subalgebra.smul_mem _ (one_mem _) _) (Algebra.subset_adjoin ⟨u i, rfl⟩)
    simpa using (Algebra.adjoin_eq_span R (orbit.range : Set (ℕ → R))).le hadj
  have hw0 : w 0 ∉ P := by
    have heval : w 0 = ∏ i ∈ Ioo 0 p, ((σ ^ i) (u i) - u i) := by simp [w, orbit]
    rw [heval, hP.prod_mem_iff]; rintro ⟨i, hi, hmem⟩; exact hu i (mem_Ioo.mp hi) hmem
  refine ⟨w 0, hw0, fun v ↦ ?_⟩
  let L : (ℕ → R) →ₗ[R] V := ∑ z ∈ Finset.range p, (LinearMap.proj z).smulRight (τ^[z] v)
  have hL_orbit (a : R) : L (orbit a) ∈ fixedPoints τ := by
    have hsmul (z : ℕ) : τ^[z] (a • v) = (σ ^ z) a • τ^[z] v := by
      induction z with | zero => simp | succ z ih => simp [iterate_succ_apply', ih, -iterate_succ]
    have hval : L (orbit a) = ∑ z ∈ Finset.range p, τ^[z] (a • v) := by simp [L, orbit, hsmul]
    obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero h.pos.ne'
    rw [mem_fixedPoints, IsFixedPt, hval, map_sum]; simp_rw [← iterate_succ_apply' τ]
    rw [hq, sum_range_succ, sum_range_succ', ← hq, hτ, iterate_zero_apply]
  have hL_w : L w = w 0 • v := by
    rw [LinearMap.sum_apply, sum_eq_single_of_mem 0 (Finset.mem_range.mpr h.pos)]
    · simp
    · intro z hz hz_ne
      simp [w, orbit, prod_eq_zero (mem_Ioo.mpr ⟨Nat.pos_of_ne_zero hz_ne, Finset.mem_range.mp hz⟩)]
  have hle : (Submodule.span R (orbit.range : Set (ℕ → R))).map L ≤ .span R (fixedPoints τ) :=
    (L.map_span_le _ _).mpr <| by rintro _ ⟨a, rfl⟩; exact Submodule.subset_span (hL_orbit a)
  exact hle ⟨w, hw_mem, hL_w⟩

/-- If `σ` is tame at level `m` with exponent `p` and `c = 1 + m • Y` is a matrix cocycle of
twisted norm `1` under `σ.mapMatrix`, then some matrix `g = 1 + m • W` satisfies `c * g.map σ = g`.
-/
theorem IsTameAtLevel.exists_fixed_eq_one_add_smul (h : IsTameAtLevel σ p m)
    {c Y : Matrix n n R} (hY : c = 1 + m • Y)
    (hc : MonoidHom.twistedNorm σ.mapMatrix.toMonoidHom p c = 1) :
    ∃ g W : Matrix n n R, c * g.map σ = g ∧ g = 1 + m • W := by
  obtain ⟨e, w, he⟩ := h.exists_dvd_sum_sub_one
  let τ : Matrix n n R →ₛₗ[σ] Matrix n n R := .mulLeft R c ∘ₛₗ σ.toSemilinearMap.mapMatrix
  have hstep (v : Matrix n n R) : τ (1 + m • v) = 1 + m • (Y + τ v) := by
    simp [τ, hY, Matrix.map_add, Matrix.map_smul, h.map_level, mul_add, add_mul, smul_add,
      add_assoc]
  let Z (i : ℕ) : Matrix n n R := (fun v : Matrix n n R ↦ Y + τ v)^[i] 0
  have hZ (i : ℕ) : τ^[i] 1 = 1 + m • Z i := by
    induction i with | zero => simp [Z] | succ i ih => simp only [iterate_succ_apply', ih, hstep, Z]
  have hsmul (i : ℕ) (a : R) (v : Matrix n n R) : τ^[i] (a • v) = (σ ^ i) a • τ^[i] v := by
    induction i with | zero => simp | succ i ih => simp [iterate_succ_apply', ih, -iterate_succ]
  have hperiod (v : Matrix n n R) : τ^[p] v = v := by
    have hiter : τ^[p] v = MonoidHom.twistedNorm σ.mapMatrix.toMonoidHom p c *
        (σ.mapMatrix.toMonoidHom)^[p] v :=
      MonoidHom.iterate_mul_map_eq_twistedNorm_mul σ.mapMatrix.toMonoidHom c p v
    have hmap (k : ℕ) : (σ.mapMatrix.toMonoidHom)^[k] v = v.map (σ ^ k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [iterate_succ_apply', ih]
        ext i j; simp [RingHom.coe_pow, iterate_succ_apply', -iterate_succ]
    rw [hiter, hc, one_mul, hmap, h.pow_eq_one]; simp
  have hfixed : τ (∑ i ∈ Finset.range p, τ^[i] (e • 1)) = ∑ i ∈ Finset.range p, τ^[i] (e • 1) := by
    obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero h.pos.ne'
    rw [map_sum]; simp_rw [← iterate_succ_apply' τ]
    rw [hq, sum_range_succ, sum_range_succ', ← hq, hperiod, iterate_zero_apply]
  refine ⟨_, w • 1 + ∑ i ∈ Finset.range p, (σ ^ i) e • Z i, hfixed, ?_⟩
  calc ∑ i ∈ Finset.range p, τ^[i] (e • 1)
      = ∑ i ∈ Finset.range p, (σ ^ i) e • (1 + m • Z i) := by simp only [hsmul, hZ]
    _ = (∑ i ∈ Finset.range p, (σ ^ i) e) • 1 + m • ∑ i ∈ Finset.range p, (σ ^ i) e • Z i := by
        simp only [smul_add, sum_add_distrib, sum_smul, smul_sum, smul_comm m]
    _ = 1 + m • (w • 1 + ∑ i ∈ Finset.range p, (σ ^ i) e • Z i) := by
        rw [eq_add_of_sub_eq' he]; simp [add_smul, mul_smul, add_assoc]

end RingHom
