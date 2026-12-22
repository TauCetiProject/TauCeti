/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Frobenius
public import Mathlib.RingTheory.WittVector.Teichmuller
public import TauCeti.RingTheory.WittVector.Truncated.Ghost

import TauCeti.Algebra.Ring.Divisibility
import TauCeti.RingTheory.WittVector.MapEquiv
import TauCeti.RingTheory.WittVector.Ramified.PTypical

/-!
# Dwork's criterion at finite length, divisibility by `p`, and the Dwork lift

Let `σ` be a ring endomorphism of a commutative ring `R` lifting the `p`-th power map modulo `p`.
Dwork's criterion `TauCeti.WittVector.mem_range_ghostMap_iff` says that a sequence `(y_k)` is the
ghost sequence of a Witt vector over `R` exactly when `y_(k+1) ≡ σ(y_k)` modulo `p ^ (k + 1)` for
every `k`. This file proves the corresponding statement for the Witt vectors `W_n(R)` of length
`n`: a family `(y_i)_(i < n)` is the family of ghost components of an element of `W_n(R)` exactly
when the congruences hold for `k + 1 < n`. As at infinite length no torsion hypothesis is needed,
and when `p` is a nonzerodivisor of `R` the element of `W_n(R)` is unique
(`TruncatedWittVector.ghostComponents_injective`). The proof extends the family by iterating `σ`,
which preserves the congruences, and truncates a preimage of the extension.

When `p` is a nonzerodivisor of `R`, divisibility by `p` in `W(R)` can be read off the ghost
components: `x ∈ p W(R)` exactly when the ghost components of `x` are `p` times those of a Witt
vector, that is, every ghost component `w_k(x)` is divisible by `p` and the quotients `w_k(x) / p`
lie in the image of the ghost map. Through Dwork's criterion this says that `p ∣ w_0(x)` and
`w_(k+1)(x) ≡ σ(w_k(x))` modulo `p ^ (k + 2)` for every `k`. The same holds in `W_n(R)` for its
ghost components `w_0, …, w_(n-1)`. That a multiple of `p` satisfies these conditions holds over
every ring.

Divisibility by `p` is not detected by the ghost components without the hypothesis on `p`: over
`R = 𝔽_p[t] / (t ^ 2)` the element `V(t) = (0, t)` of `W_2(R)` has both ghost components zero, but
`p W_2(R)` consists of the vectors `(0, a ^ p)` and `t` is not a `p`-th power.

When `p` is a nonzerodivisor of `R`, the sequence `(σ^[n] a)_n` satisfies Dwork's criterion with
equalities, and the Witt vectors with these ghost components assemble into a ring homomorphism
`R → W(R)`, the *Dwork lift* of `σ`. Its zeroth coordinate is the identity, and it intertwines `σ`
with the Witt vector Frobenius. For `R = W(k)`, with `k` perfect of characteristic `p` and `σ` the
Witt vector Frobenius, it is the coefficient diagonal `W(k) → W(W(k))`, which sends `[a]` to
`[[a]]`.

## Main results

* `WittVector.natCast_mem_nonZeroDivisors`: if `p` is a nonzerodivisor of `R`, it is one of `W(R)`.
* `TruncatedWittVector.exists_ghostComponent_eq_iff`: Dwork's criterion for Witt vectors of
  length `n`.
* `WittVector.natCast_dvd_iff_exists_ghostComponent_eq`,
  `TruncatedWittVector.natCast_dvd_iff_exists_ghostComponent_eq`: `p ∣ x` exactly when the ghost
  components of `x` are `p` times those of another Witt vector, in `W(R)` and in `W_n(R)`.
* `WittVector.natCast_dvd_iff_dvd_ghostComponent`: divisibility by `p` in `W(R)` through
  congruences between the ghost components, whose forward implication is
  `WittVector.dvd_ghostComponent_of_natCast_dvd`.
* `TruncatedWittVector.natCast_dvd_iff_dvd_ghostComponent`: the same in `W_(n+1)(R)`, whose forward
  implication is `TruncatedWittVector.dvd_ghostComponent_of_natCast_dvd`.
* `TauCeti.WittVector.dworkLift`, `TauCeti.WittVector.ghostComponent_dworkLift`: the Dwork lift
  `R →+* W(R)` of a Frobenius lift `σ` on a `p`-torsion-free ring, with `n`-th ghost component
  `σ^[n]`; it is unique with this property (`TauCeti.WittVector.dworkLift_unique`), satisfies
  `F ∘ s = s ∘ σ` (`TauCeti.WittVector.frobenius_dworkLift`) and is natural
  (`TauCeti.WittVector.map_dworkLift`); it is the Teichmüller representative on every `a` with
  `σ a = a ^ p` (`TauCeti.WittVector.dworkLift_eq_teichmuller`).

## References

* L. Hesselholt and I. Madsen, *On the K-theory of local fields*, Ann. of Math. 158 (2003),
  §3.1.
* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  §1.2.1, Lemma 1.2.3, for the Dwork lift; `TauCeti.RamifiedWittVector.dworkLift` is its ramified
  analogue.
-/

public section

open scoped nonZeroDivisors

namespace TruncatedWittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

/-- **Dwork's criterion at finite length.** Let `σ` be a ring endomorphism of `R` lifting the
`p`-th power map modulo `p`. A family `y` indexed by `Fin n` is the family of ghost components of a
Witt vector of length `n` if and only if `y (k + 1) ≡ σ (y k)` modulo `p ^ (k + 1)` whenever
`k + 1 < n`. -/
theorem exists_ghostComponent_eq_iff (σ : R →+* R) (hσ : ∀ a, (p : R) ∣ σ a - a ^ p) {n : ℕ}
    (y : Fin n → R) :
    (∃ x : TruncatedWittVector p n R, ∀ i, ghostComponent i x = y i) ↔
      ∀ k (hk : k + 1 < n),
        (p : R) ^ (k + 1) ∣ y ⟨k + 1, hk⟩ - σ (y ⟨k, Nat.lt_of_succ_lt hk⟩) := by
  constructor
  · rintro ⟨x, hx⟩ k hk
    obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p n R x
    simpa only [← hx, ghostComponent_wittVector_truncate, WittVector.ghostMap_apply] using
      (TauCeti.WittVector.mem_range_ghostMap_iff σ hσ _).1 ⟨x, rfl⟩ k
  · intro hy
    rcases n with _ | n
    · exact ⟨0, fun i ↦ i.elim0⟩
    -- Past `n`, continue `y` by iterating `σ`; the extension satisfies every congruence.
    let z : ℕ → R := fun k ↦ if hk : k < n + 1 then y ⟨k, hk⟩ else σ^[k - n] (y (Fin.last n))
    have hz : ∀ k, ¬k + 1 < n + 1 → z (k + 1) = σ (z k) := fun k hk ↦ by
      by_cases hkn : k < n + 1
      · obtain rfl : k = n := by omega
        simp [z, Fin.last]
      · simp only [z, hk, hkn, ↓reduceDIte, show k + 1 - n = k - n + 1 by omega,
          Function.iterate_succ_apply']
    obtain ⟨x, hx⟩ := (TauCeti.WittVector.mem_range_ghostMap_iff σ hσ z).2 fun k ↦ by
      by_cases hk : k + 1 < n + 1
      · simpa only [z, hk, Nat.lt_of_succ_lt hk, ↓reduceDIte] using hy k hk
      · rw [hz k hk, sub_self]
        exact dvd_zero _
    refine ⟨WittVector.truncate (n + 1) x, fun i ↦ ?_⟩
    rw [ghostComponent_wittVector_truncate, ← WittVector.ghostMap_apply, hx]
    simp only [z, i.isLt, ↓reduceDIte, Fin.eta]

end TruncatedWittVector

namespace WittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

local notation "𝕎" => WittVector p

/-- If `p` is a nonzerodivisor of `R`, then `p` is a nonzerodivisor of `W(R)`: multiplication by
`p` acts on each ghost component, and the ghost map is injective. -/
theorem natCast_mem_nonZeroDivisors (hp : (p : R) ∈ R⁰) : (p : 𝕎 R) ∈ (𝕎 R)⁰ :=
  mem_nonZeroDivisors_iff_right.2 fun z hz ↦ TauCeti.WittVector.ghostMap_injective hp <|
    funext fun n ↦ by
      have h := congrArg (ghostComponent n) hz
      rw [map_mul, map_natCast, map_zero] at h
      rw [ghostMap_apply, map_zero, Pi.zero_apply, mem_nonZeroDivisors_iff_right.1 hp _ h]

/-- **Divisibility by `p` through ghost components.** Let `p` be a nonzerodivisor of `R`. A Witt
vector `x` over `R` is divisible by `p` if and only if its ghost components are `p` times those of a
Witt vector, that is, the quotients `w_k(x) / p` lie in the image of the ghost map. -/
theorem natCast_dvd_iff_exists_ghostComponent_eq (hp : (p : R) ∈ R⁰) (x : 𝕎 R) :
    (p : 𝕎 R) ∣ x ↔ ∃ z : 𝕎 R, ∀ i, ghostComponent i x = p * ghostComponent i z := by
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨z, fun i ↦ by rw [hz, map_mul, map_natCast]⟩, fun ⟨z, hz⟩ ↦ ⟨z, ?_⟩⟩
  exact TauCeti.WittVector.ghostMap_injective hp (funext fun i ↦ by simp [ghostMap_apply, hz])

/-- **The ghost components of a multiple of `p`.** Let `σ` be a ring endomorphism of `R` lifting the
`p`-th power map modulo `p`. If a Witt vector `x` over `R` is divisible by `p`, then `p` divides its
zeroth ghost component and `w_(k+1)(x) ≡ σ(w_k(x))` modulo `p ^ (k + 2)` for every `k`. Unlike the
converse (`WittVector.natCast_dvd_iff_dvd_ghostComponent`), this needs no hypothesis on `p`. -/
theorem dvd_ghostComponent_of_natCast_dvd (σ : R →+* R) (hσ : ∀ a, (p : R) ∣ σ a - a ^ p)
    {x : 𝕎 R} (hx : (p : 𝕎 R) ∣ x) :
    (p : R) ∣ ghostComponent 0 x ∧
      ∀ k, (p : R) ^ (k + 2) ∣ ghostComponent (k + 1) x - σ (ghostComponent k x) := by
  obtain ⟨z, rfl⟩ := hx
  simp only [map_mul, map_natCast, ← mul_sub]
  refine ⟨dvd_mul_right _ _, fun k ↦ ?_⟩
  rw [pow_succ']
  refine mul_dvd_mul_left _ ?_
  simpa only [ghostMap_apply] using (TauCeti.WittVector.mem_range_ghostMap_iff σ hσ _).1 ⟨z, rfl⟩ k

/-- **Divisibility by `p` through congruences of ghost components.** Let `p` be a nonzerodivisor of
`R` and `σ` a ring endomorphism of `R` lifting the `p`-th power map modulo `p`. A Witt vector `x`
over `R` is divisible by `p` if and only if `p` divides its zeroth ghost component and
`w_(k+1)(x) ≡ σ(w_k(x))` modulo `p ^ (k + 2)` for every `k`. These conditions say that every ghost
component of `x` is divisible by `p` and that the quotients satisfy Dwork's criterion
`TauCeti.WittVector.mem_range_ghostMap_iff`. -/
theorem natCast_dvd_iff_dvd_ghostComponent (hp : (p : R) ∈ R⁰) (σ : R →+* R)
    (hσ : ∀ a, (p : R) ∣ σ a - a ^ p) (x : 𝕎 R) :
    (p : 𝕎 R) ∣ x ↔ (p : R) ∣ ghostComponent 0 x ∧
      ∀ k, (p : R) ^ (k + 2) ∣ ghostComponent (k + 1) x - σ (ghostComponent k x) := by
  refine ⟨dvd_ghostComponent_of_natCast_dvd σ hσ, fun ⟨h₀, h⟩ ↦ ?_⟩
  -- Every ghost component is divisible by `p`, and the quotients satisfy Dwork's criterion.
  choose y hy using fun k ↦ σ.natCast_dvd_of_dvd_sub_map (w := fun k ↦ ghostComponent k x) h₀
    (fun j _ ↦ (dvd_pow_self _ (by omega)).trans (h j)) k le_rfl
  obtain ⟨z, rfl⟩ := (TauCeti.WittVector.mem_range_ghostMap_iff σ hσ y).2 fun k ↦ by
    simpa only [hy, map_mul, map_natCast, ← mul_sub, pow_succ',
      dvd_cancel_left_mem_nonZeroDivisors hp] using h k
  exact (natCast_dvd_iff_exists_ghostComponent_eq hp x).2 ⟨z, fun i ↦ by rw [hy, ghostMap_apply]⟩

end WittVector

namespace TruncatedWittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] {n : ℕ}

/-- **Divisibility by `p` through ghost components in `W_n(R)`.** Let `p` be a nonzerodivisor of
`R`. An element `x` of `W_n(R)` is divisible by `p` if and only if its ghost components are `p`
times those of an element of `W_n(R)`. -/
theorem natCast_dvd_iff_exists_ghostComponent_eq (hp : (p : R) ∈ R⁰)
    (x : TruncatedWittVector p n R) :
    (p : TruncatedWittVector p n R) ∣ x ↔
      ∃ z : TruncatedWittVector p n R, ∀ i, ghostComponent i x = p * ghostComponent i z := by
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨z, fun i ↦ by rw [hz, map_mul, map_natCast]⟩, fun ⟨z, hz⟩ ↦ ⟨z, ?_⟩⟩
  exact ghostComponents_injective hp (funext fun i ↦ by simp [hz])

/-- **The ghost components of a multiple of `p` in `W_(n+1)(R)`.** Let `σ` be a ring endomorphism of
`R` lifting the `p`-th power map modulo `p`. If `x ∈ W_(n+1)(R)` is divisible by `p`, then `p`
divides its zeroth ghost component and `w_(k+1)(x) ≡ σ(w_k(x))` modulo `p ^ (k + 2)` for every
`k < n`. Unlike the converse (`TruncatedWittVector.natCast_dvd_iff_dvd_ghostComponent`), this needs
no hypothesis on `p`. -/
theorem dvd_ghostComponent_of_natCast_dvd (σ : R →+* R) (hσ : ∀ a, (p : R) ∣ σ a - a ^ p)
    {x : TruncatedWittVector p (n + 1) R} (hx : (p : TruncatedWittVector p (n + 1) R) ∣ x) :
    (p : R) ∣ ghostComponent 0 x ∧ ∀ k : Fin n,
      (p : R) ^ ((k : ℕ) + 2) ∣ ghostComponent k.succ x - σ (ghostComponent k.castSucc x) := by
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨z, rfl⟩ := WittVector.truncate_surjective p (n + 1) R z
  have h := WittVector.dvd_ghostComponent_of_natCast_dvd σ hσ
    (dvd_mul_right (p : WittVector p R) z)
  simp only [map_mul, map_natCast, ghostComponent_wittVector_truncate, Fin.val_zero, Fin.val_succ,
    Fin.val_castSucc] at h ⊢
  exact ⟨h.1, fun k ↦ h.2 k⟩

/-- **Divisibility by `p` through congruences of ghost components in `W_(n+1)(R)`.** Let `p` be a
nonzerodivisor of `R` and `σ` a ring endomorphism of `R` lifting the `p`-th power map modulo `p`.
An element `x` of `W_(n+1)(R)` is divisible by `p` if and only if `p` divides its zeroth ghost
component and `w_(k+1)(x) ≡ σ(w_k(x))` modulo `p ^ (k + 2)` for every `k < n`. -/
theorem natCast_dvd_iff_dvd_ghostComponent (hp : (p : R) ∈ R⁰) (σ : R →+* R)
    (hσ : ∀ a, (p : R) ∣ σ a - a ^ p) (x : TruncatedWittVector p (n + 1) R) :
    (p : TruncatedWittVector p (n + 1) R) ∣ x ↔ (p : R) ∣ ghostComponent 0 x ∧ ∀ k : Fin n,
      (p : R) ^ ((k : ℕ) + 2) ∣ ghostComponent k.succ x - σ (ghostComponent k.castSucc x) := by
  refine ⟨dvd_ghostComponent_of_natCast_dvd σ hσ, fun ⟨h₀, h⟩ ↦ ?_⟩
  -- Lift `x` to a Witt vector, whose ghost components form a sequence indexed by `ℕ`.
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p (n + 1) R x
  simp only [ghostComponent_wittVector_truncate, Fin.val_zero, Fin.val_succ, Fin.val_castSucc]
    at h₀ h
  -- Every retained ghost component is divisible by `p`; choose the quotients up to `n`, and junk
  -- values beyond. The quotients satisfy Dwork's criterion.
  have hdvd := σ.natCast_dvd_of_dvd_sub_map (w := fun k ↦ WittVector.ghostComponent k x) h₀
    fun k hk ↦ (dvd_pow_self _ (by omega)).trans (h ⟨k, hk⟩)
  choose y hy using fun k ↦ (em (k ≤ n)).elim
    (fun hk ↦ (hdvd k hk).imp fun c hc _ ↦ hc) fun hk ↦ ⟨0, fun h ↦ absurd h hk⟩
  obtain ⟨z, hz⟩ := (exists_ghostComponent_eq_iff σ hσ fun i : Fin (n + 1) ↦ y i).2
    fun k hk ↦ by
      simpa only [hy (k + 1) (by omega), hy k (by omega), map_mul, map_natCast, ← mul_sub,
        pow_succ', dvd_cancel_left_mem_nonZeroDivisors hp] using h ⟨k, by omega⟩
  refine (natCast_dvd_iff_exists_ghostComponent_eq hp _).2 ⟨z, fun i ↦ ?_⟩
  rw [ghostComponent_wittVector_truncate, hy _ (Nat.le_of_lt_succ i.isLt), hz]

end TruncatedWittVector

/-! ### The Dwork lift of a Frobenius lift -/

namespace TauCeti.WittVector

open _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

local notation "𝕎" => _root_.WittVector p

/-- Dwork's criterion supplies a Witt vector with ghost components `σ^[n] a`: its successive
congruences are equalities. -/
private theorem exists_ghostComponent_eq_iterate (σ : R →+* R)
    (hσ : ∀ a, (p : R) ∣ σ a - a ^ p) (a : R) : ∃ x : 𝕎 R, ∀ n, ghostComponent n x = σ^[n] a := by
  obtain ⟨x, hx⟩ := (mem_range_ghostMap_iff σ hσ fun n ↦ σ^[n] a).2 fun n ↦ by
    simp [Function.iterate_succ_apply']
  exact ⟨x, fun n ↦ by rw [← ghostMap_apply, hx]⟩

/-- A choice of the Witt vector with ghost components `σ^[n] a`, before torsion-freeness makes the
choice a ring homomorphism. -/
private noncomputable def dworkFun (σ : R →+* R) (hσ : ∀ a, (p : R) ∣ σ a - a ^ p) (a : R) : 𝕎 R :=
  (exists_ghostComponent_eq_iterate σ hσ a).choose

private theorem ghostComponent_dworkFun (σ : R →+* R) (hσ : ∀ a, (p : R) ∣ σ a - a ^ p) (a : R)
    (n : ℕ) : ghostComponent n (dworkFun σ hσ a) = σ^[n] a :=
  (exists_ghostComponent_eq_iterate σ hσ a).choose_spec n

/-- **The Dwork lift** of a Frobenius lift. Let `p` be a nonzerodivisor of `R` and `σ` a ring
endomorphism of `R` lifting the `p`-th power map modulo `p`. The Dwork lift is the ring
homomorphism `R →+* W(R)` whose `n`-th ghost component is `σ^[n]`; its zeroth coordinate is the
identity. For `R = W(k)` with `k` perfect of characteristic `p` and `σ` the Witt vector Frobenius,
it is the coefficient diagonal `W(k) → W(W(k))`. -/
noncomputable def dworkLift (hp : (p : R) ∈ R⁰) (σ : R →+* R)
    (hσ : ∀ a, (p : R) ∣ σ a - a ^ p) : R →+* 𝕎 R where
  toFun := dworkFun σ hσ
  map_zero' := ghostMap_injective hp <| funext fun n ↦ by
    simp [ghostMap_apply, ghostComponent_dworkFun]
  map_one' := ghostMap_injective hp <| funext fun n ↦ by
    simp [ghostMap_apply, ghostComponent_dworkFun]
  map_add' a b := ghostMap_injective hp <| funext fun n ↦ by
    simp [ghostMap_apply, ghostComponent_dworkFun]
  map_mul' a b := ghostMap_injective hp <| funext fun n ↦ by
    simp [ghostMap_apply, ghostComponent_dworkFun]

variable (hp : (p : R) ∈ R⁰) (σ : R →+* R) (hσ : ∀ a, (p : R) ∣ σ a - a ^ p)

/-- The `n`-th ghost component of the Dwork lift is the `n`-th iterate of the Frobenius lift. -/
@[simp]
theorem ghostComponent_dworkLift (a : R) (n : ℕ) :
    ghostComponent n (dworkLift hp σ hσ a) = σ^[n] a :=
  ghostComponent_dworkFun σ hσ a n

/-- The Dwork lift is a section of the zeroth coordinate. -/
@[simp]
theorem coeff_zero_dworkLift (a : R) : (dworkLift hp σ hσ a).coeff 0 = a := by
  simpa [ghostComponent_apply, wittPolynomial_zero] using ghostComponent_dworkLift hp σ hσ a 0

/-- The Dwork lift is the only ring homomorphism `R →+* W(R)` whose `n`-th ghost component is the
`n`-th iterate of `σ`. -/
theorem dworkLift_unique (f : R →+* 𝕎 R) (hf : ∀ a n, ghostComponent n (f a) = σ^[n] a) :
    f = dworkLift hp σ hσ :=
  RingHom.ext fun a ↦ ghostMap_injective hp <| funext fun n ↦ by
    rw [ghostMap_apply, ghostMap_apply, hf, ghostComponent_dworkLift]

/-- The Dwork lift intertwines `σ` with the Witt vector Frobenius: `F (s a) = s (σ a)`. -/
@[simp]
theorem frobenius_dworkLift (a : R) : frobenius (dworkLift hp σ hσ a) = dworkLift hp σ hσ (σ a) :=
  ghostMap_injective hp <| funext fun n ↦ by
    rw [ghostMap_apply, ghostMap_apply, ghostComponent_frobenius, ghostComponent_dworkLift,
      ghostComponent_dworkLift, Function.iterate_succ_apply]

/-- On an element `a` with `σ a = a ^ p`, the Dwork lift is the Teichmüller representative. -/
theorem dworkLift_eq_teichmuller {a : R} (ha : σ a = a ^ p) :
    dworkLift hp σ hσ a = teichmuller p a :=
  ghostMap_injective hp <| funext fun n ↦ by
    rw [ghostMap_apply, ghostMap_apply, ghostComponent_dworkLift, ghostComponent_teichmuller]
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_pow, ha, ← pow_mul, pow_succ']

/-- The Dwork lift is natural for ring homomorphisms intertwining the Frobenius lifts. -/
theorem map_dworkLift (hpS : (p : S) ∈ S⁰) (τ : S →+* S) (hτ : ∀ b, (p : S) ∣ τ b - b ^ p)
    (f : R →+* S) (hf : Function.Semiconj f σ τ) (a : R) :
    map f (dworkLift hp σ hσ a) = dworkLift hpS τ hτ (f a) :=
  ghostMap_injective hpS <| funext fun n ↦ by
    rw [ghostMap_apply, ghostMap_apply, ghostComponent_map, ghostComponent_dworkLift,
      ghostComponent_dworkLift, (hf.iterate_right n).eq]

end TauCeti.WittVector
