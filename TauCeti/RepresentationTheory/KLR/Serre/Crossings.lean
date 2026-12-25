/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.List.Range
public import Mathlib.Tactic.NoncommRing

/-!
# Moving one strand across divided-power idempotents

This file contains the computations in an arbitrary ring behind the Serre decomposition for quiver
Hecke algebras. The crossings `p 0, …, p (m - 1)` of `m + 1` strands enter only through their
relations, collected in `TauCeti.KLR.IsSerreCrossings`: one strand has a distinguished colour, `ε k`
is the idempotent of the sequence with this strand in position `k`, and `E k` is an idempotent under
`ε k` which behaves like a divided-power idempotent for the crossings of the other strands. These
relations are symmetric under reading the strands from right to left
(`TauCeti.KLR.IsSerreCrossings.reverse`), so each statement on the descending products
`p k * ⋯ * p 0` has a mirror image for the ascending products `p k * ⋯ * p (m - 1)`.

## Main results

* `TauCeti.KLR.IsSerreCrossings.mul_descendingProd_mul` and
  `TauCeti.KLR.IsSerreCrossings.mul_ascendingProd_mul`: `E k * (p k ⋯ p 0)` absorbs `E (k + 1)` on
  the right, and `E (k + 1) * (p k ⋯ p (m - 1))` absorbs `E k`.
* `TauCeti.KLR.IsSerreCrossings.mul_descendingProd_mul_descendingProd` and
  `TauCeti.KLR.IsSerreCrossings.mul_ascendingProd_mul_ascendingProd`: two consecutive such products
  compose to zero.
* `TauCeti.KLR.IsSerreCrossings.descendingProd_ascendingProd_sub`: the two composites of a
  descending and an ascending product at an interior position differ by the failure of the
  braid relation.
* `TauCeti.KLR.mul_pow_mul_descendingProd`, `TauCeti.KLR.mul_pow_mul_ascendingProd` and
  `TauCeti.KLR.mul_pow_mul_pow_mul_descendingProd_mul_ascendingProd`: the evaluation of powers of
  dots between such an idempotent and a product of crossings.

## References

* R. Rouquier, *2-Kac–Moody algebras*, Lemma 3.13.
-/

public section

namespace TauCeti.KLR

variable {R : Type*} [Ring R]

/-- The descending product `p (t - 1) * ⋯ * p 1 * p 0`. -/
def descendingProd (p : ℕ → R) (t : ℕ) : R := ((List.range t).reverse.map p).prod

theorem descendingProd_def (p : ℕ → R) (t : ℕ) :
    descendingProd p t = ((List.range t).reverse.map p).prod := (rfl)

@[simp]
theorem descendingProd_zero (p : ℕ → R) : descendingProd p 0 = 1 := by
  simp [descendingProd]

theorem descendingProd_succ (p : ℕ → R) (t : ℕ) :
    descendingProd p (t + 1) = p t * descendingProd p t := by
  simp [descendingProd, List.range_succ]

theorem commute_descendingProd {p : ℕ → R} {t : ℕ} {c : R} (h : ∀ s < t, Commute c (p s)) :
    Commute c (descendingProd p t) := by
  rw [descendingProd]
  exact Commute.list_prod_right _ _ (by simpa using h)

/-- **Dots through a descending product of crossings.** Suppose `q (s + 1) * p s` and
`p s * q s` differ by `σ * κ s` as in the nilHecke relation, and `D` is killed by the `p s` and
fixed by the `κ s`. Then, for `a ≤ t`, the element `D * q t ^ a * p (t - 1) ⋯ p 0` is `σ ^ t * D`
when `a = t` and vanishes otherwise. -/
theorem mul_pow_mul_descendingProd {p q κ : ℕ → R} {σ D : R} {N : ℕ} (hσ : ∀ x, Commute σ x)
    (hq : ∀ r s, Commute (q r) (q s)) (hκ : ∀ r s, Commute (q r) (κ s))
    (hqp : ∀ r s, s + 1 < r → r ≤ N → Commute (q r) (p s))
    (hslide : ∀ s < N, q (s + 1) * p s = p s * q s + σ * κ s)
    (hD : ∀ s < N, D * p s = 0) (hDκ : ∀ s < N, D * κ s = D) {t a : ℕ} (ht : t ≤ N) (ha : a ≤ t) :
    D * q t ^ a * descendingProd p t = if a = t then σ ^ t * D else 0 := by
  induction t generalizing a with
  | zero => simp [Nat.le_zero.mp ha]
  | succ t ih =>
    have hstep (b : ℕ) : D * q (t + 1) ^ b * p t =
        σ * ∑ c ∈ Finset.range b, D * q t ^ (b - 1 - c) * q (t + 1) ^ c := by
      induction b with
      | zero => simp [hD t ht]
      | succ b ihb =>
        calc D * q (t + 1) ^ (b + 1) * p t
            = D * q (t + 1) ^ b * p t * q t + D * q (t + 1) ^ b * (σ * κ t) := by
              rw [pow_succ, mul_assoc, mul_assoc, hslide t ht]; noncomm_ring
          _ = σ * (∑ c ∈ Finset.range b, D * q t ^ (b - c) * q (t + 1) ^ c +
                D * q (t + 1) ^ b) := by
              have hκD : D * q (t + 1) ^ b * (σ * κ t) = σ * (D * q (t + 1) ^ b) := by
                rw [(hσ (κ t)).eq, ← mul_assoc, mul_assoc D, ((hκ (t + 1) t).pow_left b).eq,
                  ← mul_assoc, hDκ t ht, ← (hσ _).eq]
              rw [ihb, hκD, mul_add, mul_assoc σ, Finset.sum_mul]
              congr 2
              refine Finset.sum_congr rfl fun c hc => ?_
              rw [mul_assoc, ((hq t (t + 1)).pow_right c).symm.eq, ← mul_assoc, mul_assoc D,
                ← pow_succ]
              congr 4
              have := Finset.mem_range.mp hc
              omega
          _ = _ := by simp [Finset.sum_range_succ]
    have hcomm (c : ℕ) : Commute (q (t + 1) ^ c) (descendingProd p t) :=
      (commute_descendingProd fun s hs => hqp _ _ (by omega) ht).pow_left c
    rw [descendingProd_succ, ← mul_assoc, hstep, mul_assoc, Finset.sum_mul]
    have hterm : ∀ c ∈ Finset.range a, D * q t ^ (a - 1 - c) * q (t + 1) ^ c *
        descendingProd p t = if c = 0 ∧ a = t + 1 then σ ^ t * D else 0 := fun c hc => by
      have hc := Finset.mem_range.mp hc
      rw [mul_assoc, (hcomm c).eq, ← mul_assoc, ih (by omega) (by omega)]
      by_cases h : c = 0 ∧ a = t + 1
      · obtain ⟨rfl, rfl⟩ := h
        simp
      · rw [ite_eq_right h, ite_eq_right (by omega), zero_mul]
    rw [Finset.sum_congr rfl hterm]
    by_cases h : a = t + 1
    · subst h
      simp [pow_succ', mul_assoc]
    · simp [h]

/-- The crossings `p s` of `m + 1` strands, of which one has a distinguished colour, together with
the sequence idempotents `ε k` in which this strand is the one numbered `k`, and idempotents
`E k` under `ε k` for which all crossings of the other strands act as for a divided power. A
crossing `p s` involves the distinguished strand of `ε k` when `s = k` or `s + 1 = k`. -/
structure IsSerreCrossings (m : ℕ) (p ε E : ℕ → R) : Prop where
  /-- Distant crossings commute. -/
  distant : ∀ {r s}, r + 2 ≤ s → s < m → Commute (p r) (p s)
  /-- Crossings away from the distinguished strand preserve its position. -/
  commute : ∀ {k s}, k ≤ m → s < m → s ≠ k → s + 1 ≠ k → Commute (p s) (ε k)
  /-- Crossings away from the distinguished strand square to zero. -/
  square : ∀ {k s}, k ≤ m → s < m → s ≠ k → s + 1 ≠ k → p s * p s * ε k = 0
  /-- The braid relation holds unless the distinguished strand is the middle one. -/
  braid : ∀ {k r}, k ≤ m → r + 1 < m → k ≠ r + 1 →
    p (r + 1) * p r * p (r + 1) * ε k = p r * p (r + 1) * p r * ε k
  /-- A crossing moves the distinguished strand one step to the right. -/
  shift : ∀ {s}, s < m → ε s * p s = p s * ε (s + 1)
  /-- A crossing moves the distinguished strand one step to the left. -/
  shift' : ∀ {s}, s < m → ε (s + 1) * p s = p s * ε s
  /-- `E k` is an idempotent. -/
  idem : ∀ {k}, E k * E k = E k
  /-- `E k` lies under `ε k` on the left. -/
  left : ∀ {k}, ε k * E k = E k
  /-- `E k` is a left multiple of every crossing away from the distinguished strand. -/
  factor : ∀ {k s}, k ≤ m → s < m → s ≠ k → s + 1 ≠ k → ∃ w, E k = w * p s
  /-- The elements absorbing `E k` on the right are those absorbing `ε k` and killed by all
  crossings away from the distinguished strand. -/
  absorb : ∀ {k x}, k ≤ m → (x * E k = x ↔
    x * ε k = x ∧ ∀ s < m, s ≠ k → s + 1 ≠ k → x * p s = 0)

namespace IsSerreCrossings

variable {m : ℕ} {p ε E : ℕ → R}

/-- Reading the strands from right to left. -/
theorem reverse (h : IsSerreCrossings m p ε E) :
    IsSerreCrossings m (fun s => p (m - 1 - s)) (fun k => ε (m - k)) (fun k => E (m - k)) where
  distant hr hs := (h.distant (by omega) (by omega)).symm
  commute hk hs h₀ h₁ := h.commute (by omega) (by omega) (by omega) (by omega)
  square hk hs h₀ h₁ := h.square (by omega) (by omega) (by omega) (by omega)
  braid {k r} hk hr hkr := by
    have := h.braid (k := m - k) (r := m - 1 - (r + 1)) (by omega) (by omega) (by omega)
    rw [show m - 1 - (r + 1) + 1 = m - 1 - r by omega] at this
    exact this.symm
  shift {s} hs := by
    have := h.shift' (s := m - 1 - s) (by omega)
    rwa [show m - 1 - s + 1 = m - s by omega, show ε (m - 1 - s) = ε (m - (s + 1)) by
      congr 1; omega] at this
  shift' {s} hs := by
    have := h.shift (s := m - 1 - s) (by omega)
    rwa [show m - 1 - s + 1 = m - s by omega, show ε (m - 1 - s) = ε (m - (s + 1)) by
      congr 1; omega] at this
  idem := h.idem
  left := h.left
  factor hk hs h₀ h₁ := h.factor (by omega) (by omega) (by omega) (by omega)
  absorb {k x} hk := by
    rw [h.absorb (by omega)]
    refine and_congr_right fun _ => ⟨fun H s hs h₀ h₁ => H _ (by omega) (by omega) (by omega),
      fun H s hs h₀ h₁ => ?_⟩
    simpa [show m - 1 - (m - 1 - s) = s by omega] using
      H (m - 1 - s) (by omega) (by omega) (by omega)

variable (h : IsSerreCrossings m p ε E)
include h

theorem mul_seq {k : ℕ} (hk : k ≤ m) : E k * ε k = E k :=
  ((h.absorb hk).mp h.idem).1

theorem mul_crossing {k s : ℕ} (hk : k ≤ m) (hs : s < m) (h₀ : s ≠ k) (h₁ : s + 1 ≠ k) :
    E k * p s = 0 :=
  ((h.absorb hk).mp h.idem).2 s hs h₀ h₁

private theorem commute_descendingProd_seq {k t : ℕ} (hk : k ≤ m) (ht : t < k) :
    Commute (descendingProd p t) (ε k) :=
  (commute_descendingProd fun s hs =>
    (h.commute hk (by omega) (by omega) (by omega)).symm).symm

/-- A crossing slides through a longer descending product, moving one strand to the left. -/
private theorem descendingProd_mul_crossing {k r t : ℕ} (hk : k ≤ m) (ht : t ≤ k)
    (hr : r + 2 ≤ t) :
    descendingProd p t * p (r + 1) * ε k = p r * descendingProd p t * ε k := by
  induction t, hr using Nat.le_induction with
  | base =>
    have hc : Commute (descendingProd p r) (p (r + 1)) :=
      (commute_descendingProd fun s hs => (h.distant (by omega) (by omega)).symm).symm
    have hε := h.commute_descendingProd_seq (t := r) hk (by omega)
    calc descendingProd p (r + 2) * p (r + 1) * ε k
        = p (r + 1) * p r * p (r + 1) * ε k * descendingProd p r := by
          simp only [descendingProd_succ, mul_assoc, hc.eq, hε.eq]
      _ = _ := by
          rw [h.braid hk (by omega) (by omega)]
          simp only [descendingProd_succ, mul_assoc, hε.eq]
  | succ t hrt ih =>
    rw [descendingProd_succ, mul_assoc, mul_assoc, ← mul_assoc _ (p (r + 1)), ih (by omega),
      ← mul_assoc, ← mul_assoc, ← mul_assoc, ((h.distant hrt (by omega)).symm).eq]

private theorem descendingProd_mul_crossing_zero {k t : ℕ} (hk : k ≤ m) (h₂ : 2 ≤ k)
    (h₁ : 1 ≤ t) (ht : t ≤ m) : descendingProd p t * p 0 * ε k = 0 := by
  induction t, h₁ using Nat.le_induction with
  | base => simpa [descendingProd_succ] using h.square (s := 0) hk (by omega) (by omega) (by omega)
  | succ t _ ih =>
    rw [descendingProd_succ, mul_assoc, mul_assoc, ← mul_assoc _ (p 0), ih (by omega), mul_zero]

/-- Two nested descending products vanish. -/
private theorem descendingProd_mul_descendingProd {k s t : ℕ} (hk : k ≤ m) (h₂ : 2 ≤ k)
    (hs : 1 ≤ s) (hst : s ≤ t) (ht : t ≤ k) :
    descendingProd p t * descendingProd p s * ε k = 0 := by
  induction s, hs using Nat.le_induction with
  | base =>
    simpa [descendingProd_succ] using h.descendingProd_mul_crossing_zero hk h₂ hst (by omega)
  | succ s hs ih =>
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hs
    have hε := h.commute_descendingProd_seq (t := r + 1) hk (by omega)
    rw [descendingProd_succ, ← mul_assoc, mul_assoc, hε.eq, ← mul_assoc,
      h.descendingProd_mul_crossing hk ht (by omega), mul_assoc, ← hε.eq, mul_assoc,
      ← mul_assoc _ _ (ε k), ih (by omega), mul_zero]

private theorem seq_mul_descendingProd {k : ℕ} (hk : k < m) :
    ε k * descendingProd p (k + 1) = descendingProd p (k + 1) * ε (k + 1) := by
  rw [descendingProd_succ, ← mul_assoc, h.shift hk, mul_assoc, mul_assoc,
    (h.commute_descendingProd_seq hk (Nat.lt_succ_self k)).eq]

/-- The element `E k * (p k ⋯ p 0)` absorbs `E (k + 1)` on the right. -/
theorem mul_descendingProd_mul {k : ℕ} (hk : k < m) :
    E k * descendingProd p (k + 1) * E (k + 1) = E k * descendingProd p (k + 1) := by
  have hε : E k * descendingProd p (k + 1) * ε (k + 1) = E k * descendingProd p (k + 1) := by
    rw [mul_assoc, ← h.seq_mul_descendingProd hk, ← mul_assoc, h.mul_seq hk.le]
  refine (h.absorb hk).mpr ⟨hε, fun s hs h₀ h₁ => ?_⟩
  -- Bring the crossing `p s` next to `E k`, or to the bottom of the descending product.
  rw [← hε, mul_assoc, ← (h.commute hk hs h₀ h₁).eq, mul_assoc]
  rcases Nat.lt_or_ge (k + 1) s with hks | hks
  · have hc : Commute (descendingProd p (k + 1)) (p s) :=
      (commute_descendingProd fun r hr => (h.distant (by omega) hs).symm).symm
    rw [hc.left_comm, ← mul_assoc, h.mul_crossing hk.le hs (by omega) (by omega), zero_mul]
  · rw [← mul_assoc (descendingProd p _)]
    cases s with
    | zero => rw [h.descendingProd_mul_crossing_zero hk (by omega) (by omega) hk, mul_zero]
    | succ s =>
      rw [h.descendingProd_mul_crossing hk le_rfl (by omega), ← mul_assoc, ← mul_assoc,
        h.mul_crossing hk.le (by omega) (by omega) (by omega), zero_mul, zero_mul]

/-- Two consecutive descending products between the idempotents `E k` compose to zero. -/
theorem mul_descendingProd_mul_descendingProd {k : ℕ} (hk : k + 2 ≤ m) :
    E k * descendingProd p (k + 1) * (descendingProd p (k + 2) * E (k + 2)) = 0 := by
  obtain ⟨w, hw⟩ := h.factor (k := k) (s := k + 1) (by omega) (by omega) (by omega) (by omega)
  have hz := h.descendingProd_mul_descendingProd (t := k + 2) hk (by omega) (by omega) le_rfl le_rfl
  calc E k * descendingProd p (k + 1) * (descendingProd p (k + 2) * E (k + 2))
      = w * (descendingProd p (k + 2) * descendingProd p (k + 2) * ε (k + 2)) * E (k + 2) := by
        rw [hw, mul_assoc w, ← descendingProd_succ]
        simp only [mul_assoc, h.left]
    _ = 0 := by rw [hz, mul_zero, zero_mul]

end IsSerreCrossings

/-- The ascending product `p k * p (k + 1) * ⋯ * p (m - 1)`. -/
def ascendingProd (p : ℕ → R) (m k : ℕ) : R := descendingProd (fun s => p (m - 1 - s)) (m - k)

theorem ascendingProd_def (p : ℕ → R) (m k : ℕ) :
    ascendingProd p m k = descendingProd (fun s => p (m - 1 - s)) (m - k) := (rfl)

@[simp]
theorem ascendingProd_self (p : ℕ → R) (m : ℕ) : ascendingProd p m m = 1 := by
  simp [ascendingProd]

theorem ascendingProd_of_lt (p : ℕ → R) {m k : ℕ} (hk : k < m) :
    ascendingProd p m k = p k * ascendingProd p m (k + 1) := by
  rw [ascendingProd, ascendingProd, show m - k = m - (k + 1) + 1 by omega, descendingProd_succ,
    show m - 1 - (m - (k + 1)) = k by omega]

theorem commute_ascendingProd {p : ℕ → R} {m k : ℕ} {c : R}
    (h : ∀ s < m, k ≤ s → Commute c (p s)) : Commute c (ascendingProd p m k) :=
  commute_descendingProd fun s hs => h _ (by omega) (by omega)

namespace IsSerreCrossings

variable {m : ℕ} {p ε E : ℕ → R} (h : IsSerreCrossings m p ε E)
include h

/-- The element `E (k + 1) * (p k ⋯ p (m - 1))` absorbs `E k` on the right. -/
theorem mul_ascendingProd_mul {k : ℕ} (hk : k < m) :
    E (k + 1) * ascendingProd p m k * E k = E (k + 1) * ascendingProd p m k := by
  have := h.reverse.mul_descendingProd_mul (k := m - (k + 1)) (by omega)
  simpa only [ascendingProd, show m - (k + 1) + 1 = m - k by omega,
    show m - (m - (k + 1)) = k + 1 by omega, show m - (m - k) = k by omega] using this

/-- Two consecutive ascending products between the idempotents `E k` compose to zero. -/
theorem mul_ascendingProd_mul_ascendingProd {k : ℕ} (hk : k + 2 ≤ m) :
    E (k + 2) * ascendingProd p m (k + 1) * (ascendingProd p m k * E k) = 0 := by
  have := h.reverse.mul_descendingProd_mul_descendingProd (k := m - (k + 2)) (by omega)
  simpa only [ascendingProd, show m - (k + 2) + 1 = m - (k + 1) by omega,
    show m - (k + 2) + 2 = m - k by omega,
    show m - (m - (k + 2)) = k + 2 by omega, show m - (m - k) = k by omega] using this

private theorem commute_ascendingProd_seq {k r : ℕ} (hr : k < r) :
    Commute (ε k) (ascendingProd p m r) :=
  commute_ascendingProd fun s hs hrs => (h.commute (by omega) hs (by omega) (by omega)).symm

private theorem commute_descendingProd_ascendingProd {t r : ℕ} (hr : t < r) :
    Commute (descendingProd p t) (ascendingProd p m r) :=
  commute_ascendingProd fun _ hs hrs =>
    (commute_descendingProd fun _ hs' => (h.distant (by omega) hs).symm).symm

/-- At an interior position the two composites of a descending and an ascending product differ by
the failure of the braid relation at the distinguished strand. -/
theorem descendingProd_ascendingProd_sub {k : ℕ} (hk : k + 1 < m) :
    E (k + 1) * descendingProd p (k + 2) * ascendingProd p m (k + 1) -
      E (k + 1) * ascendingProd p m k * descendingProd p (k + 1) =
    E (k + 1) * ((p (k + 1) * p k * p (k + 1) - p k * p (k + 1) * p k) * ε (k + 1)) *
      (descendingProd p k * ascendingProd p m (k + 2)) := by
  have hdu := h.commute_descendingProd_ascendingProd (t := k) (r := k + 2) (by omega)
  have hd : Commute (descendingProd p k) (p (k + 1)) :=
    (commute_descendingProd fun s hs => (h.distant (by omega) hk).symm).symm
  have hu : Commute (p k) (ascendingProd p m (k + 2)) :=
    commute_ascendingProd fun s hs hks => h.distant hks hs
  -- Both cubic products preserve the position of the distinguished strand.
  have h₁ : ε (k + 1) * (p (k + 1) * p k * p (k + 1)) =
      p (k + 1) * p k * p (k + 1) * ε (k + 1) := by
    rw [← mul_assoc, ← mul_assoc, h.shift hk, mul_assoc (p _),
      ← (h.commute hk (by omega) (by omega) (by omega)).eq, mul_assoc, mul_assoc, h.shift' hk]
    simp only [mul_assoc]
  have h₂ : ε (k + 1) * (p k * p (k + 1) * p k) = p k * p (k + 1) * p k * ε (k + 1) := by
    rw [← mul_assoc, ← mul_assoc, h.shift' (by omega), mul_assoc (p _),
      ← (h.commute (by omega) hk (by omega) (by omega)).eq, mul_assoc, mul_assoc,
      h.shift (by omega)]
    simp only [mul_assoc]
  rw [sub_mul, ← h₁, ← h₂, mul_sub, sub_mul, ← mul_assoc (E _), ← mul_assoc (E _),
    h.mul_seq hk.le, ascendingProd_of_lt p hk, ascendingProd_of_lt p (k := k) (by omega),
    ascendingProd_of_lt p hk, descendingProd_succ, descendingProd_succ]
  simp only [mul_assoc, hd.left_comm, hu.left_comm, hdu.eq]

/-- At the left end only one composite of a descending and an ascending product occurs. -/
theorem descendingProd_ascendingProd_zero (hm : 0 < m) :
    E 0 * descendingProd p 1 * ascendingProd p m 0 =
      E 0 * (p 0 * p 0 * ε 0) * ascendingProd p m 1 := by
  rw [ascendingProd_of_lt p hm, mul_assoc (p 0), ← h.shift' hm, ← mul_assoc (p 0), ← h.shift hm]
  simp only [← mul_assoc, h.mul_seq (Nat.zero_le m), descendingProd_succ, descendingProd_zero,
    mul_one]

/-- At the right end only one composite of a descending and an ascending product occurs. -/
theorem ascendingProd_descendingProd_last {n : ℕ} (hm : m = n + 1) :
    E (n + 1) * ascendingProd p m n * descendingProd p (n + 1) =
      E (n + 1) * (p n * p n * ε (n + 1)) * descendingProd p n := by
  subst hm
  have hn := Nat.lt_succ_self n
  rw [ascendingProd_of_lt p hn, ascendingProd_self, descendingProd_succ, mul_one,
    mul_assoc (p n), ← h.shift hn, ← mul_assoc (p n), ← h.shift' hn]
  simp only [← mul_assoc, h.mul_seq le_rfl]

end IsSerreCrossings

/-- The mirror image of `mul_pow_mul_descendingProd` for the ascending product
`p r * p (r + 1) * ⋯ * p (m - 1)`. -/
theorem mul_pow_mul_ascendingProd {m r : ℕ} {p q κ : ℕ → R} {D : R} (hr : r ≤ m)
    (hq : ∀ r s, Commute (q r) (q s)) (hκ : ∀ r s, Commute (q r) (κ s))
    (hqp : ∀ r s, s < m → r < s → Commute (q r) (p s))
    (hslide : ∀ s < m, q s * p s = p s * q (s + 1) - κ s)
    (hD : ∀ s < m, r ≤ s → D * p s = 0) (hDκ : ∀ s < m, r ≤ s → D * κ s = D)
    {a : ℕ} (ha : a ≤ m - r) :
    D * q r ^ a * ascendingProd p m r = if a = m - r then (-1) ^ (m - r) * D else 0 := by
  have := mul_pow_mul_descendingProd (p := fun s => p (m - 1 - s)) (q := fun s => q (m - s))
    (κ := fun s => κ (m - 1 - s)) (σ := -1) (D := D) (N := m - r) (t := m - r) (a := a)
    Commute.neg_one_left (fun _ _ => hq _ _) (fun _ _ => hκ _ _)
    (fun _ _ _ _ => hqp _ _ (by omega) (by omega))
    (fun s hs => by
      have h := hslide (m - 1 - s) (by omega)
      rw [show m - 1 - s + 1 = m - s by omega] at h
      rw [show m - (s + 1) = m - 1 - s by omega, h, neg_one_mul, sub_eq_add_neg])
    (fun _ _ => hD _ (by omega) (by omega)) (fun _ _ => hDκ _ (by omega) (by omega)) le_rfl ha
  simpa only [ascendingProd, show m - (m - r) = r by omega] using this

/-- **Dots on both sides of the distinguished strand.** Under the hypotheses of a nilHecke action
on the strands other than the distinguished strand `k` of `D`, the element
`D * q (k - 1) ^ b * q (k + 1) ^ c * (p (k - 2) ⋯ p 0) * (p (k + 1) ⋯ p (m - 1))` vanishes for
`b + c ≤ m - 2`, except that it is `± D` for `(b, c) = (k - 1, m - k - 1)`. Here the position `k` is
written `k + 1`. -/
theorem mul_pow_mul_pow_mul_descendingProd_mul_ascendingProd {m k : ℕ} {p q κ : ℕ → R} {D : R}
    (hk : k + 1 < m) (hq : ∀ r s, Commute (q r) (q s)) (hκ : ∀ r s, Commute (q r) (κ s))
    (hqp : ∀ r s, s < m → r ≠ s → r ≠ s + 1 → Commute (q r) (p s))
    (hp : ∀ r s, r + 2 ≤ s → s < m → Commute (p r) (p s))
    (hslide : ∀ s < m, q (s + 1) * p s = p s * q s + κ s)
    (hslide' : ∀ s < m, q s * p s = p s * q (s + 1) - κ s)
    (hD : ∀ s < m, s ≠ k → s ≠ k + 1 → D * p s = 0)
    (hDκ : ∀ s < m, s ≠ k → s ≠ k + 1 → D * κ s = D) {b c : ℕ} (hbc : b + c + 2 ≤ m) :
    D * q k ^ b * q (k + 2) ^ c * (descendingProd p k * ascendingProd p m (k + 2)) =
      if b = k ∧ c = m - (k + 2) then (-1) ^ (m - (k + 2)) * D else 0 := by
  have hup : Commute (q k) (ascendingProd p m (k + 2)) :=
    commute_ascendingProd fun s hs hks => hqp _ _ hs (by omega) (by omega)
  have hdn : Commute (q (k + 2)) (descendingProd p k) :=
    commute_descendingProd fun s hs => hqp _ _ (by omega) (by omega) (by omega)
  have hdu : Commute (descendingProd p k) (ascendingProd p m (k + 2)) :=
    commute_ascendingProd fun s hs hks => (commute_descendingProd fun r hr =>
      (hp r s (by omega) hs).symm).symm
  have hU {a : ℕ} (ha : a ≤ m - (k + 2)) := mul_pow_mul_ascendingProd (D := D) (r := k + 2)
    (by omega) hq hκ (fun r s hs hrs => hqp r s hs (by omega) (by omega)) hslide'
    (fun s hs hrs => hD s hs (by omega) (by omega))
    (fun s hs hrs => hDκ s hs (by omega) (by omega)) ha
  rcases Nat.lt_or_ge k b with hb | hb
  · -- Too few dots remain on the right of the distinguished strand.
    calc _ = D * q (k + 2) ^ c * ascendingProd p m (k + 2) * (q k ^ b * descendingProd p k) := by
          simp only [mul_assoc, ((hq k (k + 2)).pow_pow b c).left_comm, hdu.eq,
            (hup.pow_left b).left_comm]
      _ = _ := by rw [hU (by omega), ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]
  · have hL := mul_pow_mul_descendingProd (D := D) (σ := 1) (N := k) Commute.one_left hq hκ
      (fun r s hs hr => hqp r s (by omega) (by omega) (by omega))
      (fun s hs => by rw [hslide s (by omega), one_mul])
      (fun s hs => hD s (by omega) (by omega) (by omega))
      (fun s hs => hDκ s (by omega) (by omega) (by omega)) le_rfl hb
    calc _ = D * q k ^ b * descendingProd p k * (q (k + 2) ^ c * ascendingProd p m (k + 2)) := by
          simp only [mul_assoc, (hdn.pow_left c).left_comm]
      _ = _ := by
          rw [hL]
          by_cases hbk : b = k
          · simp only [hbk, true_and, ite_true, one_pow, one_mul, ← mul_assoc]
            exact hU (by omega)
          · simp [hbk]

end TauCeti.KLR
