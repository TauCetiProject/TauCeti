/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Finite.AdditiveMaps
public import TauCeti.Algebra.Polynomial.Taylor
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Finite.PowNeOne
import TauCeti.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Borel resonances for symmetric powers of a plane

On the monomial with second exponent `i` in the determinant twist by `j` of the
`k`-th symmetric power, a diagonal element acts by `a^(k-i+j) d^(i+j)`. Conjugation
on the upper unipotent subgroup acts by `a/d`. A resonance matches the first
character with a Frobenius power of the second. Thus resonances detect the possible
nonzero additive maps from the unipotent subgroup to each graded line.

In the affine coordinate Y/X the upper unipotent group acts by translation.
For `k < p`, assuming every resonance has `s = 0` and `i < k`,
`exists_eq_taylor_sub_of_forall_isResonance` removes the highest coefficient of a normalized
cocycle by a monomial coboundary, then repeats in lower degree. The primitive stays
in the symmetric power because a resonant index is assumed strictly below `k`.

We compute these matches on the determinant-one torus and the full diagonal torus.
In the restricted range `k < p`, the determinant-one torus has a resonance at the
last monomial precisely over the prime field in degree `p - 3` (for `p ≥ 5`).

For the cohomological application see Clozel–Harris–Taylor (2008), proof of
Corollary 2.5.4.
-/

public section

namespace TauCeti.GL2

variable {F E T : Type*} [Field F] [Field E] {p r k : ℕ}

/-- Resonance of a twisted monomial with the `s`-th Frobenius power of the positive root.
The two diagonal entries may be indexed by any family, in particular any subtorus.
For a field of order `p ^ r`, indexing by `Fin r` avoids repeating Frobenius powers. -/
def IsResonance (a d : T → Fˣ) (p k : ℕ) (j : ℤ) (i : Fin (k + 1)) (s : Fin r) : Prop :=
  ∀ t, (a t / d t) ^ (p ^ s.val) = a t ^ ((k : ℤ) - i.val + j) * d t ^ ((i.val : ℤ) + j)

/-- Resonance means equality of the two characters on every diagonal element. -/
theorem isResonance_iff {a d : T → Fˣ} {j : ℤ} {i : Fin (k + 1)} {s : Fin r} :
    IsResonance a d p k j i s ↔ ∀ t, (a t / d t) ^ p ^ s.val =
      a t ^ ((k : ℤ) - i.val + j) * d t ^ ((i.val : ℤ) + j) :=
  Iff.rfl

/-- Resonance can be tested after embedding the scalars into the coefficient field. -/
theorem isResonance_iff_map (φ : F →+* E) (a d : T → Fˣ) (j : ℤ)
    (i : Fin (k + 1)) (s : Fin r) :
    IsResonance a d p k j i s ↔ ∀ t, φ ↑(a t / d t) ^ p ^ s.val =
      φ ↑(a t ^ ((k : ℤ) - i.val + j) * d t ^ ((i.val : ℤ) + j)) := by
  simp only [IsResonance, ← map_pow, φ.injective.eq_iff, ← Units.val_pow_eq_pow_val, Units.val_inj]

/-- The determinant twist cancels on the determinant-one torus, leaving a single
congruence modulo the order of the unit group. -/
theorem isResonance_sl2_iff [Finite F] (j : ℤ) (i : Fin (k + 1)) (s : Fin r) :
    IsResonance (id : Fˣ → Fˣ) (·⁻¹) p k j i s ↔
      (k : ℤ) - 2 * i.val ≡ 2 * (p : ℤ) ^ s.val [ZMOD (Nat.card F : ℤ) - 1] := by
  rw [Int.modEq_iff_dvd, ← FiniteField.forall_zpow_eq_one_iff]
  rw [isResonance_iff]
  refine forall_congr' fun a ↦ ?_
  dsimp only [id_eq]
  rw [div_inv_eq_mul, ← sq, ← pow_mul, inv_zpow, ← zpow_sub,
    zpow_sub _ (2 * (p : ℤ) ^ s.val), mul_inv_eq_one]
  rw [show (k : ℤ) - i.val + j - (i.val + j) = k - 2 * i.val by ring]
  norm_cast

/-- For `p ≥ 5` and `k < p`, resonance on the determinant-one torus requires `s = 0`
and either `k = 2i + 2` or, when `r = 1`, `k + (p - 1) = 2i + 2`. -/
theorem isResonance_sl2_iff_of_lt (hF : Nat.card F = p ^ r)
    (hp : 5 ≤ p) (hk : k < p) (j : ℤ) (i : Fin (k + 1)) (s : Fin r) :
    IsResonance (id : Fˣ → Fˣ) (·⁻¹) p k j i s ↔
      s.val = 0 ∧ (k = 2 * i.val + 2 ∨ r = 1 ∧ k + (p - 1) = 2 * i.val + 2) := by
  have := finite_of_natCard_eq_pow (by omega) hF
  rw [isResonance_sl2_iff, Int.modEq_iff_dvd, hF]
  rw [← Nat.cast_pow]
  constructor
  · intro hd
    by_cases hr : r = 1
    · have hs : s.val = 0 := by omega
      rw [hs, pow_zero, hr, pow_one] at hd
      refine ⟨hs, ?_⟩
      by_cases h : 2 * (1 : ℤ) - (k - 2 * i.val) < p - 1
      · have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
        omega
      · have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (dvd_sub hd (dvd_refl _)) (by omega)
        omega
    have hs : p ^ s.val * p ≤ p ^ r := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by omega) s.isLt
    have hr2 : 2 ≤ r := by
      have := s.isLt
      omega
    have hq : p ^ 2 ≤ p ^ r := Nat.pow_le_pow_right (by omega) hr2
    have hb : p + 2 * p ^ s.val < p ^ r := by nlinarith
    have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
    by_cases hz : s.val = 0
    · rw [hz, pow_zero] at he
      omega
    have hs1 : 1 ≤ s.val := by omega
    have : p ^ 1 ≤ p ^ s.val := Nat.pow_le_pow_right (by omega) hs1
    rw [pow_one] at this
    omega
  · rintro ⟨hs, h | ⟨hr, h⟩⟩
    · rw [hs, pow_zero]
      convert dvd_zero ((p ^ r : ℕ) - (1 : ℤ)) using 1
      omega
    · rw [hs, pow_zero, hr, pow_one]
      convert dvd_refl ((p : ℤ) - 1) using 1
      omega

/-- For `p ≥ 5` and `k < p`, the last monomial on the determinant-one torus
is resonant exactly when `r = 1` and `k = p - 3`. -/
theorem isResonance_sl2_last_iff (hF : Nat.card F = p ^ r) (hp : 5 ≤ p) (hk : k < p)
    (j : ℤ) (s : Fin r) :
    IsResonance (id : Fˣ → Fˣ) (·⁻¹) p k j (Fin.last k) s ↔ r = 1 ∧ k = p - 3 := by
  rw [isResonance_sl2_iff_of_lt hF hp hk, Fin.val_last]
  have := s.isLt
  omega

/-- Resonance on the determinant-one diagonal torus agrees with resonance on `Fˣ` under the
identification `a ↦ (a, a⁻¹)`. -/
theorem isResonance_diagTorusSL2_iff {k : ℕ} {j : ℤ}
    (i : Fin (k + 1)) (s : Fin r) :
    IsResonance (fun t : GL2.diagTorusSL2 F => t.val.1)
      (fun t : GL2.diagTorusSL2 F => t.val.2) p k j i s ↔
      IsResonance (id : Fˣ → Fˣ) (·⁻¹) p k j i s := by
  rw [isResonance_iff, isResonance_iff]
  constructor
  · intro h a
    let t : GL2.diagTorusSL2 F := ⟨(a, a⁻¹), by simp [GL2.mem_diagTorusSL2_iff]⟩
    simpa [t, _root_.inv_zpow] using h t
  · intro h t
    have ht : t.val.2 = t.val.1⁻¹ := by
      have hprod : t.val.1 * t.val.2 = 1 := (GL2.mem_diagTorusSL2_iff).1 t.property
      exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hprod)
    have hh := h t.val.1
    simpa [ht, _root_.inv_zpow] using hh

/-- For `p ≥ 5`, `k < p`, and not both `r = 1` and `k = p - 3`, every resonance on the
determinant-one torus has Frobenius index `0` and monomial index below `k`. -/
theorem eq_zero_and_lt_of_isResonance_diagTorusSL2 (hF : Nat.card F = p ^ r) (k : ℕ) (j : ℤ)
    (hk : k < p) (hp : 5 ≤ p) (hnot : ¬ (r = 1 ∧ k = p - 3)) :
    ∀ (i : Fin (k + 1)) (s : Fin r),
      IsResonance (fun t : GL2.diagTorusSL2 F => t.val.1)
        (fun t : GL2.diagTorusSL2 F => t.val.2) p k j i s → s.val = 0 ∧ i.val < k := by
  intro i s h
  rw [isResonance_diagTorusSL2_iff] at h
  have h' := (isResonance_sl2_iff_of_lt hF hp hk j i s).1 h
  refine ⟨h'.1, ?_⟩
  rcases h'.2 with hk2 | ⟨hr, hk2⟩
  · have := i.isLt
    omega
  · have := i.isLt
    by_contra hge
    exact hnot ⟨hr, by omega⟩

/-- On the full diagonal torus the two exponents must agree separately with
those of the Frobenius twist of the positive root. -/
theorem isResonance_gl2_iff [Finite F] (j : ℤ) (i : Fin (k + 1)) (s : Fin r) :
    IsResonance (Prod.fst : Fˣ × Fˣ → Fˣ) Prod.snd p k j i s ↔
      (k : ℤ) - i.val + j ≡ (p : ℤ) ^ s.val [ZMOD (Nat.card F : ℤ) - 1] ∧
      (i.val : ℤ) + j ≡ -(p : ℤ) ^ s.val [ZMOD (Nat.card F : ℤ) - 1] := by
  simp only [Int.modEq_iff_dvd, ← FiniteField.forall_zpow_eq_one_iff, zpow_sub,
    mul_inv_eq_one, zpow_neg, ← Nat.cast_pow, zpow_natCast]
  constructor
  · intro h
    exact ⟨fun a ↦ by simpa using h (a, 1), fun d ↦ by simpa using h (1, d)⟩
  · rintro ⟨ha, hd⟩ ⟨a, d⟩
    dsimp only
    rw [div_pow, div_eq_mul_inv, hd, ha]

/-- For `p ≥ 5`, the only resonance of the adjoint weights (`k = 2`, `j = -1`)
on the full diagonal torus is the first monomial with Frobenius index zero. -/
theorem isResonance_gl2_adjoint_iff (hF : Nat.card F = p ^ r) (hp : 5 ≤ p)
    (i : Fin (2 + 1)) (s : Fin r) :
    IsResonance (Prod.fst : Fˣ × Fˣ → Fˣ) Prod.snd p 2 (-1) i s ↔
      i.val = 0 ∧ s.val = 0 := by
  have := finite_of_natCard_eq_pow (by omega) hF
  rw [isResonance_gl2_iff, hF, ← Nat.cast_pow]
  constructor
  · rintro ⟨h, -⟩
    rw [Int.modEq_iff_dvd] at h
    have hb : p ^ s.val * p ≤ p ^ r := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by omega) s.isLt
    have hpos : 0 < p ^ s.val := pow_pos (by omega) _
    have hlt : p ^ s.val + 2 < p ^ r := by nlinarith
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)
    by_cases hs : s.val = 0
    · omega
    have := Nat.pow_lt_pow_right (a := p) (by omega) (show 0 < s.val by omega)
    rw [pow_zero] at this
    omega
  · rintro ⟨hi, hs⟩
    norm_num [hi, hs]

/-- The trivial weight never resonates on the full torus when the field has
more than two elements. -/
theorem not_isResonance_gl2_trivial [Fact p.Prime] (hF : Nat.card F = p ^ r)
    (hq : 2 < Nat.card F) (s : Fin r) :
    ¬ IsResonance (Prod.fst : Fˣ × Fˣ → Fˣ) Prod.snd p 0 0 0 s := by
  have := FiniteField.charP_of_natCard_eq_prime_pow hF
  obtain ⟨x, hx, hx'⟩ := FiniteField.exists_ne_zero_pow_ne_one (k := 1) one_ne_zero hq
  intro h
  apply hx'
  rw [pow_one]
  apply iterateFrobenius_inj F p s.val
  simpa [iterateFrobenius_def, Units.val_pow_eq_pow_val] using
    congrArg Units.val (h (Units.mk0 x hx, 1))

section Translation

open Polynomial

variable (φ : F →+* E) (a d : T → Fˣ) (k : ℕ) (j : ℤ)

-- The next monomial is torus-fixed. Its difference under translation transforms
-- with precisely the required weight in each lower degree.
private lemma translation_weight (n : ℕ)
    (hw : ∀ t, a t / d t = a t ^ ((k : ℤ) - n + j) * d t ^ ((n : ℤ) + j))
    (m : ℕ) (hm : m ≤ n + 1) (t : T) :
    (a t / d t) ^ (n + 1 - m) = a t ^ ((k : ℤ) - m + j) * d t ^ ((m : ℤ) + j) := by
  rw [← zpow_natCast, Nat.cast_sub hm, Nat.cast_add, Nat.cast_one,
    show (n : ℤ) + 1 - m = 1 + (n - m) by ring, zpow_add, zpow_one, div_zpow, hw t,
    div_eq_mul_inv, ← zpow_neg]
  rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add]
  congr 2 <;> ring

private lemma translation_equivariant (n : ℕ)
    (hw : ∀ t, a t / d t = a t ^ ((k : ℤ) - n + j) * d t ^ ((n : ℤ) + j))
    (c : E) (t : T) (x : F) (m : ℕ) :
    (taylor (φ (↑(a t / d t) * x)) (monomial (n + 1) c) - monomial (n + 1) c).coeff m =
      φ ↑(a t ^ ((k : ℤ) - m + j) * d t ^ ((m : ℤ) + j)) *
        (taylor (φ x) (monomial (n + 1) c) - monomial (n + 1) c).coeff m := by
  by_cases hm : m < n + 1
  · simp only [coeff_sub, taylor_monomial, coeff_C_mul, coeff_X_add_C_pow, coeff_monomial,
      Finsupp.single_eq_of_ne hm.ne, sub_zero]
    rw [map_mul, mul_pow, ← map_pow, ← Units.val_pow_eq_pow_val,
      translation_weight a d k j n hw m hm.le t]
    ac_rfl
  · have hle := (natDegree_monomial_le c).trans (le_of_not_gt hm)
    simp only [coeff_sub, coeff_taylor_eq_coeff_of_natDegree_le hle, sub_self, mul_zero]

variable {k} [Fact p.Prime] {a d j φ}

private lemma translation_step (hF : Nat.card F = p ^ r) (hk : k < p)
    (hr : ∀ (i : Fin (k + 1)) (s : Fin r), IsResonance a d p k j i s →
      s.val = 0 ∧ i.val < k)
    (n : ℕ) (hn : n ≤ k) (f : F → E[X])
    (hf : ∀ x y, f (x + y) = f x + taylor (φ x) (f y))
    (ht : ∀ t x m, (f (↑(a t / d t) * x)).coeff m =
      φ ↑(a t ^ ((k : ℤ) - m + j) * d t ^ ((m : ℤ) + j)) * (f x).coeff m)
    (hd : ∀ x m, n < m → (f x).coeff m = 0) :
    ∃ P : E[X], P.natDegree ≤ k ∧
      (∀ x m, n ≤ m → (f x).coeff m = (taylor (φ x) P - P).coeff m) ∧
      ∀ t x m, (taylor (φ (↑(a t / d t) * x)) P - P).coeff m =
        φ ↑(a t ^ ((k : ℤ) - m + j) * d t ^ ((m : ℤ) + j)) * (taylor (φ x) P - P).coeff m := by
  -- Translation fixes the highest remaining coefficient, making it additive.
  have hadd (x y : F) : (f (x + y)).coeff n = (f x).coeff n + (f y).coeff n := by
    rw [hf, coeff_add, coeff_taylor_eq_coeff_of_natDegree_le
      (natDegree_le_iff_coeff_eq_zero.mpr (hd y))]
  let g : F →+ E := AddMonoidHom.mk' (fun x ↦ (f x).coeff n) hadd
  let i : Fin (k + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
  have he (t : T) (x : F) : g (↑(a t / d t) * x) =
      φ ↑(a t ^ ((k : ℤ) - n + j) * d t ^ ((n : ℤ) + j)) * g x := ht t x n
  by_cases hz : g = 0
  · refine ⟨0, by simp, fun x m hm ↦ ?_, by simp⟩
    rcases hm.eq_or_lt with rfl | h
    · simpa [g] using DFunLike.congr_fun hz x
    simp [hd x m h]
  obtain ⟨s, hs⟩ := (FiniteField.exists_addMonoidHom_ne_zero_iff φ hF
    (fun t ↦ ↑(a t / d t)) (fun t ↦ φ ↑(a t ^ ((k : ℤ) - n + j) * d t ^ ((n : ℤ) + j)))).mp
      ⟨g, hz, he⟩
  have hres (s : Fin r) (hs : ∀ t, φ ↑(a t / d t) ^ p ^ s.val =
      φ ↑(a t ^ ((k : ℤ) - n + j) * d t ^ ((n : ℤ) + j))) :=
    hr i s ((isResonance_iff_map φ a d j i s).mpr hs)
  obtain ⟨hs0, hn'⟩ := hres s hs
  have hw : ∀ t, a t / d t = a t ^ ((k : ℤ) - n + j) * d t ^ ((n : ℤ) + j) := by
    simpa only [hs0, pow_zero, pow_one, φ.injective.eq_iff, Units.val_inj] using hs
  have := FiniteField.charP_of_natCard_eq_prime_pow hF
  have := charP_of_injective_ringHom φ.injective p
  have hne : ((n + 1 : ℕ) : E) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff E p]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by dsimp [i] at hn'; omega)
  -- Subtract the difference of g(1) X^(n+1) / (n+1) to kill this coefficient.
  refine ⟨monomial (n + 1) (g 1 / ↑(n + 1)), (natDegree_monomial_le _).trans hn',
    fun x m hm ↦ ?_, translation_equivariant φ a d k j n hw _⟩
  rw [coeff_sub]
  rcases hm.eq_or_lt with rfl | h
  · have hx := g.apply_eq_mul_pow_of_frobenius_index_eq φ hF he (fun s h ↦ (hres s h).1) x
    simp only [taylor_monomial, coeff_C_mul, coeff_X_add_C_pow, coeff_monomial,
      Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right,
      Finsupp.single_eq_of_ne (Nat.lt_succ_self n).ne, sub_zero]
    rw [mul_comm (φ x), ← mul_assoc, div_mul_cancel₀ _ hne]
    simpa only [pow_zero, pow_one] using! hx
  rw [coeff_taylor_eq_coeff_of_natDegree_le ((natDegree_monomial_le _).trans h),
    sub_self, hd x m h]

/-- The Borel resonance criterion for the restriction of a normalized cocycle to
the upper unipotent group. In the affine coordinate on the plane, the cocycle law
is the translation identity `hf`, and normalization to zero on the torus gives
`ht`. Assume `k < p`. If every resonance has Frobenius index `s = 0` and monomial
index `i < k` (including when there are no resonances), the cocycle is the
coboundary of a polynomial of degree at most `k`. -/
theorem exists_eq_taylor_sub_of_forall_isResonance (hF : Nat.card F = p ^ r) (hk : k < p)
    (hr : ∀ (i : Fin (k + 1)) (s : Fin r), IsResonance a d p k j i s →
      s.val = 0 ∧ i.val < k)
    (f : F → E[X]) (hd : ∀ x, (f x).natDegree ≤ k)
    (hf : ∀ x y, f (x + y) = f x + taylor (φ x) (f y))
    (ht : ∀ t x m, (f (↑(a t / d t) * x)).coeff m =
      φ ↑(a t ^ ((k : ℤ) - m + j) * d t ^ ((m : ℤ) + j)) * (f x).coeff m) :
    ∃ P : E[X], P.natDegree ≤ k ∧ ∀ x, f x = taylor (φ x) P - P := by
  have bound (x : F) (m : ℕ) (hm : k + 1 ≤ m) := natDegree_le_iff_coeff_eq_zero.mp (hd x) m hm
  clear hd
  generalize hn : k + 1 = n at bound
  have hn' : n ≤ k + 1 := hn.ge
  clear hn
  induction n generalizing f with
  | zero =>
    refine ⟨0, by simp, fun x ↦ ?_⟩
    ext m
    simp [bound x m (Nat.zero_le _)]
  | succ n ih =>
    obtain ⟨P, hP, htop, hwt⟩ := translation_step hF hk hr n (by omega) f hf ht bound
    let g (x : F) := f x - (taylor (φ x) P - P)
    have hg (x y : F) : g (x + y) = g x + taylor (φ x) (g y) := by
      simp only [g, hf, map_add, map_sub, taylor_taylor]
      abel
    have hgt (t : T) (x : F) (m : ℕ) : (g (↑(a t / d t) * x)).coeff m =
        φ ↑(a t ^ ((k : ℤ) - m + j) * d t ^ ((m : ℤ) + j)) * (g x).coeff m := by
      unfold g
      rw [coeff_sub, ht, hwt, ← mul_sub, ← coeff_sub]
    have hgd (x : F) (m : ℕ) (hm : n ≤ m) : (g x).coeff m = 0 := by
      unfold g
      rw [coeff_sub, htop x m hm, sub_self]
    obtain ⟨Q, hQ, he⟩ := ih g hg hgt hgd (by omega)
    refine ⟨Q + P, natDegree_add_le_of_degree_le hQ hP, fun x ↦ ?_⟩
    rw [map_add, add_sub_add_comm, ← he]
    exact (sub_add_cancel _ _).symm

end Translation

end TauCeti.GL2
