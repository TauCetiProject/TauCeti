/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Big.Frobenius
public import TauCeti.RingTheory.WittVector.Big.Verschiebung
import TauCeti.RingTheory.WittVector.Big.Select

/-!
# Relations between Frobenius and Verschiebung on big Witt vectors

The Frobenius `F_n : W_S(R) → W_{S/n}(R)` and the Verschiebung `V_n : W_{S/n}(R) → W_S(R)` satisfy
`F_n V_n = n` and the projection formula `V_n(F_n(x) y) = x V_n(y)`, so the image of `V_n` is an
ideal. At different indices they can be interchanged: for `c = gcd(a, b)`,
`F_a V_b = c V_{b/c} F_{a/c}`, and in particular `F_a V_b = V_b F_a` when `a` and `b` are coprime.

These hold over every commutative ring, with or without torsion. Each is verified on ghost
components over an integral polynomial ring, where the ghost map is injective, and specialised
along the coordinatewise map induced by `MvPolynomial.counit`.

## Main results

* `TauCeti.BigWittVector.frobenius_verschiebung`: `F_n V_n = n`.
* `TauCeti.BigWittVector.frobenius_verschiebung_gcd`: the interchange formula for `F_a V_b`, with
  the coprime case `TauCeti.BigWittVector.frobenius_verschiebung_of_coprime`.
* `TauCeti.BigWittVector.verschiebung_frobenius_mul` and
  `TauCeti.BigWittVector.verschiebung_mul_frobenius`: the projection formula, with `F_n(x)` on the
  left and on the right.
* `TauCeti.BigWittVector.verschiebung_frobenius_eq_verschiebung_one_mul`: `V_n F_n` is
  multiplication by `V_n(1)`.
* `TauCeti.BigWittVector.verschiebung_mul_verschiebung`: `V_n(x) V_n(y) = n V_n(x y)`.
* `TauCeti.BigWittVector.coeff_frobenius_sub_coeff_frobenius`: the coordinate of `F_n x` at `k` is
  `n * x_{nk}` plus a term depending only on the coordinates of `x` at the proper divisors of `n k`.

The names follow the `p`-typical statements in `Mathlib.RingTheory.WittVector.Identities`.

## References

* L. Hesselholt, *The big de Rham–Witt complex*, Acta Math. 214 (2015), §1, Lemma 1.5.
-/

public section

namespace TauCeti.BigWittVector

open BigWitt _root_.MvPolynomial

variable {S : TruncationSet} {R : Type*} [CommRing R]

/-- The composite `F_n V_n` is multiplication by `n`. -/
@[simp]
theorem frobenius_verschiebung (n : ℕ) (x : BigWittVector (S / n) R) :
    frobenius n (verschiebung n x) = n * x := by
  obtain ⟨x, rfl⟩ := map_surjective (counit R) (counit_surjective R) x
  have hghost : ghostMap (frobenius n (verschiebung n x)) =
      ghostMap ((n : BigWittVector (S / n) _) * x) := by
    funext k
    simp
  simpa only [← verschiebung_map, ← frobenius_map, map_mul, map_natCast] using
    map_counit_eq_of_ghostMap_eq hghost

/-- If the coordinates of `x` at the proper divisors of `k` vanish, multiplication by a natural
number `n` multiplies the coordinate at `k` by `n`. -/
theorem coeff_natCast_mul_of_forall_dvd {k : ℕ} (n : ℕ) {x : BigWittVector S R}
    (h : ∀ d, d ∣ k → d ≠ k → x.coeff d = 0) : ((n : BigWittVector S R) * x).coeff k =
      n * x.coeff k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul,
      coeff_add_of_forall_dvd fun d hd hne ↦ Or.inr (h d hd hne), ih, Nat.cast_succ, add_mul,
      one_mul]

/-- If the coordinates of `x` at the proper divisors of `n * k` vanish, the coordinate of `F_n x` at
`k` is `n * x_{nk}`. -/
theorem coeff_frobenius_of_forall_dvd {n k : ℕ} {x : BigWittVector S R}
    (h : ∀ d, d ∣ n * k → d ≠ n * k → x.coeff d = 0) :
    (frobenius n x).coeff k = n * x.coeff (n * k) := by
  by_cases hk : k ∈ S / n
  swap
  · rw [coeff_eq_zero_of_notMem _ k hk, coeff_eq_zero_of_notMem _ _ (mt TruncationSet.mem_div.2 hk),
      mul_zero]
  have hn : n ≠ 0 := left_ne_zero_of_mul (S.ne_zero_of_mem (TruncationSet.mem_div.1 hk))
  -- At the divisors of `n * k`, the vector `x` has the coordinates of `V_n y`.
  let y : BigWittVector (S / n) R := mk' fun e ↦ x.coeff (n * e)
  have hxy (d : ℕ) (hd : d ∣ n * k) : x.coeff d = (verschiebung n y).coeff d := by
    by_cases hnd : n ∣ d
    · obtain ⟨e, rfl⟩ := hnd
      have he : e ∈ S / n := (S / n).mem_of_dvd hk (Nat.dvd_of_mul_dvd_mul_left
        (Nat.pos_of_ne_zero hn) hd)
      simp [y, he]
    · rw [coeff_verschiebung_of_not_dvd n y hnd]
      exact h d hd fun hd' ↦ hnd (hd' ▸ dvd_mul_right n k)
  rw [coeff_frobenius_congr hxy, frobenius_verschiebung, coeff_natCast_mul_of_forall_dvd,
    coeff_mk'_of_mem _ hk]
  intro e he hne
  rw [coeff_mk'_of_mem _ ((S / n).mem_of_dvd hk he)]
  exact h _ (Nat.mul_dvd_mul_left n he) fun h' ↦ hne (Nat.eq_of_mul_eq_mul_left
    (Nat.pos_of_ne_zero hn) h')

/-- **The coordinates of Frobenius are triangular.** If `x` and `y` have the same coordinates at the
proper divisors of `n * k`, the coordinates of `F_n x` and `F_n y` at `k` differ by
`n * (x_{nk} - y_{nk})`. -/
theorem coeff_frobenius_sub_coeff_frobenius {n k : ℕ} {x y : BigWittVector S R}
    (h : ∀ d, d ∣ n * k → d ≠ n * k → x.coeff d = y.coeff d) :
    (frobenius n x).coeff k - (frobenius n y).coeff k =
      n * (x.coeff (n * k) - y.coeff (n * k)) := by
  rcases eq_or_ne (n * k) 0 with hnk | hnk
  · have hk : k ∉ S / n := fun hk ↦ S.zero_notMem (hnk ▸ TruncationSet.mem_div.1 hk)
    simp [hnk, coeff_eq_zero_of_notMem _ 0 S.zero_notMem, coeff_eq_zero_of_notMem _ k hk]
  have hsub (d : ℕ) (hd : d ∣ n * k) (hne : d ≠ n * k) : (x - y).coeff d = 0 :=
    coeff_sub_eq_zero fun i hi ↦ h i (hi.trans hd) fun hi' ↦
      hne (Nat.dvd_antisymm hd (hi' ▸ hi))
  have hx : x.coeff (n * k) = (x - y).coeff (n * k) + y.coeff (n * k) := by
    rw [← coeff_add_of_forall_dvd fun d hd hne ↦ Or.inl (hsub d hd hne), sub_add_cancel]
  have hF (e : ℕ) (he : e ∣ k) (hne : e ≠ k) : (frobenius n (x - y)).coeff e = 0 := by
    have hlt : n * e ≠ n * k := fun h' ↦ hne (Nat.eq_of_mul_eq_mul_left
      (Nat.pos_of_ne_zero (left_ne_zero_of_mul hnk)) h')
    have hdvd := Nat.mul_dvd_mul_left n he
    rw [coeff_frobenius_of_forall_dvd fun d hd _ ↦ hsub d (hd.trans hdvd) fun hd' ↦
      hlt (Nat.dvd_antisymm hdvd (hd' ▸ hd)), hsub _ hdvd hlt, mul_zero]
  rw [hx, add_sub_cancel_right, ← coeff_frobenius_of_forall_dvd hsub, sub_eq_iff_eq_add,
    ← coeff_add_of_forall_dvd fun d hd hne ↦ Or.inl (hF d hd hne), ← map_add, sub_add_cancel]

-- The interchange formula for any factorisations `a = c a'`, `b = c b'` with `a'`, `b'` coprime.
-- Keeping `a'` and `b'` as variables avoids rewriting inside the truncation sets.
private theorem frobenius_verschiebung_aux {a b c a' b' : ℕ} (ha : a = c * a') (hb : b = c * b')
    (hab : 0 < c → a'.Coprime b') (h : S / a / b' ≤ S / b / a') (x : BigWittVector (S / b) R) :
    frobenius a (verschiebung b x) = c * verschiebung b' (restrict h (frobenius a' x)) := by
  obtain ⟨x, rfl⟩ := map_surjective (counit R) (counit_surjective R) x
  have hghost : ghostMap (frobenius a (verschiebung b x)) =
      ghostMap ((c : BigWittVector (S / a) _) * verschiebung b' (restrict h (frobenius a' x))) := by
    funext ⟨k, hk⟩
    have hc : 0 < c := Nat.pos_of_mul_pos_right
      (ha ▸ Nat.pos_of_mul_pos_right (S.pos_of_mem (TruncationSet.mem_div.mp hk)))
    have hdvd : b ∣ a * k ↔ b' ∣ k := by
      rw [ha, hb, mul_assoc, Nat.mul_dvd_mul_iff_left hc, (hab hc).symm.dvd_mul_left]
    rw [ghostMap_frobenius, map_mul, map_natCast, Pi.mul_apply, Pi.natCast_apply]
    by_cases hbk : b' ∣ k
    · obtain ⟨l, rfl⟩ := hbk
      have hl : l ∈ S / a / b' := TruncationSet.mem_div.mpr hk
      have hindex : a * (b' * l) = b * (a' * l) := by rw [ha, hb]; ring
      have hr := ghostMap_verschiebung_mul b' (restrict h (frobenius a' x)) ⟨l, hl⟩
      have hl' := ghostMap_verschiebung_mul b x ⟨a' * l, TruncationSet.mem_div.mp (h hl)⟩
      have hcast : (b : MvPolynomial R ℤ) = c * b' := by rw [hb, Nat.cast_mul]
      simp only [hindex]
      rw [hr, hl', ghostMap_restrict, ghostMap_frobenius, hcast, mul_assoc]
    · rw [ghostMap_verschiebung_of_not_dvd _ _ (mt hdvd.mp hbk),
        ghostMap_verschiebung_of_not_dvd _ _ hbk, mul_zero]
  simpa only [← verschiebung_map, ← frobenius_map, map_restrict, map_mul, map_natCast] using
    map_counit_eq_of_ghostMap_eq hghost

/-- **Interchange of Frobenius and Verschiebung.** For `c = gcd(a, b)`,
`F_a V_b = c V_{b/c} F_{a/c}`. The restriction identifies the target `W_{S/b/(a/c)}(R)` of
`F_{a/c}` with the source `W_{S/a/(b/c)}(R)` of `V_{b/c}`. -/
theorem frobenius_verschiebung_gcd (a b : ℕ) (x : BigWittVector (S / b) R) :
    frobenius a (verschiebung b x) =
      a.gcd b * verschiebung (b / a.gcd b)
        (restrict (TruncationSet.div_div_gcd S a b).le (frobenius (a / a.gcd b) x)) :=
  frobenius_verschiebung_aux (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm Nat.coprime_div_gcd_div_gcd _ x

/-- Frobenius and Verschiebung commute at coprime indices. The restriction identifies the target
`W_{S/b/a}(R)` of `F_a` with the source `W_{S/a/b}(R)` of `V_b`. -/
theorem frobenius_verschiebung_of_coprime {a b : ℕ} (hab : a.Coprime b)
    (x : BigWittVector (S / b) R) :
    frobenius a (verschiebung b x) =
      verschiebung b (restrict (TruncationSet.div_right_comm S a b).le (frobenius a x)) := by
  simpa only [Nat.cast_one, one_mul] using
    frobenius_verschiebung_aux (one_mul a).symm (one_mul b).symm (fun _ ↦ hab)
      (TruncationSet.div_right_comm S a b).le x

/-- **The projection formula**, with the Frobenius on the left: `V_n(F_n(x) y) = x V_n(y)`. -/
theorem verschiebung_frobenius_mul (n : ℕ) (x : BigWittVector S R)
    (y : BigWittVector (S / n) R) :
    verschiebung n (frobenius n x * y) = x * verschiebung n y := by
  obtain ⟨x, rfl⟩ := map_surjective (counit R) (counit_surjective R) x
  obtain ⟨y, rfl⟩ := map_surjective (counit R) (counit_surjective R) y
  have hghost : ghostMap (verschiebung n (frobenius n x * y)) =
      ghostMap (x * verschiebung n y) := by
    funext ⟨m, hm⟩
    rw [map_mul ghostMap, Pi.mul_apply]
    by_cases h : n ∣ m
    · obtain ⟨k, rfl⟩ := h
      have hV (z : BigWittVector (S / n) (MvPolynomial R ℤ)) :=
        ghostMap_verschiebung_mul n z ⟨k, TruncationSet.mem_div.mpr hm⟩
      rw [hV, hV, map_mul, Pi.mul_apply, ghostMap_frobenius, mul_left_comm]
    · rw [ghostMap_verschiebung_of_not_dvd _ _ h, ghostMap_verschiebung_of_not_dvd _ _ h, mul_zero]
  simpa only [← verschiebung_map, ← frobenius_map, map_mul] using
    map_counit_eq_of_ghostMap_eq hghost

/-- **The projection formula**, with the Frobenius on the right: `V_n(x F_n(y)) = V_n(x) y`. -/
theorem verschiebung_mul_frobenius (n : ℕ) (x : BigWittVector (S / n) R)
    (y : BigWittVector S R) :
    verschiebung n (x * frobenius n y) = verschiebung n x * y := by
  rw [mul_comm, verschiebung_frobenius_mul, mul_comm]

/-- The composite `V_n F_n` is multiplication by `V_n(1)`. -/
theorem verschiebung_frobenius_eq_verschiebung_one_mul (n : ℕ) (x : BigWittVector S R) :
    verschiebung n (frobenius n x) = verschiebung n 1 * x := by
  simpa only [one_mul] using verschiebung_mul_frobenius n 1 x

/-- The product of two Verschiebungs at the same index: `V_n(x) V_n(y) = n V_n(x y)`. -/
theorem verschiebung_mul_verschiebung (n : ℕ) (x y : BigWittVector (S / n) R) :
    verschiebung n x * verschiebung n y = n * verschiebung n (x * y) := by
  rw [← verschiebung_frobenius_mul, frobenius_verschiebung, mul_assoc, ← nsmul_eq_mul, map_nsmul,
    nsmul_eq_mul]

end TauCeti.BigWittVector
