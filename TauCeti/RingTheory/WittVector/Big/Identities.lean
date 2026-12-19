/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Big.Frobenius
public import TauCeti.RingTheory.WittVector.Big.Verschiebung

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
