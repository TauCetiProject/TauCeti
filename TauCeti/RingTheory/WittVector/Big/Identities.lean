/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Big.Teichmuller

/-!
# Identities between Frobenius and Verschiebung on big Witt rings

This file proves the standard algebraic identities relating the Frobenius, Verschiebung, and
Teichmüller maps on the big Witt ring `BigWittVector S R` over any commutative ring `R`:

* `TauCeti.BigWittVector.frobenius_verschiebung`: `F_n (V_n x) = n • x`.
* `TauCeti.BigWittVector.frobenius_verschiebung_gcd`: for `c = gcd a b`,
  `F_a (V_b x) = c • V_{b/c} (F_{a/c} x)` up to the identification of the intermediate truncation
  sets, with the coprime specialization `TauCeti.BigWittVector.frobenius_verschiebung_of_coprime`.
* `TauCeti.BigWittVector.mul_verschiebung` and `TauCeti.BigWittVector.verschiebung_mul`: the
  projection formulas `x * V_n y = V_n (F_n x * y)` and `V_n x * y = V_n (x * F_n y)`.
* Consequences for products and powers of Verschiebung elements and products with Teichmüller
  representatives.

All core identities are proved by comparing ghost components over the universal integral
polynomial ring `MvPolynomial R ℤ` and specializing through `MvPolynomial.counit`.

## References

* L. Hesselholt, *The big de Rham–Witt complex*, Acta Math. 214 (2015), §1, Lemmas 1.3–1.5.
* F. Wagner, *q-Witt vectors and q-Hodge complexes*, §2.6,
  <https://arxiv.org/abs/2410.23078v5>.
-/

public section

noncomputable section

namespace TauCeti.BigWittVector

open BigWitt _root_.MvPolynomial

variable {S : TruncationSet} {R : Type*} [CommRing R]

/-! ### Composition of Frobenius and Verschiebung -/

/-- Composing Frobenius and Verschiebung of the same index multiplies by that index:
`F_n (V_n x) = n • x`. -/
@[simp]
theorem frobenius_verschiebung (n : ℕ) (x : BigWittVector (S / n) R) :
    frobenius n (verschiebung n x) = n • x := by
  obtain ⟨x, rfl⟩ := map_surjective (counit R) (counit_surjective R) x
  have hghost : ghostMap (frobenius n (verschiebung n x)) = ghostMap (n • x) := by
    funext k
    simp [nsmul_eq_mul]
  simpa only [← verschiebung_map, ← frobenius_map, map_nsmul] using
    map_counit_eq_of_ghostMap_eq hghost

/-- Composing Frobenius and Verschiebung of the same index as ring multiplication by `n`. -/
theorem frobenius_verschiebung_eq_natCast_mul (n : ℕ) (x : BigWittVector (S / n) R) :
    frobenius n (verschiebung n x) = (n : BigWittVector (S / n) R) * x := by
  rw [frobenius_verschiebung, nsmul_eq_mul]

/-- Applying Frobenius to the Verschiebung of `1` gives `n`. -/
theorem frobenius_verschiebung_one (n : ℕ) :
    frobenius n (verschiebung n (1 : BigWittVector (S / n) R)) = n := by
  rw [frobenius_verschiebung, nsmul_one]

private theorem restrict_restrict {U T S : TruncationSet} (hUT : U ≤ T) (hTS : T ≤ S)
    (x : BigWittVector S R) :
    restrict hUT (restrict hTS x) = restrict (hUT.trans hTS) x :=
  DFunLike.congr_fun (restrict_comp_restrict hUT hTS) x

private theorem verschiebung_congr {a b : ℕ} (hab : a = b) (x : BigWittVector (S / a) R) :
    verschiebung a x = verschiebung b (restrict (le_of_eq (by rw [hab])) x) := by
  subst hab
  simp

private theorem frobenius_congr {a b : ℕ} (hab : a = b) (x : BigWittVector S R) :
    frobenius a x = restrict (le_of_eq (by rw [hab])) (frobenius b x) := by
  subst hab
  simp

private theorem ghostMap_frobenius_verschiebung_gcd {A : Type*} [CommRing A] (a b : ℕ)
    (x : BigWittVector (S / b) A) :
    ghostMap (frobenius a (verschiebung b x)) =
      ghostMap ((a.gcd b) • verschiebung (b / a.gcd b)
        (restrict (TruncationSet.div_div_gcd S a b).le (frobenius (a / a.gcd b) x))) := by
  rcases eq_or_ne b 0 with rfl | hb
  · rw [verschiebung_zero, map_zero, map_zero, verschiebung_congr (Nat.zero_div _),
      verschiebung_zero, smul_zero, map_zero]
  · funext k
    set c := a.gcd b
    have hc_pos : 0 < c := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right hb)
    have hca : c * (a / c) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
    have hcb : c * (b / c) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
    have hcop : (a / c).Coprime (b / c) := Nat.coprime_div_gcd_div_gcd hc_pos
    have hdvd_iff : b ∣ a * (k : ℕ) ↔ b / c ∣ (k : ℕ) := by
      have h1 : b ∣ a * (k : ℕ) ↔ c * (b / c) ∣ c * ((a / c) * (k : ℕ)) := by
        rw [hcb, ← mul_assoc, hca]
      rw [h1, Nat.mul_dvd_mul_iff_left hc_pos, hcop.symm.dvd_mul_left]
    rw [ghostMap_frobenius, ghostMap_verschiebung, map_nsmul, Pi.smul_apply,
      ghostMap_verschiebung, nsmul_eq_mul]
    by_cases hbk : b / c ∣ (k : ℕ)
    · rw [ite_eq_left (hdvd_iff.mpr hbk), ite_eq_left hbk]
      have hkmem : (k : ℕ) / (b / c) ∈ S / a / (b / c) :=
        TruncationSet.div_mem_div k.property hbk
      have hdiv : (a * (k : ℕ)) / b = (a / c) * ((k : ℕ) / (b / c)) := by
        calc (a * (k : ℕ)) / b
            = (c * ((a / c) * (k : ℕ))) / (c * (b / c)) := by rw [← mul_assoc, hca, hcb]
          _ = ((a / c) * (k : ℕ)) / (b / c) := Nat.mul_div_mul_left _ _ hc_pos
          _ = (a / c) * ((k : ℕ) / (b / c)) := Nat.mul_div_assoc _ hbk
      have hsub : (⟨(a / c) * ((k : ℕ) / (b / c)),
          TruncationSet.mem_div.mp ((TruncationSet.div_div_gcd S a b).le hkmem)⟩ : S / b) =
          ⟨(a * (k : ℕ)) / b, TruncationSet.div_mem_div
            (TruncationSet.mem_div.mp k.property) (hdvd_iff.mpr hbk)⟩ :=
        Subtype.ext hdiv.symm
      have hLHS : ghostPolynomial ((a * (k : ℕ)) / b) x.coeff =
          ghostMap x ⟨(a * (k : ℕ)) / b,
            TruncationSet.div_mem_div (TruncationSet.mem_div.mp k.property) (hdvd_iff.mpr hbk)⟩ :=
        (ghostMap_apply x ⟨(a * (k : ℕ)) / b,
          TruncationSet.div_mem_div (TruncationSet.mem_div.mp k.property) (hdvd_iff.mpr hbk)⟩).symm
      have hRHS : ghostPolynomial ((k : ℕ) / (b / c))
          (restrict (TruncationSet.div_div_gcd S a b).le (frobenius (a / c) x)).coeff =
          ghostMap (restrict (TruncationSet.div_div_gcd S a b).le (frobenius (a / c) x))
            ⟨(k : ℕ) / (b / c), hkmem⟩ :=
        (ghostMap_apply _ ⟨(k : ℕ) / (b / c), hkmem⟩).symm
      rw [hLHS, hRHS, ghostMap_restrict, ghostMap_frobenius, hsub, ghostMap_apply,
        ← mul_assoc, ← Nat.cast_mul, hcb]
    · rw [ite_eq_right (mt hdvd_iff.mp hbk), ite_eq_right hbk, mul_zero]

/-- **Frobenius–Verschiebung gcd interchange.** For `c = a.gcd b`,
`F_a (V_b x) = c • V_{b/c} (F_{a/c} x)` (with the source of `V_{b/c}` identified via
`TruncationSet.div_div_gcd`). -/
theorem frobenius_verschiebung_gcd (a b : ℕ) (x : BigWittVector (S / b) R) :
    frobenius a (verschiebung b x) =
      (a.gcd b) • verschiebung (b / a.gcd b)
        (restrict (TruncationSet.div_div_gcd S a b).le (frobenius (a / a.gcd b) x)) := by
  obtain ⟨x, rfl⟩ := map_surjective (counit R) (counit_surjective R) x
  simpa only [← verschiebung_map, ← frobenius_map, map_restrict, map_nsmul] using
    map_counit_eq_of_ghostMap_eq (ghostMap_frobenius_verschiebung_gcd a b x)

/-- Coprime Frobenius and Verschiebung commute up to identifying their shifted truncation sets:
`F_a (V_b x) = V_b (F_a x)`. -/
theorem frobenius_verschiebung_of_coprime {a b : ℕ} (hab : a.Coprime b)
    (x : BigWittVector (S / b) R) :
    frobenius a (verschiebung b x) =
      verschiebung b (restrict (TruncationSet.div_comm S a b).le (frobenius a x)) := by
  have hV : ∀ {c : ℕ} (_ : c = 1) (hle : S / a / (b / c) ≤ S / b / (a / c)),
      c • verschiebung (b / c) (restrict hle (frobenius (a / c) x)) =
        verschiebung b (restrict (TruncationSet.div_comm S a b).le (frobenius a x)) := by
    rintro _ rfl hle
    rw [one_smul, verschiebung_congr (Nat.div_one b), frobenius_congr (Nat.div_one a),
      restrict_restrict, restrict_restrict]
  exact (frobenius_verschiebung_gcd a b x).trans (hV hab.gcd_eq_one _)

/-! ### The projection formula -/

/-- **The projection formula.** Multiplying by a Verschiebung image pushes the other factor
inside through Frobenius: `x * V_n y = V_n (F_n x * y)`. -/
theorem mul_verschiebung (n : ℕ) (x : BigWittVector S R) (y : BigWittVector (S / n) R) :
    x * verschiebung n y = verschiebung n (frobenius n x * y) := by
  obtain ⟨x, rfl⟩ := map_surjective (counit R) (counit_surjective R) x
  obtain ⟨y, rfl⟩ := map_surjective (counit R) (counit_surjective R) y
  have hghost :
      ghostMap (x * verschiebung n y) = ghostMap (verschiebung n (frobenius n x * y)) := by
    funext m
    rw [map_mul, Pi.mul_apply]
    by_cases h : n ∣ (m : ℕ)
    · have hm : (m : ℕ) / n ∈ S / n := TruncationSet.div_mem_div m.property h
      have hmul : m = ⟨n * (⟨(m : ℕ) / n, hm⟩ : S / n), TruncationSet.mem_div.mp hm⟩ :=
        Subtype.ext (Nat.mul_div_cancel' h).symm
      rw [hmul, ghostMap_verschiebung_mul, ghostMap_verschiebung_mul, map_mul, Pi.mul_apply,
        ghostMap_frobenius]
      ring
    · rw [ghostMap_verschiebung_of_not_dvd n y h, ghostMap_verschiebung_of_not_dvd n _ h, mul_zero]
  simpa only [map_mul, ← verschiebung_map, ← frobenius_map] using
    map_counit_eq_of_ghostMap_eq hghost

/-- The symmetric form of the projection formula: `V_n x * y = V_n (x * F_n y)`. -/
theorem verschiebung_mul (n : ℕ) (x : BigWittVector (S / n) R) (y : BigWittVector S R) :
    verschiebung n x * y = verschiebung n (x * frobenius n y) := by
  rw [mul_comm, mul_verschiebung, mul_comm]

/-- Multiplying by `V_n 1` on the right equals `V_n (F_n x)`. -/
theorem mul_verschiebung_one (n : ℕ) (x : BigWittVector S R) :
    x * verschiebung n 1 = verschiebung n (frobenius n x) := by
  rw [mul_verschiebung, mul_one]

/-- Multiplying by `V_n 1` on the left equals `V_n (F_n x)`. -/
theorem verschiebung_one_mul (n : ℕ) (x : BigWittVector S R) :
    verschiebung n 1 * x = verschiebung n (frobenius n x) := by
  rw [mul_comm, mul_verschiebung_one]

/-! ### Products and powers of Verschiebung and Teichmüller elements -/

/-- Multiplying two Verschiebung images of the same index gives `n • V_n (x * y)`. -/
theorem verschiebung_mul_verschiebung (n : ℕ) (x y : BigWittVector (S / n) R) :
    verschiebung n x * verschiebung n y = n • verschiebung n (x * y) := by
  rw [mul_verschiebung, frobenius_verschiebung, smul_mul_assoc, map_nsmul]

/-- Multiplying two Verschiebung images of arbitrary indices `a` and `b` gives
`(a.gcd b) • V_{a.lcm b} (F_{b / a.gcd b} x * F_{a / a.gcd b} y)`. -/
theorem verschiebung_mul_verschiebung_gcd (a b : ℕ)
    (x : BigWittVector (S / a) R) (y : BigWittVector (S / b) R) :
    verschiebung a x * verschiebung b y =
      (a.gcd b) • verschiebung (a.lcm b)
        (restrict (TruncationSet.div_lcm S a b).ge (frobenius (b / a.gcd b) x) *
          restrict (TruncationSet.div_lcm_right S a b).ge (frobenius (a / a.gcd b) y)) := by
  have hmul : a * (b / a.gcd b) = a.lcm b := by
    rcases eq_or_ne (a.gcd b) 0 with hc | hc
    · simp_all
    · apply Nat.mul_left_cancel (Nat.pos_of_ne_zero hc)
      rw [mul_left_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_right a b), Nat.gcd_mul_lcm]
  rw [verschiebung_mul, frobenius_verschiebung_gcd, mul_smul_comm, map_nsmul,
    mul_verschiebung, verschiebung_verschiebung, verschiebung_congr hmul]
  congr 2
  rw [map_mul, map_mul, restrict_restrict, restrict_restrict, restrict_restrict]

/-- Multiplying two Verschiebung images of coprime indices gives
`V_{a * b} (F_b x * F_a y)`. -/
theorem verschiebung_mul_verschiebung_of_coprime {a b : ℕ} (hab : a.Coprime b)
    (x : BigWittVector (S / a) R) (y : BigWittVector (S / b) R) :
    verschiebung a x * verschiebung b y =
      verschiebung (a * b)
        (restrict (TruncationSet.div_div S a b).ge (frobenius b x) *
          restrict (by rw [TruncationSet.div_div, mul_comm]) (frobenius a y)) := by
  rw [verschiebung_mul, frobenius_verschiebung_of_coprime hab, mul_verschiebung,
    verschiebung_verschiebung, map_mul, restrict_restrict]

/-- Positive powers of a Verschiebung image satisfy
`(V_n x) ^ (k + 1) = n ^ k • V_n (x ^ (k + 1))`. -/
theorem verschiebung_pow_succ (n : ℕ) (x : BigWittVector (S / n) R) :
    ∀ k : ℕ, verschiebung n x ^ (k + 1) = n ^ k • verschiebung n (x ^ (k + 1))
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, verschiebung_pow_succ n x k, smul_mul_assoc, verschiebung_mul_verschiebung,
      ← pow_succ, ← mul_smul, ← Nat.pow_succ]

/-- Multiplying a Teichmüller representative by a Verschiebung image pushes the power inside:
`τ(r) * V_n y = V_n (τ(r ^ n) * y)`. -/
theorem teichmuller_mul_verschiebung (n : ℕ) (r : R) (y : BigWittVector (S / n) R) :
    teichmuller S r * verschiebung n y = verschiebung n (teichmuller (S / n) (r ^ n) * y) := by
  rw [mul_verschiebung, frobenius_teichmuller]

/-- Multiplying a Verschiebung image by a Teichmüller representative pushes the power inside:
`V_n x * τ(r) = V_n (x * τ(r ^ n))`. -/
theorem verschiebung_mul_teichmuller (n : ℕ) (x : BigWittVector (S / n) R) (r : R) :
    verschiebung n x * teichmuller S r = verschiebung n (x * teichmuller (S / n) (r ^ n)) := by
  rw [verschiebung_mul, frobenius_teichmuller]

end TauCeti.BigWittVector
