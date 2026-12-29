/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.QDividedPower
public import TauCeti.RingTheory.QHodge.NaiveFiltration
import TauCeti.RingTheory.Polynomial.QInteger
import TauCeti.RingTheory.PowerSeries.QInteger

/-!
# The obstruction to lifting `x ^ p / p` to the naive `q`-Hodge filtration

Let `Q` be a `δ`-ring for a prime `p` with an element `q`, and let `π : Q → D` and `c : Q → K⟦X⟧` be
comparison data for `h = q - 1` in the sense of `TauCeti.QHodge.IsRationalComparison`. Let `F` be a
filtration of `D`, and let `x ∈ Q` be such that `π x ∈ F¹` and `[p]_q` divides `φ x`. The
`q`-divided power `γ x = φ x / [p]_q - δ x` reduces to a divided power of `π x`, in the sense that
`p π (γ x) = (π x) ^ p` (`TauCeti.QCrys.natCast_mul_map_gamma`). Can it be corrected by a multiple
of `q - 1` so as to lie in the `p`-th step of the naive filtration? The answer depends on the
class of `δ x`:

* if it can, then `π (δ x) ∈ F¹ + p D`, provided that `F¹` is the preimage of its extension to `K`
  and that the coefficients of `X ^ (p - 2)` in the image of `c` come from `D`;
* conversely, if `π (δ x) ∈ F¹ + p D` and `p` is invertible in `K`, then it can.

To see this, write `[p]_q = p u + (q - 1) ^ (p - 1)` with `u ≡ 1` modulo `q - 1`. For `w ∈ Q`,

`[p]_q (γ x + (q - 1) w) = x ^ p - (q - 1) (p w' + (q - 1) ^ (p - 2) δ x) + (q - 1) ^ p w`

for an element `w'` of `Q`. Here `x ^ p` and `(q - 1) ^ p w` lie in the `p`-th step, so the
left-hand side does if and only if `p w' + (q - 1) ^ (p - 2) δ x` lies in the step `p - 1`. The
coefficient of `X ^ (p - 2)` in the image of the latter is `p d + π (δ x)`, where `d` is the one for
`w'`, and it has to be in `F¹`.

For the `q`-divided power envelope of `(x)`, with `x` a variable, the condition fails: see
`TauCeti.QHodge.natCast_mul_reduction_ne_of_mem_naiveFiltration_ideal`. For `x = z ^ α` with
`α ≥ 2` it is satisfied when `z ^ α ∈ F¹`, as `δ (z ^ α)` is the sum of a multiple of
`z ^ (p (α - 1))` and one of `p`; `TauCeti.RingTheory.QHodge.DividedPowerLift` has explicit lifts in
this case.

## Main results

* `TauCeti.QHodge.IsRationalComparison.apply_delta_mem_of_apply_eq`: the obstruction.
* `TauCeti.QHodge.IsRationalComparison.exists_mem_naiveFiltration_ideal_apply_eq_gamma`: the lift
  exists if the obstruction vanishes.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Example 4.24.
-/

public section

open PowerSeries

namespace TauCeti.QHodge.IsRationalComparison

open DeltaRing QCrys

variable {p : ℕ} [hp : Fact p.Prime] {Q D K : Type*} [CommRing Q] [DeltaRing p Q] [CommRing D]
  [CommRing K] [Algebra D K] {q : Q} {π : Q →+* D} {c : Q →+* K⟦X⟧}
  (H : IsRationalComparison (q - 1) π c) {F : AlgFiltration D}
include H

/-- `(q - 1) ^ k z` lies in the `n`-th step if `z` lies in the step `n - k`. -/
private theorem self_pow_mul_mem {n k : ℕ} {z : Q}
    (hz : z ∈ (naiveFiltration F c).ideal (n - k)) :
    (q - 1) ^ k * z ∈ (naiveFiltration F c).ideal n := by
  refine (naiveFiltration F c).antitone (by lia : n ≤ k + (n - k)) (AlgFiltration.mul_mem _ ?_ hz)
  simpa using SetLike.pow_mem_graded k (H.self_mem_naiveFiltration_ideal_one (F := F))

/-- Let `[p]_q = p (1 + (q - 1) v) + (q - 1) ^ (p - 1)`. Then `[p]_q (γ x + (q - 1) w)` lies in the
`p`-th step if and only if `p (v δ x - (1 + (q - 1) v) w) + (q - 1) ^ (p - 2) δ x` lies in the step
`p - 1`: up to elements of the `p`-th step, the former is `-(q - 1)` times the latter. -/
private theorem gamma_add_mem_iff {x v w : Q} (hx : x ∈ frobeniusPreimageIdeal p q)
    (hxF : π x ∈ F.ideal 1)
    (hv : qInteger q p = p * (1 + (q - 1) * v) + (q - 1) ^ (p - 1)) :
    qInteger q p * (gamma p q x + (q - 1) * w) ∈ (naiveFiltration F c).ideal p ↔
      p * (v * delta p x - (1 + (q - 1) * v) * w) + (q - 1) ^ (p - 2) * delta p x ∈
        (naiveFiltration F c).ideal (p - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 2 := ⟨p - 2, by have := hp.out.two_le; lia⟩
  have hxp : x ^ (m + 2) ∈ (naiveFiltration F c).ideal (m + 2) := by
    simpa using SetLike.pow_mem_graded (m + 2) (H.mem_naiveFiltration_ideal_one_of_map_mem hxF)
  have hw : (q - 1) ^ (m + 1) * w ∈ (naiveFiltration F c).ideal (m + 1) :=
    H.self_pow_mul_mem (by simp)
  have h := pAnalog_mul_gamma hx
  rw [frobenius_apply] at h
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 from rfl] at hv ⊢
  have key : qInteger q (m + 2) * (gamma (m + 2) q x + (q - 1) * w) =
      x ^ (m + 2) - (q - 1) * (((m + 2 : ℕ) * (v * delta (m + 2) x - (1 + (q - 1) * v) * w) +
        (q - 1) ^ m * delta (m + 2) x) - (q - 1) ^ (m + 1) * w) := by
    linear_combination h + ((q - 1) * w - delta (m + 2) x) * hv
  rw [key, Submodule.sub_mem_iff_right _ hxp, H.self_mul_mem_naiveFiltration_ideal_succ_iff,
    Submodule.sub_mem_iff_left _ hw]

/-- **The obstruction to lifting `x ^ p / p`.** Let `[p]_q` divide `φ x` and let `π x ∈ F¹`. If the
`p`-th step of the naive filtration contains an element with the same image in `D` as the
`q`-divided power `γ x`, then `π (δ x) ∈ F¹ + p D`. The hypotheses are that `F¹` is the preimage of
its extension to `K`, and that the coefficients of `X ^ (p - 2)` in the image of `c` come
from `D`. -/
theorem apply_delta_mem_of_apply_eq
    (hF : ((F.ideal 1).map (algebraMap D K)).comap (algebraMap D K) ≤ F.ideal 1)
    (hc : ∀ z, coeff (p - 2) (c z) ∈ (algebraMap D K).range) {x y : Q}
    (hx : x ∈ frobeniusPreimageIdeal p q) (hxF : π x ∈ F.ideal 1)
    (hy : y ∈ (naiveFiltration F c).ideal p) (hyx : π y = π (gamma p q x)) :
    π (delta p x) ∈ F.ideal 1 ⊔ Ideal.span {(p : D)} := by
  obtain ⟨v, hv⟩ := exists_qInteger_eq_natCast_mul_add_sub_one_pow p q
  obtain ⟨w, hw⟩ : q - 1 ∣ y - gamma p q x := by
    rw [← Ideal.mem_span_singleton, ← H.ker_eq, RingHom.mem_ker, map_sub, hyx, sub_self]
  rw [sub_eq_iff_eq_add'] at hw
  have h := (H.gamma_add_mem_iff hx hxF hv).1 (hw ▸ Ideal.mul_mem_left _ _ hy)
  obtain ⟨d, hd⟩ := hc (v * delta p x - (1 + (q - 1) * v) * w)
  have hp2 := hp.out.two_le
  have hd' : (p : D) * d + π (delta p x) ∈ F.ideal 1 := by
    have hcoeff : coeff (p - 2) (c (p * (v * delta p x - (1 + (q - 1) * v) * w) +
        (q - 1) ^ (p - 2) * delta p x)) = algebraMap D K (p * d + π (delta p x)) := by
      rw [map_add, map_mul, map_natCast, map_mul, map_pow, H.map_self, map_add,
        ← map_natCast (C (R := K)), coeff_C_mul, ← hd, coeff_X_pow_mul', ite_eq_left le_rfl,
        Nat.sub_self, coeff_zero_eq_constantCoeff_apply, H.constantCoeff_apply, map_add, map_mul,
        map_natCast]
    refine hF ?_
    rw [Ideal.mem_comap, ← hcoeff]
    simpa [show p - 1 - (p - 2) = 1 by lia] using mem_naiveFiltration_ideal.1 h (p - 2)
  rw [← add_sub_cancel_left ((p : D) * d) (π (delta p x))]
  exact sub_mem (Ideal.mem_sup_left hd')
    (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))

/-- **The lift exists when the obstruction vanishes.** Let `[p]_q` divide `φ x`, let `π x ∈ F¹`, and
let `p` be invertible in `K`. If `π (δ x) ∈ F¹ + p D`, then the `p`-th step of the naive filtration
contains an element with the same image in `D` as the `q`-divided power `γ x`. -/
theorem exists_mem_naiveFiltration_ideal_apply_eq_gamma (hpK : IsUnit (p : K)) {x : Q}
    (hx : x ∈ frobeniusPreimageIdeal p q) (hxF : π x ∈ F.ideal 1)
    (hδ : π (delta p x) ∈ F.ideal 1 ⊔ Ideal.span {(p : D)}) :
    ∃ y ∈ (naiveFiltration F c).ideal p, π y = π (gamma p q x) := by
  obtain ⟨v, hv⟩ := exists_qInteger_eq_natCast_mul_add_sub_one_pow p q
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hδ
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hb
  obtain ⟨e, rfl⟩ := H.surjective d
  -- `t` is an inverse of `1 + (q - 1) v` modulo `(q - 1) ^ (p - 1)`.
  let t := ∑ i ∈ Finset.range (p - 1), (-((q - 1) * v)) ^ i
  have ht : (1 + (q - 1) * v) * t = 1 - (q - 1) ^ (p - 1) * (-v) ^ (p - 1) := by
    have := mul_neg_geom_sum (-((q - 1) * v)) (p - 1)
    rw [sub_neg_eq_add] at this
    rw [this, ← mul_neg, mul_pow]
  let w := t * (v * delta p x + (q - 1) ^ (p - 2) * e)
  refine ⟨gamma p q x + (q - 1) * w, ?_, by simp [H.proj_self_eq_zero]⟩
  have hcq : c q = 1 + X := by rw [← H.map_self, map_sub, map_one, add_sub_cancel]
  have hu : IsUnit (c (qInteger q p)) := by
    rwa [map_qInteger, hcq, isUnit_qInteger_one_add_X_iff]
  rw [naiveFiltration_ideal, Ideal.mem_comap, ← Ideal.unit_mul_mem_iff_mem _ hu, ← map_mul,
    ← Ideal.mem_comap, ← naiveFiltration_ideal, H.gamma_add_mem_iff hx hxF hv]
  have hδe : delta p x - p * e ∈ (naiveFiltration F c).ideal 1 :=
    H.mem_naiveFiltration_ideal_one_of_map_mem (by
      rwa [map_sub, map_mul, map_natCast, ← hab, mul_comm, add_sub_cancel_right])
  have h₁ : (q - 1) ^ (p - 2) * (delta p x - p * e) ∈ (naiveFiltration F c).ideal (p - 1) :=
    H.self_pow_mul_mem ((naiveFiltration F c).antitone (by have := hp.out.two_le; lia) hδe)
  have h₂ : (q - 1) ^ (p - 1) * (p * (-v) ^ (p - 1) *
      (v * delta p x + (q - 1) ^ (p - 2) * e)) ∈ (naiveFiltration F c).ideal (p - 1) :=
    H.self_pow_mul_mem (by simp)
  convert add_mem h₁ h₂ using 1
  linear_combination -(p : Q) * (v * delta p x + (q - 1) ^ (p - 2) * e) * ht

end TauCeti.QHodge.IsRationalComparison
