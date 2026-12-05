/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Demazure.Perm
public import TauCeti.RingTheory.MvPolynomial.IndependentRenaming

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Independence of permutation divided differences

Permutation-indexed polynomial Demazure operators are linearly independent over the
polynomial ring acting on their outputs. This holds over every commutative coefficient
ring, including rings with zero divisors. It supplies the independence half of the
nilHecke basis theorem.

A reduced product admits a triangular expansion in variable permutations after multiplying
by a regular polynomial. Its leading coefficient is regular. The proof clears denominators
inside the polynomial ring and then uses independence of variable renamings; no fraction
field or localization is required.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2–2.3, for the divided differences and triangular independence argument.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3, Propositions 3.7–3.8.
-/

public section

noncomputable section

namespace TauCeti

open MvPolynomial BraidGroup Finset

variable {R : Type*} [CommRing R] {n : ℕ}

private theorem expansion_step (r : Fin (n - 1))
    (D : MvPolynomial (Fin n) R)
    (a : Equiv.Perm (Fin n) → MvPolynomial (Fin n) R)
    (T : MvPolynomial (Fin n) R → MvPolynomial (Fin n) R)
    (hT : ∀ f, D * T f = ∑ v, a v * rename v f) (f : MvPolynomial (Fin n) R) :
    (D * rename (transposition r) D * (X (strand r) - X (strandSucc r))) *
        demazure R (strand_ne_strandSucc r) (T f) =
      ∑ v, (rename (transposition r) D * a v -
        D * rename (transposition r) (a (transposition r * v))) * rename v f := by
  -- Clear the two denominators in the difference of an operator and its transposition.
  have hswap := congrArg (rename (transposition r)) (hT f)
  simp only [map_mul, map_sum, rename_rename, ← Equiv.Perm.coe_mul] at hswap
  have hreindex : (∑ v, rename (transposition r) (a v) * rename (transposition r * v) f) =
      ∑ v, rename (transposition r) (a (transposition r * v)) * rename v f := by
    simpa only [Equiv.coe_mulLeft, ← mul_assoc, transposition_mul_self, one_mul] using
      (Equiv.sum_comp (Equiv.mulLeft (transposition r))
        (fun v => rename (transposition r) (a v) * rename (transposition r * v) f)).symm
  rw [hreindex] at hswap
  have hd := X_sub_X_mul_demazure (strand_ne_strandSucc r) (T f)
  rw [← transposition_eq_swap] at hd
  simp only [sub_mul, sum_sub_distrib]
  linear_combination (norm := (simp only [mul_sum, ← mul_assoc]; ring))
    rename (transposition r) D * hT f - D * hswap +
    D * rename (transposition r) D * hd

private theorem expansion_step_support (ω : List (Fin (n - 1))) (r : Fin (n - 1))
    (hω : (permCoxeterSystem n).IsReduced ω) (D : MvPolynomial (Fin n) R)
    (a : Equiv.Perm (Fin n) → MvPolynomial (Fin n) R)
    (hzero : ∀ v, (permCoxeterSystem n).length v ≥ ω.length →
      v ≠ (permCoxeterSystem n).wordProd ω → a v = 0)
    (v : Equiv.Perm (Fin n)) (hv : (permCoxeterSystem n).length v ≥ ω.length + 1)
    (hne : v ≠ transposition r * (permCoxeterSystem n).wordProd ω) :
    rename (transposition r) D * a v -
      D * rename (transposition r) (a (transposition r * v)) = 0 := by
  have hs (u) : transposition r * (transposition r * u) = u := by
    simp [← mul_assoc]
  have hav : a v = 0 := hzero v (by omega) (by
    intro he
    have := congrArg (permCoxeterSystem n).length he
    rw [hω.eq] at this
    omega)
  have hasv : a (transposition r * v) = 0 := by
    apply hzero
    · have hl := (permCoxeterSystem n).length_mul_le
        ((permCoxeterSystem n).simple r) (transposition r * v)
      rw [permCoxeterSystem_simple, hs] at hl
      have hls : (permCoxeterSystem n).length (transposition r) = 1 := by
        simpa using (permCoxeterSystem n).length_simple r
      rw [hls] at hl
      omega
    · intro he
      apply hne
      rw [← he, hs]
  simp [hav, hasv]

private theorem reducedWord_expansion (ω : List (Fin (n - 1)))
    (hω : (permCoxeterSystem n).IsReduced ω) :
    ∃ (D : MvPolynomial (Fin n) R)
      (a : Equiv.Perm (Fin n) → MvPolynomial (Fin n) R),
      IsRegular D ∧
      (∀ f, D * ((ω.map (fun r => demazureSymmetric R
        (strand_ne_strandSucc r))).prod) f = ∑ v, a v * rename v f) ∧
      (∀ v, (permCoxeterSystem n).length v ≥ ω.length →
        v ≠ (permCoxeterSystem n).wordProd ω → a v = 0) ∧
      IsRegular (a ((permCoxeterSystem n).wordProd ω)) := by
  classical
  induction ω with
  | nil =>
    refine ⟨1, fun v => if v = 1 then 1 else 0, isRegular_one, ?_, ?_, ?_⟩
    · intro f
      simp
    · intro v _ hv
      simp only [CoxeterSystem.wordProd_nil] at hv
      simp [hv]
    · simpa using (isRegular_one : IsRegular (1 : MvPolynomial (Fin n) R))
  | cons r ω ih =>
    have hω' : (permCoxeterSystem n).IsReduced ω := by simpa using hω.drop 1
    obtain ⟨D, a, hD, ha, hzero, hlead⟩ := ih hω'
    let s := transposition r
    let b := fun v => rename s D * a v - D * rename s (a (s * v))
    have hreg (p : MvPolynomial (Fin n) R) (hp : IsRegular p) :
        IsRegular (rename s p) := by
      apply isRegular_iff_mem_nonZeroDivisors.mpr
      rw [← MulEquivClass.map_nonZeroDivisors (renameEquiv R s)]
      exact Submonoid.mem_map_of_mem _ (isRegular_iff_mem_nonZeroDivisors.mp hp)
    have hsD := hreg D hD
    have hlen : (permCoxeterSystem n).length ((permCoxeterSystem n).wordProd (r :: ω)) =
        ω.length + 1 := by simpa using hω.eq
    have hprod : (permCoxeterSystem n).wordProd (r :: ω) =
        s * (permCoxeterSystem n).wordProd ω := by
      simp [CoxeterSystem.wordProd_cons, permCoxeterSystem_simple, s]
    have hs (v) : s * (s * v) = v := by simp [s, ← mul_assoc]
    have htop : a (s * (permCoxeterSystem n).wordProd ω) = 0 := by
      apply hzero
      · rw [← hprod, hlen]; omega
      · intro he
        have := congrArg (permCoxeterSystem n).length he
        rw [← hprod, hlen, hω'.eq] at this
        omega
    refine ⟨D * rename s D * (X (strand r) - X (strandSucc r)), b,
      (hD.mul hsD).mul (isRegular_X_sub_X (strand_ne_strandSucc r)), ?_, ?_, ?_⟩
    · intro f
      simpa only [List.map_cons, List.prod_cons, mul_apply_eq_comp, demazureSymmetric_apply]
        using expansion_step r D a _ ha f
    · intro v hv hne
      apply expansion_step_support ω r hω' D a hzero v (by simpa using hv)
      simpa only [hprod] using hne
    · rw [hprod]
      simp only [b, htop, mul_zero, zero_sub, hs]
      simpa only [neg_one_mul] using
        (IsUnit.isRegular isUnit_neg_one).mul (hD.mul (hreg _ hlead))

/- After clearing a regular denominator, each permutation divided difference is triangular
in variable permutations ordered by Coxeter length, with a regular diagonal coefficient. -/
private theorem exists_demazurePerm_expansion (w : Equiv.Perm (Fin n)) :
    ∃ (D : MvPolynomial (Fin n) R)
      (a : Equiv.Perm (Fin n) → MvPolynomial (Fin n) R),
      IsRegular D ∧
      (∀ f, D * demazurePerm R w f = ∑ v, a v * rename v f) ∧
      (∀ v, (permCoxeterSystem n).length w ≤ (permCoxeterSystem n).length v →
        v ≠ w → a v = 0) ∧ IsRegular (a w) := by
  obtain ⟨ω, hω, rfl⟩ := (permCoxeterSystem n).exists_isReduced w
  simpa only [demazurePerm_wordProd R hω, hω.eq] using reducedWord_expansion (R := R) ω hω

private theorem expansion_relation_coefficients
    (D : Equiv.Perm (Fin n) → MvPolynomial (Fin n) R)
    (a : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → MvPolynomial (Fin n) R)
    (ha : ∀ w f, D w * demazurePerm R w f = ∑ v, a w v * rename v f)
    (p : Equiv.Perm (Fin n) → MvPolynomial (Fin n) R)
    (hp : ∀ f, ∑ w, p w * demazurePerm R w f = 0) (v : Equiv.Perm (Fin n)) :
    ∑ w, p w * (∏ u ∈ univ.erase w, D u) * a w v = 0 := by
  classical
  -- Multiply by the product of all denominators before comparing permutation coefficients.
  have he (w) : (∏ u ∈ univ.erase w, D u) * D w = ∏ u, D u :=
    prod_erase_mul _ _ (mem_univ w)
  have hfun : (∑ v, (∑ w, p w * (∏ u ∈ univ.erase w, D u) * a w v) •
      (fun f : MvPolynomial (Fin n) R => rename v f)) = 0 := by
    funext f
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sum_mul]
    rw [sum_comm]
    simp only [mul_assoc, ← mul_sum, ← ha]
    calc
      _ = ∑ w, (∏ u, D u) * (p w * demazurePerm R w f) := by
        apply sum_congr rfl
        intro w _
        rw [← mul_assoc (∏ u ∈ univ.erase w, D u), he]
        ring
      _ = 0 := by rw [← mul_sum, hp, mul_zero]
  have hli := (linearIndependent_rename R (Fin n) (Fin n)).comp
    (fun w : Equiv.Perm (Fin n) => (w : Fin n → Fin n)) Equiv.coe_fn_injective
  exact Fintype.linearIndependent_iff.mp hli _ hfun v

/-- Permutation divided differences are independent over the entire polynomial ring,
acting by multiplication on outputs. No domain or nonzero-ring hypothesis is needed. -/
theorem linearIndependent_demazurePerm :
    LinearIndependent (MvPolynomial (Fin n) R)
      (fun w : Equiv.Perm (Fin n) => (demazurePerm R w :
        MvPolynomial (Fin n) R → MvPolynomial (Fin n) R)) := by
  classical
  choose D a hD ha hzero hlead using
    (fun w : Equiv.Perm (Fin n) => exists_demazurePerm_expansion (R := R) w)
  rw [Fintype.linearIndependent_iff]
  intro p hp w
  by_contra hw
  let s : Finset (Equiv.Perm (Fin n)) := univ.filter fun v => p v ≠ 0
  have hwmem : w ∈ s := by simpa [s] using hw
  -- At a maximal-length nonzero coefficient, every off-diagonal contribution vanishes.
  obtain ⟨v, hv, hmax⟩ := s.exists_max_image (permCoxeterSystem n).length ⟨w, hwmem⟩
  have hpf (f) : ∑ u, p u * demazurePerm R u f = 0 := by
    simpa using congrFun hp f
  have hc := expansion_relation_coefficients D a ha p hpf v
  have hsingle : (∑ u, p u * (∏ t ∈ univ.erase u, D t) * a u v) =
      p v * (∏ t ∈ univ.erase v, D t) * a v v := by
    apply sum_eq_single v
    · intro u _ huv
      by_cases hu : p u = 0
      · simp [hu]
      · have humem : u ∈ s := by simpa [s] using hu
        rw [hzero u v (hmax u humem) huv.symm, mul_zero]
    · simp
  rw [hsingle, mul_assoc] at hc
  have hreg : IsRegular ((∏ t ∈ univ.erase v, D t) * a v v) :=
    (IsRegular.prod fun t _ => hD t).mul (hlead v)
  have hpv : p v = 0 := hreg.right (hc.trans (zero_mul _).symm)
  exact (mem_filter.mp hv).2 hpv

end TauCeti
