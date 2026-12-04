/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.WittVector
public import TauCeti.RingTheory.WittVector.Teichmuller.Coeff
import Mathlib.NumberTheory.Basic

/-!
# The unique `δ`-structure on `W(k)` for a perfect ring `k`

Let `k` be a perfect ring of characteristic `p`. Two ring homomorphisms `f, g : W(k) → S` to a
`p`-adically separated ring that agree modulo `p` are equal
(`WittVector.ringHom_ext_of_natCast_dvd_sub`): on a Teichmüller representative
`[a] = [a^{1/p^n}]^{p^n}`, the congruence `f [a^{1/p^n}] ≡ g [a^{1/p^n}]` modulo `p` raised to the
`p^n`-th power gives `f [a] ≡ g [a]` modulo `p^{n+1}`, so `f` and `g` agree on Teichmüller
representatives, and these determine ring homomorphisms out of `W(k)`
(`WittVector.ringHom_ext_teichmuller`).

Consequences for `δ`-rings (Bhatt and Scholze, Corollary 2.31, for the Witt vectors of a perfect
ring):

* every Frobenius lift of `W(k)` is the Witt vector Frobenius
  (`TauCeti.WittVector.eq_frobenius_of_isFrobeniusLift`), so `W(k)` has exactly one
  `δ`-structure (`TauCeti.instUniqueDeltaRingWittVector`);
* every ring homomorphism from `W(k)` to a `p`-torsion-free, `p`-adically separated `δ`-ring is a
  `δ`-map (`TauCeti.isDeltaMap_of_wittVector`); in particular every ring homomorphism
  `W(k) → W(k')` between Witt vectors of perfect rings of characteristic `p` is a `δ`-map.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Definition 2.26, Remark 2.27 and Corollary 2.31.
-/

public section

noncomputable section

namespace WittVector

variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]

omit hp in
/-- In a `p`-adically separated ring, two elements whose difference is divisible by every power
of `p` are equal. -/
private lemma eq_of_forall_natCast_pow_dvd_sub {S : Type*} [CommRing S]
    [IsHausdorff (Ideal.span {(p : S)}) S] {x y : S} (h : ∀ n, (p : S) ^ n ∣ x - y) : x = y := by
  refine (IsHausdorff.eq_iff_smodEq (I := Ideal.span {(p : S)})).mpr fun n ↦ ?_
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  exact h n

/-- **Ring homomorphisms out of `W(k)` are determined modulo `p`**: two ring homomorphisms from the
Witt vectors of a perfect ring of characteristic `p` to a `p`-adically separated ring are equal
once they agree modulo `p`. -/
theorem ringHom_ext_of_natCast_dvd_sub {S : Type*} [CommRing S]
    [IsHausdorff (Ideal.span {(p : S)}) S] {f g : WittVector p k →+* S}
    (h : ∀ x, (p : S) ∣ f x - g x) : f = g :=
  ringHom_ext_teichmuller fun a ↦ eq_of_forall_natCast_pow_dvd_sub fun n ↦ by
    cases n with
    | zero => simp
    | succ n =>
      -- `[a] = [b] ^ (p ^ n)` for the `p ^ n`-th root `b` of `a`
      set b := (iterateFrobeniusEquiv k p n).symm a
      have hb : teichmuller p a = teichmuller p b ^ p ^ n := by
        rw [← map_pow, ← iterateFrobeniusEquiv_def, RingEquiv.apply_symm_apply]
      rw [hb, map_pow, map_pow]
      exact dvd_sub_pow_of_dvd_sub (h _) n

end WittVector

namespace TauCeti

open DeltaRing

variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]

/-- **Every Frobenius lift of `W(k)` is the Witt vector Frobenius**, for a perfect ring `k` of
characteristic `p`. -/
theorem WittVector.eq_frobenius_of_isFrobeniusLift {φ : WittVector p k →+* WittVector p k}
    (hφ : IsFrobeniusLift p φ) : φ = WittVector.frobenius :=
  _root_.WittVector.ringHom_ext_of_natCast_dvd_sub fun x ↦ by
    simpa using
      dvd_sub (hφ.dvd_sub_pow x) ((WittVector.isFrobeniusLift_frobenius p k).dvd_sub_pow x)

/-- The Frobenius lift of any `δ`-structure on `W(k)` is the Witt vector Frobenius. -/
theorem frobenius_wittVector_eq (d : DeltaRing p (WittVector p k)) :
    @frobenius p _ _ _ d = WittVector.frobenius :=
  WittVector.eq_frobenius_of_isFrobeniusLift (@isFrobeniusLift_frobenius p _ _ _ d)

/-- **`W(k)` has exactly one `δ`-structure** for a perfect ring `k` of characteristic `p`
(Bhatt and Scholze, Corollary 2.31). -/
instance instUniqueDeltaRingWittVector : Unique (DeltaRing p (WittVector p k)) where
  default := instDeltaRingWittVector
  uniq d := ext_of_frobenius WittVector.isRegular_natCast fun x ↦ by
    rw [frobenius_wittVector_eq d, ← frobenius_wittVector (p := p)]

/-- **Every ring homomorphism out of `W(k)` is a `δ`-map**, into a `δ`-ring `B` in which `p` is a
nonzerodivisor and which is `p`-adically separated. -/
theorem isDeltaMap_of_wittVector {B : Type*} [CommRing B] [DeltaRing p B]
    [IsHausdorff (Ideal.span {(p : B)}) B] (hB : IsRegular (p : B))
    (f : WittVector p k →+* B) : IsDeltaMap p f := by
  refine (isDeltaMap_iff_comp_frobenius hB f).2
    (_root_.WittVector.ringHom_ext_of_natCast_dvd_sub fun x ↦ ?_)
  -- both sides are congruent to `f x ^ p` modulo `p`
  have h₁ := map_dvd f (natCast_dvd_frobenius_sub_pow (p := p) x)
  have h₂ := natCast_dvd_frobenius_sub_pow (p := p) (f x)
  rw [map_natCast, map_sub, map_pow] at h₁
  simpa using dvd_sub h₁ h₂

/-- **Every ring homomorphism `W(k) → W(k')` is a `δ`-map**, for perfect rings `k`, `k'` of
characteristic `p`. -/
theorem isDeltaMap_wittVector {k' : Type*} [CommRing k'] [CharP k' p] [PerfectRing k' p]
    (f : WittVector p k →+* WittVector p k') : IsDeltaMap p f :=
  isDeltaMap_of_wittVector WittVector.isRegular_natCast f

end TauCeti
