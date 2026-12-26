/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Ideal.BoundedPowTorsion
public import TauCeti.RingTheory.WittVector.Truncated.Ghost

import TauCeti.RingTheory.WittVector.Truncated.Teichmuller
import TauCeti.RingTheory.WittVector.Truncated.Verschiebung

/-!
# The ghost map of truncated Witt vectors is an isogeny

Let `A` be a commutative ring and `p` a prime. The ghost components assemble to a ring homomorphism
`W_n(A) → A ^ n` (`TruncatedWittVector.ghostHom`). This file shows that its kernel is killed by
`p ^ n` and that its image contains `p ^ n • A ^ n`, with no hypothesis on `A`. Hence

* after inverting `p`, the ghost map becomes an isomorphism `W_n(A)[1/p] ≅ A[1/p] ^ n`; and
* if the `p`-power torsion of every finitely generated `A`-module is bounded
  (`TauCeti.HasBoundedPowTorsion`), then so is that of every finitely generated `W_n(A)`-module.

If `p` is a nonzerodivisor of `A`, the ghost map is injective
(`TruncatedWittVector.ghostComponents_injective`), and `p` is a nonzerodivisor of `W_n(A)`.

These are the inputs at the generic fibre for the coherence of `W_n(A)` for an integral perfectoid
valuation ring `A`.

## Main definitions

* `TruncatedWittVector.ghostHom`: the ghost map `W_n(A) →+* (Fin n → A)`.

## Main results

* `TruncatedWittVector.pow_mul_eq_zero_of_ghostHom_eq_zero`: `p ^ n` kills the ghost kernel.
* `TruncatedWittVector.exists_ghostHom_eq_pow_smul`: the ghost image contains `p ^ n • A ^ n`.
* `TruncatedWittVector.isLocalization_away_of_algebraMap_eq_ghostComponent`: if `B = A[1/p]`, the ghost map makes
  `B ^ n` the localization of `W_n(A)` away from `p`.
* `TruncatedWittVector.natCast_mem_nonZeroDivisors`: `p` is a nonzerodivisor of `W_n(A)` if it is
  one of `A`.
* `TruncatedWittVector.hasBoundedPowTorsion_natCast`: bounded `p`-power torsion passes from `A` to
  `W_n(A)`.

## References

* B. Bhatt, M. Morrow and P. Scholze, *Integral `p`-adic Hodge theory*,
  Publ. Math. IHÉS 128 (2018), proof of Proposition 3.24.
-/

public section

open scoped nonZeroDivisors

namespace TruncatedWittVector

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] {n : ℕ}

variable (p A n) in
/-- The ghost map `W_n(A) → A ^ n`, whose coordinates are the ghost components. -/
noncomputable def ghostHom : TruncatedWittVector p n A →+* (Fin n → A) :=
  RingHom.pi fun i ↦ ghostComponent i

@[simp]
theorem ghostHom_apply (x : TruncatedWittVector p n A) (i : Fin n) :
    ghostHom p A n x i = ghostComponent i x := (rfl)

/-- The kernel of the ghost map of `W_n(A)` is killed by `p ^ n`. -/
theorem pow_mul_eq_zero_of_ghostHom_eq_zero {x : TruncatedWittVector p n A}
    (hx : ghostHom p A n x = 0) : (p : TruncatedWittVector p n A) ^ n * x = 0 := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    -- The zeroth coordinate of `x` vanishes, so `x = V(y)`, and `p y` is in the ghost kernel.
    obtain ⟨y, rfl⟩ := coeff_zero_eq_zero_iff_exists_verschiebung.mp <|
      (ghostComponent_zero x).symm.trans (congrFun hx 0)
    have hy : ghostHom p A n (p * y) = 0 := by
      ext i
      simpa using congrFun hx i.succ
    have h := congrArg (verschiebung n) (ih hy)
    rwa [map_zero, ← mul_assoc, ← pow_succ, ← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul,
      Nat.cast_pow] at h

/-- Every element of `p ^ n • A ^ n` is the tuple of ghost components of an element of `W_n(A)`. -/
theorem exists_ghostHom_eq_pow_smul (s : Fin n → A) :
    ∃ x, ghostHom p A n x = (p : A) ^ n • s := by
  induction n with
  | zero => exact ⟨0, Subsingleton.elim _ _⟩
  | succ n ih =>
    -- Match the zeroth component with `p ^ (n + 1) [s₀]`, and the others with a Verschiebung.
    obtain ⟨y, hy⟩ := ih fun i ↦ s i.succ - s 0 ^ p ^ (i.val + 1)
    refine ⟨(p : TruncatedWittVector p (n + 1) A) ^ (n + 1) * teichmuller p (n + 1) (s 0) + verschiebung n y, funext fun i ↦ ?_⟩
    have hT (i : Fin (n + 1)) :
        ghostComponent i (teichmuller p (n + 1) (s 0)) = s 0 ^ p ^ i.val := by
      rw [← wittVector_truncate_teichmuller, ghostComponent_wittVector_truncate,
        WittVector.ghostComponent_teichmuller]
    rw [ghostHom_apply, map_add, map_mul, map_pow, map_natCast, hT]
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · simp
    · have := congrFun hy i
      rw [ghostHom_apply] at this
      rw [ghostComponent_succ_verschiebung, this]
      simp only [Pi.smul_apply, smul_eq_mul, Fin.val_succ]
      ring

/-- **The ghost map is an isomorphism after inverting `p`.** Let `B = A[1/p]`. If `B ^ n` is an
algebra over `W_n(A)` through the ghost components, then it is the localization of `W_n(A)` away
from `p`. -/
theorem isLocalization_away_of_algebraMap_eq_ghostComponent (B : Type*) [CommRing B] [Algebra A B]
    [IsLocalization.Away (p : A) B] [Algebra (TruncatedWittVector p n A) (Fin n → B)]
    (h : ∀ (x : TruncatedWittVector p n A) (i : Fin n),
      algebraMap _ (Fin n → B) x i = algebraMap A B (ghostComponent i x)) :
    IsLocalization.Away (p : TruncatedWittVector p n A) (Fin n → B) where
  map_units := by
    rintro ⟨_, k, rfl⟩
    refine Pi.isUnit_iff.mpr fun i ↦ ?_
    simpa [h] using (IsLocalization.Away.algebraMap_isUnit (S := B) (p : A)).pow k
  surj z := by
    -- Clear denominators in `z`, then multiply by `p ^ n` to reach the ghost image.
    obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
      IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers (p : A)) z
    choose s hs using hk
    obtain ⟨x, hx⟩ := exists_ghostHom_eq_pow_smul (p := p) s
    refine ⟨(x, ⟨_, n + k, rfl⟩), funext fun i ↦ ?_⟩
    have hxi : ghostComponent i x = (p : A) ^ n * s i := congrFun hx i
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.natCast_apply, h, hxi, map_mul, hs, Algebra.smul_def,
      map_pow, map_natCast]
    ring
  exists_of_eq {x y} hxy := by
    -- A power of `p` kills the ghost components of `x - y`, and `p ^ n` kills the ghost kernel.
    have hxy' (i : Fin n) : ∃ k : ℕ, (p : A) ^ k * ghostComponent i (x - y) = 0 := by
      obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq (S := B) (p : A)
        ((h x i).symm.trans ((congrFun hxy i).trans (h y i)))
      exact ⟨k, by rw [map_sub, mul_sub, hk, sub_self]⟩
    choose k hk using hxy'
    have hg : ghostHom p A n ((p : TruncatedWittVector p n A) ^ (∑ i, k i) * (x - y)) = 0 := by
      ext i
      obtain ⟨c, hc⟩ := pow_dvd_pow (p : A) (Finset.single_le_sum_of_canonicallyOrdered
        (f := k) (Finset.mem_univ i))
      rw [ghostHom_apply, map_mul, map_pow, map_natCast, hc, mul_right_comm, hk, zero_mul,
        Pi.zero_apply]
    refine ⟨⟨_, n + ∑ i, k i, rfl⟩, sub_eq_zero.mp ?_⟩
    simpa only [pow_add, mul_assoc, mul_sub] using pow_mul_eq_zero_of_ghostHom_eq_zero hg

/-- If `p` is a nonzerodivisor of `A`, then it is a nonzerodivisor of `W_n(A)`. -/
theorem natCast_mem_nonZeroDivisors (hp : (p : A) ∈ A⁰) :
    (p : TruncatedWittVector p n A) ∈ (TruncatedWittVector p n A)⁰ := by
  refine mem_nonZeroDivisors_iff_right.mpr fun x hx ↦ ghostComponents_injective hp ?_
  funext i
  have h := congrArg (ghostComponent i) hx
  rw [map_mul, map_natCast, map_zero] at h
  exact (mem_nonZeroDivisors_iff_right.mp hp _ h).trans (map_zero _).symm

/-- **Bounded `p`-power torsion passes to truncated Witt vectors.** If the `p`-power torsion of
every finitely generated `A`-module is killed by a single power of `p`, then the same holds for
finitely generated `W_n(A)`-modules. -/
theorem hasBoundedPowTorsion_natCast (h : TauCeti.HasBoundedPowTorsion (p : A)) :
    TauCeti.HasBoundedPowTorsion (p : TruncatedWittVector p n A) := by
  refine .of_quotient (I := RingHom.ker (ghostHom p A n)) (c := n)
    (fun x hx ↦ pow_mul_eq_zero_of_ghostHom_eq_zero hx) ?_
  let := (RingHom.kerLift (ghostHom p A n)).toAlgebra
  refine .of_algebraMap (S := Fin n → A) (c := n) (RingHom.kerLift_injective _) (fun s ↦ ?_) ?_
  · obtain ⟨x, hx⟩ := exists_ghostHom_eq_pow_smul (p := p) s
    refine ⟨Ideal.Quotient.mk _ x, (RingHom.kerLift_mk _ x).trans (hx.trans ?_)⟩
    simp only [Algebra.smul_def, map_pow, map_natCast]
  · simpa only [map_natCast] using h.algebraMap_of_finite (S := Fin n → A)

end TruncatedWittVector
