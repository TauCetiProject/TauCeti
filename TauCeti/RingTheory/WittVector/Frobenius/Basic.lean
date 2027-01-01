/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.WittVector.Complete
public import Mathlib.RingTheory.WittVector.Frobenius
public import Mathlib.RingTheory.WittVector.Teichmuller
public import TauCeti.RingTheory.DeltaRing.Basic
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic

import TauCeti.Algebra.Group.End
import TauCeti.Algebra.Regular.NatCast
import TauCeti.RingTheory.WittVector.Big.Ghost
import TauCeti.RingTheory.WittVector.MapEquiv
import TauCeti.RingTheory.WittVector.Ramified.PTypical

/-!
# Witt-vector Frobenius: naturality, Teichmüller representatives and the `(p, [ϖ])`-adic topology

The Witt-vector Frobenius `φ` of `𝕎 R` commutes with `WittVector.map f` for every ring homomorphism
`f`, since the coordinates of `φ x` are given by universal integer polynomials in those of `x`.
For any commutative ring `R`, it is a Frobenius lift, `φ x ≡ x ^ p` modulo `p`: over
`ℤ[X₀, X₁, …]` this follows from Dwork's lemma for the big Witt ghost polynomials and ghost
injectivity, and the universal Witt vector `(X₀, X₁, …)` specialises to every Witt vector. It
induces Frobenius on `W(R)/p^n`, and `φⁿ ∘ Vⁿ` is multiplication by `pⁿ`. Since `φ x ≡ x ^ p`
modulo `p`, it carries every ideal `I` containing `p` into itself and is continuous for the
`I`-adic topology (in particular, for the `(p, [ϖ])`-adic topology). It also sends the Teichmüller
representative `[r]` to `[r ^ p] = [r] ^ p`.

Let `R` be a ring of characteristic `p`. The Witt-vector Frobenius `φ` of `𝕎 R` raises every
Witt coordinate to its `p`-th power, so its fixed points are the Witt vectors whose coordinates are
all fixed by the `p`-power map, and it is injective exactly when `R` is reduced. Even when `R`
merely has surjective Frobenius (without assuming perfection), `φ` is surjective on `𝕎 R` and the
kernel of the zeroth Witt coordinate is `p 𝕎 R`. When `R` is perfect, `φ⁻¹` sends `[r]` to
`[r ^ (1 / p)]`, so it carries `(p, [ϖ])` into its radical and is continuous for the
`(p, [ϖ])`-adic topology. For a perfect ring of integers `𝒪_F` this gives the continuity of
Frobenius and its inverse on `A_inf = W(𝒪_F)`, which lets
Frobenius act on its adic spectrum. Also for perfect `R`, the Verschiebung is `V = p φ⁻¹`; with
the Frobenius lift property, this is what makes `𝕎 R`, with the ideal `V (𝕎 R) = p 𝕎 R` and the
inverse of `V`, a frame in the sense of displays.

## Main results

* `WittVector.coeff_frobenius_congr` gives the coordinate dependence needed for truncation.
* `WittVector.map_frobenius` : `φ` is natural, `W(f) (φ x) = φ (W(f) x)` for every ring
  homomorphism `f`.
* `WittVector.map_comp_frobenius_pow` : `W(f) ∘ φⁿ = φⁿ ∘ W(f)` as ring homomorphisms.
* `WittVector.map_iterate_verschiebung` : `W(f) (Vⁿ x) = Vⁿ (W(f) x)` for every ring
  homomorphism `f`.
* `WittVector.semiconj_map_frobeniusEquiv`, `WittVector.semiconj_map_frobeniusEquiv_symm`,
  `WittVector.map_frobeniusEquiv`, `WittVector.map_frobeniusEquiv_symm` : for perfect rings of
  characteristic `p`, `W(f)` commutes with `φ` and `φ⁻¹`.
* `WittVector.iterate_frobenius_iterate_verschiebung` : `φⁿ (Vⁿ x) = pⁿ x` for every commutative
  ring.
* `WittVector.prod_verschiebung`, `WittVector.det_map_verschiebung` :
  `∏ V(xᵢ) = p ^ (m - 1) V(∏ xᵢ)` for `m ≥ 1` factors, and `det V(A) = p ^ (n - 1) V(det A)` for an
  `n × n` matrix `A` with `n ≥ 1`.
* `WittVector.charP_of_noZeroDivisors` : if `W(R)` has no zero divisors and `R` is nontrivial, then
  `R` has characteristic `p`.
* `WittVector.frobenius_pow_eq_map_iterateFrobenius` : `φⁿ = W(x ↦ x ^ p ^ n)` in characteristic
  `p`.
* `WittVector.frobenius_teichmuller` : `φ [r] = [r] ^ p` for every commutative ring.
* `WittVector.frobenius_eq_self_iff_forall_coeff` : `φ x = x` iff every coordinate of `x` is fixed
  by the `p`-power map, in characteristic `p`.
* `WittVector.frobeniusEquiv_symm_teichmuller` : `φ⁻¹ [r] = [r ^ (1 / p)]` for perfect `R`.
* `WittVector.isFrobeniusLift_frobenius` : `φ x ≡ x ^ p` modulo `p`, for every commutative ring.
* `WittVector.frobenius_mem_span_natCast_self` : `φ x ∈ (p, x)`, for every commutative ring.
* `WittVector.frobeniusEquiv_symm_frobenius`, `WittVector.frobenius_frobeniusEquiv_symm` :
  `φ⁻¹ (φ x) = x` and `φ (φ⁻¹ x) = x` for perfect `R`, with `φ` written as `WittVector.frobenius`.
  The ring homomorphisms underlying `WittVector.frobeniusEquiv p R` and its inverse are registered
  as a `RingHomInvPair`, so that there are semilinear equivalences over them.
* `WittVector.verschiebung_eq_frobeniusEquiv_symm_mul` : `V x = φ⁻¹ x * p` for perfect `R`.
* `WittVector.mem_span_p_iff_exists_verschiebung` : `p 𝕎 R = V (𝕎 R)` for perfect `R`.
* `WittVector.frobenius_surjective`, `WittVector.coeff_zero_eq_zero_iff_p_dvd` :
  for a characteristic-`p` ring with surjective Frobenius, `φ` is surjective and `x.coeff 0 = 0`
  if and only if `p ∣ x`.
* `WittVector.frobenius_injective`, `WittVector.frobenius_injective_iff_isReduced` : for a ring of
  characteristic `p`, `φ` is injective exactly when the ring is reduced.
* `WittVector.exact_nsmul_constantCoeff` : for such a ring `R`, the sequence
  `𝕎 R --p--> 𝕎 R → R` is exact.
* `TauCeti.WittVector.frobeniusMod` : Witt Frobenius induced on `W(R)/p^n`, for any commutative
  ring, with its value on representatives given by `TauCeti.WittVector.frobeniusMod_mk`.
* `TauCeti.WittVector.mk_eq_mk_iff_forall_coeff_eq` : over a perfect ring of characteristic `p`,
  two classes modulo `p^n` agree exactly when their first `n` coefficients agree.
* `TauCeti.WittVector.intCast_pow_mul_eq_iterate_verschiebung` : in characteristic `p`, the
  integer `p^n d` is the iterated Verschiebung `V^n d`.
* `TauCeti.WittVector.continuous_frobenius` : `φ` is continuous for the `(p, [ϖ])`-adic topology.
* `TauCeti.WittVector.continuous_frobeniusEquiv_symm` : so is `φ⁻¹`, for perfect `R`.
* `WittVector.frobeniusAlgHom`, `WittVector.frobeniusAlgHom_apply` : promote
  Witt-vector Frobenius to an `R`-algebra endomorphism when it fixes the image of `R`.

## References

* K. S. Kedlaya, *Sheaves, stacks, and shtukas*, lecture notes, Arizona Winter School 2017, §3.1.
-/

public section

namespace WittVector

section Map

variable {p : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

open Finset MvPolynomial in
/-- Witt Frobenius coordinate `i` depends only on input coordinates through `i + 1`. -/
theorem coeff_frobenius_congr {x y : WittVector p R} {i : ℕ}
    (h : ∀ j ≤ i + 1, x.coeff j = y.coeff j) :
    (frobenius x).coeff i = (frobenius y).coeff i := by
  have hvars : (frobeniusPoly p i).vars ⊆ range (i + 2) := by
    rw [← vars_map_of_injective (frobeniusPoly p i) (f := Int.castRingHom ℚ) Int.cast_injective,
      map_frobeniusPoly, frobeniusPolyRat]
    intro j hj
    obtain ⟨k, hk, hj⟩ := mem_vars_aeval _ _ hj
    have hk' := mem_range.mp (xInTermsOfW_vars_subset p i hk)
    have hj' := mem_range.mp (vars_wittPolynomial_subset p ℚ (k + 1) hj)
    exact mem_range.mpr (by omega)
  rw [coeff_frobenius, coeff_frobenius]
  exact eval₂Hom_congr' rfl (fun j hj _ ↦ h j (by
    have := mem_range.mp (hvars hj)
    omega)) rfl

/-- The Witt-vector Frobenius is natural: `W(f) (φ x) = φ (W(f) x)` for every ring homomorphism
`f : R →+* S`. -/
@[simp]
theorem map_frobenius (f : R →+* S) (x : WittVector p R) :
    map f (frobenius x) = frobenius (map f x) := by
  ext n
  -- the `n`-th coordinate of `φ x` is the integer polynomial `frobeniusPoly p n` evaluated at the
  -- coordinates of `x`, and `f` commutes with evaluating integer polynomials
  simp only [map_coeff, coeff_frobenius, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

/-- `W(f)` commutes with every power of the Witt-vector Frobenius: `W(f) ∘ φⁿ = φⁿ ∘ W(f)`. -/
theorem map_comp_frobenius_pow (f : R →+* S) (n : ℕ) :
    (map f).comp ((frobenius : WittVector p R →+* WittVector p R) ^ n) =
      ((frobenius : WittVector p S →+* WittVector p S) ^ n).comp (map f) := by
  ext1 x
  simpa only [RingHom.comp_apply, RingHom.coe_pow] using
    Function.Semiconj.iterate_right (map_frobenius f) n x

/-- `W(f)` commutes with every iterate of the Verschiebung: `W(f) (Vⁿ x) = Vⁿ (W(f) x)`. -/
@[simp]
theorem map_iterate_verschiebung (f : R →+* S) (x : WittVector p R) (n : ℕ) :
    map f (verschiebung^[n] x) = verschiebung^[n] (map f x) :=
  Function.Semiconj.iterate_right (map_verschiebung f) n x

section Perfect

variable {R S : Type*} [CommRing R] [CharP R p] [PerfectRing R p] [CommRing S] [CharP S p]
  [PerfectRing S p]

/-- `W(f)` commutes with the Witt-vector Frobenius of perfect rings of characteristic `p`:
`W(f) ∘ φ = φ ∘ W(f)`. -/
theorem semiconj_map_frobeniusEquiv (f : R →+* S) :
    Function.Semiconj (map f) (frobeniusEquiv p R) (frobeniusEquiv p S) := fun x ↦ by
  rw [frobeniusEquiv_apply, frobeniusEquiv_apply, map_frobenius]

/-- `W(f)` commutes with the inverse of the Witt-vector Frobenius of perfect rings of
characteristic `p`: `W(f) ∘ φ⁻¹ = φ⁻¹ ∘ W(f)`. -/
theorem semiconj_map_frobeniusEquiv_symm (f : R →+* S) :
    Function.Semiconj (map f) (frobeniusEquiv p R).symm (frobeniusEquiv p S).symm :=
  (semiconj_map_frobeniusEquiv f).inverses_right (frobeniusEquiv p R).apply_symm_apply
    (frobeniusEquiv p S).symm_apply_apply

/-- `W(f) (φ x) = φ (W(f) x)` for the Witt-vector Frobenius of perfect rings of
characteristic `p`. -/
theorem map_frobeniusEquiv (f : R →+* S) (x : WittVector p R) :
    map f (frobeniusEquiv p R x) = frobeniusEquiv p S (map f x) :=
  semiconj_map_frobeniusEquiv f x

/-- `W(f) (φ⁻¹ x) = φ⁻¹ (W(f) x)` for the Witt-vector Frobenius of perfect rings of
characteristic `p`. -/
theorem map_frobeniusEquiv_symm (f : R →+* S) (x : WittVector p R) :
    map f ((frobeniusEquiv p R).symm x) = (frobeniusEquiv p S).symm (map f x) :=
  semiconj_map_frobeniusEquiv_symm f x

end Perfect

end Map

/-- `Fⁿ (Vⁿ x) = pⁿ x` for Witt vectors over any commutative ring; compare
`WittVector.iterate_verschiebung_iterate_frobenius`, its reverse in characteristic `p`. -/
theorem iterate_frobenius_iterate_verschiebung {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (x : WittVector p R) (n : ℕ) :
    frobenius^[n] (verschiebung^[n] x) = x * (p : WittVector p R) ^ n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, map_mul,
      frobenius_verschiebung, map_pow, map_natCast]
    ring

/-- The product of two Verschiebung images satisfies `V(x) * V(y) = p * V(x * y)`. -/
theorem verschiebung_mul_verschiebung {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (x y : WittVector p R) :
    verschiebung x * verschiebung y = (p : WittVector p R) * verschiebung (x * y) := by
  rw [← verschiebung_mul_frobenius, frobenius_verschiebung, ← mul_assoc, ← nsmul_eq_mul',
    map_nsmul, nsmul_eq_mul]

/-- A product of `m + 1` Verschiebung images is `p ^ m` times the Verschiebung of the product:
`∏ V(xᵢ) = p ^ (#s - 1) * V(∏ xᵢ)` for a nonempty finite set `s`. -/
theorem prod_verschiebung {p : ℕ} [Fact p.Prime] {R ι : Type*} [CommRing R] {s : Finset ι}
    (hs : s.Nonempty) (x : ι → WittVector p R) :
    ∏ i ∈ s, verschiebung (x i) =
      (p : WittVector p R) ^ (s.card - 1) * verschiebung (∏ i ∈ s, x i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons a s ha hs ih =>
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.mpr hs.card_pos
    rw [Finset.prod_cons, ih, mul_left_comm, verschiebung_mul_verschiebung, Finset.prod_cons,
      Finset.card_cons, hm, ← mul_assoc, Nat.add_sub_cancel, Nat.add_sub_cancel, pow_succ]

/-- If `R` is nontrivial and `W(R)` has no zero divisors, then `R` has characteristic `p`. So the
characteristic hypothesis in the instance that `W(R)` has no zero divisors is necessary. -/
theorem charP_of_noZeroDivisors (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]
    [Nontrivial R] [NoZeroDivisors (WittVector p R)] : CharP R p := by
  -- `V(1) ^ 2 = p V(1)` gives `V(1) = p`, and the zeroth coordinate of `V(1)` is `0`.
  have hV0 : verschiebung (1 : WittVector p R) ≠ 0 := fun h ↦ by
    simpa using congr(($h).coeff 1)
  have hV : verschiebung (1 : WittVector p R) = p := by
    refine mul_left_cancel₀ hV0 ?_
    rw [verschiebung_mul_verschiebung, mul_one, mul_comm]
  rw [CharP.charP_iff_prime_eq_zero Fact.out, ← map_natCast (constantCoeff (p := p)), ← hV,
    constantCoeff_apply, verschiebung_coeff_zero]

/-- Powers of a Verschiebung image satisfy `V(y)^(n + 1) = p^n * V(y^(n + 1))`. -/
theorem verschiebung_pow_succ {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (y : WittVector p R) (n : ℕ) :
    verschiebung y ^ (n + 1) = (p : WittVector p R) ^ n * verschiebung (y ^ (n + 1)) := by
  simpa using prod_verschiebung Finset.univ_nonempty fun _ : Fin (n + 1) ↦ y

section Determinant

variable {p : ℕ} [Fact p.Prime] {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- The determinant of a nonempty `n × n` matrix of Verschiebung images is
`det (V(A)) = p ^ (n - 1) * V(det A)`. -/
theorem det_map_verschiebung [Nonempty ι] (A : Matrix ι ι (WittVector p R)) :
    (A.map verschiebung).det =
      (p : WittVector p R) ^ (Fintype.card ι - 1) * verschiebung A.det := by
  simp only [Matrix.det_apply, map_sum, Finset.mul_sum, Matrix.map_apply, Units.smul_def,
    map_zsmul, prod_verschiebung Finset.univ_nonempty, Finset.card_univ, mul_smul_comm]

variable [CharP R p]

/-- In characteristic `p`, the Witt coordinates of the determinant of an `n × n` matrix of
Verschiebung images are, from the `n`-th on, the `p ^ (n - 1)`-th powers of those of `det A`. -/
theorem coeff_add_card_det_map_verschiebung [Nonempty ι] (A : Matrix ι ι (WittVector p R))
    (m : ℕ) : (A.map verschiebung).det.coeff (m + Fintype.card ι) =
      A.det.coeff m ^ p ^ (Fintype.card ι - 1) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.mpr (Fintype.card_pos (α := ι))
  rw [det_map_verschiebung, hn, Nat.add_sub_cancel, mul_comm, ← add_assoc, add_right_comm,
    mul_pow_charP_coeff_succ, verschiebung_coeff_succ]

/-- In characteristic `p`, the first `n` Witt coordinates of the determinant of an `n × n` matrix of
Verschiebung images vanish. -/
theorem coeff_det_map_verschiebung_of_lt_card (A : Matrix ι ι (WittVector p R)) {m : ℕ}
    (hm : m < Fintype.card ι) : (A.map verschiebung).det.coeff m = 0 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hm)
  rw [det_map_verschiebung, mul_comm]
  rcases (Nat.le_sub_one_of_lt hm).lt_or_eq with h | rfl
  · exact mul_pow_charP_coeff_zero _ h
  · have h := mul_pow_charP_coeff_succ (verschiebung A.det) (m := 0) (n := Fintype.card ι - 1)
    rwa [Nat.zero_add, verschiebung_coeff_zero,
      zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] at h

end Determinant

section FrobeniusLift

variable {p : ℕ} [Fact p.Prime]

variable (p) in
open MvPolynomial in
/-- **The Witt-vector Frobenius lifts the `p`-power map**: `p` divides `φ x - x ^ p` in `W(R)`, for
every commutative ring `R`. -/
theorem isFrobeniusLift_frobenius (R : Type*) [CommRing R] :
    TauCeti.DeltaRing.IsFrobeniusLift p (frobenius : WittVector p R →+* WittVector p R) := by
  -- For the universal Witt vector `(X₀, X₁, …)` over `ℤ[X₀, X₁, …]`, the ghost quotient
  -- `TauCeti.BigWitt.exists_natCast_mul_ghostPolynomial_eq` (Dwork's lemma), read on the powers
  -- of `p`, gives the ghost components of the quotient by `p`; ghost injectivity over
  -- `ℤ[X₀, X₁, …]` identifies it, and the universal Witt vector then specialises to every Witt
  -- vector.
  refine ⟨fun x ↦ ?_⟩
  have hp : p.Prime := Fact.out
  -- On the powers of `p`, the big ghost components of `i ↦ X_{log_p i}` are those of `(X₀, X₁, …)`.
  have hX (n : ℕ) : TauCeti.BigWitt.ghostPolynomial (p ^ n) (fun i ↦ X (Nat.log p i)) =
      ghostComponent n (mk p (X : ℕ → MvPolynomial ℕ ℤ)) := by
    rw [TauCeti.BigWitt.ghostPolynomial_pow_eq_aeval_wittPolynomial, ghostComponent_apply, coeff_mk]
    simp only [Nat.log_pow hp.one_lt]
  obtain ⟨y, hy⟩ := TauCeti.BigWitt.exists_natCast_mul_ghostPolynomial_eq hp
    (fun i ↦ (X (Nat.log p i) : MvPolynomial ℕ ℤ))
  have h : (p : WittVector p (MvPolynomial ℕ ℤ)) * mk p (fun k ↦ y (p ^ k)) =
      frobenius (mk p X) - mk p X ^ p := by
    refine TauCeti.WittVector.ghostMap_injective
      (TauCeti.natCast_mem_nonZeroDivisors hp.ne_zero) (funext fun k ↦ ?_)
    simp only [ghostMap_apply, map_mul, map_natCast, map_sub, map_pow, ghostComponent_frobenius]
    rw [ghostComponent_apply, coeff_mk,
      ← TauCeti.BigWitt.ghostPolynomial_pow_eq_aeval_wittPolynomial, hy, ← pow_succ', hX, hX]
  refine ⟨map (eval₂Hom (Int.castRingHom R) x.coeff) (mk p fun k ↦ y (p ^ k)), ?_⟩
  rw [← map_eval₂Hom_mk_X x, ← map_frobenius, ← map_pow, ← map_sub, ← h, map_mul, map_natCast,
    map_eval₂Hom_mk_X]

/-- The Witt vector Frobenius carries every Witt vector `x` into the ideal `(p, x)`, as does every
Frobenius lift (`TauCeti.DeltaRing.IsFrobeniusLift.mem_span_natCast_self`). -/
theorem frobenius_mem_span_natCast_self {R : Type*} [CommRing R] (x : WittVector p R) :
    frobenius x ∈ Ideal.span {(p : WittVector p R), x} :=
  (isFrobeniusLift_frobenius p R).mem_span_natCast_self x

end FrobeniusLift

section Teichmuller

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

open MvPolynomial in
/-- The Witt-vector Frobenius sends a Teichmüller representative `[r]` to its `p`-th power
`[r] ^ p = [r ^ p]`, for every commutative ring. -/
@[simp]
theorem frobenius_teichmuller (r : R) : frobenius (teichmuller p r) = teichmuller p r ^ p := by
  -- Ghost components identify the two sides for the universal element `X` of `ℤ[X]`.
  have h : frobenius (teichmuller p (X () : MvPolynomial Unit ℤ)) = teichmuller p (X ()) ^ p :=
    TauCeti.WittVector.ghostMap_injective
      (TauCeti.natCast_mem_nonZeroDivisors (Fact.out : p.Prime).ne_zero) <| funext fun n ↦ by
        simp only [ghostMap_apply, map_pow, ghostComponent_frobenius, ghostComponent_teichmuller,
          ← pow_mul, pow_succ]
  simpa only [map_frobenius, map_pow, map_teichmuller, coe_eval₂Hom, eval₂_X] using
    congrArg (map (eval₂Hom (Int.castRingHom R) fun _ ↦ r)) h

/-- The `k`-th iterate of `WittVector.frobenius` sends a Teichmüller
representative `[r]` to `[r] ^ p ^ k`. -/
@[simp]
theorem iterate_frobenius_teichmuller (r : R) (k : ℕ) :
    (frobenius (p := p) (R := R)^[k]) (teichmuller p r) = teichmuller p r ^ p ^ k := by
  simpa only [pow_one, mul_one] using
    TauCeti.iterate_map_pow_eq_pow_pow_mul frobenius (frobenius_teichmuller (p := p) r) k 1

end Teichmuller

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]

variable (p R) in
/-- In characteristic `p`, the `n`-th power of the Witt-vector Frobenius is `W(φₙ)` for the
`n`-th iterate `φₙ : x ↦ x ^ p ^ n` of the Frobenius of `R`. For `n = 1` this is
`WittVector.frobenius_eq_map_frobenius`. -/
theorem frobenius_pow_eq_map_iterateFrobenius (n : ℕ) :
    (frobenius : WittVector p R →+* WittVector p R) ^ n = map (iterateFrobenius R p n) := by
  ext x i
  rw [RingHom.coe_pow, iterate_frobenius_coeff, map_coeff, iterateFrobenius_def]

/-- In characteristic `p`, a Witt vector is fixed by the Witt-vector Frobenius if and only if each
of its coordinates is fixed by the `p`-power map. -/
theorem frobenius_eq_self_iff_forall_coeff (x : WittVector p R) :
    frobenius x = x ↔ ∀ n, x.coeff n ^ p = x.coeff n := by
  simp [frobenius_eq_map_frobenius, WittVector.ext_iff, map_coeff, frobenius_def]

/-- For a perfect ring of characteristic `p`, the inverse of the Witt-vector Frobenius sends a
Teichmüller representative `[r]` to the Teichmüller representative of the `p`-th root of `r`. -/
@[simp]
theorem frobeniusEquiv_symm_teichmuller [PerfectRing R p] (r : R) :
    (frobeniusEquiv p R).symm (teichmuller p r) =
      teichmuller p ((_root_.frobeniusEquiv R p).symm r) := by
  simp [frobeniusEquiv_symm_apply, map_teichmuller]

-- The next two lemmas are not `@[simp]`: simp first rewrites `(frobeniusEquiv p R).symm` to
-- `map (_root_.frobeniusEquiv R p).symm` by `WittVector.frobeniusEquiv_symm_apply`.

/-- For a perfect ring of characteristic `p`, the inverse of the Witt-vector Frobenius undoes
`WittVector.frobenius`. -/
theorem frobeniusEquiv_symm_frobenius [PerfectRing R p] (x : WittVector p R) :
    (frobeniusEquiv p R).symm (frobenius x) = x :=
  (frobeniusEquiv p R).symm_apply_apply x

/-- For a perfect ring of characteristic `p`, `WittVector.frobenius` undoes the inverse of the
Witt-vector Frobenius. -/
theorem frobenius_frobeniusEquiv_symm [PerfectRing R p] (x : WittVector p R) :
    frobenius ((frobeniusEquiv p R).symm x) = x :=
  (frobeniusEquiv p R).apply_symm_apply x

/-- The Frobenius automorphism of `𝕎 R` and its inverse, as a pair of inverse ring homomorphisms:
semilinear equivalences for either of them can be formed and inverted. -/
instance [PerfectRing R p] :
    RingHomInvPair (frobeniusEquiv p R : WittVector p R →+* WittVector p R)
      (frobeniusEquiv p R).symm :=
  .of_ringEquiv _

instance [PerfectRing R p] :
    RingHomInvPair ((frobeniusEquiv p R).symm : WittVector p R →+* WittVector p R)
      (frobeniusEquiv p R) :=
  .of_ringEquiv_symm _

/-- For a perfect ring of characteristic `p`, the Verschiebung is `p` times the inverse of the
Frobenius: `V x = φ⁻¹ x * p`. -/
theorem verschiebung_eq_frobeniusEquiv_symm_mul [PerfectRing R p] (x : WittVector p R) :
    verschiebung x = (frobeniusEquiv p R).symm x * p := by
  rw [← verschiebung_frobenius, frobenius_frobeniusEquiv_symm]

/-- For a perfect ring of characteristic `p`, the ideal `p 𝕎 R` is the image of the
Verschiebung. -/
theorem mem_span_p_iff_exists_verschiebung [PerfectRing R p] {x : WittVector p R} :
    x ∈ Ideal.span {(p : WittVector p R)} ↔ ∃ y, verschiebung y = x := by
  rw [Ideal.mem_span_singleton']
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨frobenius a, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨(frobeniusEquiv p R).symm y, ?_⟩⟩
  · rw [verschiebung_eq_frobeniusEquiv_symm_mul, frobeniusEquiv_symm_frobenius, ha]
  · rw [← hy, verschiebung_eq_frobeniusEquiv_symm_mul]

section AlgHom

/-- The Witt-vector Frobenius `WittVector p K →+* WittVector p K` promoted to an `R`-algebra
endomorphism when it fixes the image of `R`. -/
noncomputable def frobeniusAlgHom {p : ℕ} [Fact p.Prime] {R K : Type*} [CommRing R] [CommRing K]
    [Algebra R (_root_.WittVector p K)]
    (hφ : ∀ r : R, frobenius (algebraMap R (_root_.WittVector p K) r) =
      algebraMap R (_root_.WittVector p K) r) :
    _root_.WittVector p K →ₐ[R] _root_.WittVector p K where
  toRingHom := frobenius
  commutes' := hφ

/-- Applying `frobeniusAlgHom` agrees with Witt-vector Frobenius. -/
@[simp]
theorem frobeniusAlgHom_apply {p : ℕ} [Fact p.Prime] {R K : Type*} [CommRing R] [CommRing K]
    [Algebra R (_root_.WittVector p K)]
    (hφ : ∀ r : R, frobenius (algebraMap R (_root_.WittVector p K) r) =
      algebraMap R (_root_.WittVector p K) r) (x : _root_.WittVector p K) :
    frobeniusAlgHom hφ x = frobenius x := by
  rfl

end AlgHom

/-- If Frobenius on a characteristic-`p` ring `A` is surjective, then the Witt-vector Frobenius
`WittVector.frobenius : W(A) →+* W(A)` is surjective. -/
theorem frobenius_surjective (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [CharP A p]
    (hfrob : Function.Surjective (_root_.frobenius A p)) :
    Function.Surjective (frobenius : WittVector p A →+* WittVector p A) := by
  rw [frobenius_eq_map_frobenius]
  exact WittVector.map_surjective _ hfrob

/-- For a reduced ring `A` of characteristic `p`, the Witt-vector Frobenius
`WittVector.frobenius : W(A) →+* W(A)` is injective: it raises every Witt coordinate to its
`p`-th power. Perfection is not needed: over `𝔽_p[t]` it is injective but not surjective. -/
theorem frobenius_injective (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [CharP A p]
    [IsReduced A] : Function.Injective (frobenius : WittVector p A →+* WittVector p A) := by
  rw [frobenius_eq_map_frobenius]
  exact WittVector.map_injective _ (frobenius_inj A p)

/-- A ring `A` of characteristic `p` is reduced if and only if the Witt-vector Frobenius of `W(A)`
is injective. If `a ^ p = 0`, then `φ [a] = [a ^ p] = 0`. -/
theorem frobenius_injective_iff_isReduced (p : ℕ) [hp : Fact p.Prime] {A : Type*} [CommRing A]
    [CharP A p] :
    Function.Injective (frobenius : WittVector p A →+* WittVector p A) ↔ IsReduced A := by
  refine ⟨fun h ↦ (isReduced_iff_pow_one_lt p hp.out.one_lt).2 fun a ha ↦ ?_,
    fun _ ↦ frobenius_injective p⟩
  have h0 : teichmuller p a = 0 :=
    h (by rw [frobenius_teichmuller, ← map_pow, ha, teichmuller_zero, map_zero])
  simpa using congrArg (coeff · 0) h0

/-- Over a characteristic-`p` ring `A` with surjective Frobenius, a Witt vector `x : W(A)` has
zeroth coordinate `0` if and only if `p ∣ x`. -/
theorem coeff_zero_eq_zero_iff_p_dvd (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [CharP A p]
    (hfrob : Function.Surjective (_root_.frobenius A p)) (x : WittVector p A) :
    x.coeff 0 = 0 ↔ (p : WittVector p A) ∣ x := by
  refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · obtain ⟨y, hy⟩ := frobenius_surjective p hfrob (x.shift 1)
    refine ⟨y, ?_⟩
    rw [mul_comm (p : WittVector p A), ← verschiebung_frobenius, hy]
    simpa using eq_iterate_verschiebung (x := x) (n := 1) (by simp [hx])
  · subst hy
    rw [mul_comm (p : WittVector p A)]
    exact mul_charP_coeff_zero y

/-- Over a characteristic-`p` ring `A` with surjective Frobenius, the sequence
`W(A) --p--> W(A) → A`, with second map the zeroth Witt coordinate, is exact. -/
theorem exact_nsmul_constantCoeff (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [CharP A p]
    (hfrob : Function.Surjective (_root_.frobenius A p)) :
    Function.Exact (fun x : WittVector p A ↦ p • x) (constantCoeff : WittVector p A →+* A) :=
  fun x ↦ by
    simpa [dvd_iff_exists_eq_mul_right, eq_comm, nsmul_eq_mul] using
      coeff_zero_eq_zero_iff_p_dvd p hfrob x

/-- In characteristic `p` with surjective Frobenius, if the zeroth Witt coordinate of `w : 𝕎 A`
divides `s : A`, then `[s] ∈ (p, w)` in `𝕎 A`. -/
theorem teichmuller_mem_span_natCast_of_coeff_zero_dvd {p : ℕ} [Fact p.Prime] {A : Type*}
    [CommRing A] [CharP A p] (hfrob : Function.Surjective (_root_.frobenius A p))
    {w : WittVector p A} {s : A} (h : w.coeff 0 ∣ s) :
    teichmuller p s ∈ Ideal.span {(p : WittVector p A), w} := by
  obtain ⟨c, rfl⟩ := h
  have hzero : (teichmuller p (w.coeff 0 * c) - w * teichmuller p c).coeff 0 = 0 := by
    rw [← constantCoeff_apply]
    simp [map_sub, map_mul, constantCoeff_apply]
  obtain ⟨q, hq⟩ := (coeff_zero_eq_zero_iff_p_dvd p hfrob _).mp hzero
  refine Ideal.mem_span_pair.mpr ⟨q, teichmuller p c, ?_⟩
  linear_combination -hq

end WittVector

namespace TauCeti.WittVector

open _root_.WittVector

noncomputable section

variable (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k]

local notation "W" => _root_.WittVector p k

/-- Witt Frobenius on the quotient by `p^n`. This definition includes the zero quotient at
`n = 0` and requires no perfection assumption. -/
def frobeniusMod (n : ℕ) : W ⧸ Ideal.span {(p : W) ^ n} →+* W ⧸ Ideal.span {(p : W) ^ n} :=
  Ideal.quotientMap _ frobenius <| by
    rw [Ideal.span_singleton_le_iff_mem]
    simpa only [Ideal.mem_comap, map_pow, map_natCast] using
      (Ideal.mem_span_singleton_self ((p : W) ^ n))

/-- Frobenius modulo `p^n` is induced by the full Witt Frobenius. -/
@[simp]
theorem frobeniusMod_mk (n : ℕ) (x : W) :
    frobeniusMod p k n (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (frobenius x) :=
  Ideal.quotientMap_mk

variable {p k} [CharP k p] [PerfectRing k p]

/-- Over a perfect ring of characteristic `p`, two Witt vectors have the same class modulo
`p^n` exactly when their coefficients below `n` agree. -/
theorem mk_eq_mk_iff_forall_coeff_eq (n : ℕ) (x y : W) :
    Ideal.Quotient.mk (Ideal.span {(p : W) ^ n}) x = Ideal.Quotient.mk _ y ↔
      ∀ i < n, x.coeff i = y.coeff i := by
  rw [Ideal.Quotient.eq, mem_span_p_pow_iff_le_coeff_eq_zero,
    ← le_coeff_eq_iff_le_sub_coeff_eq_zero]

omit [PerfectRing k p] in
/-- Over a ring of characteristic `p`, the integer `p^n d` is the iterated Verschiebung
`V^n d = V^n (F^n d)` of `d`. -/
theorem intCast_pow_mul_eq_iterate_verschiebung (n : ℕ) (d : ℤ) :
    ((p ^ n * d : ℤ) : W) = verschiebung^[n] (d : W) := by
  rw [← Function.iterate_fixed (map_intCast (_root_.WittVector.frobenius : W →+* W) d) n,
    iterate_verschiebung_iterate_frobenius]
  push_cast
  ring

end

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
  [TopologicalSpace (WittVector p R)] {ϖ : R}

omit [CharP R p] in
/-- The Witt-vector Frobenius is continuous for the `I`-adic topology whenever `p ∈ I`: for every
`x ∈ I`, `φ x ∈ (p, x) ⊆ I`, so `φ` carries `I` into itself. -/
theorem continuous_frobenius {I : Ideal (WittVector p R)} (hI : IsAdic I)
    (hpI : (p : WittVector p R) ∈ I) :
    Continuous (frobenius : WittVector p R →+* WittVector p R) := by
  refine IsAdic.continuous_of_map_le hI hI (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_)
  exact Ideal.span_le.mpr (Set.pair_subset hpI hx) (frobenius_mem_span_natCast_self x)

/-- For a perfect ring of characteristic `p`, the inverse of the Witt-vector Frobenius is
continuous for the `(p, [ϖ])`-adic topology: it fixes `p` and sends `[ϖ]` to a `p`-th root
`[ϖ ^ (1 / p)]` of `[ϖ]`, so it carries the ideal `(p, [ϖ])` into its radical. -/
theorem continuous_frobeniusEquiv_symm [PerfectRing R p]
    (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ})) :
    Continuous (frobeniusEquiv p R).symm := by
  refine IsAdic.continuous_of_map_le_radical hI hI (f := (frobeniusEquiv p R).symm.toRingHom)
    (Submodule.fg_span (by simp)) ?_
  rw [Ideal.map_le_iff_le_comap, Ideal.span_le, Set.insert_subset_iff,
    Set.singleton_subset_iff]
  refine ⟨Ideal.le_radical ?_, Ideal.mem_radical_iff.mpr ⟨p, ?_⟩⟩
  · simpa using Ideal.subset_span (by simp)
  · -- the `p`-th power of `[ϖ ^ (1 / p)]` is `[ϖ ^ (1 / p) ^ p] = [ϖ]`
    have h : ((_root_.frobeniusEquiv R p).symm ϖ) ^ p = ϖ := by simp [← frobenius_def]
    simpa [← map_pow, h] using Ideal.subset_span (by simp)

end TauCeti.WittVector
