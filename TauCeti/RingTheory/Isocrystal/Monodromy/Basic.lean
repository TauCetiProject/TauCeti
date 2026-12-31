/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.RingTheory.WittVector.Isocrystal
import TauCeti.LinearAlgebra.Charpoly.Projective
import TauCeti.LinearAlgebra.End.Basic
import TauCeti.RingTheory.Algebraic.Basic
import TauCeti.RingTheory.WittVector.FractionRing

/-!
# Nilpotence of monodromy

Let `R` be a commutative ring with an automorphism `σ`, and let `V` be a finite free `R`-module
with a bijective `σ`-semilinear Frobenius `φ`. A *monodromy operator* is an `R`-linear
endomorphism `N` of `V` satisfying the Frobenius–monodromy relation `N φ = c φ N` for a fixed
scalar `c`. For `(φ, N)`-modules over the fraction field `K₀ = W(k)[1/p]` of the Witt vectors of a
perfect field `k`, such as the Hyodo–Kato cohomology of a semistable degeneration, `σ` is the
Witt vector Frobenius and `c = p`.

If `σ` preserves a valuation `v` with `v c ≠ 1`, the relation forces `N ^ dim V = 0`. The
general statements only ask that the equation `σ(a) c ^ k = a` with `k ≥ 1` have no solution
`a ≠ 0`; over `K₀` with `c = p` this holds without choosing a valuation. The coefficients of the
reversed characteristic polynomial of `N` satisfy this equation, because `φ` conjugates `N` to a
scalar multiple of itself.

Neither the bijectivity of `φ` nor the finiteness of `V` can be dropped: for `φ = 0` every `N`
satisfies the relation, and on the `ℚ_p`-vector space with basis `(e_i)_(i ∈ ℤ)` the shift
`φ (e_i) = e_(i+1)` and `N (e_i) = p ^ i e_(i-1)` satisfy `N φ = p φ N`, while `N` is not
nilpotent.

## Main results

* `TauCeti.charpoly_eq_X_pow_finrank_of_frobenius_monodromy`,
  `TauCeti.pow_finrank_eq_zero_of_frobenius_monodromy`: if `N φ = c φ N` and `σ(a) c ^ k = a`
  with `k ≥ 1` forces `a = 0`, then `N.charpoly = X ^ dim V` and `N ^ dim V = 0`.
* `TauCeti.pow_finrank_eq_zero_of_frobenius_monodromy_of_valuation`: the same conclusion over a
  field when `σ` preserves a valuation `v` with `v c ≠ 1`.
* `TauCeti.pow_finrank_eq_zero_of_frobenius_monodromy_of_isAlgebraic`: the same conclusion over a
  domain `L` algebraic over `E` when `σ` is an `E`-automorphism and `c ∈ E` is not a root of unity.
* `TauCeti.pow_finrank_eq_zero_of_isocrystal_monodromy`: on a finite-dimensional isocrystal over
  the fraction field `K(p, k)` of `W(k)` in the sense of Mathlib's `WittVector.Isocrystal`, every
  linear `N` with `N Φ = p Φ N` satisfies `N ^ dim V = 0`. The input over `K(p, k)` is
  `WittVector.FractionRing.eq_zero_of_frobenius_mul_p_pow_eq`.

## References

* O. Hyodo and K. Kato, *Semi-stable reduction and crystalline cohomology with logarithmic poles*,
  Astérisque 223 (1994), 221–268, §3.2 and §3.4.
-/

public section

open Module Module.End Polynomial

namespace TauCeti

section General

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Module.Free R V]
  [Module.Finite R V] {σ σ' : R →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  {φ : V ≃ₛₗ[σ] V} {N : Module.End R V} {c : R}

/-- Under the Frobenius–monodromy relation `N φ = c φ N`, the coefficient `a_k` of `X ^ k` in the
reversed characteristic polynomial of `N` satisfies `σ(a_k) c ^ k = a_k`. -/
private theorem map_coeff_reverse_charpoly_mul_pow (hN : ∀ x, N (φ x) = c • φ (N x)) (k : ℕ) :
    σ (N.charpoly.reverse.coeff k) * c ^ k = N.charpoly.reverse.coeff k := by
  -- `φ` conjugates `σ⁻¹(c) • N` to `N`.
  have hsemi (x : V) : N (φ x) = φ ((σ' c • N) x) := by
    rw [LinearMap.smul_apply, map_smulₛₗ, RingHomInvPair.comp_apply_eq₂, hN]
  have h := congr(($(LinearMap.projectiveCharpolyRev_eq_map_of_comp_eq φ hsemi)).coeff k)
  rw [coeff_map, LinearMap.coeff_projectiveCharpolyRev_smul, map_mul, map_pow,
    RingHomInvPair.comp_apply_eq₂, LinearMap.projectiveCharpolyRev_eq_reverse_charpoly] at h
  exact (mul_comm _ _).trans h.symm

/-- **Nilpotence of monodromy**, characteristic polynomial form. Let `φ` be a `σ`-semilinear
automorphism of a finite free module `V` and `N` an endomorphism with `N φ = c φ N`. If the only
solution of `σ(a) c ^ k = a` with `k ≥ 1` is `a = 0`, then the characteristic polynomial of `N`
is `X ^ dim V`. -/
theorem charpoly_eq_X_pow_finrank_of_frobenius_monodromy (hN : ∀ x, N (φ x) = c • φ (N x))
    (hc : ∀ a : R, ∀ k : ℕ, k ≠ 0 → σ a * c ^ k = a → a = 0) :
    N.charpoly = X ^ finrank R V := by
  nontriviality R
  have hrev (k : ℕ) (hk : k ≠ 0) : N.charpoly.reverse.coeff k = 0 :=
    hc _ k hk (map_coeff_reverse_charpoly_mul_pow hN k)
  ext j
  rw [coeff_X_pow]
  rcases lt_trichotomy j (finrank R V) with hj | rfl | hj
  · -- Below the degree, the coefficient of `X ^ j` is that of `X ^ (dim V - j)` in the reversal.
    rw [ite_eq_right hj.ne, ← hrev (finrank R V - j) (by omega), coeff_reverse,
      LinearMap.charpoly_natDegree, revAt_le (by omega), Nat.sub_sub_self hj.le]
  · rw [ite_eq_left rfl, ← LinearMap.charpoly_natDegree]
    exact (LinearMap.charpoly_monic N).coeff_natDegree
  · rw [ite_eq_right hj.ne', coeff_eq_zero_of_natDegree_lt (by rwa [LinearMap.charpoly_natDegree])]

/-- **Nilpotence of monodromy**. Let `φ` be a `σ`-semilinear automorphism of a finite free
module `V` and `N` an endomorphism with `N φ = c φ N`. If the only solution of `σ(a) c ^ k = a`
with `k ≥ 1` is `a = 0`, then `N ^ dim V = 0`. -/
theorem pow_finrank_eq_zero_of_frobenius_monodromy (hN : ∀ x, N (φ x) = c • φ (N x))
    (hc : ∀ a : R, ∀ k : ℕ, k ≠ 0 → σ a * c ^ k = a → a = 0) :
    N ^ finrank R V = 0 := by
  simpa [charpoly_eq_X_pow_finrank_of_frobenius_monodromy hN hc] using N.aeval_self_charpoly

end General

section Valuation

variable {L V Γ₀ : Type*} [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V]
  [LinearOrderedCommGroupWithZero Γ₀] {σ σ' : L →+* L} [RingHomInvPair σ σ']
  [RingHomInvPair σ' σ] {φ : V ≃ₛₗ[σ] V} {N : Module.End L V} {c : L}

/-- **Nilpotence of monodromy** over a valued field. Let `σ` be an automorphism of a field `L`
preserving a valuation `v`, let `φ` be a `σ`-semilinear automorphism of a finite-dimensional
`L`-vector space `V`, and let `N` be an endomorphism with `N φ = c φ N`, where `v c ≠ 1`. Then
`N ^ dim V = 0`. -/
theorem pow_finrank_eq_zero_of_frobenius_monodromy_of_valuation {v : Valuation L Γ₀}
    (hv : ∀ x, v (σ x) = v x) (hvc : v c ≠ 1) (hN : ∀ x, N (φ x) = c • φ (N x)) :
    N ^ finrank L V = 0 :=
  pow_finrank_eq_zero_of_frobenius_monodromy hN fun a k hk ha ↦ by
    by_contra ha0
    have hva := congrArg v ha
    rw [map_mul, map_pow, hv] at hva
    have hpow : v c ^ k = 1 :=
      mul_left_cancel₀ ((map_ne_zero v).2 ha0) (hva.trans (mul_one _).symm)
    exact hvc (pow_eq_one_iff.1 hpow |>.resolve_right hk)

end Valuation

section Algebraic

variable {E L V : Type*} [CommRing E] [CommRing L] [IsDomain L] [Algebra E L]
  [FaithfulSMul E L] [Algebra.IsAlgebraic E L] [AddCommGroup V] [Module L V] [Module.Free L V]
  [Module.Finite L V]
  {σ : L ≃ₐ[E] L} {σ' : L →+* L} [RingHomInvPair (σ : L →+* L) σ']
  [RingHomInvPair σ' (σ : L →+* L)] {φ : V ≃ₛₗ[(σ : L →+* L)] V} {N : Module.End L V} {e : E}

/-- **Nilpotence of monodromy** over an algebraic extension. Let `L` be a domain algebraic over a
subring `E`, let `φ` be an automorphism of a finite free `L`-module `V`, semilinear over an
`E`-automorphism of `L`, and let `N` be an endomorphism with `N φ = e φ N`, where `e ∈ E` is not a
root of unity. Then `N ^ dim V = 0`. This applies to the maximal unramified extension of `ℚ_p`, with
`e = p`. -/
theorem pow_finrank_eq_zero_of_frobenius_monodromy_of_isAlgebraic (he : ¬IsOfFinOrder e)
    (hN : ∀ x, N (φ x) = algebraMap E L e • φ (N x)) : N ^ finrank L V = 0 :=
  pow_finrank_eq_zero_of_frobenius_monodromy hN fun a k hk ha ↦ by
    by_contra ha0
    -- `σ⁻¹ a = e ^ k a`, and `a` is fixed by some power `σ⁻¹ ^ n`, so `e ^ (k n) a = a`.
    obtain ⟨n, hn, hfix⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := E) a)
      |>.exists_pow_apply_eq_self_of_algEquiv σ.symm
    have hsymm : σ.symm.toLinearMap a = e ^ k • a := by
      rw [AlgEquiv.toLinearMap_apply, AlgEquiv.symm_apply_eq, map_smul, Algebra.smul_def, map_pow,
        mul_comm]
      exact ha.symm
    have h := pow_apply_of_eq_smul hsymm n
    rw [← AlgEquiv.pow_toLinearMap, AlgEquiv.toLinearMap_apply, hfix, ← pow_mul,
      Algebra.smul_def] at h
    refine he (isOfFinOrder_iff_pow_eq_one.2 ⟨k * n, by positivity, ?_⟩)
    exact FaithfulSMul.algebraMap_injective E L <| by
      rw [map_one, mul_right_cancel₀ ha0 (h.symm.trans (one_mul a).symm)]

end Algebraic

section Witt

open _root_.WittVector
open scoped Isocrystal

variable (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [IsDomain k] [CharP k p]
  [PerfectRing k p]

/-- **Nilpotence of Hyodo–Kato monodromy**. On a finite-dimensional isocrystal `V` over the
fraction field `K(p, k)` of the Witt vectors `W(k)` of a perfect domain `k` of characteristic `p`,
every linear endomorphism `N` satisfying `N Φ = p Φ N` with the Frobenius `Φ` of `V` has
`N ^ dim V = 0`. -/
theorem pow_finrank_eq_zero_of_isocrystal_monodromy {V : Type*} [AddCommGroup V]
    [Isocrystal p k V] [FiniteDimensional K(p, k) V] {N : V →ₗ[K(p, k)] V}
    (hN : ∀ x, N (Φ(p, k) x) = (p : K(p, k)) • Φ(p, k) (N x)) :
    N ^ finrank K(p, k) V = 0 :=
  pow_finrank_eq_zero_of_frobenius_monodromy hN fun _ _ hn ha ↦
    FractionRing.eq_zero_of_frobenius_mul_p_pow_eq p k hn ha

end Witt

end TauCeti
