/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Expand
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.Algebra.MvPolynomial.Laurent.Basic
public import TauCeti.RingTheory.WittVector.Truncated.MonoidAlgebra

import Mathlib.RingTheory.WittVector.Identities

/-!
# Truncated Witt vectors of polynomial and Laurent polynomial rings

Let `S` be a commutative ring, `σ` a type of variables and `n` a length. With `Uᵢ = [Tᵢ]`, this file
proves the inclusions

`Wₙ(S[Tᵢ ^ pᵏ]) ⊆ Wₙ(S)[Uᵢ] ⊆ Wₙ(S[Tᵢ])` for `n ≤ k + 1`,

their analogue for Laurent polynomials, and the equality `Wₙ(S)[Uᵢ^(1/p^∞)] = Wₙ(S[Tᵢ^(1/p^∞)])`.
There is no hypothesis on `S`, which may have `p`-torsion, and `σ` may be infinite.

The second inclusion is the statement that the ring map `Wₙ(S)[Uᵢ] → Wₙ(S[Tᵢ])` with `Uᵢ ↦ [Tᵢ]` is
injective. The first is the statement that its range contains the Witt vectors whose coordinates
lie in the subring generated over `S` by the `Tᵢ ^ pᵏ`. Bhatt, Morrow and Scholze take `k = n`;
in fact `k = n - 1` is enough, and it is optimal: `Vⁿ[Tᵢ ^ d]`, at length `n + 1`, lies in the range
exactly when `pⁿ ∣ d`.

The three cases are those of the exponent monoids `σ →₀ ℕ`, `σ →₀ ℤ` and `σ →₀ N` with `p`
invertible in `N`, such as `N = ℕ[1/p]` and `N = ℤ[1/p]`, in the comparison of `Wₙ(S)[M]` with
`Wₙ(S[M])`.

## Main definitions

* `TruncatedWittVector.mvPolynomialHom`: the map `Wₙ(S)[Uᵢ] → Wₙ(S[Tᵢ])`.
* `TruncatedWittVector.finsuppMonoidAlgebraEquiv`: the isomorphism
  `Wₙ(S)[Uᵢ^(1/p^∞)] ≃ Wₙ(S[Tᵢ^(1/p^∞)])`, also for Laurent polynomials.

## Main results

* `TruncatedWittVector.mvPolynomialHom_injective`: the second inclusion.
* `TruncatedWittVector.mem_range_mvPolynomialHom_of_forall_coeff_mem_adjoin`: the first inclusion.
* `TruncatedWittVector.exists_injective_mvPolynomialHom_comp_eq_map_expand`: the first inclusion,
  as an injective ring map.
* `TruncatedWittVector.truncate_iterate_verschiebung_teichmuller_X_pow_mem_range_iff`: optimality
  of the exponent.
* `TruncatedWittVector.monoidAlgebraHom_laurentRing_injective`,
  `TruncatedWittVector.mem_range_monoidAlgebraHom_laurentRing_of_forall_coeff_mem_adjoin`: the
  inclusions for Laurent polynomials.

## References

* B. Bhatt, M. Morrow and P. Scholze, *Integral `p`-adic Hodge theory*, Publ. Math. IHÉS 128
  (2018), Lemma 9.8, https://arxiv.org/abs/1602.03148v3
-/

public section

noncomputable section

namespace TruncatedWittVector

variable (p : ℕ) [Fact p.Prime] (n : ℕ)
variable (S σ : Type*) [CommRing S]

/-! ### Polynomials -/

section Polynomial

open MvPolynomial

/-- The map `Wₙ(S)[Uᵢ] → Wₙ(S[Tᵢ])` which is the coefficient map on `Wₙ(S)` and sends `Uᵢ` to the
Teichmüller representative `[Tᵢ]`. -/
def mvPolynomialHom :
    MvPolynomial σ (TruncatedWittVector p n S) →+* TruncatedWittVector p n (MvPolynomial σ S) :=
  eval₂Hom (map n C) fun i ↦ teichmuller p n (X i)

variable {S σ}

/-- The map `Wₙ(S)[Uᵢ] → Wₙ(S[Tᵢ])` on constants. -/
@[simp]
theorem mvPolynomialHom_C (w : TruncatedWittVector p n S) :
    mvPolynomialHom p n S σ (C w) = map n C w :=
  eval₂Hom_C _ _ _

/-- The map `Wₙ(S)[Uᵢ] → Wₙ(S[Tᵢ])` sends `Uᵢ` to `[Tᵢ]`. -/
@[simp]
theorem mvPolynomialHom_X (i : σ) :
    mvPolynomialHom p n S σ (X i) = teichmuller p n (X i) :=
  eval₂Hom_X' _ _ _

/-- The polynomial comparison map is the one of the monoid algebra of `σ →₀ ℕ`. -/
theorem mvPolynomialHom_eq_monoidAlgebraHom :
    mvPolynomialHom p n S σ = monoidAlgebraHom p n S (σ →₀ ℕ) := by
  refine MvPolynomial.ringHom_ext (fun w ↦ ?_) fun i ↦ ?_
  · rw [mvPolynomialHom_C]
    refine Eq.trans ?_ (monoidAlgebraHom_single p n (0 : σ →₀ ℕ) w).symm
    rw [← AddMonoidAlgebra.one_def, map_one, mul_one]
    rfl
  · rw [mvPolynomialHom_X]
    refine Eq.trans ?_ (monoidAlgebraHom_single p n (Finsupp.single i 1) 1).symm
    rw [map_one, one_mul]
    rfl

/-- The map `Wₙ(S)[Uᵢ] → Wₙ(S[Tᵢ])`, `Uᵢ ↦ [Tᵢ]`, is injective, for every commutative ring `S`. -/
theorem mvPolynomialHom_injective : Function.Injective (mvPolynomialHom p n S σ) := by
  rw [mvPolynomialHom_eq_monoidAlgebraHom]
  exact monoidAlgebraHom_injective p n (nsmul_right_injective (NeZero.ne p))

variable {p n}

private theorem expand_eq_mapDomainRingHom (d : ℕ) :
    (expand d : MvPolynomial σ S →ₐ[S] MvPolynomial σ S).toRingHom =
      AddMonoidAlgebra.mapDomainRingHom S (nsmulAddMonoidHom (α := σ →₀ ℕ) d) := by
  refine MvPolynomial.ringHom_ext (fun w ↦ ?_) fun i ↦ ?_
  · exact (expand_C d w).trans (by simp [C_apply, monomial])
  · exact (expand_X d i).trans (by simp [X, monomial, AddMonoidAlgebra.single_pow])

/-- The inclusion `Wₙ(S[Tᵢ ^ pᵏ]) ⊆ Wₙ(S)[Uᵢ]` for `n ≤ k + 1`: a Witt vector whose coordinates are
all polynomials in the `Tᵢ ^ pᵏ` is a polynomial in the `[Tᵢ]` with coefficients in `Wₙ(S)`. -/
theorem mem_range_mvPolynomialHom_of_forall_coeff_mem_adjoin {k : ℕ} (hk : n ≤ k + 1)
    {x : TruncatedWittVector p n (MvPolynomial σ S)}
    (hx : ∀ j, x.coeff j ∈
      Algebra.adjoin S (Set.range fun i : σ ↦ (X i : MvPolynomial σ S) ^ p ^ k)) :
    x ∈ (mvPolynomialHom p n S σ).range := by
  rw [mvPolynomialHom_eq_monoidAlgebraHom]
  refine mem_range_monoidAlgebraHom_of_forall_coeff_mem_range hk fun j ↦ ?_
  rw [← expand_eq_mapDomainRingHom]
  have h := hx j
  rw [Algebra.adjoin_range_eq_range_aeval] at h
  exact h

/-- The inclusion `Wₙ(S[Tᵢ ^ pᵏ]) ⊆ Wₙ(S)[Uᵢ]` for `n ≤ k + 1`, as an injective ring map
`g : Wₙ(S[Tᵢ]) → Wₙ(S)[Uᵢ]`. Its composite with `Wₙ(S)[Uᵢ] → Wₙ(S[Tᵢ])` is induced by
`Tᵢ ↦ Tᵢ ^ pᵏ`. -/
theorem exists_injective_mvPolynomialHom_comp_eq_map_expand {k : ℕ} (hk : n ≤ k + 1) :
    ∃ g : TruncatedWittVector p n (MvPolynomial σ S) →+*
        MvPolynomial σ (TruncatedWittVector p n S),
      Function.Injective g ∧
        (mvPolynomialHom p n S σ).comp g = map n (expand (p ^ k)).toRingHom := by
  have hp : Function.Injective fun m : σ →₀ ℕ ↦ p • m := nsmul_right_injective (NeZero.ne p)
  refine ⟨monoidAlgebraNsmulLift hp hk, monoidAlgebraNsmulLift_injective hp hk, ?_⟩
  ext1 x
  rw [mvPolynomialHom_eq_monoidAlgebraHom, expand_eq_mapDomainRingHom]
  exact monoidAlgebraHom_monoidAlgebraNsmulLift hp hk x

/-- The exponent `n` in `Wₙ₊₁(S[Tᵢ ^ pⁿ]) ⊆ Wₙ₊₁(S)[Uᵢ]` is optimal: over a nontrivial ring, the
element `Vⁿ[Tᵢ ^ d]` of `Wₙ₊₁(S[Tᵢ])` lies in `Wₙ₊₁(S)[Uᵢ]` if and only if `pⁿ ∣ d`. -/
theorem truncate_iterate_verschiebung_teichmuller_X_pow_mem_range_iff [Nontrivial S] (i : σ)
    (d : ℕ) :
    WittVector.truncate (n + 1) (WittVector.verschiebung^[n]
      (WittVector.teichmuller p (X i ^ d : MvPolynomial σ S))) ∈
        (mvPolynomialHom p (n + 1) S σ).range ↔ p ^ n ∣ d := by
  classical
  set z := WittVector.truncate (n + 1) (WittVector.verschiebung^[n]
    (WittVector.teichmuller p (X i ^ d : MvPolynomial σ S))) with hz
  have hlt (j : Fin (n + 1)) (hj : j.val < n) : z.coeff j = 0 := by
    rw [hz, WittVector.coeff_truncate, WittVector.iterate_verschiebung_coeff_eq_zero _ hj]
  have hlast : z.coeff (Fin.last n) = X i ^ d := by
    have h := WittVector.iterate_verschiebung_coeff
      (WittVector.teichmuller p (X i ^ d : MvPolynomial σ S)) n 0
    rw [zero_add, WittVector.teichmuller_coeff_zero] at h
    rw [hz, WittVector.coeff_truncate, Fin.val_last, h]
  constructor
  · rw [mvPolynomialHom_eq_monoidAlgebraHom]
    rintro ⟨x, hx⟩
    have h := coeff_monoidAlgebraHom (x := x) (Fin.last n) fun m j hj ↦
      coeff_coeff_eq_zero_of_coeff_monoidAlgebraHom_eq_zero
        (nsmul_right_injective (NeZero.ne p)) (i := n) (fun j hj ↦ hx ▸ hlt j hj) m j hj
    rw [hx, hlast, X_pow_eq_monomial] at h
    by_contra hd
    have hne (m : σ →₀ ℕ) : p ^ n • m ≠ Finsupp.single i d := fun hm ↦
      hd ⟨m i, by simpa using (DFunLike.congr_fun hm i).symm⟩
    have h' := congrArg
      (fun y : MvPolynomial σ S ↦ AddMonoidAlgebra.coeff y (Finsupp.single i d)) h
    simp [AddMonoidAlgebra.coeff_sum, monomial, hne] at h'
  · rintro ⟨e, rfl⟩
    refine mem_range_mvPolynomialHom_of_forall_coeff_mem_adjoin (k := n) le_rfl fun j ↦ ?_
    obtain hj | hj := (Nat.lt_succ_iff.mp j.isLt).lt_or_eq
    · rw [hlt j hj]
      exact zero_mem _
    · rw [show j = Fin.last n from Fin.ext hj, hlast, pow_mul]
      exact pow_mem (Algebra.subset_adjoin (Set.mem_range_self i)) e

end Polynomial

/-! ### Laurent polynomials -/

section Laurent

open AddMonoidAlgebra TauCeti

variable {S σ}

/-- The comparison map `Wₙ(S)[Uᵢ^{±1}] → Wₙ(S[Tᵢ^{±1}])` of Laurent polynomial rings sends `Uᵢ` to
`[Tᵢ]`. -/
@[simp]
theorem monoidAlgebraHom_laurentRing_X (i : σ) :
    monoidAlgebraHom p n S (σ →₀ ℤ) (LaurentRing.X i) = teichmuller p n (LaurentRing.X i) := by
  simp [LaurentRing.X_def]

variable (S σ) in
/-- The map `Wₙ(S)[Uᵢ^{±1}] → Wₙ(S[Tᵢ^{±1}])`, `Uᵢ ↦ [Tᵢ]`, is injective, for every commutative
ring `S`. -/
theorem monoidAlgebraHom_laurentRing_injective :
    Function.Injective (monoidAlgebraHom p n S (σ →₀ ℤ)) :=
  monoidAlgebraHom_injective p n (nsmul_right_injective (NeZero.ne p))

variable {p n}

/-- The inclusion `Wₙ(S[Tᵢ^{±pᵏ}]) ⊆ Wₙ(S)[Uᵢ^{±1}]` for `n ≤ k + 1`: a Witt vector whose
coordinates are all Laurent polynomials in the `Tᵢ ^ pᵏ` is a Laurent polynomial in the `[Tᵢ]`
with coefficients in `Wₙ(S)`. -/
theorem mem_range_monoidAlgebraHom_laurentRing_of_forall_coeff_mem_adjoin {k : ℕ}
    (hk : n ≤ k + 1) {x : TruncatedWittVector p n (LaurentRing S σ)}
    (hx : ∀ j, x.coeff j ∈ Algebra.adjoin S
      (Set.range fun iε : σ × ℤˣ ↦
        ((LaurentRing.unitX iε.1 ^ (iε.2 * p ^ k : ℤ) : (LaurentRing S σ)ˣ) : LaurentRing S σ))) :
    x ∈ (monoidAlgebraHom p n S (σ →₀ ℤ)).range := by
  refine mem_range_monoidAlgebraHom_of_forall_coeff_mem_range hk fun j ↦ ?_
  have hle : Algebra.adjoin S (Set.range fun iε : σ × ℤˣ ↦
      ((LaurentRing.unitX iε.1 ^ (iε.2 * p ^ k : ℤ) : (LaurentRing S σ)ˣ) : LaurentRing S σ)) ≤
      (mapDomainAlgHom S S (nsmulAddMonoidHom (α := σ →₀ ℤ) (p ^ k))).range := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨⟨i, ε⟩, rfl⟩
    refine ⟨single (Finsupp.single i (ε : ℤ)) 1, ?_⟩
    simp [mul_comm]
  exact hle (hx j)

end Laurent

/-! ### All `p`-power roots of the variables -/

section Roots

variable (N : Type*) [Semiring N]

omit [Fact p.Prime] in
/-- If `p` is invertible in `N`, then multiplication by `p` is bijective on `σ →₀ N`. -/
private theorem bijective_nsmul_finsupp (hN : IsUnit (p : N)) :
    Function.Bijective fun m : σ →₀ N ↦ p • m := by
  simpa only [Nat.cast_smul_eq_nsmul] using hN.smul_bijective (β := σ →₀ N)

/-- For a semiring `N` in which `p` is invertible, the monoid algebras with exponents in `σ →₀ N`
satisfy `Wₙ(S)[σ →₀ N] ≃ Wₙ(S[σ →₀ N])`. For `N = Localization.Away (p : ℕ)`, the semiring
`ℕ[1/p]`, this is the isomorphism `Wₙ(S)[Uᵢ^(1/p^∞)] ≃ Wₙ(S[Tᵢ^(1/p^∞)])`, and for
`N = Localization.Away (p : ℤ)` it is the version for Laurent polynomials. -/
def finsuppMonoidAlgebraEquiv (hN : IsUnit (p : N)) :
    AddMonoidAlgebra (TruncatedWittVector p n S) (σ →₀ N) ≃+*
      TruncatedWittVector p n (AddMonoidAlgebra S (σ →₀ N)) :=
  monoidAlgebraEquiv p n S (bijective_nsmul_finsupp p σ N hN)

variable {σ N}

/-- The isomorphism `Wₙ(S)[σ →₀ N] ≃ Wₙ(S[σ →₀ N])` sends each monomial `U^q` to `[T^q]`. -/
@[simp]
theorem finsuppMonoidAlgebraEquiv_single_one (hN : IsUnit (p : N)) (q : σ →₀ N) :
    finsuppMonoidAlgebraEquiv p n S σ N hN (.single q 1) = teichmuller p n (.single q 1) := by
  simp [finsuppMonoidAlgebraEquiv]

end Roots

end TruncatedWittVector
