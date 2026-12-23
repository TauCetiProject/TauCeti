/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Map
public import TauCeti.RingTheory.Polynomial.FamilyLimit.MixedAdic
import TauCeti.Algebra.Polynomial.Map.Basic
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Polynomial.Cyclotomic.Comaximal

/-!
# Cyclotomic completions over a complete ring as adic completions

Let `R` be complete for an ideal `J`, let `S` be a set of orders and let `n ∈ S`. Suppose that
modulo `J` every `Φ_m` with `m ∈ S` divides a power of `Φ_n`. Then the cyclotomic completion
`R[q]^S` is the completion of `R[q]` for the ideal `(Φ_n, J)`
(`TauCeti.CycloCompletion.mixedAdicEquiv`). In particular `R[q]^S` depends only on `n` and `J`: the
restriction to any smaller set of orders containing `n` is an isomorphism
(`TauCeti.CycloCompletion.restrict_bijective_of_forall_dvd_pow`).

The main example is a `p`-chain `S = {n p ^ k | k ≥ 0}`, for a prime `p ∈ J`. There
`Φ_{n p ^ k}` is a power of `Φ_n` modulo `p`, so `R[q]^S` is the `(Φ_n, J)`-adic completion
(`TauCeti.CycloCompletion.mulPrimePowMixedAdicEquiv`). This holds for every `n`, also if `p`
divides `n`. Over `ℤ_p` with `J = (p)`, it is the `(p, Φ_n)`-adic completion of `ℤ_p[q]`.

The two topologies on `R[q]` differ. For `R = ℤ_p` and `n = 1` the scalar `p` lies in
`(p, q - 1)`, but no power of `p` is divisible by `q - 1`. The two completions agree since the
quotients of `ℤ_p[q]` by products of cyclotomic polynomials are already `p`-adically complete.

## Main definitions

* `TauCeti.CycloCompletion.mixedAdicEquiv`: the isomorphism of `R[q]^S` with the `(Φ_n, J)`-adic
  completion of `R[q]`.
* `TauCeti.CycloCompletion.mulPrimePowMixedAdicEquiv`: the case of a `p`-chain.

## Main results

* `TauCeti.CycloCompletion.evalₐ_mixedAdicEquiv_of_proj_eq_mk`: the coordinates of the isomorphism.
* `TauCeti.CycloCompletion.mixedAdicEquiv_restrict`: compatibility with restriction of orders.
* `TauCeti.CycloCompletion.restrict_bijective_of_forall_dvd_pow`: the restriction between two sets
  of orders as above is bijective.
* `TauCeti.CycloCompletion.mulPrimePowMixedAdicEquiv_eq_mixedAdicEquiv`: the isomorphism for a
  `p`-chain is a case of `mixedAdicEquiv`.
* `TauCeti.CycloCompletion.evalₐ_mulPrimePowMixedAdicEquiv_of_proj_eq_mk`,
  `TauCeti.CycloCompletion.mulPrimePowMixedAdicEquiv_fromPoly`,
  `TauCeti.CycloCompletion.mulPrimePowMixedAdicEquiv_symm_of`: the coordinates of the isomorphism
  for a `p`-chain, and its values and those of its inverse on polynomials.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2, (14), p. 7.
* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Lemma 2.12, p. 18.
-/

public section

open Polynomial Ideal

namespace TauCeti.CycloCompletion

open PolyFamilyLimit

variable {R : Type*} [CommRing R] {S T : Set ℕ} {n : ℕ} {J : Ideal R}

/-- If modulo `J` every `Φ_m` with `m ∈ S` divides a power of `Φ_n`, every index of `R[q]^S`
generates together with `J` an ideal containing a power of `(Φ_n, J)`. -/
private theorem exists_pow_le_span_sup
    (hS : ∀ m ∈ S, ∃ k, cyclotomic m (R ⧸ J) ∣ cyclotomic n (R ⧸ J) ^ k) (f : cycloIndex R S) :
    ∃ k : ℕ, (span {cyclotomic n R} ⊔ J.map C) ^ k ≤ span {(f : R[X])} ⊔ J.map C := by
  obtain ⟨k, hk⟩ := exists_dvd_pow_of_forall_cyclotomic_dvd_pow (fun m hm _ ↦ hS m hm)
    (map_mem_cycloIndex (Ideal.Quotient.mk J) f.property)
  rw [← map_cyclotomic n (Ideal.Quotient.mk J), ← Polynomial.map_pow,
    map_dvd_map_iff_mem_span_sup Ideal.Quotient.mk_surjective, mk_ker] at hk
  refine ⟨k, ?_⟩
  rw [sup_comm]
  refine (Ideal.sup_pow_le_sup_pow_right _ _ k).trans (sup_le le_sup_right ?_)
  rwa [span_singleton_pow, span_singleton_le_iff_mem]

private theorem cyclotomic_pow_mem_pow (n N : ℕ) :
    cyclotomic n R ^ N ∈ (span {cyclotomic n R} ⊔ J.map C) ^ N :=
  Ideal.pow_mem_pow (mem_sup_left (mem_span_singleton_self _)) N

variable [IsAdicComplete J R]

section MixedAdic

variable (hn : n ∈ S) (hS : ∀ m ∈ S, ∃ k, cyclotomic m (R ⧸ J) ∣ cyclotomic n (R ⧸ J) ^ k)

/-- **Cyclotomic completions over a complete ring.** Let `R` be `J`-adically complete and `n ∈ S`.
If modulo `J` every `Φ_m` with `m ∈ S` divides a power of `Φ_n`, then `R[q]^S` is the
`(Φ_n, J)`-adic completion of `R[q]`. -/
noncomputable def mixedAdicEquiv :
    CycloCompletion R S ≃ₐ[R] AdicCompletion (span {cyclotomic n R} ⊔ J.map C) R[X] :=
  PolyFamilyLimit.mixedAdicEquiv cycloIndex.directed_dvd cycloIndex.monic le_sup_right
    (exists_pow_le_span_sup hS)
    fun N ↦ ⟨⟨_, cyclotomic_pow_mem_cycloIndex hn N⟩, cyclotomic_pow_mem_pow n N⟩

/-- The coordinate equation: for an index `f` in the `N`-th power of `(Φ_n, J)`, a polynomial
representing `x` modulo `f` represents the image of `x` modulo that power. -/
theorem evalₐ_mixedAdicEquiv_of_proj_eq_mk {f : cycloIndex R S} {N : ℕ}
    (hf : (f : R[X]) ∈ (span {cyclotomic n R} ⊔ J.map C) ^ N) {x : CycloCompletion R S} {p : R[X]}
    (hp : proj f x = AdjoinRoot.mk (f : R[X]) p) :
    AdicCompletion.evalₐ _ N (mixedAdicEquiv hn hS x) = Ideal.Quotient.mk _ p :=
  PolyFamilyLimit.evalₐ_mixedAdicEquiv_of_proj_eq_mk _ _ _ _ _ hf hp

/-- The isomorphism extends the identity of `R[q]`. -/
@[simp]
theorem mixedAdicEquiv_fromPoly (p : R[X]) :
    mixedAdicEquiv hn hS (fromPoly R S p) = AdicCompletion.of _ R[X] p :=
  PolyFamilyLimit.mixedAdicEquiv_fromPoly _ _ _ _ _ p

/-- The inverse isomorphism extends the identity of `R[q]`. -/
@[simp]
theorem mixedAdicEquiv_symm_of (p : R[X]) :
    (mixedAdicEquiv hn hS).symm (AdicCompletion.of _ R[X] p) = fromPoly R S p :=
  PolyFamilyLimit.mixedAdicEquiv_symm_of _ _ _ _ _ p

/-- The isomorphisms for two sets of orders `T ⊆ S` containing `n` are compatible with
restriction. -/
@[simp]
theorem mixedAdicEquiv_restrict (hTS : T ⊆ S) (hnT : n ∈ T) (x : CycloCompletion R S) :
    mixedAdicEquiv hnT (fun m hm ↦ hS m (hTS hm)) (restrict R hTS x) =
      mixedAdicEquiv (hTS hnT) hS x := by
  refine AdicCompletion.ext_evalₐ fun N ↦ ?_
  have hN := cyclotomic_pow_mem_cycloIndex (R := R) hnT N
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (proj ⟨_, cycloIndex_mono hTS hN⟩ x)
  rw [evalₐ_mixedAdicEquiv_of_proj_eq_mk _ _ (cyclotomic_pow_mem_pow n N) hp.symm,
    evalₐ_mixedAdicEquiv_of_proj_eq_mk (f := ⟨_, hN⟩) _ _ (cyclotomic_pow_mem_pow n N)
      ((proj_mk_restrict hTS hN x).trans hp.symm)]

include hS in
/-- Let `n ∈ T ⊆ S`, over a `J`-adically complete ring `R`. If modulo `J` every `Φ_m` with `m ∈ S`
divides a power of `Φ_n`, the restriction `R[q]^S → R[q]^T` is bijective. -/
theorem restrict_bijective_of_forall_dvd_pow (hTS : T ⊆ S) (hnT : n ∈ T) :
    Function.Bijective (restrict R hTS) := by
  rw [← (mixedAdicEquiv hnT fun m hm ↦ hS m (hTS hm)).bijective.of_comp_iff']
  convert (mixedAdicEquiv (hTS hnT) hS).bijective using 1
  exact funext (mixedAdicEquiv_restrict hS hTS hnT)

end MixedAdic

section MulPrimePow

variable {p : ℕ}

/-- **The completion along a `p`-chain.** Let `R` be `J`-adically complete and let `p ∈ J` be prime.
The cyclotomic completion of `R[q]` at the orders `n p ^ k`, `k ≥ 0`, is the `(Φ_n, J)`-adic
completion. For `R = ℤ_p` and `J = (p)` it is the `(p, Φ_n)`-adic completion of `ℤ_p[q]`. -/
noncomputable def mulPrimePowMixedAdicEquiv (n : ℕ) (hp : p.Prime) (hpJ : (p : R) ∈ J) :
    CycloCompletion R (Set.range fun k ↦ n * p ^ k) ≃ₐ[R]
      AdicCompletion (span {cyclotomic n R} ⊔ J.map C) R[X] :=
  mixedAdicEquiv ⟨0, by simp⟩ (exists_cyclotomic_dvd_pow_of_mem_range_mul_prime_pow n hp hpJ)

variable (hp : p.Prime) (hpJ : (p : R) ∈ J)

/-- The isomorphism along a `p`-chain is a case of `mixedAdicEquiv`. -/
theorem mulPrimePowMixedAdicEquiv_eq_mixedAdicEquiv (hn : n ∈ Set.range fun k ↦ n * p ^ k)
    (hS : ∀ m ∈ Set.range fun k ↦ n * p ^ k,
      ∃ k, cyclotomic m (R ⧸ J) ∣ cyclotomic n (R ⧸ J) ^ k) :
    mulPrimePowMixedAdicEquiv n hp hpJ = mixedAdicEquiv hn hS :=
  (rfl)

/-- The coordinate equation along a `p`-chain: for an index `f` in the `N`-th power of `(Φ_n, J)`,
a polynomial representing `x` modulo `f` represents the image of `x` modulo that power. -/
theorem evalₐ_mulPrimePowMixedAdicEquiv_of_proj_eq_mk
    {f : cycloIndex R (Set.range fun k ↦ n * p ^ k)} {N : ℕ}
    (hf : (f : R[X]) ∈ (span {cyclotomic n R} ⊔ J.map C) ^ N)
    {x : CycloCompletion R (Set.range fun k ↦ n * p ^ k)} {g : R[X]}
    (hg : proj f x = AdjoinRoot.mk (f : R[X]) g) :
    AdicCompletion.evalₐ _ N (mulPrimePowMixedAdicEquiv n hp hpJ x) = Ideal.Quotient.mk _ g :=
  evalₐ_mixedAdicEquiv_of_proj_eq_mk _ _ hf hg

/-- The isomorphism along a `p`-chain extends the identity of `R[q]`. -/
@[simp]
theorem mulPrimePowMixedAdicEquiv_fromPoly (f : R[X]) :
    mulPrimePowMixedAdicEquiv n hp hpJ (fromPoly R _ f) = AdicCompletion.of _ R[X] f :=
  mixedAdicEquiv_fromPoly _ _ f

/-- The inverse isomorphism along a `p`-chain extends the identity of `R[q]`. -/
@[simp]
theorem mulPrimePowMixedAdicEquiv_symm_of (f : R[X]) :
    (mulPrimePowMixedAdicEquiv n hp hpJ).symm (AdicCompletion.of _ R[X] f) = fromPoly R _ f :=
  mixedAdicEquiv_symm_of _ _ f

end MulPrimePow

end TauCeti.CycloCompletion
