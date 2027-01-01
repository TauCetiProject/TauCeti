/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import TauCeti.RingTheory.Ideal.Height

/-!
# Avoiding the minimal primes of a principal ideal inside a radical

Let `R` be a Noetherian ring, `p ∈ R`, and `J` an ideal of `R` contained in no minimal prime of
`R`; geometrically, the closed subset `V(J)` of `Spec R` contains no irreducible component. Then
there is `g ∈ R`, lying in no minimal prime over `p`, with `p * g` in the radical of `J`. In other
words `V(J) ⊆ V(p) ∪ V(g)`, while the hypersurface `V(g)` contains none of the components of
`V(p)`: away from `p`, the closed subset `V(J)` is cut out inside a hypersurface that is in
general position with respect to `V(p)`.

This is the avoidance step in reductions of the direct summand theorem: there `V(J)` is the
non-étale locus of a finite, generically étale algebra, and one finds `g` with the algebra étale
over `R[1/(pg)]` while `g` stays nonzero modulo every minimal prime over `p`.

The proof takes for `g` an element of the intersection of the minimal primes `Q` of `J` not
containing `p` which avoids the finitely many minimal primes `P` over `p`. Such an element exists
by prime avoidance: each `Q` is not a minimal prime of `R`, while each `P` has height at most one
by Krull's principal ideal theorem, so `Q ≤ P` would force `Q = P ∋ p`.

## Main results

* `Ideal.exists_forall_notMem_minimalPrimes_and_mul_mem_radical`: for `J` contained in no
  minimal prime, some `g` lies in no minimal prime over `p` and has `p * g ∈ J.radical`.

## References

* B. Bhatt, *On the direct summand conjecture and its derived variant*, Invent. Math. 212
  (2018), proof of Theorem 5.4, first paragraph.
-/

public section

namespace Ideal

variable {R : Type*} [CommRing R] [IsNoetherianRing R]

/-- **Avoiding the minimal primes over `p` inside a radical.** Let `R` be a Noetherian ring and
`J` an ideal of `R` contained in no minimal prime of `R`. For every `p ∈ R` there is `g ∈ R`
lying in no minimal prime over `p` such that `p * g` lies in the radical of `J`. -/
theorem exists_forall_notMem_minimalPrimes_and_mul_mem_radical {J : Ideal R}
    (hJ : ∀ 𝔭 ∈ minimalPrimes R, ¬J ≤ 𝔭) (p : R) :
    ∃ g : R, (∀ P ∈ (span {p}).minimalPrimes, g ∉ P) ∧ p * g ∈ J.radical := by
  classical
  -- The minimal primes of `J` not containing `p`, and their intersection `K`.
  set S := {Q ∈ J.minimalPrimes | p ∉ Q}
  have hS : S.Finite := J.finite_minimalPrimes_of_isNoetherianRing.subset fun _ h ↦ h.1
  set K := hS.toFinset.inf id
  -- No minimal prime `P` over `p` contains `K`: it would contain some `Q ∈ S`, and `Q` is not a
  -- minimal prime of `R` while `P` has height at most one, so `Q = P ∋ p`.
  have hK : ¬∃ P ∈ (span {p}).minimalPrimes, K ≤ id P := by
    rintro ⟨P, hP, hKP⟩
    obtain ⟨Q, hQ, hQP⟩ := hP.1.1.inf_le'.mp hKP
    obtain ⟨hQJ, hpQ⟩ := hS.mem_toFinset.mp hQ
    have := hQJ.1.1
    have hQP : Q = P := eq_of_le_of_height_le_one (fun h ↦ hJ Q h hQJ.1.2) hQP
      (height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hP)
    exact hpQ (hQP ▸ hP.1.2 (mem_span_singleton_self p))
  rw [← subset_union_prime_finite (f := id)
    ((span {p}).finite_minimalPrimes_of_isNoetherianRing R) ⊥ ⊥ fun P hP _ _ ↦ hP.1.1] at hK
  obtain ⟨g, hgK, hg⟩ := Set.not_subset.mp hK
  simp only [Set.mem_iUnion, id, SetLike.mem_coe, not_exists] at hg
  refine ⟨g, fun P hP hgP ↦ hg P hP hgP, ?_⟩
  -- `p * g` lies in every minimal prime of `J`: in `p` if it contains `p`, in `K` otherwise.
  rw [← sInf_minimalPrimes, Submodule.mem_sInf]
  intro Q hQ
  by_cases hpQ : p ∈ Q
  · exact Ideal.mul_mem_right g Q hpQ
  · exact Ideal.mul_mem_left Q p (Finset.inf_le (f := id) (hS.mem_toFinset.mpr ⟨hQ, hpQ⟩) hgK)

end Ideal
