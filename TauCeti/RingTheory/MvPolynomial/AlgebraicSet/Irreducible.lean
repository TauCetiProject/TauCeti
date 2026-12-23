/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.AlgebraicSet
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.RingTheory.Ideal.Operations

/-!
# Prime vanishing ideals in polynomial coordinates

Let the coefficient semiring be nontrivial and have no zero divisors. A set has
prime vanishing ideal if and only if it is nonempty and every cover by two algebraic
sets has one member that contains the set. If the polynomial semiring is Noetherian,
this criterion gives induction on finite unions of sets with prime vanishing ideal.

The product theorem assumes that preimages of algebraic sets under two-sided
translations are algebraic. Thus translates of irreducible algebraic subgroups
remain irreducible. For a finite coset cover of an algebraic hull, induction can
reduce a property of the union to the pieces with prime vanishing ideal.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter I, §1, Proposition 1.5
  (irreducible components of a Noetherian space).
-/

public section

open Set MvPolynomial
open scoped Pointwise

namespace TauCeti

variable {G ι R : Type*} [CommSemiring R] {c : G → ι → R} {S T : Set G}

/-- The vanishing ideal of a single point is prime over a nontrivial
coefficient semiring with no zero divisors. -/
theorem isPrime_coordVanishingIdeal_singleton [Nontrivial R] [NoZeroDivisors R]
    (c : G → ι → R) (x : G) : (coordVanishingIdeal c {x}).IsPrime := by
  have he : coordVanishingIdeal c {x} = RingHom.ker (eval (c x)) := by
    ext
    simp
  rw [he]
  exact RingHom.ker_isPrime _

private theorem isPrime_of_zero_set_covers [Nontrivial R] [NoZeroDivisors R]
    (hs : S.Nonempty) (h : ∀ p q : MvPolynomial ι R,
      S ⊆ {x | eval (c x) p = 0} ∪ {x | eval (c x) q = 0} →
      S ⊆ {x | eval (c x) p = 0} ∨ S ⊆ {x | eval (c x) q = 0}) :
    (coordVanishingIdeal c S).IsPrime := by
  rw [Ideal.isPrime_iff, Ideal.ne_top_iff_one, one_mem_coordVanishingIdeal_iff]
  refine ⟨hs.ne_empty, fun {p q} hpq ↦ ?_⟩
  have hc : S ⊆ {x | eval (c x) p = 0} ∪ {x | eval (c x) q = 0} := by
    intro y hy
    simpa only [mem_union, mem_ofPred_eq, map_mul, mul_eq_zero] using
      mem_coordVanishingIdeal_iff.mp hpq y hy
  exact (h p q hc).imp (fun hp ↦ mem_coordVanishingIdeal_iff.mpr fun _ hx ↦ hp hx)
    (fun hq ↦ mem_coordVanishingIdeal_iff.mpr fun _ hx ↦ hq hx)

/-- Primality of the vanishing ideal is equivalent to irreducibility under
covers by two algebraic sets. The set itself need not be algebraic. -/
theorem isPrime_coordVanishingIdeal_iff [Nontrivial R] [NoZeroDivisors R] :
    (coordVanishingIdeal c S).IsPrime ↔ S.Nonempty ∧
      ∀ A B, IsAlgebraicSet c A → IsAlgebraicSet c B → S ⊆ A ∪ B → S ⊆ A ∨ S ⊆ B := by
  constructor
  · intro hp
    refine ⟨?_, fun A B ha hb h ↦ ?_⟩
    · exact (Set.ne_empty_iff_nonempty (s := S)).mp fun he ↦
        hp.one_notMem (one_mem_coordVanishingIdeal_iff.mpr he)
    · have hle : coordVanishingIdeal c A ⊓ coordVanishingIdeal c B ≤
          coordVanishingIdeal c S := by
        intro p hmem
        refine mem_coordVanishingIdeal_iff.mpr fun x hx ↦ ?_
        exact (h hx).elim (mem_coordVanishingIdeal_iff.mp hmem.1 x)
          (mem_coordVanishingIdeal_iff.mp hmem.2 x)
      exact (hp.inf_le.mp hle).imp ha.subset_of_coordVanishingIdeal_le
        hb.subset_of_coordVanishingIdeal_le
  · rintro ⟨hs, h⟩
    exact isPrime_of_zero_set_covers hs fun p q ↦
      h _ _ (isAlgebraicSet_setOf_eval_eq_zero c p) (isAlgebraicSet_setOf_eval_eq_zero c q)

private theorem nontrivial_noZeroDivisors_of_isPrime_coordVanishingIdeal
    (hs : (coordVanishingIdeal c S).IsPrime) : Nontrivial R ∧ NoZeroDivisors R := by
  have : Nontrivial R := ⟨1, 0, fun he ↦ hs.one_notMem (mem_coordVanishingIdeal_iff.mpr
    fun _ _ ↦ (map_one _).trans he)⟩
  obtain ⟨u, hu⟩ : S.Nonempty := by
    by_contra h
    exact hs.one_notMem (one_mem_coordVanishingIdeal_iff.mpr (Set.not_nonempty_iff_eq_empty.mp h))
  refine ⟨this, ⟨fun {a b} hab ↦ ?_⟩⟩
  have hm : (C a : MvPolynomial ι R) * C b = 0 := by rw [← map_mul, hab, map_zero]
  simpa using (hs.mem_or_mem_of_mul_eq_zero hm).imp
    (fun h ↦ mem_coordVanishingIdeal_iff.mp h u hu)
    (fun h ↦ mem_coordVanishingIdeal_iff.mp h u hu)

section Mul

variable [MulOneClass G] (ha : HasAlgebraicTranslates c)

include ha

private theorem algebraic_fiber {A : Set G} (hA : IsAlgebraicSet c A) (T : Set G) :
    IsAlgebraicSet c {x | ∀ y ∈ T, x * y ∈ A} := by
  have he : {x | ∀ y ∈ T, x * y ∈ A} = ⋂ y ∈ T, (fun x ↦ 1 * x * y) ⁻¹' A := by
    ext x
    simp
  rw [he]
  exact isAlgebraicSet_iInter fun y ↦ isAlgebraicSet_iInter fun _ ↦
    hasAlgebraicTranslates_iff.mp ha _ hA _ _

/-- The product of two sets with prime vanishing ideals has prime
vanishing ideal if preimages under two-sided translations are algebraic. -/
theorem isPrime_coordVanishingIdeal_mul
    (hs : (coordVanishingIdeal c S).IsPrime) (ht : (coordVanishingIdeal c T).IsPrime) :
    (coordVanishingIdeal c (S * T)).IsPrime := by
  obtain ⟨hR, hD⟩ := nontrivial_noZeroDivisors_of_isPrime_coordVanishingIdeal hs
  rw [isPrime_coordVanishingIdeal_iff] at hs ht ⊢
  refine ⟨hs.1.mul ht.1, fun A B hA hB h ↦ ?_⟩
  have hcover : S ⊆ {x | ∀ y ∈ T, x * y ∈ A} ∪ {x | ∀ y ∈ T, x * y ∈ B} := by
    intro x hx
    have hpre : T ⊆ (fun y ↦ x * y * 1) ⁻¹' A ∪ (fun y ↦ x * y * 1) ⁻¹' B := by
      intro y hy
      simpa using h (mul_mem_mul hx hy)
    simpa only [mem_union, mem_ofPred_eq, subset_def, mem_preimage, mul_one] using
      ht.2 _ _ (hasAlgebraicTranslates_iff.mp ha _ hA _ _)
        (hasAlgebraicTranslates_iff.mp ha _ hB _ _) hpre
  rcases hs.2 _ _ (algebraic_fiber ha hA T)
      (algebraic_fiber ha hB T) hcover with h' | h'
  · exact Or.inl (mul_subset_iff.mpr fun x hx ↦ h' hx)
  · exact Or.inr (mul_subset_iff.mpr fun x hx ↦ h' hx)

end Mul

/-- To prove a property stable under finite unions, reduce to sets with prime
vanishing ideal. The admissible sets must be stable under intersection with
the zero set of any one polynomial. -/
theorem induction_on_isPrime_coordVanishingIdeal [Nontrivial R] [NoZeroDivisors R]
    [IsNoetherianRing (MvPolynomial ι R)] {D P : Set G → Prop}
    (hD : D S) (hz : ∀ T, D T → ∀ p : MvPolynomial ι R, D (T ∩ {x | eval (c x) p = 0}))
    (he : P ∅) (hu : ∀ A B, P A → P B → P (A ∪ B))
    (hp : ∀ T, D T → (coordVanishingIdeal c T).IsPrime → P T) : P S := by
  by_contra h
  obtain ⟨M, -, hm, ⟨T, hT, ht, hh⟩, hmin⟩ := (isAlgebraicSet_univ c).exists_minimal
    (P := fun M ↦ ∃ T ⊆ M, D T ∧ ¬P T) ⟨S, subset_univ _, hD, h⟩
  have slice (p : MvPolynomial ι R) (hp : p ∉ coordVanishingIdeal c T) :
      P (T ∩ {x | eval (c x) p = 0}) := by
    by_contra h'
    have hme := hmin _ inter_subset_left (hm.inter (isAlgebraicSet_setOf_eval_eq_zero c p))
      ⟨_, inter_subset_inter hT Subset.rfl, hz T ht p, h'⟩
    exact hp (mem_coordVanishingIdeal_iff.mpr fun x hx ↦
      (show x ∈ M ∩ {x | eval (c x) p = 0} by rw [hme]; exact hT hx).2)
  apply hh
  apply hp T ht
  apply isPrime_of_zero_set_covers
    ((Set.ne_empty_iff_nonempty (s := T)).mp fun h ↦ hh (h.symm ▸ he))
  intro p q hc
  by_contra! hn
  apply hh
  have heq : T = (T ∩ {x | eval (c x) p = 0}) ∪ (T ∩ {x | eval (c x) q = 0}) := by
    rw [← inter_union_distrib_left, left_eq_inter]
    exact hc
  rw [heq]
  exact hu _ _ (slice p fun h ↦ hn.1 fun _ hx ↦ mem_coordVanishingIdeal_iff.mp h _ hx)
    (slice q fun h ↦ hn.2 fun _ hx ↦ mem_coordVanishingIdeal_iff.mp h _ hx)

end TauCeti
