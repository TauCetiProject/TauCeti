/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.Contraction
import Mathlib.Order.Preorder.Finite

/-!
# Bounds on the number of primes in towers

A finite set of primes above a base ideal, together with a bound on the sizes of the fibres
of contraction, bounds the number of primes at the top. In an increasing union of integral
algebras, uniformly bounded finite prime counts let one compute the primes at a finite stage.
-/

public section

namespace Ideal

/-- In a tower, if `p` has finitely many primes above it in `S` and each has at most `d`
primes above it in `T`, then there are at most `p.primesOver S`'s cardinality times `d`
primes above `p` in `T`, in the sense of `Set.ncard`. -/
theorem ncard_primesOver_le_mul_of_tower {R S T : Type*} [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (p : Ideal R) {d : ℕ} (hS : (p.primesOver S).Finite)
    (hT : ∀ q ∈ p.primesOver S, (primesOver q T).ncard ≤ d) :
    (p.primesOver T).ncard ≤ (p.primesOver S).ncard * d := by
  by_cases hfin : (p.primesOver T).Finite
  · let : Fintype (p.primesOver S) := hS.fintype
    let (q : p.primesOver S) : Finite (q.val.primesOver T) := hfin.subset fun r hr ↦ by
      have := hr.2
      have := q.property.2
      exact ⟨hr.1, LiesOver.trans r q.val p⟩
    let f (r : p.primesOver T) : Σ q : p.primesOver S, q.val.primesOver T :=
      ⟨⟨r.val.under S, r.property.1.comap _,
        ⟨r.property.2.over.trans (under_under (A := R) (B := S) r.val).symm⟩⟩,
        r, r.property.1, ⟨rfl⟩⟩
    have hf : Function.Injective f := fun _ _ h ↦ Subtype.ext (congrArg (fun x ↦ x.2.val) h)
    simp only [← Nat.card_coe_set_eq] at hT ⊢
    refine (Nat.card_le_card_of_injective f hf).trans ?_
    rw [Nat.card_sigma, Nat.card_eq_fintype_card (α := p.primesOver S)]
    calc
      _ ≤ ∑ _ : p.primesOver S, d := Finset.sum_le_sum fun q _ ↦ hT q q.property
      _ = _ := by simp
  · rw [Set.Infinite.ncard hfin]
    exact Nat.zero_le _

/-- Uniformly bounded finite prime counts in an increasing union of integral algebras
stabilize. Contraction to a stage attaining the largest count is bijective. -/
theorem exists_bijOn_under_primesOver_of_bounded_ncard {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] [Algebra.IsIntegral R B] (p : Ideal R) (S : ℕ → Subalgebra R B)
    (hmono : Monotone S) (hcover : ∀ x : B, ∃ n, x ∈ S n) {d : ℕ}
    (hbound : ∀ n, (p.primesOver (S n)).Finite ∧ (p.primesOver (S n)).ncard ≤ d) :
    ∃ n, Set.BijOn (under (S n)) (p.primesOver B) (p.primesOver (S n)) := by
  let c (n : ℕ) := (p.primesOver (S n)).ncard
  have hf : (Set.range c).Finite := (Set.finite_le_nat d).subset (by
    rintro _ ⟨n, rfl⟩
    exact (hbound n).2)
  obtain ⟨_, ⟨n₀, rfl⟩, hn₀⟩ := hf.exists_maximal (Set.range_nonempty c)
  refine ⟨n₀, p.bijOn_under_primesOver_of_stable_ncard S hmono hcover n₀ fun n hn ↦ ?_⟩
  let f := Subalgebra.inclusion (hmono hn)
  have himg := p.image_comap_primesOver f (Subalgebra.inclusion_injective _) <|
    RingHom.IsIntegral.tower_top (f := algebraMap R (S n₀)) (g := (f : S n₀ →+* S n))
      (by rw [f.comp_algebraMap]; exact Algebra.IsIntegral.isIntegral)
  have hle : c n₀ ≤ c n := by
    simp only [c, ← himg]
    exact Set.ncard_image_le (hbound n).1
  exact ⟨(hbound n).1, (hn₀ (Set.mem_range_self n) hle).antisymm hle⟩

end Ideal
