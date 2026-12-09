/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.GoingUp
public import TauCeti.RingTheory.Ideal.LiesOver
import Mathlib.Data.Set.Card
import Mathlib.Order.Preorder.Finite
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Prime ideals above an ideal in an increasing union

If the finite sets of prime ideals above `p` stabilize in size along an increasing union
of integral algebras, contraction from the union to any stable stage is bijective.
This gives a way to count primes in an infinite extension from its finite layers. If the
counts are only known to be finite and uniformly bounded, some stage attains the largest count,
and contraction to that stage is bijective.
-/

public section

namespace Ideal

/-- Contraction along an injective integral algebra homomorphism maps the primes above `p`
onto the primes above `p`. -/
theorem image_comap_primesOver {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (p : Ideal R) (f : A →ₐ[R] B) (hf : Function.Injective f)
    (hint : (f : A →+* B).IsIntegral) :
    comap f '' p.primesOver B = p.primesOver A := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨P, ⟨hP, hPp⟩, rfl⟩
    exact ⟨hP.comap _, Ideal.comap_liesOver P p f⟩
  · rintro Q ⟨hQ, hQp⟩
    obtain ⟨⟨P, hP⟩, hPQ⟩ := RingHom.IsIntegral.comap_surjective hint hf ⟨Q, hQ⟩
    replace hPQ : P.comap (f : A →+* B) = Q := congrArg PrimeSpectrum.asIdeal hPQ
    have hPp : P.LiesOver p := ⟨by
      rw [under_def, ← f.comp_algebraMap, ← comap_comap, hPQ, ← under_def, ← Q.over_def p]⟩
    exact ⟨P, ⟨hP, hPp⟩, hPQ⟩

/-- In an integral algebra, let `S n` be an increasing sequence of subalgebras whose union is
all of the algebra. If the prime sets over `p` at and after `n₀` are finite with the same size,
contraction gives a bijection to the prime set over `p` at `n₀`. -/
theorem bijOn_under_primesOver_of_stable_ncard {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] [Algebra.IsIntegral R B] (p : Ideal R) (S : ℕ → Subalgebra R B)
    (hmono : Monotone S) (hcover : ∀ x : B, ∃ n, x ∈ S n) (n₀ : ℕ)
    (hstable : ∀ n ≥ n₀, (p.primesOver (S n)).Finite ∧
      (p.primesOver (S n)).ncard = (p.primesOver (S n₀)).ncard) :
    Set.BijOn (under (S n₀)) (p.primesOver B) (p.primesOver (S n₀)) := by
  have hsurj : ∀ n, under (S n) '' p.primesOver B = p.primesOver (S n) := fun n ↦
    image_comap_primesOver p (S n).val Subtype.val_injective
      (RingHom.IsIntegral.tower_top (f := algebraMap R (S n)) (g := ((S n).val : S n →+* B))
        (by rw [(S n).val.comp_algebraMap]; exact Algebra.IsIntegral.isIntegral))
  refine ⟨?_, ?_, ?_⟩
  · intro P hP
    rw [← hsurj]
    exact Set.mem_image_of_mem _ hP
  · intro P hP Q hQ hPQ
    ext x
    obtain ⟨n, hn⟩ := hcover x
    let j := max n n₀
    have hj : n₀ ≤ j := le_max_right n n₀
    have hx : x ∈ S j := hmono (le_max_left n n₀) hn
    let f := Subalgebra.inclusion (hmono hj)
    have himage : comap f '' p.primesOver (S j) = p.primesOver (S n₀) :=
      image_comap_primesOver p f (Subalgebra.inclusion_injective _) <|
        RingHom.IsIntegral.tower_top (f := algebraMap R (S n₀)) (g := (f : S n₀ →+* S j))
          (by rw [f.comp_algebraMap]; exact Algebra.IsIntegral.isIntegral)
    have hinj := Set.injOn_of_ncard_image_eq
      ((congrArg Set.ncard himage).trans (hstable j hj).2.symm) (hstable j hj).1
    have h : P.under (S j) = Q.under (S j) := hinj
      (hsurj j ▸ Set.mem_image_of_mem _ hP) (hsurj j ▸ Set.mem_image_of_mem _ hQ)
      ((comap_inclusion_under (hmono hj) P).trans
        (hPQ.trans (comap_inclusion_under (hmono hj) Q).symm))
    exact SetLike.ext_iff.mp h (⟨x, hx⟩ : S j)
  · intro P hP
    rw [← hsurj] at hP
    exact hP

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
