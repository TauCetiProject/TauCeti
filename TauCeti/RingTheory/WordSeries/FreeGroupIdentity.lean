/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.FreeGroupIdentityLanguage
public import TauCeti.RingTheory.WordSeries.Algebraic

/-!
# The identity language of a free group is algebraic

The identity language of the free group on `A` consists of the words in the letters `inl a`, read as
the generator `a`, and `inr a`, read as `a⁻¹`, whose value is `1`
(`TauCeti.freeGroupIdentityLanguage A`). If `A` is finite, its characteristic series is algebraic
over every commutative semiring.

A *prime word* is a nonempty word of the language with no nonempty proper prefix in the language.
Every word of the language is a product of prime words in exactly one way. A prime word that begins
with the letter `x` is `x u x⁻¹`, where `u` is a word of the language none of whose prime factors
begins with `x⁻¹`. For a set `P` of letters let `z_P` be the sum of the nonempty words of the
language whose prime factors all begin with letters in `P`. Splitting off the first prime factor
gives the proper system

`z_P = ∑_{x ∈ P} x (1 + z_{Q x}) x⁻¹ (1 + z_P)`, where `Q x` consists of the letters other than
`x⁻¹`,

and the characteristic series of the identity language is `1 + z_P` for the set `P` of all letters.

## Main results

* `TauCeti.WordSeries.isAlgebraicSeries_ofLanguage_freeGroupIdentityLanguage`: the characteristic
  series of the identity language is algebraic if the free group has finite rank.
* `TauCeti.WordSeries.isAlgebraicSupport_freeGroupIdentityLanguage`: the identity language is then
  an algebraic support over every nontrivial commutative semiring.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999,
  Example 6.6.8, pp. 205-206.
* J. Berstel, *Transductions and Context-Free Languages*, Teubner, 1979, Section II.3, Theorem 3.7.
* C. Defant, https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa (Apache-2.0). The system and its proof are adapted from
  `EnumerativeCombinatorics.mem_branchWords_iff` and
  `EnumerativeCombinatorics.existsUnique_append_mem_primeWords` in
  `EnumerativeCombinatorics/NoncommutativeSeries/FreeGroupIdentityLanguage.lean`, and from
  `EnumerativeCombinatorics.ofLanguage_branchWords_eq` and
  `EnumerativeCombinatorics.isAlgebraicNC_ofLanguage_freeGroupIdentityLanguage` in
  `EnumerativeCombinatorics/NoncommutativeSeries/FreeGroupIdentitySeries.lean`. There the last
  prime factor is split off instead of the first, and the coefficients form a commutative ring.
-/

public section

noncomputable section

namespace TauCeti.WordSeries

variable {A : Type*} {P : Set (A ⊕ A)} {l : List (A ⊕ A)} {x : A ⊕ A}

/-- The words of the identity language whose prime factors begin with letters in `P`: whenever a
prefix of the word belongs to the identity language, the next letter is in `P`. -/
private def primesIn (P : Set (A ⊕ A)) : Language (A ⊕ A) :=
  {l | l ∈ freeGroupIdentityLanguage A ∧
    ∀ u x v, l = u ++ x :: v → u ∈ freeGroupIdentityLanguage A → x ∈ P}

private theorem mem_primesIn : l ∈ primesIn P ↔ l ∈ freeGroupIdentityLanguage A ∧
    ∀ u x v, l = u ++ x :: v → u ∈ freeGroupIdentityLanguage A → x ∈ P := .rfl

private theorem primesIn_univ : primesIn .univ = freeGroupIdentityLanguage A := by
  ext l
  simp [mem_primesIn]

private theorem nil_mem_primesIn : [] ∈ primesIn P :=
  ⟨nil_mem_freeGroupIdentityLanguage, by simp⟩

/-- The first occurrence of `x` after a prefix in the identity language is unique. -/
private theorem eq_of_append_cons_eq {u v u' v' : List (A ⊕ A)} (hu : u ∈ primesIn {x}ᶜ)
    (hu' : u' ∈ primesIn {x}ᶜ) (h : u ++ x :: v = u' ++ x :: v') : u = u' := by
  wlog hl : u.length ≤ u'.length generalizing u u' v v'
  · exact (this hu' hu h.symm (Nat.le_of_not_le hl)).symm
  obtain ⟨c, rfl, hc⟩ | ⟨c, rfl, -⟩ := List.append_eq_append_iff.1 h
  · obtain ⟨rfl, -⟩ | ⟨c, rfl, -⟩ := List.cons_eq_append_iff.1 hc
    · simp
    · exact absurd rfl (hu'.2 u x c rfl hu.1)
  · simpa using hl

/-- If `x l` belongs to the identity language, then `l` has a first occurrence of the inverse letter
that comes after a prefix in the identity language. -/
private theorem exists_append_cons_of_cons_mem (h : x :: l ∈ freeGroupIdentityLanguage A) :
    ∃ u ∈ primesIn {x.swap}ᶜ, ∃ v ∈ freeGroupIdentityLanguage A, l = u ++ x.swap :: v := by
  obtain ⟨u₀, hu₀, v₀, -, h₀⟩ := cons_mem_freeGroupIdentityLanguage_iff.1 h
  obtain ⟨u, ⟨hu, v, rfl⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun u => u ∈ freeGroupIdentityLanguage A ∧ ∃ v, l = u ++ x.swap :: v) List.length
    ⟨u₀, hu₀, v₀, h₀⟩
  refine ⟨u, ⟨hu, ?_⟩, v,
    (cons_append_swap_cons_mem_freeGroupIdentityLanguage_iff hu).1 h, rfl⟩
  rintro u₁ _ u₂ rfl hu₁ rfl
  simpa using hmin (j := u₁) ⟨hu₁, u₂ ++ x.swap :: v, by simp⟩ (by simp)

/-- The decomposition at the first return to `1`: a nonempty word is `x u x.swap v`, where no prime
factor of `u` begins with `x.swap`, and the prime factors of the word are `x u x.swap` and those of
`v`. -/
private theorem cons_mem_primesIn : x :: l ∈ primesIn P ↔
    x ∈ P ∧ l ∈ primesIn {x.swap}ᶜ * ({[x.swap]} * primesIn P) := by
  constructor
  · intro ⟨h, hP⟩
    refine ⟨hP [] x l rfl nil_mem_freeGroupIdentityLanguage, ?_⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := exists_append_cons_of_cons_mem h
    refine Language.append_mem_mul hu
      (Language.append_mem_mul (Language.mem_singleton.2 rfl) ⟨hv, ?_⟩)
    rintro v₁ y v₂ rfl hv₁
    exact hP (x :: (u ++ x.swap :: v₁)) y v₂ (by simp)
      ((cons_append_swap_cons_mem_freeGroupIdentityLanguage_iff hu.1).2 hv₁)
  · simp only [Language.mem_mul, Language.mem_singleton]
    rintro ⟨hx, u, hu, _, ⟨_, rfl, v, hv, rfl⟩, rfl⟩
    refine ⟨(cons_append_swap_cons_mem_freeGroupIdentityLanguage_iff hu.1).2 hv.1, ?_⟩
    rintro (_ | ⟨_, p⟩) y q h hp
    · obtain ⟨rfl, -⟩ := List.cons_eq_cons.1 h
      exact hx
    · obtain ⟨rfl, h⟩ := List.cons_eq_cons.1 h
      obtain ⟨u', hu', v', hv', rfl⟩ := exists_append_cons_of_cons_mem hp
      replace h : u ++ x.swap :: v = u' ++ x.swap :: (v' ++ y :: q) := by simpa using h
      obtain rfl := eq_of_append_cons_eq hu hu' h
      exact hv.2 v' y q (List.cons_injective (List.append_cancel_left h)) hv'

variable (R : Type*) [CommSemiring R]

/-- The product decomposition at the first return is unique, so the characteristic series
multiply. -/
private theorem ofLanguage_primesIn_mul (P : Set (A ⊕ A)) (x : A ⊕ A) :
    ofLanguage R (primesIn {x}ᶜ * ({[x]} * primesIn P)) =
      ofLanguage R (primesIn {x}ᶜ) * (X x * ofLanguage R (primesIn P)) := by
  rw [ofLanguage_mul, ofLanguage_mul, ofLanguage_singleton, FreeMonoid.ofList_singleton, X_def]
  · simp_all
  · simp only [Language.mem_mul, Language.mem_singleton]
    rintro u hu u' hu' _ ⟨_, rfl, v, -, rfl⟩ _ ⟨_, rfl, v', -, rfl⟩ h
    exact eq_of_append_cons_eq hu hu' h

/-- The characteristic series of the nonempty words of `primesIn P`. -/
private def primesInSeries (P : Set (A ⊕ A)) : WordSeries (A ⊕ A) R :=
  ofLanguage R (primesIn P - 1)

private theorem one_add_primesInSeries (P : Set (A ⊕ A)) :
    1 + primesInSeries R P = ofLanguage R (primesIn P) := by
  classical
  ext w
  obtain rfl | hw := eq_or_ne w 1
  · simp [primesInSeries, Language.mem_sub, nil_mem_primesIn]
  · have hw' : w.toList ≠ [] := fun h => hw (FreeMonoid.ext h)
    simp [primesInSeries, Language.mem_sub, hw, hw']

/-- The equation of the system: a nonempty word is decomposed at its first return to `1`. -/
private theorem primesInSeries_eq [Fintype A] (P : Set (A ⊕ A)) [DecidablePred (· ∈ P)] :
    primesInSeries R P = ∑ x with x ∈ P, X x * ((1 + primesInSeries R {x.swap}ᶜ) *
      (X x.swap * (1 + primesInSeries R P))) := by
  classical
  simp only [one_add_primesInSeries, ← ofLanguage_primesIn_mul]
  ext w
  cases w with
  | one => simp [primesInSeries, Language.mem_sub, ← constantCoeff_apply]
  | of_mul x w => simp [primesInSeries, Language.mem_sub, cons_mem_primesIn, ite_and]

/-- The characteristic series of the identity language of a free group of finite rank is algebraic
over every commutative semiring. -/
theorem isAlgebraicSeries_ofLanguage_freeGroupIdentityLanguage (A : Type*) [Finite A] :
    IsAlgebraicSeries (ofLanguage R (freeGroupIdentityLanguage A)) := by
  classical
  have := Fintype.ofFinite A
  let p (P : Set (A ⊕ A)) : FreeAlgebra R ((A ⊕ A) ⊕ Set (A ⊕ A)) :=
    ∑ x with x ∈ P, FreeAlgebra.ι R (.inl x) * ((1 + FreeAlgebra.ι R (.inr {x.swap}ᶜ)) *
      (FreeAlgebra.ι R (.inl x.swap) * (1 + FreeAlgebra.ι R (.inr P))))
  have hp : IsProperSystem p := isProperSystem_iff_affinePart_eq_zero.2 fun P => by simp [p]
  have hr : IsSolution p (primesInSeries R) :=
    ⟨fun P => by simp [primesInSeries, Language.mem_sub, constantCoeff_apply],
      fun P => by simpa [p] using primesInSeries_eq R P⟩
  rw [← primesIn_univ, ← one_add_primesInSeries]
  exact isAlgebraicSeries_one.add (hr.isAlgebraicSeries hp .univ)

/-- The identity language of a free group of finite rank is an algebraic support over every
nontrivial commutative semiring. -/
theorem isAlgebraicSupport_freeGroupIdentityLanguage [Nontrivial R] (A : Type*) [Finite A] :
    (freeGroupIdentityLanguage A).IsAlgebraicSupport R :=
  (isAlgebraicSeries_ofLanguage_freeGroupIdentityLanguage R A).isAlgebraicSupport_of_ofLanguage

end TauCeti.WordSeries
