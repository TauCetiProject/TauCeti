/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Patching.ExactSquare
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Regular.NatCast

/-!
# The arithmetic square

Let `R` be a commutative ring and let `R_p`, for the prime numbers `p`, be `R`-algebras in which all
primes `ℓ ≠ p` are invertible and such that `R ⧸ p → R_p ⧸ p` is bijective, for example the `p`-adic
completions of `R`. If `R` and the `R_p` are torsion-free as abelian groups, then the *arithmetic
square*

```
R     ⟶ ∏ R_p
↓          ↓
R ⊗ ℚ ⟶ (∏ R_p) ⊗ ℚ
```

is exact in the sense of `TauCeti.ExactSquare`: the ring `R` is the pullback of the other three
corners, and every element of `(∏ R_p) ⊗ ℚ` is the sum of an element of `∏ R_p` and one of `R ⊗ ℚ`.
The overlap is the localization of the product. In general it is smaller than the product of the
rings `R_p ⊗ ℚ`, for example for `R = ℤ` and `R_p = ℤ_p`.

The square for an ideal `I` of `R` and ideals `I_p` of the `R_p` is exact on the right under the
analogous condition `I_p ⊆ I + p I_p`. This is applied to the steps of filtrations.

The localizations are taken at the image of `nonZeroDivisors ℤ`. All conditions modulo a nonzero
integer are reduced to conditions modulo primes by multiplicativity.

## Main results

* `TauCeti.exactSquare_pi_primes`: the arithmetic square is exact.
* `TauCeti.exists_algebraMap_add_algebraMap_eq_of_primes`: right exactness for ideals.

## References

* [The Stacks Project, Tag 0BNR](https://stacks.math.columbia.edu/tag/0BNR), for the analogous
  square of one element.
* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Construction 4.28, where
  filtrations are glued along arithmetic squares.
-/

public section

namespace TauCeti

variable {R : Type*} [CommRing R] {E : Nat.Primes → Type*} [∀ p, CommRing (E p)]
  [∀ p, Algebra R (E p)]

/-- The case of a natural number of `exists_algebraMap_add_intCast_mul_eq_of_primes`. The condition
on `n` is multiplicative, and for a prime `n` it is the hypothesis `h`. -/
private theorem exists_algebraMap_add_natCast_mul_eq_of_primes {I : Ideal R} {I' : ∀ p, Ideal (E p)}
    (hu : ∀ p ℓ : Nat.Primes, ℓ ≠ p → IsUnit ((ℓ : ℕ) : E p))
    (hI : ∀ p, I ≤ (I' p).comap (algebraMap R (E p)))
    (h : ∀ p, ∀ y ∈ I' p, ∃ x ∈ I, ∃ z ∈ I' p, algebraMap R (E p) x + (p : ℕ) * z = y)
    {n : ℕ} (hn : n ≠ 0) : ∀ y ∈ Ideal.pi I', ∃ x ∈ I, ∃ z ∈ Ideal.pi I',
      algebraMap R (∀ p, E p) x + (n : ∀ p, E p) * z = y := by
  induction n using induction_on_primes with
  | zero => exact absurd rfl hn
  | one => exact fun y hy ↦ ⟨0, I.zero_mem, y, hy, by simp⟩
  | prime_mul ℓ m hℓ ih =>
    intro y hy
    obtain ⟨ℓ, rfl⟩ : ∃ q : Nat.Primes, (q : ℕ) = ℓ := ⟨⟨ℓ, hℓ⟩, rfl⟩
    obtain ⟨x, hx, z, hz, rfl⟩ : ∃ x ∈ I, ∃ z ∈ Ideal.pi I',
        algebraMap R (∀ p, E p) x + (ℓ : ∀ p, E p) * z = y := by
      rw [Ideal.mem_pi] at hy
      obtain ⟨x, hx, z, hz, hxz⟩ := h ℓ (y ℓ) (hy ℓ)
      have (p : Nat.Primes) : ∃ z ∈ I' p, algebraMap R (E p) x + ℓ * z = y p := by
        obtain rfl | hp := eq_or_ne ℓ p
        · exact ⟨z, hz, hxz⟩
        · obtain ⟨u, hu⟩ := (hu p ℓ hp).exists_right_inv
          exact ⟨u * (y p - algebraMap R (E p) x),
            Ideal.mul_mem_left _ _ (sub_mem (hy p) (hI p hx)),
            by linear_combination (y p - algebraMap R (E p) x) * hu⟩
      choose z hz hxz using this
      exact ⟨x, hx, z, (Ideal.mem_pi _ _).2 hz, funext fun p ↦ by simpa using hxz p⟩
    obtain ⟨x', hx', z', hz', rfl⟩ := ih (right_ne_zero_of_mul hn) z hz
    exact ⟨x + ℓ * x', add_mem hx (Ideal.mul_mem_left _ _ hx'), z', hz', by
      simp only [map_add, map_mul, map_natCast, Nat.cast_mul]; ring⟩

/-- Let `I` be an ideal of `R` mapping into ideals `I' p` of algebras `E p`, for `p` prime, such
that `I' p ⊆ I + p I' p`. If all primes `ℓ ≠ p` are invertible in `E p`, then
`∏ I' p ⊆ I + n ∏ I' p` for every nonzero integer `n`. -/
theorem exists_algebraMap_add_intCast_mul_eq_of_primes {I : Ideal R} {I' : ∀ p, Ideal (E p)}
    (hu : ∀ p ℓ : Nat.Primes, ℓ ≠ p → IsUnit ((ℓ : ℕ) : E p))
    (hI : ∀ p, I ≤ (I' p).comap (algebraMap R (E p)))
    (h : ∀ p, ∀ y ∈ I' p, ∃ x ∈ I, ∃ z ∈ I' p, algebraMap R (E p) x + (p : ℕ) * z = y)
    {n : ℤ} (hn : n ≠ 0) : ∀ y ∈ Ideal.pi I', ∃ x ∈ I, ∃ z ∈ Ideal.pi I',
      algebraMap R (∀ p, E p) x + (n : ∀ p, E p) * z = y := by
  intro y hy
  obtain ⟨x, hx, z, hz, rfl⟩ := exists_algebraMap_add_natCast_mul_eq_of_primes hu hI h
    (Int.natAbs_ne_zero.2 hn) y hy
  obtain hn | hn := n.natAbs_eq <;> rw [hn]
  · exact ⟨x, hx, z, hz, by simp⟩
  · exact ⟨x, hx, -z, neg_mem hz, by simp⟩

/-- The case of a natural number of `intCast_dvd_of_primes`. The condition on `n` is multiplicative,
and for a prime `n` it is the hypothesis `h`. -/
private theorem natCast_dvd_of_primes [∀ p, IsAddTorsionFree (E p)]
    (h : ∀ (p : Nat.Primes) (x : R), ((p : ℕ) : E p) ∣ algebraMap R (E p) x → ((p : ℕ) : R) ∣ x)
    {n : ℕ} (hn : n ≠ 0) : ∀ x, (n : ∀ p, E p) ∣ algebraMap R (∀ p, E p) x → (n : R) ∣ x := by
  induction n using induction_on_primes with
  | zero => exact absurd rfl hn
  | one => simp
  | prime_mul ℓ m hℓ ih =>
    rintro x ⟨z, hz⟩
    obtain ⟨ℓ, rfl⟩ : ∃ q : Nat.Primes, (q : ℕ) = ℓ := ⟨⟨ℓ, hℓ⟩, rfl⟩
    obtain ⟨x, rfl⟩ := h ℓ x ⟨m * z ℓ, by simpa [mul_assoc] using congr_fun hz ℓ⟩
    rw [Nat.cast_mul]
    refine mul_dvd_mul_left _ (ih (right_ne_zero_of_mul hn) x
      ⟨z, (isRegular_natCast_of_ne_zero ℓ.prop.ne_zero).left ?_⟩)
    simpa [mul_assoc] using hz

/-- If the `E p` are torsion-free and `R ⧸ p → E p ⧸ p` is injective for every prime `p`, then
`R ⧸ n → ∏ E p ⧸ n` is injective for every nonzero integer `n`. -/
theorem intCast_dvd_of_primes [∀ p, IsAddTorsionFree (E p)]
    (h : ∀ (p : Nat.Primes) (x : R), ((p : ℕ) : E p) ∣ algebraMap R (E p) x → ((p : ℕ) : R) ∣ x)
    {n : ℤ} (hn : n ≠ 0) : ∀ x, (n : ∀ p, E p) ∣ algebraMap R (∀ p, E p) x → (n : R) ∣ x := by
  intro x hx
  have h₁ := Int.cast_dvd_cast (α := ∀ p, E p) _ _ (Int.natAbs_dvd.2 (dvd_refl n))
  have h₂ := Int.cast_dvd_cast (α := R) _ _ (Int.dvd_natAbs.2 (dvd_refl n))
  rw [Int.cast_natCast] at h₁ h₂
  exact h₂.trans (natCast_dvd_of_primes h (Int.natAbs_ne_zero.2 hn) x (h₁.trans hx))

section Localization

variable {K L : Type*} [CommRing K] [CommRing L] [Algebra R K] [Algebra R L] [Algebra K L]
  [Algebra (∀ p, E p) L] [IsScalarTower R K L] [IsScalarTower R (∀ p, E p) L]
  [IsLocalization (Algebra.algebraMapSubmonoid R (nonZeroDivisors ℤ)) K]
  [IsLocalization (Algebra.algebraMapSubmonoid (∀ p, E p) (nonZeroDivisors ℤ)) L]

/-- **Right exactness of the arithmetic square for ideals.** Let `I` be an ideal of `R` mapping into
ideals `I' p` of algebras `E p`, for `p` prime, such that `I' p ⊆ I + p I' p` and such that all
primes `ℓ ≠ p` are invertible in `E p`. Then `(∏ I' p) ⊗ ℚ` is the sum of `∏ I' p` and `I ⊗ ℚ`. -/
theorem exists_algebraMap_add_algebraMap_eq_of_primes {I : Ideal R} {I' : ∀ p, Ideal (E p)}
    (hu : ∀ p ℓ : Nat.Primes, ℓ ≠ p → IsUnit ((ℓ : ℕ) : E p))
    (hI : ∀ p, I ≤ (I' p).comap (algebraMap R (E p)))
    (h : ∀ p, ∀ y ∈ I' p, ∃ x ∈ I, ∃ z ∈ I' p, algebraMap R (E p) x + (p : ℕ) * z = y)
    {z : L} (hz : z ∈ (Ideal.pi I').map (algebraMap (∀ p, E p) L)) :
    ∃ a ∈ Ideal.pi I', ∃ b ∈ I.map (algebraMap R K),
      algebraMap (∀ p, E p) L a + algebraMap K L b = z := by
  have : IsLocalization (Algebra.algebraMapSubmonoid (∀ p, E p)
      (Algebra.algebraMapSubmonoid R (nonZeroDivisors ℤ))) L := by
    rwa [Algebra.algebraMapSubmonoid_map_map]
  refine exists_algebraMap_add_algebraMap_eq (Algebra.algebraMapSubmonoid R (nonZeroDivisors ℤ))
    ?_ hz
  rintro _ ⟨n, hn, rfl⟩ y hy
  simpa using exists_algebraMap_add_intCast_mul_eq_of_primes hu hI h (nonZeroDivisors.ne_zero hn)
    y hy

variable (R E K L) in
/-- **The arithmetic square is exact.** Let `E p` be `R`-algebras for `p` prime in which all primes
`ℓ ≠ p` are invertible and such that `R ⧸ p → E p ⧸ p` is bijective. If `R` and the `E p` are
torsion-free, then `R` is the pullback of `∏ E p` and `R ⊗ ℚ` over `(∏ E p) ⊗ ℚ`, and the latter is
the sum of the images of the former two. -/
theorem exactSquare_pi_primes [IsAddTorsionFree R] [∀ p, IsAddTorsionFree (E p)]
    (hu : ∀ p ℓ : Nat.Primes, ℓ ≠ p → IsUnit ((ℓ : ℕ) : E p))
    (hs : ∀ (p : Nat.Primes) (y : E p), ∃ x z, algebraMap R (E p) x + (p : ℕ) * z = y)
    (hi : ∀ (p : Nat.Primes) (x : R), ((p : ℕ) : E p) ∣ algebraMap R (E p) x →
      ((p : ℕ) : R) ∣ x) :
    ExactSquare R (∀ p, E p) K L := by
  have : IsLocalization (Algebra.algebraMapSubmonoid (∀ p, E p)
      (Algebra.algebraMapSubmonoid R (nonZeroDivisors ℤ))) L := by
    rwa [Algebra.algebraMapSubmonoid_map_map]
  refine exactSquare_of_isLocalization (Algebra.algebraMapSubmonoid R (nonZeroDivisors ℤ))
    ?_ ?_ ?_
  · rintro _ ⟨n, hn, rfl⟩ y
    obtain ⟨x, -, z, -, h⟩ := exists_algebraMap_add_intCast_mul_eq_of_primes (I := ⊤)
      (I' := fun _ ↦ ⊤) hu (by simp) (by simpa using hs)
      (nonZeroDivisors.ne_zero hn) y (by simp [Ideal.mem_pi])
    exact ⟨x, z, by simpa using h⟩
  · rintro _ ⟨n, hn, rfl⟩ x hx
    simpa using intCast_dvd_of_primes hi (nonZeroDivisors.ne_zero hn) x (by simpa using hx)
  · -- there is no torsion on either side, as nonzero integers are regular
    rw [Algebra.algebraMapSubmonoid_map_map, (Submodule.eq_bot_iff (Submodule.torsion' R R _)).2 ?_,
      (Submodule.eq_bot_iff (Submodule.torsion' (∀ p, E p) (∀ p, E p) _)).2 ?_]
    · simp
    all_goals
      rintro x ⟨⟨_, n, hn, rfl⟩, hx⟩
      refine (isRegular_intCast_of_ne_zero
        (nonZeroDivisors.ne_zero hn)).left.mul_left_eq_zero_iff.1 ?_
      simpa [Submonoid.smul_def] using hx

end Localization

end TauCeti
