/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Nat.Multiplicity
public import Mathlib.RingTheory.Polynomial.Eisenstein.Distinguished
import Mathlib.RingTheory.IntegralClosure.GoingDown
import TauCeti.Algebra.Polynomial.Degree.Map

/-!
# The polynomial `(1 + X) ^ n - 1`

The polynomial `(1 + X) ^ n - 1` over a ring `R` is monic of degree `n` for `n ≠ 0`,
with constant coefficient `0` and, for `0 < k`, `k`-th coefficient the binomial coefficient
`n.choose k`. Over a commutative ring, when `n = p ^ m` is a power of a prime `p`, every
binomial coefficient `(p ^ m).choose k` with `0 < k < p ^ m` is divisible by `p`, so the
polynomial is *distinguished* at every ideal `I` containing `p`: monic with all non-leading
coefficients in `I`. Over the `p`-adic integers, or any complete local ring of residue
characteristic `p`, this is the shape of divisor for which Mathlib's Weierstrass division is
available.

This is the polynomial cutting out the finite levels of the power-series coordinate on the
completed group algebra `ℤ_p[[Γ]]` of a procyclic pro-`p` group `Γ`: at a level `Γ ⧸ U` of order
`p ^ m`, the class of the topological generator satisfies `σ ^ (p ^ m) = 1`, so
`(1 + X) ^ (p ^ m) - 1` vanishes at `X = σ - 1`.

For a general polynomial `F` distinguished at an ideal `I` with `I ^ e ⊆ (a)`, every root `t` of
`F` in an `O`-algebra `S` satisfies `t ^ deg F ∈ I S`, hence `a ∣ t ^ (deg F * e)` in `S`.
Distinguished polynomials at `I` are closed under finite products, including the empty product `1`.

## Main results

* `TauCeti.Polynomial.monic_one_add_X_pow_sub_one`: `(1 + X) ^ n - 1` is monic for `n ≠ 0`.
* `TauCeti.Polynomial.natDegree_one_add_X_pow_sub_one`: `(1 + X) ^ n - 1` has `natDegree` equal
  to `n` (at `n = 0` the polynomial is `0`, whose `natDegree` is `0` by convention).
* `TauCeti.Polynomial.isDistinguishedAt_one_add_X_pow_sub_one`: `(1 + X) ^ (p ^ m) - 1` is
  distinguished at every ideal containing `p`.
* `TauCeti.Polynomial.isDistinguishedAt_X_sub_C`: `X - a` is distinguished at every ideal
  containing `a`.
* `Polynomial.IsDistinguishedAt.algebraMap_dvd_pow_of_aeval_eq_zero`: a root `t` of a polynomial
  `F` distinguished at `I`, with `I ^ e ⊆ (a)`, satisfies `a ∣ t ^ (deg F * e)`.
* `Polynomial.IsDistinguishedAt.of_dvd`: a monic divisor of a polynomial distinguished at a radical
  ideal is distinguished at that ideal.
* `Polynomial.isDistinguishedAt_one`, `Polynomial.IsDistinguishedAt.pow`,
  `Polynomial.isDistinguishedAt_prod`: `1`, powers and finite products of distinguished
  polynomials are distinguished.
* `Polynomial.isDistinguishedAt_ker_iff_monic_and_map_eq_X_pow`: a polynomial is distinguished
  at the kernel of a ring homomorphism `φ` if and only if it is monic and `φ` maps it to
  `X ^ natDegree`; for instance, over a local ring, distinguished at the maximal ideal means monic
  and reducing to `X ^ natDegree` in the residue field.
-/

public section

namespace TauCeti

open Polynomial

namespace Polynomial

variable {R : Type*}

section Ring

variable [Ring R]

/-- The polynomial `(1 + X) ^ n - 1` has `natDegree` equal to `n`. For `n ≠ 0` this is its
degree; at `n = 0` the polynomial is `0`, whose `natDegree` is `0` by convention. -/
@[simp]
theorem natDegree_one_add_X_pow_sub_one [Nontrivial R] (n : ℕ) :
    ((1 + X) ^ n - 1 : R[X]).natDegree = n := by
  simpa [add_comm] using
    (natDegree_sub_C (p := (X + C (1 : R)) ^ n) (a := 1)).trans
      (natDegree_pow_X_add_C n 1)

/-- The polynomial `(1 + X) ^ n - 1` is monic for `n ≠ 0`. -/
theorem monic_one_add_X_pow_sub_one {n : ℕ} (hn : n ≠ 0) : ((1 + X) ^ n - 1 : R[X]).Monic := by
  nontriviality R
  rw [Monic, leadingCoeff, natDegree_one_add_X_pow_sub_one]
  simp [coeff_one_add_X_pow, coeff_one, hn]

end Ring

variable [CommRing R]

/-- **`(1 + X) ^ (p ^ m) - 1` is a distinguished polynomial at every ideal containing `p`**, for a
prime `p`: it is monic, its constant coefficient is `0`, and its other non-leading coefficients are
the binomial coefficients `(p ^ m).choose k` with `0 < k < p ^ m`, which `p` divides. -/
theorem isDistinguishedAt_one_add_X_pow_sub_one {p : ℕ} (hp : p.Prime) {I : Ideal R}
    (hI : (p : R) ∈ I) (m : ℕ) : ((1 + X) ^ p ^ m - 1 : R[X]).IsDistinguishedAt I := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨⟨fun hk ↦ by simp [natDegree_of_subsingleton] at hk⟩, monic_of_subsingleton _⟩
  refine ⟨⟨fun {k} hk ↦ ?_⟩, monic_one_add_X_pow_sub_one (pow_ne_zero m hp.ne_zero)⟩
  rw [natDegree_one_add_X_pow_sub_one] at hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp [coeff_one_add_X_pow]
  · rw [coeff_sub, coeff_one_add_X_pow, coeff_one, ite_eq_right hk0.ne', sub_zero]
    exact I.mem_of_dvd (Nat.cast_dvd_cast (hp.dvd_choose_pow hk0.ne' hk.ne)) hI

/-- `X - a` is distinguished at every ideal containing `a`. -/
theorem isDistinguishedAt_X_sub_C {I : Ideal R} {a : R} (ha : a ∈ I) :
    (X - C a).IsDistinguishedAt I where
  mem {n} hn := by
    obtain rfl : n = 0 := by have := natDegree_X_sub_C_le a; omega
    simpa using ha
  monic := monic_X_sub_C a

end Polynomial

end TauCeti

namespace Polynomial

/-- If a ring homomorphism `φ` maps `p` to `X ^ n`, then every coefficient of `p` other than the
`n`-th lies in the kernel of `φ`. -/
theorem coeff_mem_ker_of_map_eq_X_pow {R S : Type*} [Semiring R] [Semiring S] {φ : R →+* S}
    {p : R[X]} {n i : ℕ} (hp : p.map φ = X ^ n) (hi : i ≠ n) : p.coeff i ∈ RingHom.ker φ := by
  rw [RingHom.mem_ker, ← coeff_map, hp, coeff_X_pow, ite_eq_right hi]

variable {R : Type*} [CommRing R] {I : Ideal R}

/-- The constant polynomial `1` is distinguished at every ideal. -/
theorem isDistinguishedAt_one : (1 : R[X]).IsDistinguishedAt I :=
  ⟨⟨fun hn ↦ by simp at hn⟩, monic_one⟩

/-- A power of a distinguished polynomial is distinguished. -/
theorem IsDistinguishedAt.pow {f : R[X]} (hf : f.IsDistinguishedAt I) (n : ℕ) :
    (f ^ n).IsDistinguishedAt I := by
  induction n with
  | zero => exact pow_zero f ▸ isDistinguishedAt_one
  | succ n ih => exact pow_succ f n ▸ ih.mul hf

/-- A finite product of distinguished polynomials is distinguished. -/
theorem isDistinguishedAt_prod {ι : Type*} {s : Finset ι} {f : ι → R[X]}
    (hf : ∀ i ∈ s, (f i).IsDistinguishedAt I) : (∏ i ∈ s, f i).IsDistinguishedAt I :=
  Finset.prod_induction f (·.IsDistinguishedAt I) (fun _ _ ↦ IsDistinguishedAt.mul)
    isDistinguishedAt_one hf

/-- A polynomial is distinguished at the kernel of a ring homomorphism `φ` exactly when it is monic
and `φ` maps it to `X ^ natDegree`. For the quotient map by an ideal `I`, whose kernel is `I`, the
forward direction is Mathlib's `Polynomial.IsDistinguishedAt.map_eq_X_pow`. -/
theorem isDistinguishedAt_ker_iff_monic_and_map_eq_X_pow {S : Type*} [Semiring S] {φ : R →+* S}
    {p : R[X]} : p.IsDistinguishedAt (RingHom.ker φ) ↔ p.Monic ∧ p.map φ = X ^ p.natDegree :=
  ⟨fun h ↦ ⟨h.monic, h.monic.map_eq_X_pow_of_map_coeff_eq_zero fun _ hi ↦
      RingHom.mem_ker.1 (h.mem hi)⟩,
    fun ⟨hm, hp⟩ ↦ ⟨⟨fun hi ↦ coeff_mem_ker_of_map_eq_X_pow hp hi.ne⟩, hm⟩⟩

end Polynomial

namespace Polynomial.IsDistinguishedAt

variable {O : Type*} [CommRing O] {I : Ideal O} {F : O[X]}

/-- If `F` is distinguished at `I` and `I ^ e ⊆ (a)`, then for every root `t` of `F` in an
`O`-algebra `S`, the image of `a` in `S` divides `t ^ (deg F * e)`. -/
theorem algebraMap_dvd_pow_of_aeval_eq_zero (hF : F.IsDistinguishedAt I) {a : O} {e : ℕ}
    (hI : I ^ e ≤ Ideal.span {a}) {S : Type*} [CommRing S] [Algebra O S] {t : S}
    (ht : aeval t F = 0) : algebraMap O S a ∣ t ^ (F.natDegree * e) := by
  have h := hF.toIsWeaklyEisensteinAt.pow_natDegree_le_of_aeval_zero_of_monic_mem_map ht
    hF.monic F.natDegree natDegree_map_le
  have h' : t ^ (F.natDegree * e) ∈ (Ideal.span {a}).map (algebraMap O S) := by
    rw [pow_mul]
    exact Ideal.map_mono hI (Ideal.map_pow (algebraMap O S) I e ▸ Ideal.pow_mem_pow h e)
  rwa [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at h'

/-- A monic divisor of a polynomial distinguished at a radical ideal is distinguished at that
ideal. Follows from Mathlib's `Polynomial.coeff_mem_radical_span_coeff_of_dvd`. -/
theorem of_dvd {P : Ideal O} (hP : P.IsRadical) {f g : O[X]} (hg : g.IsDistinguishedAt P)
    (hf : f.Monic) (hfg : f ∣ g) : f.IsDistinguishedAt P := by
  refine ⟨⟨fun {i} hi ↦ ?_⟩, hf⟩
  have hle : (Ideal.span { g.coeff j | j < g.natDegree }).radical ≤ P :=
    hP.radical_le_iff.2 (Ideal.span_le.2 (by rintro _ ⟨_, hj, rfl⟩; exact hg.mem hj))
  exact hle (coeff_mem_radical_span_coeff_of_dvd g f hg.monic hf hfg i hi.ne)

end Polynomial.IsDistinguishedAt
