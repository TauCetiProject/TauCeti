/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Basic

import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Naturality
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Restrict.Intersection
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Injective
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Singleton

/-!
# The Habiro ring as an intersection of divisor completions in a power series ring

Let `ζ` be a root of the cyclotomic polynomial `Φ_m`, `m > 0`, in an `R`-algebra `B`. The Taylor
expansion at `ζ` maps the completion `R[q]^{ℕ_{>0}}` at all positive orders, and the completion
`R[q]^{D(N)}` at the divisors of each multiple `N > 0` of `m`, to `B⟦X⟧`, `X = q - ζ`. This file
shows that the image of the full completion is the intersection of the images of these divisor
completions. Over `ℤ` and at `ζ = 1` this describes the Habiro ring inside `ℤ⟦q - 1⟧`: a power
series in `q - 1` is the expansion of an element of `ℤ[q]^{ℕ_{>0}}` exactly when, for every
`N > 0`, it is the expansion of an element of the completion of `ℤ[q]` at the divisors of `N`.

The expansions factor through the completion `R[q]^{m}` at the single order `m`, where the
statement is `TauCeti.CycloCompletion.range_restrict_pos_eq_iInf`. Images under an injective map
commute with intersections, so the theorem holds whenever the expansion of `R[q]^{m}` at `ζ` is
injective. This is so over a domain contained in `B` that is separated at every odd prime dividing
`m`, and at `2` if `4 ∣ m`, by Habiro's rigidity theorem
`TauCeti.CycloCompletion.taylorAt_injective`; over a ring contained in `B` and in a field over which
`Φ_m` is irreducible, by `TauCeti.CycloCompletion.taylorAt_injective_of_irreducible`; and over every
ring at `m = 1`, `ζ = 1`.

## Main results

* `TauCeti.CycloCompletion.range_taylorAt_pos_eq_iInf_of_injective`: the general statement.
* `TauCeti.CycloCompletion.range_taylorAt_pos_eq_iInf`: at any root of `Φ_m`, over a domain in which
  each prime is invertible or that is separated for it, and that is separated at the odd primes
  dividing `m`, and at `2` if `4 ∣ m`.
* `TauCeti.CycloCompletion.range_taylorAt_one_eq_iInf`: at `ζ = 1`, over any ring in which each
  prime is invertible or that is separated for it.
* `TauCeti.CycloCompletion.range_taylorAt_one_int_eq_iInf`: the Habiro ring is the intersection of
  the integral divisor completions inside `ℤ⟦q - 1⟧`.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, §3.2, Theorem 4.1 and Corollary 4.1, pp. 1135–1136, for the restriction maps
  and their injectivity, and Theorem 5.2, for the expansion at a root of unity.
-/

public section

open Polynomial

namespace TauCeti

namespace CycloCompletion

variable {R : Type*} [CommRing R]

/-- Let every prime be invertible in `R` or `R` be separated for it, and let `ζ` be a root of `Φ_m`,
`m > 0`, such that the Taylor expansion at `ζ` of the completion at the single order `m` is
injective. Then the image in `B⟦X⟧` of the completion at all positive orders is the intersection of
the images of the completions at the divisors of `N`, over the `N` having `m` as a divisor. -/
theorem range_taylorAt_pos_eq_iInf_of_injective
    (hR : ∀ p : ℕ, p.Prime → IsUnit (p : R) ∨ IsHausdorff (Ideal.span {(p : R)}) R) {m : ℕ}
    (hm : 0 < m) {B : Type*} [CommRing B] [Algebra R B] {ζ : B}
    (hζ : aeval ζ (cyclotomic m R) = 0)
    (hinj : Function.Injective (taylorAt (Set.mem_singleton m) ζ hζ)) :
    (taylorAt (S := {n | 0 < n}) hm ζ hζ).range =
      ⨅ N : {N : ℕ // m ∈ (N.divisors : Set ℕ)}, (taylorAt N.property ζ hζ).range := by
  have hfac {S : Set ℕ} (hmS : m ∈ S) : (taylorAt hmS ζ hζ).range =
      (restrict R (Set.singleton_subset_iff.2 hmS)).range.map
        (taylorAt (Set.mem_singleton m) ζ hζ) := by
    rw [← AlgHom.range_comp]
    congr 1
    ext1 x
    rw [AlgHom.comp_apply, taylorAt_restrict]
  have : Nonempty {N : ℕ // {m} ⊆ (N.divisors : Set ℕ)} := ⟨⟨m, by simpa using hm.ne'⟩⟩
  rw [hfac (S := {n | 0 < n}) hm,
    range_restrict_pos_eq_iInf hR (Set.finite_singleton m) (Set.singleton_subset_iff.2 hm),
    Algebra.map_iInf _ hinj]
  exact (Equiv.subtypeEquivRight fun N ↦ Set.singleton_subset_iff).iInf_congr
    fun N ↦ hfac (Set.singleton_subset_iff.1 N.property)

/-- **The full completion is the intersection of the divisor completions in `B⟦X⟧`.** Let `R` be a
domain such that every prime is invertible in `R` or `R` is separated for it, and let `m > 0` be
such that `R` is separated for every odd prime dividing `m`, and for `2` if `4 ∣ m`. Let `ζ` be a
root of `Φ_m` in an `R`-algebra `B` containing `R`. Then the image of the Taylor expansion at `ζ` of
the completion at all positive orders is the intersection of the images of the completions at the
divisors of `N`, over the `N` having `m` as a divisor. -/
theorem range_taylorAt_pos_eq_iInf [IsDomain R]
    (hR : ∀ p : ℕ, p.Prime → IsUnit (p : R) ∨ IsHausdorff (Ideal.span {(p : R)}) R) {m : ℕ}
    (hm : 0 < m)
    (hsep : ∀ p : ℕ, p.Prime → p ∣ m → (p ≠ 2 ∨ 4 ∣ m) → IsHausdorff (Ideal.span {(p : R)}) R)
    {B : Type*} [CommRing B] [Algebra R B] [FaithfulSMul R B] {ζ : B}
    (hζ : aeval ζ (cyclotomic m R) = 0) :
    (taylorAt (S := {n | 0 < n}) hm ζ hζ).range =
      ⨅ N : {N : ℕ // m ∈ (N.divisors : Set ℕ)}, (taylorAt N.property ζ hζ).range :=
  range_taylorAt_pos_eq_iInf_of_injective hR hm hζ
    (taylorAt_injective (Relation.isChainConnectedOn_singleton _) (Set.mem_singleton m) hsep hζ)

/-- **The full completion is the intersection of the divisor completions in `R⟦X⟧`, `X = q - 1`.**
Let every prime be invertible in `R` or `R` be separated for it. Then the image of the Taylor
expansion at `1` of the completion at all positive orders is the intersection, over all `N > 0`, of
the images of the completions at the divisors of `N`. -/
theorem range_taylorAt_one_eq_iInf
    (hR : ∀ p : ℕ, p.Prime → IsUnit (p : R) ∨ IsHausdorff (Ideal.span {(p : R)}) R) :
    (taylorAt (S := {n | 0 < n}) (n := 1) Nat.one_pos (1 : R) (by simp)).range =
      ⨅ N : ℕ+, (taylorAt (R := R) (S := ((N : ℕ).divisors : Set ℕ)) (n := 1)
        (Nat.one_mem_divisors.2 N.ne_zero) (1 : R) (by simp)).range := by
  have hinj : Function.Injective (taylorAt (R := R) (Set.mem_singleton 1) (1 : R) (by simp)) :=
    taylorAt_singleton_injective _
      (fun p hp ↦ by rw [cyclotomic_one, ← C_1, dvd_iff_isRoot]; simpa using hp) (by simp)
  rw [range_taylorAt_pos_eq_iInf_of_injective hR Nat.one_pos _ hinj]
  let e (N : ℕ+) : {N : ℕ // 1 ∈ (N.divisors : Set ℕ)} := ⟨N, Nat.one_mem_divisors.2 N.ne_zero⟩
  have he : Function.Surjective e := fun N ↦
    ⟨⟨N, Nat.pos_of_ne_zero (Nat.one_mem_divisors.1 N.property)⟩, rfl⟩
  exact (he.iInf_congr e fun _ ↦ rfl).symm

/-- **The Habiro ring is the intersection of the integral divisor completions in `ℤ⟦q - 1⟧`.** A
power series over `ℤ` is the Taylor expansion at `1` of an element of the completion of `ℤ[q]` at
all positive orders exactly when, for every `N > 0`, it is that of an element of the completion of
`ℤ[q]` at the divisors of `N`. -/
theorem range_taylorAt_one_int_eq_iInf :
    (taylorAt (S := {n | 0 < n}) (n := 1) Nat.one_pos (1 : ℤ) (by simp)).range =
      ⨅ N : ℕ+, (taylorAt (R := ℤ) (S := ((N : ℕ).divisors : Set ℕ)) (n := 1)
        (Nat.one_mem_divisors.2 N.ne_zero) (1 : ℤ) (by simp)).range :=
  range_taylorAt_one_eq_iInf fun _ hp ↦ .inr hp.isHausdorff_int_span_singleton

end CycloCompletion

end TauCeti
