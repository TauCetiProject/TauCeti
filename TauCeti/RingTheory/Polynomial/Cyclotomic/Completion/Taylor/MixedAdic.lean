/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.AdjoinRoot
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.MixedAdic
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Comaximal
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Naturality
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Singleton

/-!
# The Taylor chart of an adic completion at a cyclotomic polynomial

Let `R` be complete for an ideal `J`, let `Φ_n` be separable over `R`, let `A_n = R[q]/(Φ_n)` and
let `z_n ∈ A_n` be the class of `q`. The Taylor expansion `q ↦ z_n + X` is an isomorphism from the
`(Φ_n, J)`-adic completion of `R[q]` to `A_n⟦X⟧` (`TauCeti.CycloCompletion.mixedAdicTaylorEquiv`).

If `n` is a unit of `R`, then `Φ_n` is separable
(`Polynomial.separable_cyclotomic_of_isUnit`). So for a prime `p` not dividing `n` the chart is
`ℤ_p[q]^(p, Φ_n) ≃ A_n(ℤ_p)⟦X⟧`. It keeps all of `A_n(ℤ_p)`: modulo `p` the polynomial `Φ_n` may
split, for instance into linear factors for `n = 5` and `p = 11`, and only its separability is used.
Separability is needed: for `n = p = 3` the completion is `ℤ_3⟦q - 1⟧`, whose reduction modulo `3`
is a domain, while that of `A_3(ℤ_3)⟦X⟧` is not reduced. It can hold without `n` being a unit, as
for `Φ_2 = q + 1` over `ℤ_2`.

Let `S` be a set of orders containing `n` such that modulo `J` every `Φ_m` with `m ∈ S` divides a
power of `Φ_n`. Then `R[q]^S` is the `(Φ_n, J)`-adic completion, and the chart is the Taylor
expansion of `R[q]^S` at `z_n`, which is therefore bijective
(`TauCeti.CycloCompletion.taylorAt_root_bijective_of_forall_dvd_pow`). This applies to the
`p`-chain `S = {n p ^ k | k ≥ 0}` of a prime `p ∈ J`.

## Main definitions

* `TauCeti.CycloCompletion.mixedAdicTaylorEquiv`: the Taylor chart.

## Main results

* `TauCeti.CycloCompletion.mixedAdicTaylorEquiv_of`,
  `TauCeti.CycloCompletion.mixedAdicTaylorEquiv_of_X`: the chart on polynomials, and on `q`.
* `TauCeti.CycloCompletion.mixedAdicTaylorEquiv_mixedAdicEquiv`,
  `TauCeti.CycloCompletion.mixedAdicTaylorEquiv_mulPrimePowMixedAdicEquiv`: the chart is the Taylor
  expansion of the cyclotomic completion, in general and for a `p`-chain.
* `TauCeti.CycloCompletion.taylorAt_root_bijective_of_forall_dvd_pow`: the Taylor expansion of
  `R[q]^S` at `z_n` is bijective.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Lemma 2.12, p. 18. The
  printed proof takes `Φ_n` to be irreducible modulo `p`, which is not needed here.
* S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2, (14), p. 7.
-/

public section

open Polynomial Ideal AdjoinRoot

open scoped PowerSeries

namespace TauCeti.CycloCompletion

open PolyFamilyLimit

variable {R : Type*} [CommRing R] {S : Set ℕ} {n : ℕ} {J : Ideal R} [IsAdicComplete J R]

/-- Let `R` be `J`-adically complete, let `Φ_n` be separable over `R`, and let `n ∈ S`. If modulo
`J` every `Φ_m` with `m ∈ S` divides a power of `Φ_n`, the Taylor expansion of `R[q]^S` at the class
`z_n` of `q` in `A_n = R[q]/(Φ_n)` is a bijection onto `A_n⟦X⟧`. -/
theorem taylorAt_root_bijective_of_forall_dvd_pow (hn : n ∈ S)
    (hS : ∀ m ∈ S, ∃ k, cyclotomic m (R ⧸ J) ∣ cyclotomic n (R ⧸ J) ^ k)
    (hsep : (cyclotomic n R).Separable) :
    Function.Bijective (taylorAt hn _ (aeval_root_cyclotomic R R n)) := by
  have hnS : {n} ⊆ S := Set.singleton_subset_iff.2 hn
  convert (taylorAt_singleton_root_bijective hsep).comp
    (restrict_bijective_of_forall_dvd_pow hS hnS (Set.mem_singleton n)) using 1
  exact funext fun x ↦ (taylorAt_restrict hnS (Set.mem_singleton n) _ x).symm

variable (J) in
/-- **The Taylor chart.** Let `R` be `J`-adically complete and let `Φ_n` be separable over `R`, for
instance `n` a unit of `R`. The Taylor expansion `q ↦ z_n + X` at the class `z_n` of `q` in
`A_n = R[q]/(Φ_n)` is an isomorphism from the `(Φ_n, J)`-adic completion of `R[q]` to `A_n⟦X⟧`. -/
noncomputable def mixedAdicTaylorEquiv (hsep : (cyclotomic n R).Separable) :
    AdicCompletion (span {cyclotomic n R} ⊔ J.map C) R[X] ≃ₐ[R] (AdjoinRoot (cyclotomic n R))⟦X⟧ :=
  (mixedAdicEquiv (Set.mem_singleton n) fun _ hm ↦ ⟨1, by simp [Set.mem_singleton_iff.1 hm]⟩).symm
    |>.trans (AlgEquiv.ofBijective _ (taylorAt_singleton_root_bijective hsep))

/-- The chart carries the image of `x ∈ R[q]^S` in the `(Φ_n, J)`-adic completion to the Taylor
expansion of `x` at `z_n`. -/
@[simp]
theorem mixedAdicTaylorEquiv_mixedAdicEquiv (hn : n ∈ S)
    (hS : ∀ m ∈ S, ∃ k, cyclotomic m (R ⧸ J) ∣ cyclotomic n (R ⧸ J) ^ k)
    (hsep : (cyclotomic n R).Separable) (x : CycloCompletion R S) :
    mixedAdicTaylorEquiv J hsep (mixedAdicEquiv hn hS x) =
      taylorAt hn _ (aeval_root_cyclotomic R R n) x := by
  have hnS : {n} ⊆ S := Set.singleton_subset_iff.2 hn
  rw [mixedAdicTaylorEquiv, AlgEquiv.trans_apply,
    ← mixedAdicEquiv_restrict hS hnS (Set.mem_singleton n), AlgEquiv.symm_apply_apply,
    AlgEquiv.ofBijective_apply, taylorAt_restrict]

/-- The chart carries the image of `x ∈ R[q]^S`, for a `p`-chain `S = {n p ^ k | k ≥ 0}`, in the
`(Φ_n, J)`-adic completion to the Taylor expansion of `x` at `z_n`. -/
@[simp]
theorem mixedAdicTaylorEquiv_mulPrimePowMixedAdicEquiv {p : ℕ} (hp : p.Prime) (hpJ : (p : R) ∈ J)
    (hsep : (cyclotomic n R).Separable) (x : CycloCompletion R (Set.range fun k ↦ n * p ^ k)) :
    mixedAdicTaylorEquiv J hsep (mulPrimePowMixedAdicEquiv n hp hpJ x) =
      taylorAt (Set.mem_range.2 ⟨0, by simp⟩) _ (aeval_root_cyclotomic R R n) x := by
  rw [mulPrimePowMixedAdicEquiv_eq_mixedAdicEquiv hp hpJ (Set.mem_range.2 ⟨0, by simp⟩)
    (exists_cyclotomic_dvd_pow_of_mem_range_mul_prime_pow n hp hpJ),
    mixedAdicTaylorEquiv_mixedAdicEquiv]

/-- The chart carries a polynomial to its Taylor expansion at `z_n`. -/
@[simp]
theorem mixedAdicTaylorEquiv_of (hsep : (cyclotomic n R).Separable) (f : R[X]) :
    mixedAdicTaylorEquiv J hsep (AdicCompletion.of _ R[X] f) =
      (taylor (root (cyclotomic n R)) (f.map (AdjoinRoot.of (cyclotomic n R))) :
        (AdjoinRoot (cyclotomic n R))⟦X⟧) := by
  rw [mixedAdicTaylorEquiv, AlgEquiv.trans_apply, mixedAdicEquiv_symm_of,
    AlgEquiv.ofBijective_apply, taylorAt_fromPoly, AdjoinRoot.algebraMap_eq]

/-- The chart carries `q` to `z_n + X`. -/
theorem mixedAdicTaylorEquiv_of_X (hsep : (cyclotomic n R).Separable) :
    mixedAdicTaylorEquiv J hsep (AdicCompletion.of _ R[X] X) =
      PowerSeries.C (root (cyclotomic n R)) + PowerSeries.X := by
  simp [add_comm]

/-- The inverse chart carries the Taylor expansion of a polynomial at `z_n` to the polynomial. -/
@[simp]
theorem mixedAdicTaylorEquiv_symm_taylor (hsep : (cyclotomic n R).Separable) (f : R[X]) :
    (mixedAdicTaylorEquiv J hsep).symm
        (taylor (root (cyclotomic n R)) (f.map (AdjoinRoot.of (cyclotomic n R))) :
          (AdjoinRoot (cyclotomic n R))⟦X⟧) = AdicCompletion.of _ R[X] f := by
  rw [AlgEquiv.symm_apply_eq, mixedAdicTaylorEquiv_of]

end TauCeti.CycloCompletion
