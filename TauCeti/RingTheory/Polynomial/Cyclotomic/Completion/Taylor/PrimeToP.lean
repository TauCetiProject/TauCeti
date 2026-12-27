/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.AdjoinRoot
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Basic
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Reexpansion
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Comaximal
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Comaximal
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Naturality
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.MixedAdic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Separable

/-!
# Taylor expansions of the Habiro ring over a `p`-adically complete ring

Let `p` be a prime and let `R` be a `p`-adically complete ring, for instance `R = ℤ_p`. For an order
`m` let `A_m = R[q]/(Φ_m)` and let `z_m ∈ A_m` be the class of `q`. This file describes the
completion `R[q]^{>0}` at all positive orders by its Taylor expansions at the `z_m`.

* **Prime-to-`p` seeds.** The expansions at the orders prime to `p` form an isomorphism
  `R[q]^{>0} ≃ ∏_{p ∤ m} A_m⟦X⟧` (`TauCeti.CycloCompletion.primeToPTaylorEquiv`). Indeed, every
  prime `ℓ ≠ p` is a unit of `R`, so the positive orders split into the `p`-chains
  `{m p ^ k | k ≥ 0}`, `p ∤ m`, with coprime cyclotomic polynomials across chains. The completion at
  one chain is `A_m⟦X⟧`, as `Φ_m` is separable over `R`.
* **All orders.** The expansion at `p m` is determined by the one at `m`, by the re-expansion
  `TauCeti.cyclotomicReexpand` along `m → p m`. A family of power series `f_m ∈ A_m⟦X⟧`, for all
  `m ≥ 1`, is the family of expansions of an element of `R[q]^{>0}` exactly when the re-expansion of
  `f_m` is `f_{p m}` for all `m`
  (`TauCeti.CycloCompletion.exists_forall_taylorAt_eq_iff_cyclotomicReexpand`).

The algebras `A_m` are the full cyclotomic algebras, which need not be domains: `Φ_5` has four
linear factors over `ℤ_11`, and expanding at only one of its roots in `ℤ_11` loses information.

## Main definitions

* `TauCeti.CycloCompletion.primeToPTaylorEquiv`: the isomorphism `R[q]^{>0} ≃ ∏_{p ∤ m} A_m⟦X⟧`.

## Main results

* `TauCeti.CycloCompletion.primeToPTaylorEquiv_apply`,
  `TauCeti.CycloCompletion.taylorAt_primeToPTaylorEquiv_symm`: its components are the Taylor
  expansions.
* `TauCeti.CycloCompletion.eq_of_forall_not_dvd_taylorAt_eq`: if `R` is only `p`-adically
  separated, an element of `R[q]^{>0}` is still determined by its expansions at the orders prime
  to `p`.
* `TauCeti.CycloCompletion.exists_forall_taylorAt_eq_iff_cyclotomicReexpand`: the image of the
  expansions at all orders.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2, (14), p. 7.
* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Lemma 2.12, p. 18.
-/

public section

open Polynomial Ideal

open scoped PowerSeries

namespace TauCeti.CycloCompletion

variable (R : Type*) [CommRing R] (p : ℕ) [hp : Fact p.Prime] [IsAdicComplete (span {(p : R)}) R]

include hp

private theorem isCoprime_cyclotomic_of_mem_range_mul_prime_pow (m n : {m : ℕ // ¬p ∣ m})
    (hmn : m ≠ n) :
    ∀ a ∈ Set.range fun k ↦ (m : ℕ) * p ^ k, ∀ b ∈ Set.range fun k ↦ (n : ℕ) * p ^ k,
      IsCoprime (cyclotomic a R) (cyclotomic b R) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  have hu (k : {m : ℕ // ¬p ∣ m}) : IsUnit ((k : ℕ) : R) :=
    Ring.isUnit_natCast_of_coprime_of_mem_jacobson
      (IsAdicComplete.le_jacobson _ (mem_span_singleton_self _))
      (hp.out.coprime_iff_not_dvd.2 k.property)
  exact isCoprime_cyclotomic_mul_prime_pow_of_ne hp.out (hu m) (hu n) m.property n.property
    (Subtype.coe_injective.ne hmn) i j

omit hp in
private theorem pos_of_not_dvd (m : {m : ℕ // ¬p ∣ m}) : 0 < (m : ℕ) :=
  Nat.pos_of_ne_zero fun h ↦ m.property (h ▸ dvd_zero p)

private theorem range_mul_prime_pow_subset (m : {m : ℕ // ¬p ∣ m}) :
    (Set.range fun k ↦ (m : ℕ) * p ^ k) ⊆ {n | 0 < n} := by
  rintro _ ⟨k, rfl⟩
  exact Nat.mul_pos (pos_of_not_dvd p m) (pow_pos hp.out.pos k)

private theorem subset_iUnion_range_mul_prime_pow :
    {n | 0 < n} ⊆ ⋃ m : {m : ℕ // ¬p ∣ m}, Set.range fun k ↦ (m : ℕ) * p ^ k := fun n hn ↦ by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.out.ne_one
  exact Set.mem_iUnion.2 ⟨⟨m, hm⟩, k, mul_comm _ _⟩

private theorem taylorAt_range_mul_prime_pow_bijective (m : {m : ℕ // ¬p ∣ m}) :
    Function.Bijective (taylorAt (S := Set.range fun k ↦ (m : ℕ) * p ^ k) ⟨0, by simp⟩ _
      (aeval_root_cyclotomic R R m)) :=
  taylorAt_root_bijective_of_forall_dvd_pow _
    (exists_cyclotomic_dvd_pow_of_mem_range_mul_prime_pow _ hp.out
      (mem_span_singleton_self (p : R)))
    (separable_cyclotomic_of_isUnit (Ring.isUnit_natCast_of_coprime_of_mem_jacobson
      (IsAdicComplete.le_jacobson _ (mem_span_singleton_self _))
      (hp.out.coprime_iff_not_dvd.2 m.property)))

/-- **The prime-to-`p` Taylor splitting.** Let `R` be a `p`-adically complete ring. The Taylor
expansions at the classes `z_m` of `q` in `A_m = R[q]/(Φ_m)`, for the orders `m` not divisible by
`p`, form an isomorphism `R[q]^{>0} ≃ ∏_{p ∤ m} A_m⟦X⟧`. -/
noncomputable def primeToPTaylorEquiv :
    CycloCompletion R {n | 0 < n} ≃ₐ[R]
      ∀ m : {m : ℕ // ¬p ∣ m}, (AdjoinRoot (cyclotomic (m : ℕ) R))⟦X⟧ :=
  (comaximalEquiv (isCoprime_cyclotomic_of_mem_range_mul_prime_pow R p)
    (range_mul_prime_pow_subset p) (subset_iUnion_range_mul_prime_pow p)).toAlgEquiv.trans
      (AlgEquiv.piCongrRight fun m ↦
        AlgEquiv.ofBijective _ (taylorAt_range_mul_prime_pow_bijective R p m))

/-- The components of the splitting are the Taylor expansions. -/
@[simp]
theorem primeToPTaylorEquiv_apply (x : CycloCompletion R {n | 0 < n}) (m : {m : ℕ // ¬p ∣ m}) :
    primeToPTaylorEquiv R p x m =
      taylorAt (S := {n | 0 < n})
        (Nat.pos_of_ne_zero fun h : (m : ℕ) = 0 ↦ m.property (h ▸ dvd_zero p)) _
        (aeval_root_cyclotomic R R m) x := by
  simp only [primeToPTaylorEquiv, AlgEquiv.trans_apply, AlgEquiv.piCongrRight_apply,
    ContinuousAlgEquiv.coe_toAlgEquiv, comaximalEquiv_apply, AlgEquiv.ofBijective_apply]
  exact taylorAt_restrict (range_mul_prime_pow_subset p m) _ _ x

/-- The element of `R[q]^{>0}` with prescribed Taylor expansions at the orders prime to `p`. -/
@[simp]
theorem taylorAt_primeToPTaylorEquiv_symm
    (y : ∀ m : {m : ℕ // ¬p ∣ m}, (AdjoinRoot (cyclotomic (m : ℕ) R))⟦X⟧) {m : ℕ} (hm : 0 < m)
    (hpm : ¬p ∣ m) :
    taylorAt (S := {n | 0 < n}) hm _ (aeval_root_cyclotomic R R m)
      ((primeToPTaylorEquiv R p).symm y) = y ⟨m, hpm⟩ := by
  rw [← primeToPTaylorEquiv_apply R p _ ⟨m, hpm⟩, AlgEquiv.apply_symm_apply]

variable {R} in
omit [IsAdicComplete (span {(p : R)}) R] in
/-- Over a `p`-adically separated ring, for instance `ℤ` or `ℤ_p`, an element of `R[q]^{>0}` is
determined by its Taylor expansions at the orders not divisible by `p`. -/
theorem eq_of_forall_not_dvd_taylorAt_eq [IsHausdorff (span {(p : R)}) R]
    {x y : CycloCompletion R {n | 0 < n}}
    (h : ∀ (m : ℕ) (hm : 0 < m), ¬p ∣ m →
      taylorAt (S := {n | 0 < n}) hm _ (aeval_root_cyclotomic R R m) x =
        taylorAt (S := {n | 0 < n}) hm _ (aeval_root_cyclotomic R R m) y) : x = y := by
  -- The coefficients embed into the `p`-adic completion `R'`, over which the expansions at the
  -- orders prime to `p` are the components of an isomorphism.
  let R' := AdicCompletion (span {(p : R)}) R
  refine map_injective (φ := algebraMap R R') (AdicCompletion.of_injective _ R) _
    ((primeToPTaylorEquiv R' p).injective (funext fun m ↦ ?_))
  rw [primeToPTaylorEquiv_apply, primeToPTaylorEquiv_apply, taylorAt_map_algebraMap,
    taylorAt_map_algebraMap, taylorAt_eq_map_taylorAt_root, h m _ m.property,
    ← taylorAt_eq_map_taylorAt_root]

variable {R} in
/-- **The image of the Taylor expansions at all orders.** Let `R` be a `p`-adically complete ring,
and let `f` be a family of power series `f_m ∈ A_m⟦X⟧`, `A_m = R[q]/(Φ_m)`, for `m ≥ 1`. There is
an element of `R[q]^{>0}` whose Taylor expansion at the class of `q` in `A_m` is `f_m` for all `m`
exactly when, for all `m`, the re-expansion of `f_m` along `m → p m` is `f_{p m}`. -/
theorem exists_forall_taylorAt_eq_iff_cyclotomicReexpand
    {f : ∀ m : ℕ+, (AdjoinRoot (cyclotomic (m : ℕ) R))⟦X⟧} :
    (∃ x : CycloCompletion R {n | 0 < n},
        ∀ m : ℕ+, taylorAt m.pos _ (aeval_root_cyclotomic R R m) x = f m) ↔
      ∀ (m n : ℕ+) (h : (n : ℕ) = p * m), cyclotomicReexpand R p h (f m) = f n := by
  refine ⟨fun ⟨x, hx⟩ m n h ↦ ?_, fun hf ↦ ?_⟩
  · rw [← hx m, ← hx n]
    exact cyclotomicReexpand_taylorAt p h _ _ x
  -- The components of `f` at the orders prime to `p` determine the only candidate `x`.
  · let x := (primeToPTaylorEquiv R p).symm fun m ↦ f ⟨m, pos_of_not_dvd p m⟩
    refine ⟨x, fun n ↦ ?_⟩
    induction n using PNat.strongInductionOn with | _ n ih
    by_cases hpn : p ∣ n
    · obtain ⟨m, hm⟩ := hpn
      lift m to ℕ+ using Nat.pos_of_ne_zero fun h ↦ n.ne_zero (by rw [hm, h, mul_zero])
      have hmn : m < n := by
        rw [← PNat.coe_lt_coe, hm]
        exact lt_mul_left m.pos hp.out.one_lt
      rw [← hf m n hm, ← ih m hmn]
      exact (cyclotomicReexpand_taylorAt p hm _ _ x).symm
    · exact taylorAt_primeToPTaylorEquiv_symm R p _ n.pos hpn

end TauCeti.CycloCompletion
