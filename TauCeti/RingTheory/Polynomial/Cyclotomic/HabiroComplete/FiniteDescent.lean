/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.HabiroComplete
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Adjacency
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Fracture
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Invertible
import TauCeti.RingTheory.Polynomial.Cyclotomic.Comaximal

/-!
# Finite cyclotomic descent for derived completions

Let `R` be a commutative ring and `m ≥ 1`. Since `X ^ m - 1` is the product of the cyclotomic
polynomials `Φ_d` with `d ∣ m`, the closed subset `X ^ m = 1` of `Spec R[X]` is covered by the
finitely many closed subsets `Φ_d = 0`. This file describes the derived completion `L_m` of an
object `M` of `D(R[X])` along `X ^ m - 1` by its derived completions along products of the `Φ_d`.

* **The pieces detect isomorphisms.** A morphism becomes an isomorphism after derived completion
  along `X ^ m - 1` if and only if it does so after derived completion along every `Φ_d` with
  `d ∣ m` (`TauCeti.isIso_derivedCompletionAt_X_pow_sub_one_map_iff`). The same holds for the Habiro
  completion and all `d ≥ 1` (`TauCeti.isIso_derivedCompletionAt_xPowSubOneSubmonoid_map_iff`).
* **Two pieces glue.** Let the divisors of `m` be the union of two sets `s` and `t`. Write `L_s` and
  `L_t` for the derived completions along `∏ d ∈ s, Φ_d` and `∏ d ∈ t, Φ_d`. Then there is a
  distinguished triangle `L_m M ⟶ L_s M ⊞ L_t M ⟶ L_t (L_s M) ⟶ (L_m M)⟦1⟧`
  (`TauCeti.exists_distTriang_derivedCompletionAt_X_pow_sub_one`).
* **Overlaps.** The iterated completion of `M` along `Φ_a` and `Φ_b` vanishes if the adjacency
  index of `a` and `b` acts invertibly on `M`
  (`TauCeti.isZero_derivedCompletionAt_cyclotomic_obj_derivedCompletionAt_cyclotomic_obj`).
  For distinct orders the index is `1` unless one is the other times a power of a prime `p`. On
  derived `p`-complete objects, the completions along `Φ_{p ^ a * n}` and `Φ_{p ^ b * n}` agree
  (`TauCeti.derivedCompletionAtCyclotomicPrimePowMulIso`).

When all overlaps vanish, the derived completion along `X ^ m - 1` is a direct sum.

* If `m` acts invertibly on `M`, it is the sum of the derived completions along the `Φ_d` with
  `d ∣ m` (`TauCeti.isIso_biproduct_lift_derivedCompletionAtMap_cyclotomic_app`).
* If `M` is derived `p`-complete and `m = p ^ a * n` with `p ∤ n`, it is the sum of the derived
  completions along the `Φ_{p ^ i * d}` with `d ∣ n`, for any single `i ≤ a`
  (`TauCeti.isIso_biproduct_lift_derivedCompletionAtMap_cyclotomic_prime_pow_mul_app`). There is one
  summand for each `d ∣ n` and not one for each divisor of `m`, because the orders
  `d, p * d, …, p ^ a * d` give the same completion.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, §2.1: Setup 2.1,
  Lemma 2.2, Remark 2.3 and Corollary 2.4. The results there are equivalences of `∞`-categories;
  this file treats objects and morphisms of the triangulated category `D(R[X])`.
-/

public section

noncomputable section

open CategoryTheory Limits DerivedCategory Pretriangulated Polynomial Submonoid

universe w u

namespace TauCeti

variable (R : Type u) [CommRing R]

/-! ### The closed cover -/

variable [HasDerivedCategory.{w} (ModuleCat.{u} R[X])]

/-- For `m ≥ 1`, derived completeness along `X ^ m - 1` is derived completeness at the join of the
powers of the `Φ_d` with `d ∣ m`. -/
theorem derivedCompleteAt_powers_X_pow_sub_one_eq_iSup {m : ℕ} (hm : 0 < m) :
    derivedCompleteAt.{w} (powers (X ^ m - 1 : R[X])) =
      derivedCompleteAt (⨆ d : m.divisors, powers (cyclotomic d R)) := by
  refine le_antisymm (derivedCompleteAt_mono (powers_le.2 ?_))
    (derivedCompleteAt_mono_of_le_saturation (iSup_le fun d ↦
      powers_cyclotomic_le_saturation_powers_X_pow_sub_one R (Nat.dvd_of_mem_divisors d.property)))
  rw [← prod_cyclotomic_eq_X_pow_sub_one hm]
  exact prod_mem fun d hd ↦ mem_iSup_of_mem (⟨d, hd⟩ : m.divisors) (mem_powers _)

/-- Habiro-completeness is derived completeness at the join of the powers of the `Φ_d` with
`d ≥ 1`. -/
theorem habiroComplete_eq_derivedCompleteAt_iSup : habiroComplete.{w} R =
    derivedCompleteAt (⨆ d : ℕ+, powers (cyclotomic d R)) := by
  rw [habiroComplete_eq_derivedCompleteAt]
  refine le_antisymm (derivedCompleteAt_mono ((xPowSubOneSubmonoid_le_iff R).2 fun n ↦ ?_))
    (derivedCompleteAt_mono_of_le_saturation (iSup_le fun d ↦
      powers_cyclotomic_le_saturation R d))
  rw [← prod_cyclotomic_eq_X_pow_sub_one n.succ_pos]
  exact prod_mem fun d hd ↦ mem_iSup_of_mem (⟨d, Nat.pos_of_mem_divisors hd⟩ : ℕ+) (mem_powers _)

section Detection

variable {R} {M N : DerivedCategory (ModuleCat.{u} R[X])} {f : M ⟶ N}

/-- For `m ≥ 1`, a morphism becomes an isomorphism after derived completion along `X ^ m - 1` if and
only if it does so after derived completion along `Φ_d` for every `d ∣ m`. -/
theorem isIso_derivedCompletionAt_X_pow_sub_one_map_iff {m : ℕ} (hm : 0 < m) :
    IsIso ((derivedCompletionAt (powers (X ^ m - 1 : R[X]))).map f) ↔
      ∀ d ∈ m.divisors, IsIso ((derivedCompletionAt (powers (cyclotomic d R))).map f) := by
  simp only [isIso_derivedCompletionAt_map_iff]
  rw [derivedCompleteAt_powers_X_pow_sub_one_eq_iSup R hm, isLocal_derivedCompleteAt_iSup_iff,
    Subtype.forall]

/-- A morphism becomes an isomorphism after Habiro completion if and only if it does so after
derived completion along `Φ_d` for every `d ≥ 1`. -/
theorem isIso_derivedCompletionAt_xPowSubOneSubmonoid_map_iff :
    IsIso ((derivedCompletionAt (xPowSubOneSubmonoid R)).map f) ↔
      ∀ d, 0 < d → IsIso ((derivedCompletionAt (powers (cyclotomic d R))).map f) := by
  simp only [isIso_derivedCompletionAt_map_iff]
  rw [← habiroComplete_eq_derivedCompleteAt, habiroComplete_eq_derivedCompleteAt_iSup,
    isLocal_derivedCompleteAt_iSup_iff]
  exact ⟨fun h d hd ↦ h ⟨d, hd⟩, fun h d ↦ h d d.pos⟩

end Detection

/-- **The cyclotomic fracture square.** Let the set of divisors of `m ≥ 1` be the union of `s` and
`t`. The derived completion of `M` along `X ^ m - 1` is the homotopy pullback of its derived
completions along `∏ d ∈ s, Φ_d` and `∏ d ∈ t, Φ_d` over the iterated derived completion. -/
theorem exists_distTriang_derivedCompletionAt_X_pow_sub_one {m : ℕ} (hm : 0 < m) {s t : Finset ℕ}
    (h : s ∪ t = m.divisors) (M : DerivedCategory (ModuleCat.{u} R[X])) :
    ∃ δ, Triangle.mk
      (biprod.lift
        ((derivedCompletionAtMap
          (powers_prod_cyclotomic_le_saturation_powers_X_pow_sub_one R fun _ hd ↦
            Nat.dvd_of_mem_divisors (h ▸ Finset.mem_union_left t hd))).app M)
        ((derivedCompletionAtMap
          (powers_prod_cyclotomic_le_saturation_powers_X_pow_sub_one R fun _ hd ↦
            Nat.dvd_of_mem_divisors (h ▸ Finset.mem_union_right s hd))).app M))
      (biprod.desc
        ((derivedCompletionAtUnit (powers (∏ d ∈ t, cyclotomic d R))).app
          ((derivedCompletionAt (powers (∏ d ∈ s, cyclotomic d R))).obj M))
        (-(derivedCompletionAt (powers (∏ d ∈ t, cyclotomic d R))).map
          ((derivedCompletionAtUnit (powers (∏ d ∈ s, cyclotomic d R))).app M))) δ ∈ distTriang _ :=
  exists_distTriang_derivedCompletionAt _ _
    (powers_X_pow_sub_one_le_saturation_powers_prod_cyclotomic_sup R hm h.superset) M

/-! ### Overlaps -/

variable {R}

/-- If the adjacency index of `a` and `b` acts invertibly on `M`, then the completions along `Φ_a`
and `Φ_b` do not overlap: the iterated derived completion of `M` vanishes. -/
theorem isZero_derivedCompletionAt_cyclotomic_obj_derivedCompletionAt_cyclotomic_obj {a b : ℕ}
    {M : DerivedCategory (ModuleCat.{u} R[X])} (h : IsIso ((cycloAdjIndex a b : R[X]) • 𝟙 M)) :
    IsZero ((derivedCompletionAt (powers (cyclotomic b R))).obj
      ((derivedCompletionAt (powers (cyclotomic a R))).obj M)) :=
  isZero_derivedCompletionAt_obj_derivedCompletionAt_obj_of_mem_span_pair
    (natCast_cycloAdjIndex_mem_span_cyclotomic a b) h

/-! ### Product decompositions -/

/-- **Finite cyclotomic descent after inverting `m`.** If `m` acts invertibly on `M`, then the
derived completion of `M` along `X ^ m - 1` is the direct sum of its derived completions along the
`Φ_d` with `d ∣ m`. -/
theorem isIso_biproduct_lift_derivedCompletionAtMap_cyclotomic_app {m : ℕ}
    {M : DerivedCategory (ModuleCat.{u} R[X])} (h : IsIso ((m : R[X]) • 𝟙 M)) :
    IsIso (biproduct.lift fun d : m.divisors ↦ (derivedCompletionAtMap
      (powers_cyclotomic_le_saturation_powers_X_pow_sub_one R
        (Nat.dvd_of_mem_divisors d.property))).app M) := by
  refine isIso_biproduct_lift_derivedCompletionAtMap_app _ ?_ fun a b hab ↦ ?_
  · obtain rfl | hm := m.eq_zero_or_pos
    · -- If `0` acts invertibly on `M`, then `M` is zero.
      have h₀ : ((0 : ℕ) : R[X]) • 𝟙 M = 0 := by rw [Nat.cast_zero, zero_smul]
      have hM : IsZero M := IsZero.of_mono_eq_zero _ h₀
      exact ObjectProperty.prop_of_isZero _ (Functor.map_isZero _ hM)
    · rw [← derivedCompleteAt_powers_X_pow_sub_one_eq_iSup R hm]
      exact derivedCompleteAt_derivedCompletionAt_obj _ M
  · -- The adjacency index divides `b * a`, hence `m ^ 2`, so `m ^ 2` lies in `(Φ_b, Φ_a)`.
    refine isZero_derivedCompletionAt_obj_derivedCompletionAt_obj_of_mem_span_pair
      (c := (m : R[X]) ^ 2)
      (Ideal.mem_of_dvd _ ?_ (natCast_cycloAdjIndex_mem_span_cyclotomic (b : ℕ) (a : ℕ)))
      ((leftOrthogonal_derivedCompleteAt_iff _ M).1
        (leftOrthogonal_derivedCompleteAt_powers_iff.2 h) _ ⟨2, rfl⟩)
    rw [← Nat.cast_pow, sq]
    exact Nat.cast_dvd_cast ((cycloAdjIndex_dvd_mul (Subtype.coe_injective.ne hab.symm)).trans
      (mul_dvd_mul (Nat.dvd_of_mem_divisors b.property) (Nat.dvd_of_mem_divisors a.property)))

section Prime

variable {p : ℕ} (hp : p.Prime) {M : DerivedCategory (ModuleCat.{u} R[X])}
  (hM : derivedCompleteAt (powers (p : R[X])) M)

include hp hM

/-- **Adjacent cyclotomic completeness agrees on `p`-complete objects.** A derived `p`-complete
object is derived complete along `Φ_{p ^ a * n}` if and only if it is derived complete along
`Φ_{p ^ b * n}`. -/
theorem derivedCompleteAt_powers_cyclotomic_prime_pow_mul_iff (n a b : ℕ) :
    derivedCompleteAt (powers (cyclotomic (p ^ a * n) R)) M ↔
      derivedCompleteAt (powers (cyclotomic (p ^ b * n) R)) M := by
  have := Fact.mk hp
  have key (a b : ℕ) (h : derivedCompleteAt (powers (cyclotomic (p ^ b * n) R)) M) :
      derivedCompleteAt (powers (cyclotomic (p ^ a * n) R)) M :=
    derivedCompleteAt_powers_of_mem_radical (s := {(p : R[X]), cyclotomic (p ^ b * n) R})
      (by simp [hM, h]) (cyclotomic_prime_pow_mul_mem_radical_of_mem
        (Ideal.subset_span (by simp)) a (b := b) (Ideal.subset_span (by simp)))
  exact ⟨key b a, key a b⟩

/-- The derived completion along `Φ_{p ^ a * n}` of a derived `p`-complete object is derived
complete along `Φ_{p ^ b * n}`. -/
theorem derivedCompleteAt_powers_cyclotomic_prime_pow_mul_derivedCompletionAt_obj (n a b : ℕ) :
    derivedCompleteAt (powers (cyclotomic (p ^ b * n) R))
      ((derivedCompletionAt (powers (cyclotomic (p ^ a * n) R))).obj M) :=
  (derivedCompleteAt_powers_cyclotomic_prime_pow_mul_iff hp
    (derivedCompleteAt_derivedCompletionAt_obj_of_derivedCompleteAt _ _ hM) n b a).2
      (derivedCompleteAt_derivedCompletionAt_obj _ M)

omit hp hM in
/-- **Adjacent cyclotomic completions agree on `p`-complete objects.** For a derived `p`-complete
`M`, this is the isomorphism between the derived completions of `M` along `Φ_{p ^ a * n}` and along
`Φ_{p ^ b * n}`. By `TauCeti.derivedCompletionAt_hom_ext`, it is the only one compatible with the
maps from `M`
(`TauCeti.derivedCompletionAtUnit_app_comp_derivedCompletionAtCyclotomicPrimePowMulIso_hom`). -/
def derivedCompletionAtCyclotomicPrimePowMulIso (n a b : ℕ) :
    (derivedCompletionAt (powers (cyclotomic (p ^ a * n) R))).obj M ≅
      (derivedCompletionAt (powers (cyclotomic (p ^ b * n) R))).obj M :=
  derivedCompletionAtObjIso
    (derivedCompleteAt_powers_cyclotomic_prime_pow_mul_derivedCompletionAt_obj hp hM n a b)
    (derivedCompleteAt_powers_cyclotomic_prime_pow_mul_derivedCompletionAt_obj hp hM n b a)

/-- The comparison of the completions along `Φ_{p ^ a * n}` and `Φ_{p ^ b * n}` sends the unit of
the first to the unit of the second. -/
@[reassoc (attr := simp)]
theorem derivedCompletionAtUnit_app_comp_derivedCompletionAtCyclotomicPrimePowMulIso_hom
    (n a b : ℕ) : (derivedCompletionAtUnit (powers (cyclotomic (p ^ a * n) R))).app M ≫
        (derivedCompletionAtCyclotomicPrimePowMulIso hp hM n a b).hom =
      (derivedCompletionAtUnit (powers (cyclotomic (p ^ b * n) R))).app M := by
  rw [derivedCompletionAtCyclotomicPrimePowMulIso,
    derivedCompletionAtUnit_app_comp_derivedCompletionAtObjIso_hom]

/-- The inverse of the comparison of the completions along `Φ_{p ^ a * n}` and `Φ_{p ^ b * n}` sends
the unit of the second to the unit of the first. -/
@[reassoc (attr := simp)]
theorem derivedCompletionAtUnit_app_comp_derivedCompletionAtCyclotomicPrimePowMulIso_inv
    (n a b : ℕ) : (derivedCompletionAtUnit (powers (cyclotomic (p ^ b * n) R))).app M ≫
        (derivedCompletionAtCyclotomicPrimePowMulIso hp hM n a b).inv =
      (derivedCompletionAtUnit (powers (cyclotomic (p ^ a * n) R))).app M := by
  rw [derivedCompletionAtCyclotomicPrimePowMulIso,
    derivedCompletionAtUnit_app_comp_derivedCompletionAtObjIso_inv]

/-- The comparison of the completion along `Φ_{p ^ a * n}` with itself is the identity. -/
@[simp]
theorem derivedCompletionAtCyclotomicPrimePowMulIso_self (n a : ℕ) :
    derivedCompletionAtCyclotomicPrimePowMulIso hp hM n a a = Iso.refl _ := by
  rw [derivedCompletionAtCyclotomicPrimePowMulIso, derivedCompletionAtObjIso_self]

/-- The inverse of the comparison of the completions along `Φ_{p ^ a * n}` and `Φ_{p ^ b * n}` is
the comparison in the other direction. -/
theorem derivedCompletionAtCyclotomicPrimePowMulIso_symm (n a b : ℕ) :
    (derivedCompletionAtCyclotomicPrimePowMulIso hp hM n a b).symm =
      derivedCompletionAtCyclotomicPrimePowMulIso hp hM n b a := by
  rw [derivedCompletionAtCyclotomicPrimePowMulIso, derivedCompletionAtCyclotomicPrimePowMulIso,
    derivedCompletionAtObjIso_symm]

/-- The comparisons of the completions along `Φ_{p ^ a * n}`, `Φ_{p ^ b * n}` and `Φ_{p ^ c * n}`
compose. -/
@[reassoc (attr := simp)]
theorem derivedCompletionAtCyclotomicPrimePowMulIso_hom_comp_hom (n a b c : ℕ) :
    (derivedCompletionAtCyclotomicPrimePowMulIso hp hM n a b).hom ≫
        (derivedCompletionAtCyclotomicPrimePowMulIso hp hM n b c).hom =
      (derivedCompletionAtCyclotomicPrimePowMulIso hp hM n a c).hom := by
  simp only [derivedCompletionAtCyclotomicPrimePowMulIso, derivedCompletionAtObjIso_hom_comp_hom]

/-- The comparisons of the completions along `Φ_{p ^ a * n}`, `Φ_{p ^ b * n}` and `Φ_{p ^ c * n}`
compose. -/
@[simp]
theorem derivedCompletionAtCyclotomicPrimePowMulIso_trans (n a b c : ℕ) :
    derivedCompletionAtCyclotomicPrimePowMulIso hp hM n a b ≪≫
        derivedCompletionAtCyclotomicPrimePowMulIso hp hM n b c =
      derivedCompletionAtCyclotomicPrimePowMulIso hp hM n a c :=
  Iso.ext (by simp)

/-- The comparison of the completions along `Φ_{p ^ a * n}` and `Φ_{p ^ b * n}` is natural in the
derived `p`-complete object. -/
@[reassoc]
theorem map_comp_derivedCompletionAtCyclotomicPrimePowMulIso_hom
    {N : DerivedCategory (ModuleCat.{u} R[X])} (hN : derivedCompleteAt (powers (p : R[X])) N)
    (f : M ⟶ N) (n a b : ℕ) :
    (derivedCompletionAt (powers (cyclotomic (p ^ a * n) R))).map f ≫
        (derivedCompletionAtCyclotomicPrimePowMulIso hp hN n a b).hom =
      (derivedCompletionAtCyclotomicPrimePowMulIso hp hM n a b).hom ≫
        (derivedCompletionAt (powers (cyclotomic (p ^ b * n) R))).map f := by
  rw [derivedCompletionAtCyclotomicPrimePowMulIso, derivedCompletionAtCyclotomicPrimePowMulIso,
    map_comp_derivedCompletionAtObjIso_hom]

/-- The comparison of the completions along `Φ_{p ^ a * n}` and `Φ_{p ^ b * n}` is compatible with
the restrictions from a derived completion at `U`, for instance at the powers of `X ^ m - 1` for a
common multiple `m` of the orders. -/
@[reassoc]
theorem derivedCompletionAtMap_app_comp_derivedCompletionAtCyclotomicPrimePowMulIso_hom
    {n a b : ℕ} {U : Submonoid R[X]}
    (h : powers (cyclotomic (p ^ a * n) R) ≤ U.saturation.toSubmonoid)
    (h' : powers (cyclotomic (p ^ b * n) R) ≤ U.saturation.toSubmonoid) :
    (derivedCompletionAtMap h).app M ≫
        (derivedCompletionAtCyclotomicPrimePowMulIso hp hM n a b).hom =
      (derivedCompletionAtMap h').app M := by
  rw [derivedCompletionAtCyclotomicPrimePowMulIso,
    derivedCompletionAtMap_app_comp_derivedCompletionAtObjIso_hom]

/-- **Finite cyclotomic descent for `p`-complete objects.** Let `n` be prime to `p`, and let
`i ≤ a`. The derived completion of a derived `p`-complete object along `X ^ (p ^ a * n) - 1` is the
direct sum of its derived completions along the `Φ_{p ^ i * d}` with `d ∣ n`. -/
theorem isIso_biproduct_lift_derivedCompletionAtMap_cyclotomic_prime_pow_mul_app {n a i : ℕ}
    (hpn : ¬p ∣ n) (hi : i ≤ a) :
    IsIso (biproduct.lift fun d : n.divisors ↦ (derivedCompletionAtMap
      (powers_cyclotomic_le_saturation_powers_X_pow_sub_one R (mul_dvd_mul (pow_dvd_pow p hi)
        (Nat.dvd_of_mem_divisors d.property)))).app M) := by
  have hn : n ≠ 0 := by rintro rfl; exact hpn (dvd_zero p)
  refine isIso_biproduct_lift_derivedCompletionAtMap_app _ ?_ fun b c hbc ↦
    isZero_derivedCompletionAt_cyclotomic_obj_derivedCompletionAt_cyclotomic_obj ?_
  · -- The completion along `X ^ (p ^ a * n) - 1` is complete along the product of the
    -- `Φ_{p ^ i * d}`, because this product lies in the radical of `(p, X ^ (p ^ a * n) - 1)`.
    have := Fact.mk hp
    have hmem : ∏ d ∈ n.divisors, cyclotomic (p ^ i * d) R ∈
        ⨆ d : n.divisors, powers (cyclotomic (p ^ i * d) R) :=
      prod_mem fun d hd ↦ mem_iSup_of_mem (⟨d, hd⟩ : n.divisors) (mem_powers _)
    refine derivedCompleteAt_mono (powers_le.2 hmem) _ (derivedCompleteAt_powers_of_mem_radical ?_
      (prod_cyclotomic_prime_pow_mul_mem_radical hn a i))
    rintro _ (rfl | rfl)
    exacts [derivedCompleteAt_derivedCompletionAt_obj_of_derivedCompleteAt _ _ hM,
      derivedCompleteAt_derivedCompletionAt_obj _ M]
  · -- The adjacency index is prime to `p`, since `b` and `c` do not differ by a power of `p`.
    have hcop := coprime_cycloAdjIndex_prime_pow_mul hp
      (fun h ↦ hpn (h.trans (Nat.dvd_of_mem_divisors c.property)))
      (fun h ↦ hpn (h.trans (Nat.dvd_of_mem_divisors b.property)))
      (Subtype.coe_injective.ne hbc.symm) i i
    refine hM.isIso_smul_id_of_isCoprime ?_
    rintro _ ⟨k, rfl⟩
    simpa using ((Nat.isCoprime_iff_coprime.2 hcop).map (Int.castRingHom R[X])).pow_left (m := k)

end Prime

end TauCeti
