/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.RamificationInertia.Unramified
import TauCeti.RingTheory.LocalRing.ResidueField.Instances

/-!
# Unramifiedness, residue separability, and radical extensions of ideals

A locally essentially finite type algebra is unramified at a prime exactly when its ramification
index is one and its residue field extension is separable. The separability condition concerns
only the selected prime, rather than every prime above its contraction. This distinction matters
over imperfect residue fields, where ramification index one alone does not imply unramifiedness.
At a prime over a maximal ideal the residue fields may be replaced by the quotients.

A maximal ideal extends to a radical ideal whenever every maximal ideal lying over it has
ramification index one (`Ideal.isRadical_map_of_forall_ramificationIdx_eq_one`). In particular,
an unramified maximal ideal in an essentially finite type algebra extends to a radical ideal
(`Algebra.IsUnramifiedIn.isRadical_map`).
-/

public section

namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- A prime ideal `q` of `S` has ramification index `1` over `R` if and only if the contraction
`q ∩ R` generates the maximal ideal of `Localization.AtPrime q`. -/
theorem ramificationIdx_eq_one_iff_map_eq_maximalIdeal (q : Ideal S) [q.IsPrime] :
    q.ramificationIdx R = 1 ↔
      (q.under R).map (algebraMap R (Localization.AtPrime q)) =
        IsLocalRing.maximalIdeal (Localization.AtPrime q) := by
  -- Follows the length reduction in Mathlib's `Ideal.ramificationIdx_eq_one_iff_of_isSeparable`.
  rw [ramificationIdx_def, ENat.toNat_eq_iff_eq_natCast, Nat.cast_one,
    Module.length_eq_one_iff, isSimpleModule_iff_isCoatom, ← Ideal.isMaximal_def,
    IsLocalRing.isMaximal_iff]

/-- Unramifiedness at a prime is ramification index one together with separability of the
selected residue extension. No separability assumption is imposed at other primes, and
essential finiteness is only needed locally at `q`. -/
theorem isUnramifiedAt_iff_ramificationIdx_eq_one_and_isSeparable_residueField
    (q : Ideal S) [q.IsPrime] [Algebra.EssFiniteType R (Localization.AtPrime q)] :
    Algebra.IsUnramifiedAt R q ↔ q.ramificationIdx R = 1 ∧
      let := Localization.AtPrime.algebraOfLiesOver (q.under R) q
      Algebra.IsSeparable (q.under R).ResidueField q.ResidueField := by
  let p := q.under R
  let := Localization.AtPrime.algebraOfLiesOver p q
  -- Adapted from the proof of Mathlib's `Algebra.isUnramifiedAt_iff_map_eq`.
  -- Essential finiteness at `q` suffices for the change of base from `R` to `Rₚ`.
  have : Algebra.EssFiniteType (Localization.AtPrime p) (Localization.AtPrime q) :=
    .of_comp R _ _
  calc Algebra.IsUnramifiedAt R q
      ↔ Algebra.FormallyUnramified (Localization.AtPrime p) (Localization.AtPrime q) :=
        ⟨fun _ ↦ .of_restrictScalars R _ _,
          fun _ ↦ Algebra.FormallyUnramified.comp _ (Localization.AtPrime p) _⟩
    _ ↔ Algebra.IsSeparable p.ResidueField q.ResidueField ∧
          (IsLocalRing.maximalIdeal (Localization.AtPrime p)).map
            (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) =
            IsLocalRing.maximalIdeal (Localization.AtPrime q) :=
        Algebra.FormallyUnramified.iff_map_maximalIdeal_eq
    _ ↔ q.ramificationIdx R = 1 ∧ Algebra.IsSeparable p.ResidueField q.ResidueField := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map,
          ← IsScalarTower.algebraMap_eq, ← ramificationIdx_eq_one_iff_map_eq_maximalIdeal,
          and_comm]

/-- At a prime `q` over a maximal ideal `p`, unramifiedness is ramification index one
together with separability of the extension of quotients `(S ⧸ q) / (R ⧸ p)`. -/
theorem isUnramifiedAt_iff_ramificationIdx_eq_one_and_isSeparable_quotient
    (p : Ideal R) [p.IsMaximal] (q : Ideal S) [q.IsPrime] [q.LiesOver p]
    [Algebra.EssFiniteType R (Localization.AtPrime q)] :
    Algebra.IsUnramifiedAt R q ↔
      q.ramificationIdx R = 1 ∧ Algebra.IsSeparable (R ⧸ p) (S ⧸ q) := by
  obtain rfl := q.over_def p
  let := Localization.AtPrime.algebraOfLiesOver (q.under R) q
  rw [isUnramifiedAt_iff_ramificationIdx_eq_one_and_isSeparable_residueField,
    q.isSeparable_residueField_iff_quotient]

/-- A maximal ideal `P` of `R` extends to a radical ideal of `S` whenever every maximal ideal
of `S` lying over `P` has ramification index `1` over `R`. -/
theorem isRadical_map_of_forall_ramificationIdx_eq_one (P : Ideal R) [P.IsMaximal]
    (h : ∀ (Q : Ideal S) [Q.IsMaximal], Q.LiesOver P → Q.ramificationIdx R = 1) :
    (P.map (algebraMap R S)).IsRadical := by
  rw [← Ideal.radical_eq_iff]
  refine Ideal.eq_of_localization_maximal fun Q hQ ↦ ?_
  rw [IsLocalization.map_radical Q.primeCompl, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  by_cases hPQ : P.map (algebraMap R S) ≤ Q
  · have : Q.LiesOver P :=
      ⟨‹P.IsMaximal›.eq_of_le (Ideal.IsPrime.under R Q).ne_top (Ideal.map_le_iff_le_comap.mp hPQ)⟩
    have hmap : P.map (algebraMap R (Localization.AtPrime Q)) =
        IsLocalRing.maximalIdeal (Localization.AtPrime Q) := by
      rw [Q.over_def P]
      exact (ramificationIdx_eq_one_iff_map_eq_maximalIdeal Q).mp (h Q inferInstance)
    rw [hmap]
    exact (IsLocalRing.maximalIdeal.isMaximal _).isPrime.isRadical.radical
  · have htop : P.map (algebraMap R (Localization.AtPrime Q)) = ⊤ := by
      rw [IsScalarTower.algebraMap_eq R S, ← Ideal.map_map]
      exact IsLocalization.AtPrime.map_eq_top_of_not_le _ hPQ
    rw [htop, Ideal.radical_top]

end Ideal

/-- An unramified maximal ideal extends to a radical ideal in an essentially finite type
algebra. -/
theorem Algebra.IsUnramifiedIn.isRadical_map {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [EssFiniteType R S] {P : Ideal R} [P.IsMaximal]
    (h : Algebra.IsUnramifiedIn S P) :
    (P.map (algebraMap R S)).IsRadical :=
  P.isRadical_map_of_forall_ramificationIdx_eq_one fun _ _ hQ ↦ h.ramificationIdx_eq_one hQ
