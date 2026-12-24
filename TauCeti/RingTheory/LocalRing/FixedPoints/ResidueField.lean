/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Invariant.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.RingTheory.LocalRing.FixedPoints.Basic
import Mathlib.RingTheory.Invariant.Basic
import TauCeti.Data.Nat.Choose.Factorization
import TauCeti.RingTheory.LocalRing.RingHom.Subalgebra

/-!
# Residue-field separability for fixed-point subalgebras of local rings

Separability of `ResidueField B / ResidueField A` along a local homomorphism `A → B` descends to
`ResidueField B / ResidueField B^G` (`isSeparable_residueField_fixedPoints_subalgebra`) and
`ResidueField B^H / ResidueField B^G` (`isSeparable_residueField_fixedPoints_subalgebra_of_le`).
When `G` is finite, `ResidueField B / ResidueField B^G` is integral
(`isIntegral_residueField_fixedPoints_subalgebra`), and when `ResidueField B` also has
characteristic zero it is automatically separable
(`isSeparable_residueField_fixedPoints_subalgebra_of_charZero`).

If a finite group acts trivially on a perfect residue field, then every residue class contains an
invariant (`algebraMap_residueField_surjective_of_perfectField`). Perfectness cannot be dropped: on
`k⟦y⟧` with `k = 𝔽_p(t)`, the automorphism `t ↦ t + y`, `y ↦ y` has order `p` and acts trivially on
the residue field `k`, but the residues of its invariants form the subfield `𝔽_p(t ^ p)`.
-/

public section
namespace TauCeti

/-- If a local homomorphism `A → B` has separable residue extension and `G` acts on `B` over `A`,
then the residue extension of `B^G → B` is separable. -/
theorem isSeparable_residueField_fixedPoints_subalgebra (A B G : Type*) [CommRing A]
    [IsLocalRing A] [CommRing B] [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]
    [Monoid G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsSeparable (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B)] :
    Algebra.IsSeparable (IsLocalRing.ResidueField (FixedPoints.subalgebra A B G))
      (IsLocalRing.ResidueField B) :=
  Algebra.isSeparable_tower_top_of_isSeparable (IsLocalRing.ResidueField A)
    (IsLocalRing.ResidueField (FixedPoints.subalgebra A B G)) (IsLocalRing.ResidueField B)

/-- If a local homomorphism `A → B` has separable residue extension and `G` acts on `B` over `A`,
then for any submonoid-like subobject `H` of `G` the residue extension of `B^G → B^H` is
separable. -/
theorem isSeparable_residueField_fixedPoints_subalgebra_of_le (A B : Type*) {G S : Type*}
    [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] [Monoid G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsSeparable (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B)]
    [SetLike S G] [SubmonoidClass S G] (H : S) :
    letI := fixedPointsSubalgebraAlgebra A B H
    letI := isLocalHom_algebraMap_fixedPoints_subalgebra A B H
    Algebra.IsSeparable (IsLocalRing.ResidueField (FixedPoints.subalgebra A B G))
      (IsLocalRing.ResidueField (FixedPoints.subalgebra A B H)) :=
  let _ := fixedPointsSubalgebraAlgebra A B H
  let _ := isScalarTower_fixedPoints_subalgebra A B H
  let _ := isLocalHom_algebraMap_fixedPoints_subalgebra A B H
  let _ := isSeparable_residueField_fixedPoints_subalgebra A B G
  Algebra.isSeparable_tower_bot_of_isSeparable
    (IsLocalRing.ResidueField (FixedPoints.subalgebra A B G))
    (IsLocalRing.ResidueField (FixedPoints.subalgebra A B H)) (IsLocalRing.ResidueField B)

/-- If a finite group `G` acts on a local ring `B` over `A`, then `ResidueField B` is integral
over `ResidueField (B^G)`. -/
theorem isIntegral_residueField_fixedPoints_subalgebra (A B G : Type*)
    [CommRing A] [CommRing B] [IsLocalRing B] [Algebra A B] [Group G] [Finite G]
    [MulSemiringAction G B] [SMulCommClass G A B] :
    Algebra.IsIntegral (IsLocalRing.ResidueField (FixedPoints.subalgebra A B G))
      (IsLocalRing.ResidueField B) := by
  let R := FixedPoints.subalgebra A B G
  have : Algebra.IsIntegral R B := Algebra.IsInvariant.isIntegral R B G
  have : Algebra.IsIntegral B (IsLocalRing.ResidueField B) :=
    .of_surjective (Algebra.ofId B (IsLocalRing.ResidueField B)) IsLocalRing.residue_surjective
  have : Algebra.IsIntegral R (IsLocalRing.ResidueField B) := .trans B
  have : IsScalarTower R (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField B) := by
    refine .of_algebraMap_eq fun x ↦ ?_
    rw [IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.ResidueField.algebraMap_residue,
      IsScalarTower.algebraMap_apply R B (IsLocalRing.ResidueField B),
      IsLocalRing.ResidueField.algebraMap_eq]
  exact .tower_top R

/-- If a finite group `G` acts on a local ring `B` over `A` and `ResidueField B` has
characteristic zero, then the residue extension of `B^G → B` is separable. -/
theorem isSeparable_residueField_fixedPoints_subalgebra_of_charZero (A B G : Type*)
    [CommRing A] [CommRing B] [IsLocalRing B] [Algebra A B] [Group G] [Finite G]
    [MulSemiringAction G B] [SMulCommClass G A B] [CharZero (IsLocalRing.ResidueField B)] :
    Algebra.IsSeparable (IsLocalRing.ResidueField (FixedPoints.subalgebra A B G))
      (IsLocalRing.ResidueField B) := by
  let R := FixedPoints.subalgebra A B G
  have : Algebra.IsIntegral (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField B) :=
    isIntegral_residueField_fixedPoints_subalgebra A B G
  have : CharZero (IsLocalRing.ResidueField R) :=
    (algebraMap (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField B)).charZero
  infer_instance

section Perfect

open Polynomial _root_.IsLocalRing

/-- **Invariant representatives of residue classes.** Let a finite group `G` act on a local ring `A`
with perfect residue field, trivially on the residue field, and let every invariant of `G` come from
`R`. Then `R` maps onto the residue field of `A`. -/
theorem algebraMap_residueField_surjective_of_perfectField (R A G : Type*) [CommRing R]
    [CommRing A] [IsLocalRing A] [Algebra R A] [Group G] [Finite G] [MulSemiringAction G A]
    [Algebra.IsInvariant R A G] [PerfectField (ResidueField A)]
    (hG : ∀ (g : G) (a : A), residue A (g • a) = residue A a) :
    Function.Surjective (algebraMap R (ResidueField A)) := by
  cases nonempty_fintype G
  intro c
  obtain ⟨q, _⟩ := ExpChar.exists (ResidueField A)
  have := PerfectField.toPerfectRing (K := ResidueField A) q
  obtain ⟨e, hle, hne⟩ :=
    Nat.exists_natCast_choose_pow_ne_zero (ResidueField A) q (Fintype.card_ne_zero (α := G))
  obtain ⟨b, hb⟩ := (bijective_iterateFrobenius (R := ResidueField A) (p := q) e).surjective
    (((-1) ^ q ^ e * ((Fintype.card G).choose (q ^ e) : ResidueField A))⁻¹ * c)
  rw [iterateFrobenius_def] at hb
  obtain ⟨a, rfl⟩ := residue_surjective b
  obtain ⟨P, hP⟩ := Algebra.IsInvariant.charpoly_mem_lifts R A G a
  have hmap : (MulSemiringAction.charpoly G a).map (residue A) =
      (X + C (-residue A a)) ^ Fintype.card G := by
    simp [← sub_eq_add_neg, MulSemiringAction.charpoly_eq, Polynomial.map_prod, hG]
  -- Up to a nonzero factor, this coefficient of the orbit polynomial of `a` reduces to `a ^ q ^ e`.
  refine ⟨P.coeff (Fintype.card G - q ^ e), ?_⟩
  calc algebraMap R (ResidueField A) (P.coeff (Fintype.card G - q ^ e))
    _ = ((MulSemiringAction.charpoly G a).map (residue A)).coeff (Fintype.card G - q ^ e) := by
      simp [← hP, IsScalarTower.algebraMap_apply R A (ResidueField A)]
    _ = (-1) ^ q ^ e * residue A a ^ q ^ e * (Fintype.card G).choose (q ^ e) := by
      rw [hmap, coeff_X_add_C_pow, Nat.sub_sub_self hle, Nat.choose_symm hle, neg_pow]
    _ = c := by
      rw [hb]
      field_simp

end Perfect

end TauCeti
