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
public import TauCeti.RingTheory.LocalRing.RingHom.Subalgebra
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.RingTheory.Nakayama
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.RingTheory.Ideal.FixedPoint
import TauCeti.RingTheory.Invariant.Basic
import TauCeti.RingTheory.LocalRing.ResidueField.Integral
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient

/-!
# Residue-field separability for fixed-point subalgebras of local rings

Separability of `ResidueField B / ResidueField A` along a local homomorphism `A → B` descends to
`ResidueField B / ResidueField B^G` (`isSeparable_residueField_fixedPoints_subalgebra`) and
`ResidueField B^H / ResidueField B^G` (`isSeparable_residueField_fixedPoints_subalgebra_of_le`).
When `G` is finite, `ResidueField B / ResidueField B^G` is integral
(`isIntegral_residueField_fixedPoints_subalgebra`), and when `ResidueField B` also has
characteristic zero it is automatically separable
(`isSeparable_residueField_fixedPoints_subalgebra_of_charZero`). If `B` is integral over `A` and
`ResidueField A` is perfect, then `ResidueField B^G / ResidueField A` is separable
(`isSeparable_residueField_fixedPoints_subalgebra_of_perfectField`).

If the residue field is perfect and `G` is finite, then every residue class fixed by `G` contains an
invariant (`isInvariant_residueField_of_perfectField`). If `G` acts trivially on the residue field,
these are all residue classes (`algebraMap_residueField_surjective_of_perfectField`). Perfectness
cannot be dropped: on `k⟦y⟧` with `k = 𝔽_p(t)`, the automorphism `t ↦ t + y`, `y ↦ y` has order `p`
and acts trivially on the residue field `k`, but the residues of its invariants form the subfield
`𝔽_p(t ^ p)`. If the ring is Noetherian, it follows that an element of the group that acts trivially
on the residue field and fixes generators of the maximal ideal acts trivially on the ring
(`smul_eq_self_of_span_range_eq_maximalIdeal`).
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
  have : Algebra.IsIntegral (FixedPoints.subalgebra A B G) B :=
    Algebra.IsInvariant.isIntegral _ B G
  exact isIntegral_residueField _ B

/-- If a local ring `B` is integral over a local ring `A` with perfect residue field, then for any
action on `B` over `A` the residue extension of `A → B^G` is separable. When `A` is the ring of
invariants of a finite group acting on `B`, integrality is `Algebra.IsInvariant.isIntegral`, and
this applies to every subgroup of that group. -/
theorem isSeparable_residueField_fixedPoints_subalgebra_of_perfectField (A B G : Type*)
    [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] [Monoid G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsIntegral A B] [PerfectField (IsLocalRing.ResidueField A)] :
    Algebra.IsSeparable (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField (FixedPoints.subalgebra A B G)) :=
  have := isIntegral_residueField A (FixedPoints.subalgebra A B G)
  inferInstance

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

open Polynomial TauCeti.MulSemiringAction _root_.IsLocalRing

/-- **Invariant representatives of residue classes.** Let a finite group `G` act on a local ring `A`
with perfect residue field, and let every invariant of `G` come from `R`. Then every residue class
fixed by `G` comes from `R`. -/
theorem isInvariant_residueField_of_perfectField (R A G : Type*) [CommRing R] [CommRing A]
    [IsLocalRing A] [Algebra R A] [Group G] [Finite G] [MulSemiringAction G A]
    [Algebra.IsInvariant R A G] [PerfectField (ResidueField A)] :
    Algebra.IsInvariant R (ResidueField A) G := by
  cases nonempty_fintype G
  refine ⟨fun c hc ↦ ?_⟩
  obtain ⟨q, _⟩ := ExpChar.exists (ResidueField A)
  have := PerfectField.toPerfectRing (K := ResidueField A) q
  obtain ⟨e, hle, hne⟩ :=
    exists_natCast_choose_pow_ne_zero (ResidueField A) q (Fintype.card_ne_zero (α := G))
  have hbij := bijective_iterateFrobenius (R := ResidueField A) (p := q) e
  obtain ⟨b, hb⟩ := hbij.surjective
    (((-1) ^ q ^ e * ((Fintype.card G).choose (q ^ e) : ResidueField A))⁻¹ * c)
  have hgb (g : G) : g • b = b := hbij.injective <| by
    rw [iterateFrobenius_def] at hb
    rw [iterateFrobenius_def, iterateFrobenius_def, ← smul_pow', hb]
    have hn := map_natCast (MulSemiringAction.toRingHom G (ResidueField A) g)
      ((Fintype.card G).choose (q ^ e))
    rw [MulSemiringAction.toRingHom_apply] at hn
    simp [smul_mul', hn, hc g]
  rw [iterateFrobenius_def] at hb
  obtain ⟨a, rfl⟩ := residue_surjective b
  obtain ⟨P, hP⟩ := Algebra.IsInvariant.charpoly_mem_lifts R A G a
  have hmap : (MulSemiringAction.charpoly G a).map (residue A) =
      (X + C (-residue A a)) ^ Fintype.card G := by
    simp [← sub_eq_add_neg, MulSemiringAction.charpoly_eq, Polynomial.map_prod, hgb]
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

/-- Let a finite group `G` act on a local ring `A` with perfect residue field, trivially on the
residue field, and let every invariant of `G` come from `R`. Then `R` maps onto the residue field of
`A`. -/
theorem algebraMap_residueField_surjective_of_perfectField (R A G : Type*) [CommRing R]
    [CommRing A] [IsLocalRing A] [Algebra R A] [Group G] [Finite G] [MulSemiringAction G A]
    [Algebra.IsInvariant R A G] [PerfectField (ResidueField A)]
    (hG : ∀ (g : G) (a : A), residue A (g • a) = residue A a) :
    Function.Surjective (algebraMap R (ResidueField A)) := by
  have := isInvariant_residueField_of_perfectField R A G
  refine residue_surjective.forall.2 fun a ↦
    Algebra.IsInvariant.isInvariant (G := G) (residue A a) fun g ↦ ?_
  rw [← ResidueField.residue_smul, hG]

/-- Let `g` be an element of a finite group acting on a Noetherian local ring `A` with perfect
residue field. If `g` acts trivially on the residue field and fixes a family generating the maximal
ideal, then `g` acts trivially on `A`. -/
theorem smul_eq_self_of_span_range_eq_maximalIdeal {A G ι : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [PerfectField (ResidueField A)] [Group G] [Finite G]
    [MulSemiringAction G A] {x : ι → A} (hx : Ideal.span (Set.range x) = maximalIdeal A) {g : G}
    (hg : ∀ a : A, residue A (g • a) = residue A a) (hfix : ∀ i, g • x i = x i) (a : A) :
    g • a = a := by
  let J := fixedPointIdeal (Subgroup.zpowers g) A
  have hfix' (h : Subgroup.zpowers g) (i : ι) : h • x i = x i :=
    Subgroup.zpowers_le.2 (MulAction.mem_stabilizer_iff.2 (hfix i)) h.property
  have hG (h : Subgroup.zpowers g) (a : A) : residue A (h • a) = residue A a :=
    residue_eq_residue_iff.2 <| Ideal.mem_inertia.1 (Subgroup.zpowers_le.2
      (Ideal.mem_inertia.2 fun a ↦ residue_eq_residue_iff.1 (hg a)) h.property) a
  -- As the `x i` are fixed, elements of the maximal ideal `𝔪` are moved by elements of `𝔪 J`.
  have hm (h : Subgroup.zpowers g) {b : A} (hb : b ∈ Ideal.span (Set.range x)) :
      h • b - b ∈ maximalIdeal A * J := by
    induction hb using Submodule.span_induction with
    | mem _ hb => obtain ⟨i, rfl⟩ := hb; simp [hfix' h i]
    | zero => simp
    | add b c _ _ hb hc => rw [smul_add, add_sub_add_comm]; exact add_mem hb hc
    | smul c b hb' hb =>
      have : h • (c • b) - c • b = b * (h • c - c) + h • c * (h • b - b) := by
        rw [smul_eq_mul, smul_mul']
        ring
      rw [this]
      exact add_mem (Ideal.mul_mem_mul (hx.le hb') (smul_sub_mem_fixedPointIdeal h c))
        (Ideal.mul_mem_left _ _ hb)
  -- Every element of `A` is the sum of an invariant and an element of `𝔪`, so `J ≤ 𝔪 J`.
  have hle : J ≤ maximalIdeal A * J := fixedPointIdeal_le_iff.2 fun h a ↦ by
    obtain ⟨r, hr⟩ := algebraMap_residueField_surjective_of_perfectField
      (FixedPoints.subring A (Subgroup.zpowers g)) A _ hG (residue A a)
    rw [IsScalarTower.algebraMap_apply _ A (ResidueField A), ResidueField.algebraMap_eq] at hr
    have hb := hm h (hx.ge (residue_eq_residue_iff.1 hr.symm))
    rwa [smul_sub, smul_algebraMap, sub_sub_sub_cancel_right] at hb
  have hbot : J = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson _ _
    (IsNoetherian.noetherian J) hle (ringJacobson_eq_maximalIdeal A).ge
  exact fixedPointIdeal_eq_bot_iff.1 hbot ⟨g, Subgroup.mem_zpowers g⟩ a

end Perfect

end TauCeti
