/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.IterateColimit
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Reversal
public import TauCeti.RingTheory.WittVector.Ramified.RobbaRing.FrobeniusModule

/-!
# Frobenius modules over the Robba ring and over punctured discs

Let `ℛ` be the relative Robba ring, the union of the rings `B_(0,r]` of functions on the punctured
relative period discs with exponents in `(0, r]`, for `r > 0`. The Frobenius `φ` of `ℛ` is an
automorphism that maps `B_(0,q r]` onto `B_(0,r]`. So `φ` does not preserve `B_(0,r]`, but its
inverse does: `φ⁻¹` maps `B_(0,r]` into `B_(0,q r] ⊆ B_(0,r]`.

This file shows that a finite projective Frobenius module over `ℛ` is the same as a finite
projective module `M` over `B_(0,r]` with an isomorphism `(φ⁻¹)^* M ≅ M`, for each `r > 0`. Since
`φ⁻¹ : B_(0,r] → B_(0,r]` is restriction to `B_(0,r/q]` followed by the isomorphism
`φ⁻¹ : B_(0,r/q] ≅ B_(0,r]`, this is an isomorphism over `B_(0,r/q]` between the Frobenius pullback
of `M` and the restriction of `M`. Thus every Frobenius module over `ℛ` extends, uniquely and
compatibly with morphisms, tensor products and exact sequences, to the punctured disc of each
radius.

The reason is that the powers of `φ⁻¹` multiply exponents by powers of `q`, so they carry each
element of `ℛ` into `B_(0,r]`. Hence `B_(0,r]` and `ℛ` have the same colimit along `φ⁻¹`, and
`TauCeti.FrobeniusModuleCat.isEquivalence_extendScalarsFiniteProjective_of_bijective` applies.

## Main definitions

* `TauCeti.RamifiedWittVector.puncturedDiscFrobeniusInv`: the endomorphism `φ⁻¹` of `B_(0,r]`.
* `TauCeti.RamifiedWittVector.PuncturedDiscFrobeniusModule`: the category of finite projective
  modules over `B_(0,r]` with an isomorphism `(φ⁻¹)^* M ≅ M`.
* `TauCeti.RamifiedWittVector.puncturedDiscFrobeniusModuleEquivalence`: its equivalence with the
  category of finite projective Frobenius modules over `ℛ`, a braided monoidal functor.
* `TauCeti.RamifiedWittVector.puncturedDiscFrobeniusModuleEquivalenceRestrictIso`: the
  compatibility of these equivalences for different radii.

## Main results

* `TauCeti.RamifiedWittVector.exists_iterate_frobeniusEquiv_symm_eq_of`: a power of `φ⁻¹` carries a
  given element of `ℛ` into `B_(0,r]`.
* `TauCeti.RamifiedWittVector.isEquivalence_extendScalarsFiniteProjective_of`,
  `TauCeti.RamifiedWittVector.isEquivalence_extendScalarsFiniteProjective_puncturedDiscRestrict`:
  base change from `B_(0,r]` to `ℛ`, and to a smaller punctured disc, is an equivalence.
* `TauCeti.RamifiedWittVector.shortExact_map_extendScalarsFiniteProjective_of_iff`,
  `TauCeti.RamifiedWittVector.shortExact_map_puncturedDiscFrobeniusModuleEquivalence_iff`: base
  change from `B_(0,r]` to `ℛ`, and the equivalence above, preserve and reflect short exact
  sequences.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Definition 5.1.1 for the rings, and Theorem 6.3.12 for the comparison of Frobenius modules over
  the Robba ring with those over the rings of annuli.
-/

public section

namespace TauCeti.RamifiedWittVector

open CategoryTheory IsLocalRing FrobeniusModuleCat Function

universe u

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type u}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c : ℝ}
  (hpow : IsPowMul f) (hπ : algebraMap O A π = 0) (hc : c ∈ Set.Ioo 0 1) {r r' : ℝ}

local notation "q" => Nat.card (ResidueField O)

/-- The ring of functions on the punctured disc. -/
local notation "D" => PuncturedPeriodDiscRing hpow hπ hc

/-- The relative Robba ring. -/
local notation "R" => ExtendedRobbaRing hpow hπ hc

/-! ### The inverse Frobenius on a punctured disc -/

/-- **The inverse Frobenius `φ⁻¹ : B_(0,r] → B_(0,r]`**: the isomorphism
`φ⁻¹ : B_(0,r] ≅ B_(0,q r]` followed by restriction to `B_(0,r]`. It is an endomorphism that is
usually not surjective, since its values extend to exponents in `(0, q r]`. -/
noncomputable def puncturedDiscFrobeniusInv (hr : 0 < r) : D r →ₐ[O] D r :=
  ((puncturedDiscRestrict hpow hπ hc
    (le_mul_of_one_le_left hr.le (Nat.one_le_cast.2 Nat.card_pos))).restrictScalars O).comp
      (puncturedDiscFrobeniusEquiv hpow hπ hc r).symm.toAlgHom

theorem puncturedDiscFrobeniusInv_apply (hr : 0 < r) (x : D r) :
    puncturedDiscFrobeniusInv hpow hπ hc hr x = puncturedDiscRestrict hpow hπ hc
      (le_mul_of_one_le_left hr.le (Nat.one_le_cast.2 Nat.card_pos))
        ((puncturedDiscFrobeniusEquiv hpow hπ hc r).symm x) := (rfl)

/-- The inverse Frobenius undoes the Frobenius `B_(0,q r] → B_(0,r]`, up to restriction. -/
@[simp]
theorem puncturedDiscFrobeniusInv_puncturedDiscFrobenius (hr : 0 < r) (x : D (q * r)) :
    puncturedDiscFrobeniusInv hpow hπ hc hr (puncturedDiscFrobenius hpow hπ hc r x) =
      puncturedDiscRestrict hpow hπ hc
        (le_mul_of_one_le_left hr.le (Nat.one_le_cast.2 Nat.card_pos)) x := by
  rw [puncturedDiscFrobeniusInv_apply, puncturedDiscFrobeniusEquiv_symm_puncturedDiscFrobenius]

/-- The inclusion `B_(0,r] → ℛ` intertwines the inverse Frobenii. -/
@[simp]
theorem of_puncturedDiscFrobeniusInv (hr : 0 < r) (x : D r) :
    ExtendedRobbaRing.of hpow hπ hc hr (puncturedDiscFrobeniusInv hpow hπ hc hr x) =
      (ExtendedRobbaRing.frobeniusEquiv hpow hπ hc).symm
        (ExtendedRobbaRing.of hpow hπ hc hr x) := by
  rw [puncturedDiscFrobeniusInv_apply, ExtendedRobbaRing.of_puncturedDiscRestrict,
    ExtendedRobbaRing.frobeniusEquiv_symm_of]

/-- The inverse Frobenius is injective. -/
theorem puncturedDiscFrobeniusInv_injective (hr : 0 < r) :
    Injective (puncturedDiscFrobeniusInv hpow hπ hc hr) :=
  (puncturedDiscRestrict_injective hr
    (le_mul_of_one_le_left hr.le (Nat.one_le_cast.2 Nat.card_pos))).comp
      (puncturedDiscFrobeniusEquiv hpow hπ hc r).symm.injective

/-- The inverse Frobenius commutes with restriction to a smaller punctured disc. -/
theorem puncturedDiscRestrict_puncturedDiscFrobeniusInv (hr' : 0 < r') (h : r' ≤ r) (x : D r) :
    puncturedDiscRestrict hpow hπ hc h
        (puncturedDiscFrobeniusInv hpow hπ hc (hr'.trans_le h) x) =
      puncturedDiscFrobeniusInv hpow hπ hc hr' (puncturedDiscRestrict hpow hπ hc h x) := by
  obtain ⟨y, rfl⟩ := puncturedDiscFrobenius_bijective.surjective x
  simp [puncturedDiscRestrict_puncturedDiscFrobenius]

/-- **The powers of `φ⁻¹` carry each element of `ℛ` into `B_(0,r]`**, for every `r > 0`. -/
theorem exists_iterate_frobeniusEquiv_symm_eq_of (hr : 0 < r) (x : R) :
    ∃ (n : ℕ) (y : D r), (ExtendedRobbaRing.frobeniusEquiv hpow hπ hc).symm^[n] x =
      ExtendedRobbaRing.of hpow hπ hc hr y := by
  -- `φ⁻ⁿ` maps `B_(0,s]` into `B_(0,qⁿ s]`.
  have key (n : ℕ) : ∀ (s : ℝ) (hs : 0 < s) (y : D s), ∃ (t : ℝ) (ht : 0 < t) (z : D t),
      t = (q : ℝ) ^ n * s ∧ (ExtendedRobbaRing.frobeniusEquiv hpow hπ hc).symm^[n]
        (ExtendedRobbaRing.of hpow hπ hc hs y) = ExtendedRobbaRing.of hpow hπ hc ht z := by
    induction n with
    | zero => exact fun s hs y ↦ ⟨s, hs, y, by simp, rfl⟩
    | succ n ih =>
      intro s hs y
      obtain ⟨t, ht, z, rfl, h⟩ := ih _ (mul_pos (Nat.cast_pos.2 Nat.card_pos) hs)
        ((puncturedDiscFrobeniusEquiv hpow hπ hc s).symm y)
      exact ⟨_, ht, z, by ring, by
        rw [iterate_succ_apply, ExtendedRobbaRing.frobeniusEquiv_symm_of, h]⟩
  obtain ⟨s, hs, y, rfl⟩ := ExtendedRobbaRing.exists_of x
  have hq : (1 : ℝ) < q := Nat.one_lt_cast.2 Finite.one_lt_card
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r / s) hq
  obtain ⟨t, ht, z, rfl, h⟩ := key n s hs y
  exact ⟨n, puncturedDiscRestrict hpow hπ hc ((div_lt_iff₀ hs).1 hn).le z, by
    rw [h, ExtendedRobbaRing.of_puncturedDiscRestrict]⟩

/-! ### Frobenius modules over a punctured disc -/

/-- The category of finite projective modules `M` over `B_(0,r]` with an isomorphism
`(φ⁻¹)^* M ≅ M`. Equivalently, over `B_(0,r/q]` the Frobenius pullback of `M` is identified with the
restriction of `M`. -/
abbrev PuncturedDiscFrobeniusModule (hr : 0 < r) :=
  (isFiniteProjective
    (RingHomClass.toRingHom (puncturedDiscFrobeniusInv hpow hπ hc hr))).FullSubcategory

/-- The inclusion `B_(0,r] → ℛ` intertwines the inverse Frobenii, as ring homomorphisms. -/
theorem of_comp_puncturedDiscFrobeniusInv (hr : 0 < r) :
    (RingHomClass.toRingHom (ExtendedRobbaRing.of hpow hπ hc hr)).comp
        (RingHomClass.toRingHom (puncturedDiscFrobeniusInv hpow hπ hc hr)) =
      RingHom.comp ((ExtendedRobbaRing.frobeniusEquiv hpow hπ hc).toRingEquiv.symm : R →+* R)
        (RingHomClass.toRingHom (ExtendedRobbaRing.of hpow hπ hc hr)) :=
  RingHom.ext (of_puncturedDiscFrobeniusInv hpow hπ hc hr)

/-- The inclusion `B_(0,r] → ℛ` induces an isomorphism of colimits along the inverse Frobenii. -/
theorem bijective_iterateColimitMap_of (hr : 0 < r) :
    Bijective (RingHom.IterateColimit.map
      (RingHomClass.toRingHom (puncturedDiscFrobeniusInv hpow hπ hc hr))
      ((ExtendedRobbaRing.frobeniusEquiv hpow hπ hc).toRingEquiv.symm : R →+* R)
      (RingHomClass.toRingHom (ExtendedRobbaRing.of hpow hπ hc hr))
      (RingHom.congr_fun (of_comp_puncturedDiscFrobeniusInv hpow hπ hc hr))) :=
  ⟨RingHom.IterateColimit.map_injective _ (ExtendedRobbaRing.of_injective hr),
    (RingHom.IterateColimit.map_surjective_iff _ _).2
      (exists_iterate_frobeniusEquiv_symm_eq_of hpow hπ hc hr)⟩

/-- **Base change from `B_(0,r]` to `ℛ` is an equivalence** on finite projective modules with an
isomorphism `(φ⁻¹)^* M ≅ M`, for every `r > 0`. -/
theorem isEquivalence_extendScalarsFiniteProjective_of (hr : 0 < r) :
    (extendScalarsFiniteProjective _
      (of_comp_puncturedDiscFrobeniusInv hpow hπ hc hr)).IsEquivalence :=
  isEquivalence_extendScalarsFiniteProjective_of_bijective _
    (bijective_iterateColimitMap_of hpow hπ hc hr)

/-- **Frobenius modules over `ℛ` are Frobenius modules over the punctured disc of any radius.** The
equivalence sends a module `M` over `B_(0,r]` with an isomorphism `(φ⁻¹)^* M ≅ M` to its base change
to `ℛ`, with the Frobenius inverse to the one induced by `φ⁻¹`. -/
noncomputable def puncturedDiscFrobeniusModuleEquivalence (hr : 0 < r) :
    PuncturedDiscFrobeniusModule hpow hπ hc hr ≌ ExtendedRobbaFrobeniusModule hpow hπ hc :=
  have := isEquivalence_extendScalarsFiniteProjective_of hpow hπ hc hr
  (extendScalarsFiniteProjective _
    (of_comp_puncturedDiscFrobeniusInv hpow hπ hc hr)).asEquivalence.trans
      (reverseFiniteProjectiveEquivalence
        (ExtendedRobbaRing.frobeniusEquiv hpow hπ hc).toRingEquiv).symm

/-- The functor of `puncturedDiscFrobeniusModuleEquivalence` is base change to `ℛ` followed by
passage to the inverse Frobenius. -/
theorem puncturedDiscFrobeniusModuleEquivalence_functor (hr : 0 < r) :
    (puncturedDiscFrobeniusModuleEquivalence hpow hπ hc hr).functor =
      extendScalarsFiniteProjective _ (of_comp_puncturedDiscFrobeniusInv hpow hπ hc hr) ⋙
        (reverseFiniteProjectiveEquivalence
          (ExtendedRobbaRing.frobeniusEquiv hpow hπ hc).toRingEquiv).inverse := (rfl)

/-- The equivalence between Frobenius modules over `B_(0,r]` and over `ℛ` is braided monoidal. -/
noncomputable instance (hr : 0 < r) :
    (puncturedDiscFrobeniusModuleEquivalence hpow hπ hc hr).functor.Braided :=
  -- The functor is this composite by `puncturedDiscFrobeniusModuleEquivalence_functor`.
  inferInstanceAs (extendScalarsFiniteProjective _
    (of_comp_puncturedDiscFrobeniusInv hpow hπ hc hr) ⋙
      (reverseFiniteProjectiveEquivalence
        (ExtendedRobbaRing.frobeniusEquiv hpow hπ hc).toRingEquiv).inverse).Braided

/-- Base change from `B_(0,r]` to `ℛ` preserves and reflects the short exact sequences of finite
projective Frobenius modules. -/
theorem shortExact_map_extendScalarsFiniteProjective_of_iff (hr : 0 < r)
    (T : ShortComplex (PuncturedDiscFrobeniusModule hpow hπ hc hr)) :
    ((T.map (extendScalarsFiniteProjective _
      (of_comp_puncturedDiscFrobeniusInv hpow hπ hc hr))).map
        (ObjectProperty.ι _ ⋙ forget _)).ShortExact ↔
      (T.map (ObjectProperty.ι _ ⋙ forget _)).ShortExact :=
  shortExact_map_extendScalarsFiniteProjective_iff _
    (bijective_iterateColimitMap_of hpow hπ hc hr) T

/-- **The equivalence between Frobenius modules over `B_(0,r]` and over `ℛ` is exact in both
directions**: it preserves and reflects short exact sequences of underlying modules. -/
theorem shortExact_map_puncturedDiscFrobeniusModuleEquivalence_iff (hr : 0 < r)
    (T : ShortComplex (PuncturedDiscFrobeniusModule hpow hπ hc hr)) :
    ((T.map (puncturedDiscFrobeniusModuleEquivalence hpow hπ hc hr).functor).map
        (ObjectProperty.ι _ ⋙ forget _)).ShortExact ↔
      (T.map (ObjectProperty.ι _ ⋙ forget _)).ShortExact :=
  -- By `puncturedDiscFrobeniusModuleEquivalence_functor`, the functor is base change followed by
  -- passage to the inverse Frobenius, which does not change the underlying modules.
  (ShortComplex.shortExact_iff_of_iso ((T.map (extendScalarsFiniteProjective _
    (of_comp_puncturedDiscFrobeniusInv hpow hπ hc hr))).mapNatIso
      (Functor.isoWhiskerLeft (ObjectProperty.ι _) (reverseCompForgetIso
        (σ := (ExtendedRobbaRing.frobeniusEquiv hpow hπ hc).toRingEquiv.symm))))).trans
    (shortExact_map_extendScalarsFiniteProjective_of_iff hpow hπ hc hr T)

/-! ### Change of the radius -/

/-- Restriction `B_(0,r] → B_(0,r']` intertwines the inverse Frobenii, as ring homomorphisms. -/
theorem puncturedDiscRestrict_comp_puncturedDiscFrobeniusInv (hr' : 0 < r') (h : r' ≤ r) :
    (RingHomClass.toRingHom (puncturedDiscRestrict hpow hπ hc h)).comp
        (RingHomClass.toRingHom (puncturedDiscFrobeniusInv hpow hπ hc (hr'.trans_le h))) =
      (RingHomClass.toRingHom (puncturedDiscFrobeniusInv hpow hπ hc hr')).comp
        (RingHomClass.toRingHom (puncturedDiscRestrict hpow hπ hc h)) :=
  RingHom.ext (puncturedDiscRestrict_puncturedDiscFrobeniusInv hpow hπ hc hr' h)

/-- **Restriction to a smaller punctured disc is an equivalence** on finite projective modules with
an isomorphism `(φ⁻¹)^* M ≅ M`. -/
theorem isEquivalence_extendScalarsFiniteProjective_puncturedDiscRestrict (hr' : 0 < r')
    (h : r' ≤ r) :
    (extendScalarsFiniteProjective _
      (puncturedDiscRestrict_comp_puncturedDiscFrobeniusInv hpow hπ hc hr' h)).IsEquivalence := by
  refine isEquivalence_extendScalarsFiniteProjective_of_bijective _
    ⟨RingHom.IterateColimit.map_injective _ (puncturedDiscRestrict_injective hr' h),
      (RingHom.IterateColimit.map_surjective_iff _ _).2 fun y ↦ ?_⟩
  -- A power of `φ⁻¹` carries `y` into `B_(0,r]`, and this can be checked in `ℛ`.
  obtain ⟨n, x, hx⟩ := exists_iterate_frobeniusEquiv_symm_eq_of hpow hπ hc (hr'.trans_le h)
    (ExtendedRobbaRing.of hpow hπ hc hr' y)
  refine ⟨n, x, ExtendedRobbaRing.of_injective hr' ?_⟩
  have hn := (show Semiconj (ExtendedRobbaRing.of hpow hπ hc hr')
    (puncturedDiscFrobeniusInv hpow hπ hc hr') (ExtendedRobbaRing.frobeniusEquiv hpow hπ hc).symm
      from of_puncturedDiscFrobeniusInv hpow hπ hc hr').iterate_right n y
  exact hn.trans (hx.trans (ExtendedRobbaRing.of_puncturedDiscRestrict hr' h x).symm)

/-- The equivalences `puncturedDiscFrobeniusModuleEquivalence` for different radii are compatible
with restriction to a smaller punctured disc. -/
noncomputable def puncturedDiscFrobeniusModuleEquivalenceRestrictIso (hr' : 0 < r') (h : r' ≤ r) :
    extendScalarsFiniteProjective _
        (puncturedDiscRestrict_comp_puncturedDiscFrobeniusInv hpow hπ hc hr' h) ⋙
      (puncturedDiscFrobeniusModuleEquivalence hpow hπ hc hr').functor ≅
        (puncturedDiscFrobeniusModuleEquivalence hpow hπ hc (hr'.trans_le h)).functor :=
  -- Both functors are composites by `puncturedDiscFrobeniusModuleEquivalence_functor`.
  Functor.isoWhiskerRight (extendScalarsFiniteProjectiveComp' _ _ _ _ _
    (RingHom.ext fun x ↦ (ExtendedRobbaRing.of_puncturedDiscRestrict hr' h x).symm) _).symm
    (reverseFiniteProjectiveEquivalence
      (ExtendedRobbaRing.frobeniusEquiv hpow hπ hc).toRingEquiv).inverse

end TauCeti.RamifiedWittVector
