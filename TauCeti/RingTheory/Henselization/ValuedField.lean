/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.RingTheory.Henselization.ValuationRing
import Mathlib.RingTheory.Artinian.Module
import TauCeti.RingTheory.Henselization.IndEtale
import TauCeti.RingTheory.Henselization.Quotient
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# The henselization of a valued field

For a valuation subring `V` of a field `K`, let `Vʰ` be the henselization of the local ring `V`,
that is, `TauCeti.Henselization.algebra` of the maximal ideal of `V`. It is a valuation ring
(`TauCeti.Henselization.valuationRing_algebra`), and the *henselization of the valued field*
`(K, V)` is its fraction field `Kʰ = Frac Vʰ`, with `Vʰ` as valuation subring. No second
henselization is constructed: the ring of integers of `Kʰ` is the henselization of the local
ring `V`.

The field `K` is the fraction field of `V`, so the injective map `V → Vʰ → Kʰ` extends to `K`.
Since `V → Vʰ` is a local homomorphism (`TauCeti.Henselization.isLocalHom_algebraMap`), the
valuation subring `Vʰ` of `Kʰ` lies over `V`. Henselization preserves every finite quotient
`V ⧸ aV`, which is an Artinian quotient of the local ring `V`, and by faithful flatness an
infinite one injects into `Vʰ ⧸ aVʰ`; so these quotients have the same order.

## Main definitions and results

* `ValuationSubring.HenselizationField V`: the henselization `Kʰ = Frac Vʰ` of `(K, V)`, with its
  `K`-algebra structure.
* `ValuationSubring.henselization V`: the valuation subring `Vʰ` of `Kʰ`.
* `ValuationSubring.henselizationEquiv V`: the isomorphism of `Vʰ` with this valuation subring.
* `ValuationSubring.comap_henselization`: `Vʰ` lies over `V`.
* `ValuationSubring.natCard_quotient_span_henselizationEquiv`: for `a ∈ V`, the quotients
  `V ⧸ aV` and `Vʰ ⧸ aVʰ` have the same order (both infinite, or both finite of equal size).
* `ValuationSubring.natCard_quotient_span_natCast_henselization`: the same for `a` a natural
  number.

## References

* [Stacks Project, Lemma 15.125.6](https://stacks.math.columbia.edu/tag/0ASK)
-/

public section

open IsLocalRing

universe u

namespace ValuationSubring

variable {K : Type u} [Field K] (V : ValuationSubring K)

/-- The henselization `Kʰ` of the valued field `(K, V)`: the fraction field of the henselization
`Vʰ` of the local ring `V`. -/
abbrev HenselizationField : Type u :=
  FractionRing (TauCeti.Henselization.algebra (maximalIdeal V))

/-- The structure map `V → Kʰ` is injective. -/
theorem algebraMap_henselizationField_injective :
    Function.Injective (algebraMap V V.HenselizationField) := by
  rw [IsScalarTower.algebraMap_eq V (TauCeti.Henselization.algebra (maximalIdeal V)),
    RingHom.coe_comp]
  exact (IsFractionRing.injective _ _).comp (FaithfulSMul.algebraMap_injective _ _)

/-- The field `K` embeds into its henselization `Kʰ`, extending `V → Kʰ` from the fraction field
`K` of `V`. -/
noncomputable instance : Algebra K V.HenselizationField :=
  (IsFractionRing.lift (K := K) V.algebraMap_henselizationField_injective).toAlgebra

instance : IsScalarTower V K V.HenselizationField :=
  .of_algebraMap_eq fun x ↦ (IsFractionRing.lift_algebraMap (K := K)
    V.algebraMap_henselizationField_injective x).symm

/-- The henselization `Vʰ` of `V`, as a valuation subring of the henselization `Kʰ` of
`(K, V)`. -/
noncomputable def henselization : ValuationSubring V.HenselizationField :=
  (ValuationRing.valuation (TauCeti.Henselization.algebra (maximalIdeal V))
    V.HenselizationField).valuationSubring

variable {V} in
/-- The elements of `henselization V` are the images of the elements of `Vʰ`. -/
theorem mem_henselization_iff {x : V.HenselizationField} :
    x ∈ V.henselization ↔
      ∃ a : TauCeti.Henselization.algebra (maximalIdeal V), algebraMap _ _ a = x :=
  ValuationRing.mem_integer_iff _ _ x

@[simp]
theorem algebraMap_mem_henselization (a : TauCeti.Henselization.algebra (maximalIdeal V)) :
    algebraMap _ V.HenselizationField a ∈ V.henselization :=
  mem_henselization_iff.mpr ⟨a, rfl⟩

/-- The henselization `Vʰ` of the local ring `V` is isomorphic to the valuation subring
`henselization V` of `Kʰ`, through the structure map `Vʰ → Kʰ`. -/
noncomputable def henselizationEquiv :
    TauCeti.Henselization.algebra (maximalIdeal V) ≃+* V.henselization :=
  RingEquiv.ofBijective
    ((algebraMap _ V.HenselizationField).codRestrict V.henselization
      V.algebraMap_mem_henselization)
    ⟨fun _ _ h ↦ IsFractionRing.injective _ V.HenselizationField (congrArg Subtype.val h),
      fun x ↦ (mem_henselization_iff.mp x.property).imp fun _ ha ↦ Subtype.ext ha⟩

@[simp]
theorem coe_henselizationEquiv (a : TauCeti.Henselization.algebra (maximalIdeal V)) :
    (V.henselizationEquiv a : V.HenselizationField) = algebraMap _ _ a :=
  (rfl)

/-- The henselization `Vʰ` lies over `V`: its preimage in `K` is `V`. -/
theorem comap_henselization :
    V.henselization.comap (algebraMap K V.HenselizationField) = V := by
  refine comap_eq_of_map_maximalIdeal_le
    (algebraMap V (TauCeti.Henselization.algebra (maximalIdeal V)))
    (algebraMap _ V.HenselizationField) (Q := maximalIdeal _)
    (Ideal.map_le_iff_le_comap.mpr (map_nonunit _)) (algebraMap_mem_henselization V)
    (fun a ha ↦ ?_) _ fun x ↦ ?_
  · rw [← coe_henselizationEquiv, coe_mem_nonunits_iff]
    exact map_nonunit (V.henselizationEquiv : _ →+* V.henselization) a ha
  · exact (IsScalarTower.algebraMap_apply V K _ x).symm.trans
      (IsScalarTower.algebraMap_apply V _ _ x)

/-- Henselization does not change the order of a principal quotient: `Vʰ ⧸ aVʰ` and `V ⧸ aV`
have the same cardinality for every `a ∈ V`, with the junk value `0` of `Nat.card` on both sides
when they are infinite. -/
theorem natCard_quotient_span_henselizationEquiv (a : V) :
    Nat.card (V.henselization ⧸
        Ideal.span {V.henselizationEquiv (algebraMap V (TauCeti.Henselization.algebra
          (maximalIdeal V)) a)}) =
      Nat.card (V ⧸ Ideal.span {a}) := by
  let A := TauCeti.Henselization.algebra (maximalIdeal V)
  have hW : ((Ideal.span {a}).map (algebraMap V A)).map
      (V.henselizationEquiv : A →+* V.henselization) =
        Ideal.span {V.henselizationEquiv (algebraMap V A a)} := by
    rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
      RingEquiv.coe_toRingHom]
  rw [← Nat.card_congr (Ideal.quotientEquiv _ _ V.henselizationEquiv hW.symm).toEquiv]
  by_cases hfin : Finite (V ⧸ Ideal.span {a})
  · -- A finite quotient of the local ring `V` is Artinian, so henselization preserves it.
    have : IsArtinianRing (V ⧸ Ideal.span {a}) := isArtinian_of_finite
    exact (Nat.card_eq_of_bijective _
      (TauCeti.Henselization.reducedMap_bijective_of_isArtinianRing _)).symm
  · -- An infinite quotient injects into the corresponding quotient of `Vʰ`.
    have := not_finite_iff_infinite.mp hfin
    have := Infinite.of_injective _ (TauCeti.Henselization.reducedMap_injective_of_le_jacobson
      (ringJacobson_eq_maximalIdeal V).ge (Ideal.span {a}))
    rw [Nat.card_eq_zero_of_infinite, Nat.card_eq_zero_of_infinite]

/-- Henselization does not change the order of the quotient by a natural number `n`. -/
theorem natCard_quotient_span_natCast_henselization (n : ℕ) :
    Nat.card (V.henselization ⧸ Ideal.span {(n : V.henselization)}) =
      Nat.card (V ⧸ Ideal.span {(n : V)}) := by
  simpa using V.natCard_quotient_span_henselizationEquiv n

end ValuationSubring
