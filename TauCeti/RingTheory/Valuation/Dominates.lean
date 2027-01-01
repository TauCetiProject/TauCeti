/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring
public import TauCeti.RingTheory.Valuation.Center
public import TauCeti.RingTheory.Valuation.Composite.Basic
import TauCeti.RingTheory.TensorProduct.Quotient
import TauCeti.RingTheory.Valuation.Ramification.FundamentalInequality
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Valuations dominating a local ring

Let `R` be a local ring with maximal ideal `m` and a ring map to a field `K`. A valuation subring
`V` of `K` *dominates* `R` when `R` maps into `V` and the centre of `V` on `R`, the ideal of the
elements of `R` that are nonunits of `V`, is `m`: in the notation of
`ValuationSubring.IsCenteredAt`, `V` is centred at `m`. Equivalently, the map `R → V` is a local
homomorphism, and for a local subring `R` of `K` this is Mathlib's domination order
`R ≤ V.toLocalSubring` on `LocalSubring K`. Every local ring mapping to `K` is dominated by some
valuation subring of `K`. This is the setting of the Abhyankar inequality for Noetherian local
domains, where the rational rank of the value group of `V` and the transcendence degree of its
residue field over that of `R` are compared with the dimension of `R`.

Domination behaves well under composites. Let `V = W ∘ U` be the composite of a valuation subring
`W` of `K` with a valuation subring `U` of its residue field `κ(W)` (`W.comapResidue U`), and
suppose that `V` dominates `R`. Then `W` contains `R` with a centre `p ⊆ m`
(`ValuationSubring.IsCenteredAt.exists_isCenteredAt_of_le`), it dominates the localization
`R_p`, the residue field `κ(p)` embeds in `κ(W)`, and the valuation `U ∩ κ(p)` of `κ(p)`
dominates `R / p`. This splits a statement about `V` on `R` into statements about `W` on `R_p`
and about `U ∩ κ(p)` on `R / p`, as in arguments by induction on the height.

## Main definitions and results

* `ValuationSubring.Dominates V R`: `V` dominates the local ring `R`.
* `ValuationSubring.dominates_iff_centerIdeal_eq`: `V` dominates `R` exactly when its centre
  `Valuation.centerIdeal` on `R` is the maximal ideal.
* `ValuationSubring.dominates_iff_isLocalHom`: domination as a local homomorphism `R → V`
  compatible with the maps to `K`.
* `ValuationSubring.Dominates.exists_isLocalHom_algebraMap`: a dominating valuation subring is an
  `R`-algebra with `R → V` a local homomorphism.
* `ValuationSubring.dominates_iff_le_toLocalSubring`: for a local subring, domination is
  Mathlib's domination order on `LocalSubring K`.
* `ValuationSubring.exists_dominates`: every local ring mapping to `K` is dominated by a valuation
  subring of `K`.
* `ValuationSubring.top_dominates_iff_isField`: the trivial valuation dominates a local ring
  embedded in `K` only when it is a field.
* `ValuationSubring.IsCenteredAt.dominates_of_isLocalization`: a valuation subring centred at `p`
  dominates the localization at `p`.
* `Ideal.exists_valuationSubring_algHom_isUnit_iff`: for a prime `P` of an `R`-algebra `H` lying
  over the maximal ideal of `R` and containing the kernel of a map from `H` to a field, a valuation
  subring dominating `R` that contains the image of `H`, with the elements outside `P` as units.
* `IsLocalRing.exists_valuationSubring_algHom_isUnit_iff`: the case where `H` has an integral
  special fibre and `P` is the extension of the maximal ideal of `R`.
* `ValuationSubring.Dominates.comap_dominates_quotient`: if `W ∘ U` dominates `R` and `W` is
  centred at `p`, then `U ∩ κ(p)` dominates `R / p`.
* `ValuationRing.exists_valuationSubring_residue_eq`: a local homomorphism from a valuation ring to
  an algebraically closed field extends to a valuation subring of any algebraic extension of the
  fraction field.

## References

* [The Stacks Project], Tags 00I9 (domination of local rings) and 00IA (existence of a dominating
  valuation ring).
* [J. Novacoski, M. Spivakovsky, *Reduction of local uniformization to the rank one case*,
  Valuation Theory in Interaction, EMS Series of Congress Reports (2014)], Lemma 2.3, for the
  behaviour of domination under composites.
-/

public section

open IsLocalRing
open scoped TensorProduct

namespace ValuationSubring

variable {K : Type*} [Field K]

section Dominates

variable (V : ValuationSubring K) (R : Type*) [CommRing R] [IsLocalRing R] [Algebra R K]

/-- A valuation subring `V` of `K` **dominates** a local ring `R` mapping to `K` when `R` maps into
`V` and the centre of `V` on `R` is the maximal ideal of `R`: an element of `R` is a nonunit of
`V` exactly when it lies in the maximal ideal. -/
def Dominates : Prop :=
  V.IsCenteredAt (maximalIdeal R)

variable {V R}

/-- Domination of `R` is being centred at the maximal ideal of `R`. -/
theorem dominates_iff_isCenteredAt : V.Dominates R ↔ V.IsCenteredAt (maximalIdeal R) :=
  Iff.rfl

alias ⟨Dominates.isCenteredAt, IsCenteredAt.dominates⟩ := dominates_iff_isCenteredAt

/-- A valuation subring centred at `P` on a local ring `R` dominates `R` exactly when `P` is the
maximal ideal. -/
theorem IsCenteredAt.dominates_iff {P : Ideal R} (h : V.IsCenteredAt P) :
    V.Dominates R ↔ P = maximalIdeal R :=
  ⟨fun h' ↦ h.unique h'.isCenteredAt, fun hP ↦ (hP ▸ h).dominates⟩

/-- A valuation subring `V` containing the image of `R` dominates `R` exactly when its centre on
`R` is the maximal ideal of `R`. -/
theorem dominates_iff_centerIdeal_eq (hR : ∀ r : R, V.valuation (algebraMap R K r) ≤ 1) :
    V.Dominates R ↔ V.valuation.centerIdeal R hR = maximalIdeal R :=
  (V.isCenteredAt_centerIdeal hR).dominates_iff

/-- A ring map `f : R → V` lifting the map `R → K` is local exactly when `V` dominates `R`. -/
private theorem dominates_iff_isLocalHom_of_coe_eq (f : R →+* V)
    (hf : ∀ r, (f r : K) = algebraMap R K r) : V.Dominates R ↔ IsLocalHom f := by
  have key : IsLocalHom f ↔ (maximalIdeal V).comap f = maximalIdeal R := (local_hom_tfae f).out 1 5
  rw [key, dominates_iff_isCenteredAt]
  refine ⟨fun h ↦ Ideal.ext fun r ↦ ?_, fun h ↦ ⟨fun r ↦ hf r ▸ (f r).property, fun r ↦ ?_⟩⟩
  · rw [Ideal.mem_comap, ← coe_mem_nonunits_iff, hf, h.algebraMap_mem_nonunits_iff]
  · rw [← hf, coe_mem_nonunits_iff, ← Ideal.mem_comap, h]

/-- `V` dominates `R` exactly when `R → K` factors through a local homomorphism `R → V`. -/
theorem dominates_iff_exists_isLocalHom_codRestrict :
    V.Dominates R ↔ ∃ h : ∀ r : R, algebraMap R K r ∈ V,
      IsLocalHom ((algebraMap R K).codRestrict V h) :=
  ⟨fun hV ↦ ⟨hV.isCenteredAt.algebraMap_mem,
      (dominates_iff_isLocalHom_of_coe_eq _ fun _ ↦ rfl).mp hV⟩,
    fun ⟨_, hl⟩ ↦ (dominates_iff_isLocalHom_of_coe_eq _ fun _ ↦ rfl).mpr hl⟩

/-- For an `R`-algebra structure on `V` compatible with the map to `K`, `V` dominates `R` exactly
when `R → V` is a local homomorphism. -/
theorem dominates_iff_isLocalHom [Algebra R V] [IsScalarTower R V K] :
    V.Dominates R ↔ IsLocalHom (algebraMap R V) :=
  dominates_iff_isLocalHom_of_coe_eq _ fun r ↦ (IsScalarTower.algebraMap_apply R V K r).symm

/-- A valuation subring dominating `R` carries an `R`-algebra structure, compatible with the map
to `K`, for which `R → V` is a local homomorphism. -/
theorem Dominates.exists_isLocalHom_algebraMap (hV : V.Dominates R) :
    ∃ (_ : Algebra R V) (_ : IsScalarTower R V K), IsLocalHom (algebraMap R V) := by
  obtain ⟨h, hl⟩ := dominates_iff_exists_isLocalHom_codRestrict.mp hV
  let : Algebra R V := ((algebraMap R K).codRestrict V h).toAlgebra
  exact ⟨this, .of_algebraMap_eq fun _ ↦ rfl, hl⟩

variable (K R) in
/-- **Existence of a dominating valuation**: every local ring with a map to a field `K` is
dominated by some valuation subring of `K`. -/
theorem exists_dominates : ∃ V : ValuationSubring K, V.Dominates R := by
  obtain ⟨V, h, hl⟩ := IsLocalRing.exists_factor_valuationRing (algebraMap R K)
  exact ⟨V, dominates_iff_exists_isLocalHom_codRestrict.mpr ⟨h, hl⟩⟩

/-- For a local subring `S` of `K`, `V` dominates `S` exactly when `S ≤ V.toLocalSubring` in
Mathlib's domination order on `LocalSubring K`. -/
theorem dominates_iff_le_toLocalSubring (S : LocalSubring K) :
    V.Dominates S.toSubring ↔ S ≤ V.toLocalSubring :=
  -- `Subring.inclusion` is by definition the corestriction of the inclusion `S → K`
  dominates_iff_exists_isLocalHom_codRestrict.trans
    ⟨fun ⟨h, hl⟩ ↦ ⟨fun x hx ↦ h ⟨x, hx⟩, hl⟩, fun ⟨h, hl⟩ ↦ ⟨fun x ↦ h x.property, hl⟩⟩

/-- The trivial valuation subring `K` dominates `R` exactly when the maximal ideal of `R` is the
kernel of `R → K`: its only nonunit is `0`. -/
theorem top_dominates_iff :
    (⊤ : ValuationSubring K).Dominates R ↔ RingHom.ker (algebraMap R K) = maximalIdeal R := by
  have hnu (x : K) : x ∈ (⊤ : ValuationSubring K).nonunits ↔ x = 0 := by
    simp [mem_nonunits_iff_or]
  refine ⟨fun h ↦ Ideal.ext fun r ↦ ?_,
    fun h ↦ IsCenteredAt.dominates ⟨fun _ ↦ mem_top _, fun r ↦ ?_⟩⟩
  · rw [RingHom.mem_ker, ← hnu, h.isCenteredAt.algebraMap_mem_nonunits_iff]
  · rw [hnu, ← RingHom.mem_ker, h]

/-- The trivial valuation subring `K` dominates a local ring embedded in `K` only when it is a
field. -/
theorem top_dominates_iff_isField [FaithfulSMul R K] :
    (⊤ : ValuationSubring K).Dominates R ↔ IsField R := by
  rw [top_dominates_iff, FaithfulSMul.ker_algebraMap_eq_bot, isField_iff_maximalIdeal_eq, eq_comm]

end Dominates

section Composite

variable {R : Type*} [CommRing R] [IsLocalRing R] [Algebra R K]

/-- **A valuation subring dominates the localization at its centre**: if `A` is centred at `P` on
`B`, it dominates every localization `B_P` mapping compatibly to `K`. -/
theorem IsCenteredAt.dominates_of_isLocalization {B : Type*} [CommRing B] [Algebra B K]
    {A : ValuationSubring K} {P : Ideal B} [P.IsPrime] (h : A.IsCenteredAt P) (S : Type*)
    [CommRing S] [IsLocalRing S] [Algebra B S] [IsLocalization.AtPrime S P] [Algebra S K]
    [IsScalarTower B S K] : A.Dominates S :=
  (IsLocalization.AtPrime.map_eq_maximalIdeal P S ▸
    h.map_of_isLocalization P.primeCompl disjoint_compl_left).dominates

/-- **A dominating valuation with prescribed units.** Let `H` be an algebra over the local ring `R`,
with a map to a field `L`, and let `P` be a prime of `H` that lies over the maximal ideal of `R` and
contains the kernel of `H → L`. There is a valuation subring `V` of `L` that dominates `R` and
contains the image of `H`, such that an element of `H` is a unit in `V` exactly when it is not in
`P`. -/
theorem _root_.Ideal.exists_valuationSubring_algHom_isUnit_iff {H L : Type*} [CommRing H]
    [Algebra R H] [Field L] [Algebra H L] [Algebra R L] [IsScalarTower R H L] (P : Ideal H)
    [P.IsPrime] [P.LiesOver (maximalIdeal R)] (hP : RingHom.ker (algebraMap H L) ≤ P) :
    ∃ (V : ValuationSubring L) (_ : Algebra R V) (_ : IsScalarTower R V L)
      (_ : IsLocalHom (algebraMap R V)) (x : H →ₐ[R] V),
      (∀ h, (x h : L) = algebraMap H L h) ∧ ∀ h, IsUnit (x h) ↔ h ∉ P := by
  obtain ⟨V, hV⟩ := P.exists_valuationSubring_isCenteredAt hP
  have hVR : V.Dominates R := hV.under.dominates_iff.mpr (P.over_def (maximalIdeal R)).symm
  let : Algebra R V :=
    ((algebraMap R L).codRestrict V hVR.isCenteredAt.algebraMap_mem).toAlgebra
  have hRV (r : R) : ((algebraMap R V r : V) : L) = algebraMap R L r := by
    rw [RingHom.algebraMap_toAlgebra, RingHom.codRestrict_apply]
  have : IsScalarTower R V L := .of_algebraMap_eq fun r ↦ (hRV r).symm
  let x : H →ₐ[R] V :=
    { (algebraMap H L).codRestrict V hV.algebraMap_mem with
      commutes' r := Subtype.ext <| (IsScalarTower.algebraMap_apply R H L r).symm.trans
        (hRV r).symm }
  have hx (h : H) : (x h : L) = algebraMap H L h := RingHom.codRestrict_apply _ _ _ h
  refine ⟨V, inferInstance, inferInstance, dominates_iff_isLocalHom.mp hVR, x, hx, fun h ↦ ?_⟩
  rw [← hV.algebraMap_mem_nonunits_iff, ← hx, coe_mem_nonunits_iff, mem_maximalIdeal,
    _root_.mem_nonunits_iff, not_not]

/-- **A dominating valuation with generic reduction.** Let `H` be an algebra over the local ring `R`
whose special fibre `κ ⊗ H` is a domain, with a map to a field `L` whose kernel is contained in the
extension `m H` of the maximal ideal of `R`. There is a valuation subring `V` of `L` that dominates
`R` and contains the image of `H`, such that an element of `H` is a unit in `V` exactly when it is
not in `m H`. -/
theorem _root_.IsLocalRing.exists_valuationSubring_algHom_isUnit_iff {H L : Type*} [CommRing H]
    [Algebra R H] [IsDomain (ResidueField R ⊗[R] H)] [Field L] [Algebra H L] [Algebra R L]
    [IsScalarTower R H L]
    (hL : RingHom.ker (algebraMap H L) ≤ (maximalIdeal R).map (algebraMap R H)) :
    ∃ (V : ValuationSubring L) (_ : Algebra R V) (_ : IsScalarTower R V L)
      (_ : IsLocalHom (algebraMap R V)) (x : H →ₐ[R] V),
      (∀ h, (x h : L) = algebraMap H L h) ∧
        ∀ h, IsUnit (x h) ↔ h ∉ (maximalIdeal R).map (algebraMap R H) := by
  have : ((maximalIdeal R).map (algebraMap R H)).IsPrime := by
    rw [← ker_residue, ← ResidueField.algebraMap_eq,
      ← Algebra.TensorProduct.ker_includeRight_of_surjective residue_surjective]
    exact RingHom.ker_isPrime _
  have : ((maximalIdeal R).map (algebraMap R H)).LiesOver (maximalIdeal R) :=
    ⟨(Ideal.comap_map_eq_self_of_isMaximal _ Ideal.IsPrime.ne_top').symm⟩
  exact Ideal.exists_valuationSubring_algHom_isUnit_iff _ hL

/-- **Domination by a composite descends to the quotient** (Novacoski–Spivakovsky, Lemma 2.3):
if the composite `W ∘ U` of a valuation subring `W` of `K` with a valuation subring `U` of its
residue field dominates `R`, and `W` is centred at `p` on `R`, then the valuation subring
`U ∩ κ(p)` of the residue field `κ(p)`, the pullback of `U` along `κ(p) → κ(W)`, dominates
`R / p`. -/
theorem Dominates.comap_dominates_quotient {W : ValuationSubring K}
    {U : ValuationSubring (ResidueField W)} (hV : (W.comapResidue U).Dominates R) {p : Ideal R}
    [p.IsPrime] [IsLocalRing (R ⧸ p)] (hp : W.IsCenteredAt p) :
    (U.comap hp.residueFieldMap).Dominates (R ⧸ p) := by
  have : IsLocalHom (Ideal.Quotient.mk p) := .of_surjective _ Ideal.Quotient.mk_surjective
  have hmax (r : R) : Ideal.Quotient.mk p r ∈ maximalIdeal (R ⧸ p) ↔ r ∈ maximalIdeal R := by
    rw [← Ideal.mem_comap, maximalIdeal_comap]
  refine IsCenteredAt.dominates ⟨Ideal.Quotient.mk_surjective.forall.mpr fun r ↦ ?_,
    Ideal.Quotient.mk_surjective.forall.mpr fun r ↦ ?_⟩
  · rw [mem_comap, Ideal.algebraMap_quotient_residueField_mk,
      IsCenteredAt.residueFieldMap_algebraMap, ← coe_mem_comapResidue_iff]
    exact hV.isCenteredAt.algebraMap_mem r
  · rw [mem_nonunits_comap, Ideal.algebraMap_quotient_residueField_mk,
      IsCenteredAt.residueFieldMap_algebraMap, ← coe_mem_nonunits_comapResidue_iff, hmax]
    exact hV.isCenteredAt.algebraMap_mem_nonunits_iff r

end Composite

end ValuationSubring

namespace ValuationRing

/-- **Geometric points of a valuation ring extend to algebraic extensions.** Let `A` be a valuation
ring with fraction field `K` and `L / K` an algebraic extension. A local homomorphism `f` from `A`
to an algebraically closed field `Ω` extends to a valuation subring `V` of `L` with `V ∩ K = A`:
there is a ring map from the residue field of `V` to `Ω` through which `f` factors. This is the
extension theorem for places. -/
theorem exists_valuationSubring_residue_eq {A K L Ω : Type*} [CommRing A] [IsDomain A]
    [ValuationRing A] [Field K] [Algebra A K] [IsFractionRing A K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] [Algebra A L] [IsScalarTower A K L] [Field Ω] [IsAlgClosed Ω]
    (f : A →+* Ω) [IsLocalHom f] :
    ∃ (V : ValuationSubring L) (ψ : ResidueField V →+* Ω),
      (∀ x : K, algebraMap K L x ∈ V ↔ x ∈ (algebraMap A K).range) ∧
      ∀ a (ha : algebraMap A L a ∈ V), ψ (residue V ⟨algebraMap A L a, ha⟩) = f a := by
  -- take for `V` a valuation subring dominating `A`; its residue field is algebraic over that of
  -- `A`, so the map induced by `f` extends to it
  obtain ⟨V, hV⟩ := ValuationSubring.exists_dominates L A
  have hmem := hV.isCenteredAt.algebraMap_mem
  -- `A` is the valuation ring of `w` on `K`; `w.valuationSubring` is by definition `w.integer`
  let w := valuation A K
  let e : A ≃+* w.valuationSubring := equivInteger A K
  have hw : V.comap (algebraMap K L) = w.valuationSubring :=
    ValuationSubring.comap_eq_of_map_maximalIdeal_le (e.symm : w.valuationSubring →+* A)
      (algebraMap A L) (map_maximalIdeal_le _) hmem
      (fun a ha ↦ (hV.isCenteredAt.algebraMap_mem_nonunits_iff a).mpr ha) (algebraMap K L)
      fun x ↦ by
        obtain ⟨a, rfl⟩ := e.surjective x
        rw [RingHom.coe_coe, e.symm_apply_apply, coe_equivInteger_apply,
          ← IsScalarTower.algebraMap_apply]
  have hVK (x : K) : algebraMap K L x ∈ V ↔ x ∈ (algebraMap A K).range := by
    rw [← ValuationSubring.mem_comap, hw, Valuation.mem_valuationSubring_iff,
      ← Valuation.mem_integer_iff, mem_integer_iff, RingHom.mem_range]
  obtain ⟨Γ, _, v, rfl⟩ : ∃ (Γ : Type _) (_ : LinearOrderedCommGroupWithZero Γ)
      (v : Valuation L Γ), v.valuationSubring = V := ⟨_, _, _, V.valuationSubring_valuation⟩
  -- the residue field of `v` is algebraic over that of `w`
  have : w.HasExtension v := .ofComapInteger <| congrArg ValuationSubring.toSubring hw
  let f' : w.valuationSubring →+* Ω := f.comp e.symm
  have : IsLocalHom f' := RingHom.isLocalHom_comp f (e.symm : w.valuationSubring →+* A)
  let : Algebra (ResidueField w.valuationSubring) Ω := (ResidueField.lift f').toAlgebra
  let ψ : ResidueField v.valuationSubring →ₐ[ResidueField w.valuationSubring] Ω :=
    IsAlgClosed.lift
  refine ⟨_, ψ, hVK, fun a ha ↦ ?_⟩
  have hea : algebraMap w.valuationSubring v.valuationSubring (e a) =
      ⟨algebraMap A L a, ha⟩ := Subtype.ext <| by
    rw [Valuation.HasExtension.coe_algebraMap_valuationSubring_eq, coe_equivInteger_apply,
      ← IsScalarTower.algebraMap_apply]
  have hψ : ψ (algebraMap _ _ (residue _ (e a))) = f a := by
    rw [ψ.commutes, RingHom.algebraMap_toAlgebra, ResidueField.lift_residue_apply]
    simp [f']
  rwa [ResidueField.algebraMap_residue, hea] at hψ

end ValuationRing
