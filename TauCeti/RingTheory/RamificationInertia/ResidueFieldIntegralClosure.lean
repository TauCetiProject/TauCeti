/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RamificationInertia.Ramification
public import TauCeti.RingTheory.DiscreteValuationRing.TamelyRamified
import TauCeti.RingTheory.Length.RingEquiv
import TauCeti.RingTheory.RamificationInertia.Unramified

/-!
# Ramification of residue fields over a localization

Let `S` be an integral `R`-algebra, `P` a prime of `R` with localization `Rₚ`, and `L` a field
receiving `S` and `Rₚ` compatibly, generated as a field by the image of `S`. Write
`𝔔 = ker (S → L)`, so that `L` is the residue field of `S` at `𝔔`. Let `B` be the integral closure
of `Rₚ` in `L`. Suppose that at every prime `Q ⊇ 𝔔` of `S` over `P` the localization `S_Q` is
integrally closed and `𝔔` is the kernel of `S → S_Q`.

Then `L` is the fraction field of each such `S_Q`, so `S_Q` contains `B`, and `S_Q` is the
localization of `B` at the maximal ideal `𝔐 = B ∩ 𝔪_{S_Q}`. Every maximal ideal of `B` arises this
way from the prime `Q = 𝔐 ∩ S`, and from no other prime. Hence the ramification index and the
residue field extension of `B` at `𝔐` over `Rₚ` are those of `S` at `Q` over `R`, and:

* `L` is tamely ramified with respect to `Rₚ` iff at every prime `Q ⊇ 𝔔` of `S` over `P` the
  residue field extension `κ(Q) / κ(P)` is separable and the ramification index of `Q` over `R`
  is invertible in `κ(P)`;
* `L` is unramified with respect to `Rₚ` iff at every such `Q` the ramification index is one and
  the residue field extension is separable.

This is the local computation comparing, along a divisor `V(a)` of `Spec R`, Stacks' notion of a
cover tamely ramified in codimension one with its affine form
`TauCeti.Algebra.IsTamelyRamifiedAlong` (see
`TauCeti.AlgebraicGeometry.isTamelyRamifiedInCodimOne_spec_iff`). There `Rₚ` is the local ring
at a codimension-one point `P`, `L` is the residue field of a point of the cover over the generic
point of `Spec Rₚ`, and the normality of `S_Q` comes from `S` being integrally closed in its
generic fibre. No hypothesis that `Rₚ` is a discrete valuation ring, or that `L` is finite over
the fraction field of `Rₚ`, is needed.

## Main results

* `TauCeti.Algebra.isTamelyRamifiedWRT_iff_forall_liesOver`: `L` is tamely ramified with respect
  to `Rₚ` iff the primes of `S` over `P` containing `𝔔` are tamely ramified over `R`.
* `TauCeti.Algebra.isUnramifiedWRT_iff_forall_liesOver`: the same for unramified.

## References

* [Stacks Project, Section 58.31](https://stacks.math.columbia.edu/tag/0BSE).
* [Stacks Project, Definition 15.113.7](https://stacks.math.columbia.edu/tag/09E9).
-/

public section

open IsLocalRing

namespace TauCeti

section Core

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]
  {P : Ideal R} [P.IsPrime] {Rₚ : Type*} [CommRing Rₚ] [Algebra R Rₚ]
  [IsLocalization.AtPrime Rₚ P] {L : Type*} [Field L] [Algebra R L] [Algebra S L] [Algebra Rₚ L]
  [IsScalarTower R S L] [IsScalarTower R Rₚ L]

variable (R Rₚ L) in
/-- The image of `S` in `L` lies in the integral closure of `Rₚ`. -/
private noncomputable def toIntegralClosure : S →+* integralClosure Rₚ L :=
  (algebraMap S L).codRestrict (integralClosure Rₚ L) fun s ↦
    ((Algebra.IsIntegral.isIntegral (R := R) s).map (IsScalarTower.toAlgHom R S L)).tower_top

@[simp]
private theorem coe_toIntegralClosure (s : S) :
    (toIntegralClosure R Rₚ L s : L) = algebraMap S L s :=
  rfl

variable (Q : Ideal S) [Q.IsPrime]
  (hker : RingHom.ker (algebraMap S (Localization.AtPrime Q)) = RingHom.ker (algebraMap S L))
include hker

/-- The elements of `S` outside `Q` do not vanish in `L`. -/
private theorem algebraMap_ne_zero_of_notMem {t : S} (ht : t ∉ Q) : algebraMap S L t ≠ 0 := by
  intro h
  have h0 : algebraMap S (Localization.AtPrime Q) t = 0 := by
    rw [← RingHom.mem_ker, hker, RingHom.mem_ker, h]
  have hu := IsLocalization.map_units (Localization.AtPrime Q) (⟨t, ht⟩ : Q.primeCompl)
  rw [h0] at hu
  exact not_isUnit_zero hu

/-- The map `S_Q → L` induced by `S → L`. -/
private noncomputable def localizationToField : Localization.AtPrime Q →+* L :=
  IsLocalization.lift (M := Q.primeCompl) (g := algebraMap S L) fun t ↦
    (algebraMap_ne_zero_of_notMem Q hker t.property).isUnit

private theorem localizationToField_algebraMap (s : S) :
    localizationToField Q hker (algebraMap S (Localization.AtPrime Q) s) = algebraMap S L s :=
  IsLocalization.lift_eq _ s

private theorem localizationToField_injective :
    Function.Injective (localizationToField Q hker) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨⟨s, t⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl x
  rw [localizationToField, IsLocalization.lift_mk'_spec, mul_zero, ← RingHom.mem_ker, ← hker,
    RingHom.mem_ker] at hx
  -- `mk'_surjective` presents `x` through an uncurried function; expose `mk' s t`.
  change IsLocalization.mk' _ s t = 0
  rw [IsLocalization.mk'_eq_mul_mk'_one, hx, zero_mul]

variable (hL : Subfield.closure (Set.range (algebraMap S L)) = ⊤)
  [Q.LiesOver P] [IsIntegrallyClosed (Localization.AtPrime Q)]
include R P hL

variable (P Rₚ)

omit [Algebra.IsIntegral R S] in
/-- Every element of `L` integral over `Rₚ` comes from `S_Q`: `L` is the fraction field of the
integrally closed domain `S_Q`, and such an element becomes integral over `R` after multiplication
by an element of `R ∖ P`, which is a unit in `S_Q`. -/
private theorem exists_localizationToField_eq (b : integralClosure Rₚ L) :
    ∃ y, localizationToField Q hker y = b := by
  let ψ := localizationToField Q hker
  let : Algebra (Localization.AtPrime Q) L := ψ.toAlgebra
  have hψ : ∀ s, algebraMap (Localization.AtPrime Q) L (algebraMap S _ s) = algebraMap S L s :=
    localizationToField_algebraMap Q hker
  have : FaithfulSMul (Localization.AtPrime Q) L :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (localizationToField_injective Q hker)
  have : IsFractionRing (Localization.AtPrime Q) L := by
    refine IsFractionRing.of_field _ _ fun z ↦ ?_
    have hrange : Subring.closure (Set.range (algebraMap S L)) ≤ (algebraMap S L).range :=
      Subring.closure_le.mpr fun _ ⟨s, hs⟩ ↦ ⟨s, hs⟩
    obtain ⟨_, hy, _, hw, rfl⟩ := Subfield.mem_closure_iff.mp (hL ▸ Subfield.mem_top z)
    obtain ⟨s, rfl⟩ := hrange hy
    obtain ⟨t, rfl⟩ := hrange hw
    exact ⟨algebraMap S _ s, algebraMap S _ t, by rw [hψ, hψ]⟩
  have : IsScalarTower R (Localization.AtPrime Q) L := .of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R S (Localization.AtPrime Q), hψ,
      ← IsScalarTower.algebraMap_apply]
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization P.primeCompl
    (Rₘ := Rₚ) (b : L) b.property
  obtain ⟨y, hy⟩ :=
    IsIntegrallyClosed.isIntegral_iff.mp (hm.tower_top (A := Localization.AtPrime Q))
  -- The multiplier `m ∉ P` maps to a unit of `S_Q`, as `Q` lies over `P`.
  have hmQ : algebraMap R S m ∉ Q := by
    rw [← Ideal.mem_comap, ← Ideal.under_def, ← Ideal.over_def Q P]
    exact m.property
  have hu := IsLocalization.map_units (Localization.AtPrime Q)
    (⟨algebraMap R S m, Ideal.mem_primeCompl_iff.mpr hmQ⟩ : Q.primeCompl)
  have hm' : algebraMap R L m =
      algebraMap (Localization.AtPrime Q) L (algebraMap S _ (algebraMap R S m)) := by
    rw [hψ, ← IsScalarTower.algebraMap_apply]
  refine ⟨hu.unit⁻¹ * y, ?_⟩
  -- The algebra map `S_Q → L` is `ψ`, by the local algebra structure.
  change algebraMap _ L (↑hu.unit⁻¹ * y) = b
  rw [map_mul, hy, Submonoid.smul_def, Algebra.smul_def, hm', ← mul_assoc, ← map_mul,
    IsUnit.val_inv_mul, map_one, one_mul]

/-- The embedding of the integral closure of `Rₚ` in `L` into `S_Q`. -/
private noncomputable def fromIntegralClosure :
    integralClosure Rₚ L →+* Localization.AtPrime Q where
  toFun b := (exists_localizationToField_eq P Rₚ Q hker hL b).choose
  map_one' := localizationToField_injective Q hker <| by
    rw [(exists_localizationToField_eq P Rₚ Q hker hL 1).choose_spec, map_one, OneMemClass.coe_one]
  map_mul' x y := localizationToField_injective Q hker <| by
    rw [(exists_localizationToField_eq P Rₚ Q hker hL _).choose_spec, map_mul,
      (exists_localizationToField_eq P Rₚ Q hker hL _).choose_spec,
      (exists_localizationToField_eq P Rₚ Q hker hL _).choose_spec, MulMemClass.coe_mul]
  map_zero' := localizationToField_injective Q hker <| by
    rw [(exists_localizationToField_eq P Rₚ Q hker hL 0).choose_spec, map_zero,
      ZeroMemClass.coe_zero]
  map_add' x y := localizationToField_injective Q hker <| by
    rw [(exists_localizationToField_eq P Rₚ Q hker hL _).choose_spec, map_add,
      (exists_localizationToField_eq P Rₚ Q hker hL _).choose_spec,
      (exists_localizationToField_eq P Rₚ Q hker hL _).choose_spec, AddMemClass.coe_add]

omit [Algebra.IsIntegral R S] in
private theorem localizationToField_fromIntegralClosure (b : integralClosure Rₚ L) :
    localizationToField Q hker (fromIntegralClosure P Rₚ Q hker hL b) = b :=
  (exists_localizationToField_eq P Rₚ Q hker hL b).choose_spec

omit [Algebra.IsIntegral R S] in
private theorem fromIntegralClosure_injective :
    Function.Injective (fromIntegralClosure P Rₚ Q hker hL) := fun x y h ↦ Subtype.ext <| by
  rw [← localizationToField_fromIntegralClosure P Rₚ Q hker hL x,
    ← localizationToField_fromIntegralClosure P Rₚ Q hker hL y, h]

private theorem fromIntegralClosure_toIntegralClosure (s : S) :
    fromIntegralClosure P Rₚ Q hker hL (toIntegralClosure R Rₚ L s) =
      algebraMap S (Localization.AtPrime Q) s :=
  localizationToField_injective Q hker <| by
    rw [localizationToField_fromIntegralClosure, localizationToField_algebraMap,
      coe_toIntegralClosure]

private theorem fromIntegralClosure_algebraMap (r : R) :
    fromIntegralClosure P Rₚ Q hker hL
        (algebraMap Rₚ (integralClosure Rₚ L) (algebraMap R Rₚ r)) =
      algebraMap R (Localization.AtPrime Q) r := by
  have : algebraMap Rₚ (integralClosure Rₚ L) (algebraMap R Rₚ r) =
      toIntegralClosure R Rₚ L (algebraMap R S r) := Subtype.ext <| by
    -- The algebra map into the subalgebra `B` is the algebra map into `L`, restricted.
    change algebraMap Rₚ L (algebraMap R Rₚ r) = _
    rw [coe_toIntegralClosure, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  rw [this, fromIntegralClosure_toIntegralClosure, ← IsScalarTower.algebraMap_apply]

/-- The maximal ideal of `B` cut out by `S_Q`. -/
private noncomputable def maximalIdealOfLocalization : Ideal (integralClosure Rₚ L) :=
  (maximalIdeal (Localization.AtPrime Q)).comap (fromIntegralClosure P Rₚ Q hker hL)

variable [IsLocalRing Rₚ]

private instance isPrime_maximalIdealOfLocalization :
    (maximalIdealOfLocalization P Rₚ Q hker hL).IsPrime :=
  inferInstanceAs ((maximalIdeal _).comap _).IsPrime

omit [IsLocalRing Rₚ] in
private theorem comap_maximalIdealOfLocalization :
    (maximalIdealOfLocalization P Rₚ Q hker hL).comap (toIntegralClosure R Rₚ L) = Q := by
  ext s
  rw [Ideal.mem_comap, maximalIdealOfLocalization, Ideal.mem_comap,
    fromIntegralClosure_toIntegralClosure, IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q]

private instance liesOver_maximalIdealOfLocalization :
    (maximalIdealOfLocalization P Rₚ Q hker hL).LiesOver (maximalIdeal Rₚ) := by
  refine ⟨le_antisymm ?_ (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance))⟩
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P Rₚ, Ideal.map_le_iff_le_comap]
  intro r hr
  rw [Ideal.mem_comap, Ideal.under_def, Ideal.mem_comap, maximalIdealOfLocalization,
    Ideal.mem_comap, fromIntegralClosure_algebraMap,
    IsScalarTower.algebraMap_apply R S (Localization.AtPrime Q),
    IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q]
  rw [Ideal.over_def Q P] at hr
  exact hr

private instance isMaximal_maximalIdealOfLocalization :
    (maximalIdealOfLocalization P Rₚ Q hker hL).IsMaximal :=
  Ideal.IsMaximal.of_liesOver_isMaximal _ (maximalIdeal Rₚ)

omit [IsLocalRing Rₚ] in
/-- `S_Q` is the localization of `B` at `𝔐`. -/
private theorem isLocalization_atPrime :
    letI := (fromIntegralClosure P Rₚ Q hker hL).toAlgebra
    IsLocalization.AtPrime (Localization.AtPrime Q)
      (maximalIdealOfLocalization P Rₚ Q hker hL) := by
  let := (fromIntegralClosure P Rₚ Q hker hL).toAlgebra
  refine (isLocalization_iff _ _).mpr ⟨fun b ↦ ?_, fun z ↦ ?_, fun {x y} h ↦ ?_⟩
  · exact IsLocalRing.notMem_maximalIdeal.mp b.property
  · obtain ⟨⟨s, t⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl z
    have ht : toIntegralClosure R Rₚ L (t : S) ∈
        (maximalIdealOfLocalization P Rₚ Q hker hL).primeCompl :=
      fun h ↦ t.property ((comap_maximalIdealOfLocalization P Rₚ Q hker hL).le h)
    refine ⟨⟨toIntegralClosure R Rₚ L s, ⟨_, ht⟩⟩, ?_⟩
    -- Unfold the uncurried `mk'` and the algebra map `B → S_Q`, which is `θ`.
    change IsLocalization.mk' _ s t * fromIntegralClosure P Rₚ Q hker hL _ =
      fromIntegralClosure P Rₚ Q hker hL _
    rw [fromIntegralClosure_toIntegralClosure, fromIntegralClosure_toIntegralClosure,
      IsLocalization.mk'_spec]
  · exact ⟨1, by rw [fromIntegralClosure_injective P Rₚ Q hker hL h]⟩

omit [IsLocalRing Rₚ] in
/-- `𝔐` is the only maximal ideal of `B` over `Q`: an element of another one outside `𝔐` would be
a unit of `S_Q` whose numerator lies in `Q`. -/
private theorem eq_maximalIdealOfLocalization (M : Ideal (integralClosure Rₚ L)) [M.IsMaximal]
    (hM : M.comap (toIntegralClosure R Rₚ L) = Q) :
    M = maximalIdealOfLocalization P Rₚ Q hker hL := by
  refine Ideal.IsMaximal.eq_of_le ‹_› (Ideal.IsPrime.ne_top inferInstance) fun b hb ↦ ?_
  by_contra hb'
  have hu : IsUnit (fromIntegralClosure P Rₚ Q hker hL b) := IsLocalRing.notMem_maximalIdeal.mp hb'
  obtain ⟨⟨s, t⟩, hst⟩ :=
    IsLocalization.surj (M := Q.primeCompl) (fromIntegralClosure P Rₚ Q hker hL b)
  -- `b t = s` in `B`, so `s ∈ M ∩ S = Q`; but `s` is a unit times `t` in `S_Q`.
  have hbt : b * toIntegralClosure R Rₚ L (t : S) = toIntegralClosure R Rₚ L s :=
    fromIntegralClosure_injective P Rₚ Q hker hL <| by
      rw [map_mul, fromIntegralClosure_toIntegralClosure, fromIntegralClosure_toIntegralClosure]
      exact hst
  have hsQ : s ∈ Q := hM.le <| by
    rw [Ideal.mem_comap, ← hbt]
    exact M.mul_mem_right _ hb
  have hsu : IsUnit (algebraMap S (Localization.AtPrime Q) s) := by
    rw [← hst]
    exact hu.mul (IsLocalization.map_units _ t)
  exact (IsLocalization.AtPrime.isUnit_to_map_iff _ Q s).mp hsu hsQ

/-- The isomorphism `B_𝔐 ≃ S_Q`. -/
private noncomputable def localizationRingEquiv :
    Localization.AtPrime (maximalIdealOfLocalization P Rₚ Q hker hL) ≃+*
      Localization.AtPrime Q :=
  letI := (fromIntegralClosure P Rₚ Q hker hL).toAlgebra
  haveI := isLocalization_atPrime P Rₚ Q hker hL
  (IsLocalization.algEquiv (maximalIdealOfLocalization P Rₚ Q hker hL).primeCompl _ _).toRingEquiv

omit [IsLocalRing Rₚ] in
private theorem localizationRingEquiv_algebraMap (r : R) :
    localizationRingEquiv P Rₚ Q hker hL
        (algebraMap Rₚ (Localization.AtPrime (maximalIdealOfLocalization P Rₚ Q hker hL))
          (algebraMap R Rₚ r)) =
      algebraMap R (Localization.AtPrime Q) r := by
  let := (fromIntegralClosure P Rₚ Q hker hL).toAlgebra
  have := isLocalization_atPrime P Rₚ Q hker hL
  rw [IsScalarTower.algebraMap_apply Rₚ (integralClosure Rₚ L),
    ← fromIntegralClosure_algebraMap P Rₚ Q hker hL r]
  exact
    (IsLocalization.algEquiv (maximalIdealOfLocalization P Rₚ Q hker hL).primeCompl _ _).commutes _

/-- The ramification index of `B` at `𝔐` over `Rₚ` is that of `S` at `Q` over `R`. -/
private theorem ramificationIdx_maximalIdealOfLocalization :
    (maximalIdealOfLocalization P Rₚ Q hker hL).ramificationIdx Rₚ = Q.ramificationIdx R := by
  rw [Ideal.ramificationIdx_def, Ideal.ramificationIdx_def,
    ← Ideal.over_def (maximalIdealOfLocalization P Rₚ Q hker hL) (maximalIdeal Rₚ),
    ← Ideal.over_def Q P]
  congr 1
  refine length_quotient_eq_of_ringEquiv (localizationRingEquiv P Rₚ Q hker hL) _ _ ?_
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P Rₚ, Ideal.map_map, Ideal.map_map]
  congr 1
  ext r
  exact (localizationRingEquiv_algebraMap P Rₚ Q hker hL r).symm

/-- The residue field extension of `B` at `𝔐` over `Rₚ` is that of `S` at `Q` over `R`, so one is
separable iff the other is. -/
private theorem isSeparable_iff_maximalIdealOfLocalization :
    Algebra.IsSeparable (Rₚ ⧸ maximalIdeal Rₚ)
        (integralClosure Rₚ L ⧸ maximalIdealOfLocalization P Rₚ Q hker hL) ↔
      letI := Localization.AtPrime.algebraOfLiesOver P Q
      Algebra.IsSeparable P.ResidueField Q.ResidueField := by
  rw [Ideal.isSeparable_quotient_iff_residueField]
  have := Localization.AtPrime.isLocalHom_algebraMap_of_liesOver (R := Rₚ)
    (maximalIdealOfLocalization P Rₚ Q hker hL)
  let := Localization.AtPrime.algebraOfLiesOver P Q
  let eR : ResidueField Rₚ ≃+* P.ResidueField := ResidueField.mapEquiv
    (IsLocalization.algEquiv P.primeCompl Rₚ (Localization.AtPrime P)).toRingEquiv
  refine Algebra.IsSeparable.iff_of_equiv_equiv eR
    (ResidueField.mapEquiv (localizationRingEquiv P Rₚ Q hker hL)) ?_
  refine Ideal.Quotient.ringHom_ext (IsLocalization.ringHom_ext P.primeCompl
    (RingHom.ext fun r ↦ ?_))
  -- A residue field is the quotient by the maximal ideal, so the class of `x` is `residue x`.
  change algebraMap P.ResidueField Q.ResidueField (eR (residue Rₚ (algebraMap R Rₚ r))) =
    ResidueField.mapEquiv (localizationRingEquiv P Rₚ Q hker hL)
      (algebraMap (ResidueField Rₚ)
        (ResidueField (Localization.AtPrime (maximalIdealOfLocalization P Rₚ Q hker hL)))
        (residue Rₚ (algebraMap R Rₚ r)))
  rw [ResidueField.mapEquiv_apply, ResidueField.mapEquiv_apply, ResidueField.map_residue,
    ResidueField.algebraMap_residue, ResidueField.algebraMap_residue, ResidueField.map_residue]
  congr 1
  rw [RingHom.coe_coe, RingHom.coe_coe, localizationRingEquiv_algebraMap]
  -- `eR` is induced by the `R`-algebra isomorphism `Rₚ ≃ R_P`, through its ring isomorphism.
  change algebraMap (Localization.AtPrime P) (Localization.AtPrime Q)
    (IsLocalization.algEquiv P.primeCompl Rₚ (Localization.AtPrime P) (algebraMap R Rₚ r)) = _
  rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]

/-- The ramification index at any maximal ideal of `B` over `Q` is that of `Q`. -/
private theorem ramificationIdx_eq_of_comap_eq (M : Ideal (integralClosure Rₚ L)) [M.IsMaximal]
    (hM : M.comap (toIntegralClosure R Rₚ L) = Q) : M.ramificationIdx Rₚ = Q.ramificationIdx R := by
  obtain rfl := eq_maximalIdealOfLocalization P Rₚ Q hker hL M hM
  exact ramificationIdx_maximalIdealOfLocalization P Rₚ Q hker hL

/-- The residue field extension at any maximal ideal of `B` over `Q` is separable iff that of
`Q` is. -/
private theorem isSeparable_iff_of_comap_eq (M : Ideal (integralClosure Rₚ L)) [M.IsMaximal]
    [M.LiesOver (maximalIdeal Rₚ)] (hM : M.comap (toIntegralClosure R Rₚ L) = Q) :
    Algebra.IsSeparable (Rₚ ⧸ maximalIdeal Rₚ) (integralClosure Rₚ L ⧸ M) ↔
      letI := Localization.AtPrime.algebraOfLiesOver P Q
      Algebra.IsSeparable P.ResidueField Q.ResidueField := by
  obtain rfl := eq_maximalIdealOfLocalization P Rₚ Q hker hL M hM
  exact isSeparable_iff_maximalIdealOfLocalization P Rₚ Q hker hL

end Core

section Comparison

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]
  {P : Ideal R} [P.IsPrime] {Rₚ : Type*} [CommRing Rₚ] [Algebra R Rₚ]
  [IsLocalization.AtPrime Rₚ P] [IsLocalRing Rₚ] {L : Type*} [Field L] [Algebra R L] [Algebra S L]
  [Algebra Rₚ L] [IsScalarTower R S L] [IsScalarTower R Rₚ L]

/-- A maximal ideal `𝔐` of the integral closure `B` of `Rₚ` in `L` lies over the prime `𝔐 ∩ S` of
`S`, which lies over `P` and contains the kernel of `S → L`. -/
private theorem comap_toIntegralClosure_props (M : Ideal (integralClosure Rₚ L))
    [M.LiesOver (maximalIdeal Rₚ)] :
    (M.comap (toIntegralClosure (S := S) R Rₚ L)).under R = P ∧
      RingHom.ker (algebraMap S L) ≤ M.comap (toIntegralClosure (S := S) R Rₚ L) := by
  refine ⟨?_, fun s hs ↦ ?_⟩
  · have h : (toIntegralClosure R Rₚ L).comp (algebraMap R S) =
        (algebraMap Rₚ (integralClosure Rₚ L)).comp (algebraMap R Rₚ) := RingHom.ext fun r ↦
      Subtype.ext <| by
        -- Elements of `B` are compared in `L`, through the inclusion.
        change algebraMap S L (algebraMap R S r) = algebraMap Rₚ L (algebraMap R Rₚ r)
        rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    calc (M.comap (toIntegralClosure (S := S) R Rₚ L)).under R
        = M.comap ((algebraMap Rₚ (integralClosure Rₚ L)).comp (algebraMap R Rₚ)) := by
          rw [Ideal.under_def, Ideal.comap_comap, h]
      _ = (M.under Rₚ).under R := by rw [← Ideal.comap_comap]
      _ = P := by
          rw [← Ideal.over_def M (maximalIdeal Rₚ)]
          exact IsLocalization.AtPrime.under_maximalIdeal Rₚ P
  · have : toIntegralClosure R Rₚ L s = 0 := Subtype.ext hs
    rw [Ideal.mem_comap, this]
    exact M.zero_mem

variable (hL : Subfield.closure (Set.range (algebraMap S L)) = ⊤)
  (hQ : ∀ (Q : Ideal S) [Q.IsPrime], Q.under R = P → RingHom.ker (algebraMap S L) ≤ Q →
    IsIntegrallyClosed (Localization.AtPrime Q) ∧
      RingHom.ker (algebraMap S (Localization.AtPrime Q)) = RingHom.ker (algebraMap S L))
include hL hQ

namespace Algebra

/-- **Tame ramification of a residue field over a localization.** Let `S` be an integral
`R`-algebra, `Rₚ` the localization of `R` at a prime `P`, and `L` a field generated as a field by
the image of `S`, receiving `S` and `Rₚ` compatibly. Suppose that at every prime `Q` of `S` over
`P` containing `𝔔 = ker (S → L)` the localization `S_Q` is integrally closed with `𝔔` the kernel
of `S → S_Q`. Then `L` is tamely ramified with respect to `Rₚ` iff every such `Q` has a separable
residue field extension over `κ(P)` and a ramification index over `R` invertible in `κ(P)`. -/
theorem isTamelyRamifiedWRT_iff_forall_liesOver :
    Algebra.IsTamelyRamifiedWRT Rₚ L ↔
      ∀ (Q : Ideal S) [Q.IsPrime], Q.under R = P → RingHom.ker (algebraMap S L) ≤ Q →
        (letI := Localization.AtPrime.algebraOfLiesOver (Q.under R) Q;
          Algebra.IsSeparable (Q.under R).ResidueField Q.ResidueField) ∧
          IsUnit ((Q.ramificationIdx R : ℕ) : (Q.under R).ResidueField) := by
  constructor
  · intro h Q _ hQP hkQ
    subst hQP
    have : Q.LiesOver (Q.under R) := ⟨rfl⟩
    obtain ⟨_, hk⟩ := hQ Q rfl hkQ
    let M := maximalIdealOfLocalization (Q.under R) Rₚ Q hk hL
    obtain ⟨hsep, hu⟩ := Algebra.isTamelyRamifiedWRT_def.mp h M
    refine ⟨(isSeparable_iff_of_comap_eq (Q.under R) Rₚ Q hk hL M
      (comap_maximalIdealOfLocalization (Q.under R) Rₚ Q hk hL)).mp hsep, ?_⟩
    rw [← ramificationIdx_eq_of_comap_eq (Q.under R) Rₚ Q hk hL M
      (comap_maximalIdealOfLocalization (Q.under R) Rₚ Q hk hL)]
    have hu' : IsUnit ((M.ramificationIdx Rₚ : ℕ) : ResidueField Rₚ) := hu
    have := hu'.map (ResidueField.mapEquiv (IsLocalization.algEquiv (Q.under R).primeCompl Rₚ
      (Localization.AtPrime (Q.under R))).toRingEquiv)
    rwa [map_natCast] at this
  · refine fun h ↦ Algebra.isTamelyRamifiedWRT_def.mpr fun M _ _ ↦ ?_
    obtain ⟨hQP, hkQ⟩ := comap_toIntegralClosure_props (R := R) (S := S) (P := P) M
    set Q := M.comap (toIntegralClosure (S := S) R Rₚ L)
    have : Q.LiesOver P := ⟨hQP.symm⟩
    obtain ⟨_, hk⟩ := hQ Q hQP hkQ
    subst hQP
    obtain ⟨hsep, hu⟩ := h Q rfl hkQ
    refine ⟨(isSeparable_iff_of_comap_eq (Q.under R) Rₚ Q hk hL M rfl).mpr hsep, ?_⟩
    rw [ramificationIdx_eq_of_comap_eq (Q.under R) Rₚ Q hk hL M rfl]
    have := hu.map (ResidueField.mapEquiv (IsLocalization.algEquiv (Q.under R).primeCompl Rₚ
      (Localization.AtPrime (Q.under R))).toRingEquiv).symm
    rw [map_natCast] at this
    exact this

/-- **Unramifiedness of a residue field over a localization.** In the situation of
`TauCeti.Algebra.isTamelyRamifiedWRT_iff_forall_liesOver`, `L` is unramified with respect to `Rₚ`
iff every prime `Q` of `S` over `P` containing the kernel of `S → L` has ramification index one
over `R` and a separable residue field extension over `κ(P)`. -/
theorem isUnramifiedWRT_iff_forall_liesOver :
    Algebra.IsUnramifiedWRT Rₚ L ↔
      ∀ (Q : Ideal S) [Q.IsPrime], Q.under R = P → RingHom.ker (algebraMap S L) ≤ Q →
        Q.ramificationIdx R = 1 ∧
          letI := Localization.AtPrime.algebraOfLiesOver (Q.under R) Q
          Algebra.IsSeparable (Q.under R).ResidueField Q.ResidueField := by
  constructor
  · intro h Q _ hQP hkQ
    subst hQP
    have : Q.LiesOver (Q.under R) := ⟨rfl⟩
    obtain ⟨_, hk⟩ := hQ Q rfl hkQ
    let M := maximalIdealOfLocalization (Q.under R) Rₚ Q hk hL
    obtain ⟨he, hsep⟩ := Algebra.isUnramifiedWRT_def.mp h M
    exact ⟨(ramificationIdx_eq_of_comap_eq (Q.under R) Rₚ Q hk hL M
      (comap_maximalIdealOfLocalization (Q.under R) Rₚ Q hk hL)).symm.trans he,
      (isSeparable_iff_of_comap_eq (Q.under R) Rₚ Q hk hL M
        (comap_maximalIdealOfLocalization (Q.under R) Rₚ Q hk hL)).mp hsep⟩
  · refine fun h ↦ Algebra.isUnramifiedWRT_def.mpr fun M _ _ ↦ ?_
    obtain ⟨hQP, hkQ⟩ := comap_toIntegralClosure_props (R := R) (S := S) (P := P) M
    set Q := M.comap (toIntegralClosure (S := S) R Rₚ L)
    have : Q.LiesOver P := ⟨hQP.symm⟩
    obtain ⟨_, hk⟩ := hQ Q hQP hkQ
    subst hQP
    obtain ⟨he, hsep⟩ := h Q rfl hkQ
    exact ⟨(ramificationIdx_eq_of_comap_eq (Q.under R) Rₚ Q hk hL M rfl).trans he,
      (isSeparable_iff_of_comap_eq (Q.under R) Rₚ Q hk hL M rfl).mpr hsep⟩

end Algebra

end Comparison

end TauCeti
