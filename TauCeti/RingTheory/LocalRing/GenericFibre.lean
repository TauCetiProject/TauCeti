/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.KrullDimension.Basic
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.Localization.Ideal

/-!
# Closed points of the generic fibre of a local algebra

Let `O` be a local ring, precomplete for its maximal ideal, with an element `ϖ` of the maximal
ideal: typically `O` is a complete discrete valuation ring and `ϖ` a uniformizer. Let `A` be a
Noetherian local `O`-algebra along a local map, with residue field finite over `O`, for instance a
complete Noetherian local `O`-algebra with finite residue field such as a local Galois deformation
ring. Its generic fibre is `C = A[1/ϖ]`, a Jacobson ring by
`TauCeti.isJacobsonRing_localization_of_mem_jacobson`.

This file shows that the closed points of the generic fibre are exactly the points of `A` with
values in finite extensions of the fraction field `K` of `O`. For a maximal ideal `𝔪` of `C`, the
domain `A ⧸ (𝔪 ∩ A)` is finite over `O`, so `A` maps into the integral closure of `O` in the residue
field `C ⧸ 𝔪`, and `C ⧸ 𝔪` is finite over `K`. Conversely, the kernel of every `O`-algebra map from
`A` to a field finite over `K` is `𝔪 ∩ A` for a maximal ideal `𝔪` of `C`. This is how statements
about the closed points of `Spec A[1/ϖ]`, such as the Zariski density arguments of
`TauCeti.RingTheory.Spectrum.Prime.Capture`, are read as statements about points with values in
finite extensions of `K`.

The ring `A` itself need not be complete. Write `x` for the image of `ϖ` in `A`; the contraction
`q` of `𝔪` is a prime not containing `x` such that every prime strictly containing `q` contains `x`.
The Noetherian local domain `A ⧸ q` therefore has dimension at most one, so its quotient by `𝔪_O`
has dimension zero, and is an Artinian local ring with residue field finite over `O`. It is thus
finite over `O`, and Nakayama's lemma over the precomplete ring `O`
(`Module.Finite.of_finite_quotient_maximalIdeal_smul_top`) shows that `A ⧸ q` is finite over `O`.

## Main results

* `Module.Finite.of_isArtinianRing_of_surjective`: an Artinian quotient of a local `O`-algebra with
  residue field finite over `O` is finite over `O`.
* `TauCeti.finite_quotient_of_forall_lt_mem`: a quotient of `A` by a prime `q` not containing `x`,
  such that every prime strictly containing `q` contains `x`, is finite over `O`.
* `TauCeti.finite_quotient_under_of_isMaximal`: for a maximal ideal `𝔪` of the generic fibre,
  `A ⧸ (𝔪 ∩ A)` is finite over `O`.
* `TauCeti.isIntegral_algebraMap_quotient_of_isMaximal`: the image of `A` in the residue field
  `C ⧸ 𝔪` is integral over `O`.
* `TauCeti.finite_quotient_of_isMaximal`: the residue field `C ⧸ 𝔪` is finite over every
  `O`-algebra `K` in which `ϖ` is a unit and over which `C` is an algebra compatibly.
* `TauCeti.exists_isMaximal_under_eq_ker`: conversely, for a field `K` which is a localization of
  `O` inverting `ϖ`, such as its fraction field, the kernel of an `O`-algebra map from `A` to a
  field finite over `K` is `𝔪 ∩ A` for a maximal ideal `𝔪` of `C`.

## References

* G. Böckle, A. Iyengar and V. Paškūnas, *On local Galois deformation rings* (2023), §3, for the
  generic fibres of complete local Noetherian algebras.
-/

public section

open IsLocalRing

section Artinian

variable {O A R : Type*} [CommRing O] [CommRing A] [IsLocalRing A] [Algebra O A]
  [Module.Finite O (ResidueField A)] [CommRing R] [IsArtinianRing R] [Algebra O R]

/-- An Artinian ring `R` which is a quotient of a local `O`-algebra `A` with residue field finite
over `O` is finite over `O`. -/
theorem Module.Finite.of_isArtinianRing_of_surjective (e : A →ₐ[O] R)
    (he : Function.Surjective e) : Module.Finite O R := by
  nontriviality R
  have : IsLocalRing R := .of_surjective' e.toRingHom he
  have : IsLocalHom e := ⟨(IsLocalHom.of_surjective e.toRingHom he).map_nonunit⟩
  have : Module.Finite O (R ⧸ Ring.jacobson R) := by
    rw [ringJacobson_eq_maximalIdeal]
    refine .of_surjective (ResidueField.mapAlgHom e).toLinearMap fun y ↦ ?_
    obtain ⟨y, rfl⟩ := residue_surjective y
    obtain ⟨a, rfl⟩ := he y
    exact ⟨residue A a, ResidueField.mapAlgHom_residue e a⟩
  exact IsSemiprimaryRing.finite_of_isNoetherian O R R

end Artinian

namespace TauCeti

section Local

variable {O A : Type*} [CommRing O] [IsLocalRing O] [IsPrecomplete (maximalIdeal O) O]
  [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra O A] [IsLocalHom (algebraMap O A)]
  [Module.Finite O (ResidueField A)] {ϖ : O}

/-- Let `A` be a Noetherian local algebra, along a local map, over a local ring `O` precomplete for
its maximal ideal, with residue field finite over `O`. Let `ϖ` lie in the maximal ideal of `O`.
If a prime `q` of `A` does not contain the image of `ϖ`, but every prime strictly containing `q`
does, then `A ⧸ q` is finite over `O`. -/
theorem finite_quotient_of_forall_lt_mem (hϖ : ϖ ∈ maximalIdeal O) {q : Ideal A} [q.IsPrime]
    (hq : algebraMap O A ϖ ∉ q) (hlt : ∀ Q : Ideal A, Q.IsPrime → q < Q → algebraMap O A ϖ ∈ Q) :
    Module.Finite O (A ⧸ q) := by
  set B := A ⧸ q
  have : IsLocalRing B := .of_surjective' (Ideal.Quotient.mk q) Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk q) := .of_surjective _ Ideal.Quotient.mk_surjective
  have : IsLocalHom (algebraMap O B) := by
    rw [IsScalarTower.algebraMap_eq O A B]
    exact RingHom.isLocalHom_comp _ _
  -- The image of `ϖ` in the domain `B` is nonzero and lies in every nonzero prime, so `B` has
  -- dimension at most one.
  have hx : algebraMap O B ϖ ≠ 0 := by
    rwa [IsScalarTower.algebraMap_apply O A B, Ne, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem]
  have : Ring.KrullDimLE 1 B := by
    refine krullDimLE_one_of_mem_of_ne_bot hx fun P hP hP0 ↦ ?_
    have := hlt _ (hP.comap _) (Ideal.lt_comap_mk_of_ne_bot hP0)
    rwa [Ideal.mem_comap, ← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply] at this
  -- Hence `B ⧸ 𝔪_O B` has dimension zero: it is an Artinian ring, finite over `O`.
  set J := (maximalIdeal O).map (algebraMap O B)
  have : IsArtinianRing (B ⧸ J) := by
    refine isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.mpr
      ⟨inferInstance, .mk₀ fun P hP ↦ ?_⟩
    have hP0 : P.comap (Ideal.Quotient.mk J) ≠ ⊥ := fun h0 ↦ hx <| by
      rw [← Submodule.mem_bot B, ← h0, Ideal.mem_comap,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hϖ)]
      exact P.zero_mem
    have := (P.comap _).isMaximal_of_isPrime_of_ne_bot hP0
    exact ((Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective P) ▸
      Ideal.map_eq_top_or_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective this).resolve_left
        hP.ne_top
  have : Module.Finite O (B ⧸ J) := .of_isArtinianRing_of_surjective
    ((Ideal.Quotient.mkₐ O J).comp (Ideal.Quotient.mkₐ O q))
    (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)
  -- Finally `B` is finite over `O` by Nakayama's lemma over the precomplete ring `O`.
  have : Module.Finite O (B ⧸ (maximalIdeal O • ⊤ : Submodule O B)) := by
    rw [Ideal.smul_top_eq_map]
    exact .equiv (Submodule.Quotient.restrictScalarsEquiv O J).symm
  exact .of_finite_quotient_maximalIdeal_smul_top (S := B) B

variable {C : Type*} [CommRing C] [Algebra A C] [IsLocalization.Away (algebraMap O A ϖ) C]
  (𝔪 : Ideal C) [𝔪.IsMaximal]

/-- Let `A` be a Noetherian local algebra, along a local map, over a local ring `O` precomplete for
its maximal ideal, with residue field finite over `O`, and let `ϖ` lie in the maximal ideal of `O`.
For every maximal ideal `𝔪` of the generic fibre `C = A[1/ϖ]`, the quotient `A ⧸ (𝔪 ∩ A)` is
finite over `O`. -/
theorem finite_quotient_under_of_isMaximal (hϖ : ϖ ∈ maximalIdeal O) :
    Module.Finite O (A ⧸ 𝔪.under A) := by
  refine finite_quotient_of_forall_lt_mem hϖ (fun h ↦ ‹𝔪.IsMaximal›.ne_top ?_)
    fun Q _ h ↦ IsLocalization.Away.mem_of_under_lt _ h
  rw [Ideal.under_def, Ideal.mem_comap] at h
  exact Ideal.eq_top_of_isUnit_mem _ h (IsLocalization.Away.algebraMap_isUnit _)

variable [Algebra O C] [IsScalarTower O A C]

/-- In the setting of `TauCeti.finite_quotient_under_of_isMaximal`, the image of every element of
`A` in the residue field `C ⧸ 𝔪` of a closed point of the generic fibre is integral over `O`: the
point `A → C ⧸ 𝔪` lands in the integral closure of `O`. -/
theorem isIntegral_algebraMap_quotient_of_isMaximal (hϖ : ϖ ∈ maximalIdeal O) (a : A) :
    IsIntegral O (algebraMap A (C ⧸ 𝔪) a) := by
  have := finite_quotient_under_of_isMaximal (O := O) (A := A) 𝔪 hϖ
  rw [IsScalarTower.algebraMap_apply A (A ⧸ 𝔪.under A) (C ⧸ 𝔪)]
  exact (Algebra.IsIntegral.isIntegral _).algebraMap

include A in
/-- In the setting of `TauCeti.finite_quotient_under_of_isMaximal`, the residue field `C ⧸ 𝔪` of a
closed point of the generic fibre `C = A[1/ϖ]` is finite over every `O`-algebra `K` in which `ϖ`
is a unit and over which `C` is an algebra compatibly with `O`, for instance the fraction field of
a discrete valuation ring `O` with uniformizer `ϖ`, when `C = K ⊗[O] A`. -/
theorem finite_quotient_of_isMaximal (hϖ : ϖ ∈ maximalIdeal O) {K : Type*} [CommRing K]
    [Algebra O K] [Algebra K C] [IsScalarTower O K C] (hK : IsUnit (algebraMap O K ϖ)) :
    Module.Finite K (C ⧸ 𝔪) := by
  have := finite_quotient_under_of_isMaximal (O := O) (A := A) 𝔪 hϖ
  -- The `K`-span of the image of `A ⧸ (𝔪 ∩ A)` is everything, as `C` is generated by `A` and
  -- the inverse of `ϖ`.
  let f := (IsScalarTower.toAlgHom O (A ⧸ 𝔪.under A) (C ⧸ 𝔪)).toLinearMap
  refine .of_surjective (f.liftBaseChange K) fun y ↦ ?_
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨⟨a, s⟩, hc⟩ := IsLocalization.surj (Submonoid.powers (algebraMap O A ϖ)) c
  obtain ⟨n, hn⟩ := s.property
  refine ⟨(hK.unit⁻¹ ^ n : Kˣ).val ⊗ₜ Ideal.Quotient.mk _ a, ?_⟩
  have key : c = algebraMap K C (hK.unit⁻¹ ^ n : Kˣ).val * algebraMap A C a := by
    rw [← hc, ← hn, map_pow, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply O K C,
      ← map_pow, mul_left_comm, ← map_mul, Units.val_pow_eq_pow_val, ← mul_pow, hK.val_inv_mul,
      one_pow, map_one, mul_one]
  rw [LinearMap.liftBaseChange_tmul, key, Algebra.smul_def]
  simp [f]

end Local

section Point

variable {O A C K L : Type*} [CommRing O] [CommRing A] [Algebra O A] {ϖ : O}
  [CommRing C] [Algebra A C] [IsLocalization.Away (algebraMap O A ϖ) C] [Algebra O C]
  [IsScalarTower O A C] [Field K] [Algebra O K] [Algebra K C] [IsScalarTower O K C]

/-- Let `C = A[1/ϖ]` be the generic fibre of an `O`-algebra `A`, which is an algebra over a field
`K` that is a localization of `O` in which `ϖ` is a unit, such as the fraction field of a discrete
valuation ring `O` with uniformizer `ϖ`. The kernel of an `O`-algebra map from `A` to a field `L`
finite over `K` is the contraction of a maximal ideal of `C`: points of `A` with values in finite
extensions of `K` are closed points of the generic fibre. -/
theorem exists_isMaximal_under_eq_ker (M : Submonoid O) [IsLocalization M K]
    (hK : IsUnit (algebraMap O K ϖ)) [Field L] [Algebra O L] [Algebra K L] [IsScalarTower O K L]
    [Module.Finite K L] (f : A →ₐ[O] L) :
    ∃ 𝔪 : Ideal C, 𝔪.IsMaximal ∧ 𝔪.under A = RingHom.ker f := by
  have hu : IsUnit (f (algebraMap O A ϖ)) := by
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply O K L]
    exact hK.map _
  let g : C →+* L := IsLocalization.Away.lift _ hu
  have hg : g.comp (algebraMap A C) = f := IsLocalization.Away.lift_comp _ hu
  -- `g` is `K`-linear: both maps `K → L` agree on `O`, of which `K` is a localization.
  have hgK : g.comp (algebraMap K C) = algebraMap K L := IsLocalization.ringHom_ext M <| by
    ext o
    simp only [RingHom.comp_apply]
    rw [← IsScalarTower.algebraMap_apply O K C, IsScalarTower.algebraMap_apply O A C,
      ← RingHom.comp_apply g, hg, AlgHom.coe_toRingHom, AlgHom.commutes,
      IsScalarTower.algebraMap_apply O K L]
  let gK : C →ₐ[K] L := { g with commutes' := fun k ↦ congr($hgK k) }
  -- Its range is a domain algebraic over the field `K`, hence a field, so its kernel is maximal.
  refine ⟨RingHom.ker gK, Ideal.Quotient.maximal_of_isField _
    (MulEquiv.isField (Subalgebra.isField_of_algebraic gK.range)
      gK.quotientKerEquivRange.toMulEquiv), ?_⟩
  ext a
  simp [gK, ← RingHom.comp_apply g, hg]

end Point

end TauCeti
