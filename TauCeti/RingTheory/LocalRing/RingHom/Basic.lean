/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.RingTheory.Spectrum.Maximal.Defs

import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.GroupTheory.Coset.Fiber
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Units along surjective ring homomorphisms

A surjective ring homomorphism whose kernel consists of nilpotent elements reflects units; the
rings need not be commutative. Here unit reflection is Mathlib's `IsLocalHom`; neither ring is
required to be local. If the target is local, so is the source
(`RingHom.isLocalRing_of_surjective_of_isNilpotent_ker`, and
`RingHom.isLocalRing_of_surjective_of_isNilpotent_ker'` for a nilpotent kernel ideal).

Together with Mathlib's kernel containment for unit-reflecting maps, this allows unit reflection
to propagate through inverse systems with locally nilpotent transition kernels. Elementwise
nilpotence suffices, without a uniform exponent.

A surjective map out of a semilocal ring (one with finitely many maximal ideals) is surjective
on units. This is the semilocal counterpart of Mathlib's
`IsLocalRing.surjective_units_map_of_local_ringHom`; it needs no unit reflection. By the Chinese
remainder theorem a lift of a unit can be corrected by an element of the kernel so that it avoids
every maximal ideal.

A surjective unit-reflecting map is `|ker f|`-to-one on units
(`RingHom.natCard_units_eq_natCard_ker_mul`): the units are exactly the preimage of the units, and
every fibre of the underlying additive map is a coset of the kernel. Applied to the matrix ring
this counts the general linear group over `ℤ/pᵏ` from that over `𝔽_p`.

For a surjection of local rings `A → A'`, the image of the maximal ideal of `A` has radical the
maximal ideal of `A'` (`TauCeti.IsLocalRing.radical_map_maximalIdeal_of_surjective`): the closed
point of `Spec A'` is the only point over the closed point of `Spec A`. The quotient map
`A → A ⧸ I` is the basic case (`TauCeti.IsLocalRing.radical_map_maximalIdeal_quotient`). For
composable homomorphisms of local rings `A → A' → A''` with this property for `A → A'`, it holds
for `A' → A''` exactly when it holds for `A → A''`
(`TauCeti.IsLocalRing.radical_map_maximalIdeal_iff_of_isScalarTower`).

A homomorphism of local rings that reaches every residue class of its target is local
(`IsLocalHom.of_forall_exists_sub_mem_maximalIdeal`): its composite with the residue map is a
surjection onto a field, whose kernel can only be the maximal ideal.

A surjective unit-reflecting map `R → S` detects whether a family of vectors spans `R^n`: this
holds as soon as their images span `S^n` (`RingHom.span_range_eq_top_of_span_range_comp_eq_top`).

A homomorphism from a domain to a local ring extends to a local domain that contains the domain, its
localization at the preimage of the maximal ideal (`AlgHom.exists_isLocalRing_comp_eq`). Every prime
ideal in the kernel of a homomorphism `A → k` to a local ring is the kernel of a homomorphism from
`A` to a local domain that surjects onto `k` over `A`
(`Ideal.exists_isLocalRing_ker_algebraMap_eq`).
-/

public section

namespace RingHom

/-- A surjective ring homomorphism with elementwise nilpotent kernel reflects units.
No uniform nilpotence exponent is required, and the rings need not be commutative: the kernel lies
in the Jacobson radical (`TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul`), so
`TauCeti.Ring.isLocalHom_of_ker_le_jacobson` applies. -/
theorem isLocalHom_of_surjective_of_isNilpotent_ker {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) (hnil : ∀ x, f x = 0 → IsNilpotent x) :
    IsLocalHom f :=
  TauCeti.Ring.isLocalHom_of_ker_le_jacobson hf fun x hx =>
    TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y =>
      hnil _ (by simp [(mem_ker).1 hx])

/-- A ring with a surjective homomorphism onto a local ring whose kernel consists of nilpotent
elements is local. For instance, a ring is local when it surjects onto a field with nilpotent
kernel; that kernel is then its maximal ideal (`IsLocalRing.ker_eq_maximalIdeal`). -/
theorem isLocalRing_of_surjective_of_isNilpotent_ker {R S : Type*} [Ring R] [Ring S]
    [IsLocalRing S] (f : R →+* S) (hf : Function.Surjective f)
    (hnil : ∀ x, f x = 0 → IsNilpotent x) : IsLocalRing R :=
  have := f.isLocalHom_of_surjective_of_isNilpotent_ker hf hnil
  f.domain_isLocalRing

/-- A ring with a surjective homomorphism onto a local ring whose kernel is a nilpotent ideal is
local. This is `RingHom.isLocalRing_of_surjective_of_isNilpotent_ker` with a uniform nilpotence
exponent for the kernel. -/
theorem isLocalRing_of_surjective_of_isNilpotent_ker' {R S : Type*} [Ring R] [Ring S]
    [IsLocalRing S] (f : R →+* S) (hf : Function.Surjective f) (hnil : IsNilpotent (ker f)) :
    IsLocalRing R :=
  let ⟨n, hn⟩ := hnil
  f.isLocalRing_of_surjective_of_isNilpotent_ker hf fun x hx =>
    ⟨n, by simpa [hn] using Ideal.pow_mem_pow (mem_ker.mpr hx) n⟩

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A surjective ring homomorphism out of a semilocal ring is surjective on units. -/
theorem surjective_units_map_of_surjective [_root_.Finite (MaximalSpectrum R)] (f : R →+* S)
    (hf : Function.Surjective f) : Function.Surjective (Units.map f.toMonoidHom) := by
  classical
  have := Fintype.ofFinite (MaximalSpectrum R)
  intro u
  obtain ⟨a, ha⟩ := hf u
  obtain ⟨c, hc⟩ := hf ↑u⁻¹
  -- Write `1 = k + b` with `k ∈ ker f` and `b` in every maximal ideal not containing `ker f`.
  let s : Finset (MaximalSpectrum R) := {P | ¬ker f ≤ P.asIdeal}
  have hs : ker f ⊔ ⨅ P ∈ s, P.asIdeal = ⊤ := Ideal.sup_iInf_eq_top fun P hP ↦ by
    by_contra hne
    exact (Finset.mem_filter.mp hP).2
      (le_sup_left.trans_eq (P.isMaximal.eq_of_le hne le_sup_right).symm)
  obtain ⟨k, hk, b, hb, hkb⟩ := Submodule.mem_sup.mp (hs ▸ Submodule.mem_top (x := (1 : R)))
  -- The lift `a * b + k` of `u` lies in no maximal ideal `P`.
  have hunit : IsUnit (a * b + k) := by
    by_contra h
    obtain ⟨P, hP, haP⟩ := exists_max_ideal_of_mem_nonunits h
    refine hP.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)
    by_cases hkP : ker f ≤ P
    · -- Modulo `P` the lift is congruent to `a`, which is invertible modulo `ker f`.
      have hac : a * c - 1 ∈ ker f := by simp [mem_ker, ha, hc]
      rw [show (1 : R) = c * (a * b + k) + (a * c - c) * k - (a * c - 1) by
        linear_combination (-(a * c)) * hkb]
      exact P.sub_mem (P.add_mem (P.mul_mem_left _ haP) (P.mul_mem_left _ (hkP hk))) (hkP hac)
    · -- Modulo `P` the lift is congruent to `1`.
      have hbP : b ∈ P := Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hb ⟨P, hP⟩) (by simpa [s])
      rw [show (1 : R) = (a * b + k) + (1 - a) * b by linear_combination -hkb]
      exact P.add_mem haP (P.mul_mem_left _ hbP)
  have hfb : f b = 1 := by simpa [mem_ker.mp hk] using congrArg f hkb
  exact ⟨hunit.unit, Units.ext (by simp [ha, hfb, mem_ker.mp hk])⟩

/-- **Units along a surjective local homomorphism.** If `f : R →+* S` is surjective and reflects
units, then `|Rˣ| = |ker f| · |Sˣ|`: the units of `R` are the preimage of the units of `S`, and
each fibre of `f` is a coset of its kernel. The rings need not be commutative, so this applies to
matrix rings. As an identity of `Nat.card`s it also holds when the rings are infinite. -/
theorem natCard_units_eq_natCard_ker_mul {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    [IsLocalHom f] (hf : Function.Surjective f) :
    Nat.card Rˣ = Nat.card (ker f) * Nat.card Sˣ := by
  have hS : Nat.card Sˣ = Nat.card {y : S | IsUnit y} :=
    Nat.card_congr <| Submonoid.unitsTypeEquivIsUnitSubmonoid.toEquiv.trans <|
      Equiv.subtypeEquivRight fun y ↦ IsUnit.mem_submonoid_iff y
  have hker : Nat.card (ker f) = Nat.card (f : R →+ S).ker :=
    Nat.card_congr <| Equiv.subtypeEquivRight fun x ↦ by simp [mem_ker]
  rw [hS, hker, mul_comm, ← AddMonoidHom.natCard_preimage_of_surjective (f : R →+ S) hf]
  exact Nat.card_congr <| Submonoid.unitsTypeEquivIsUnitSubmonoid.toEquiv.trans <|
    Equiv.subtypeEquivRight fun x ↦ by simp [IsUnit.mem_submonoid_iff, isUnit_map_iff]

end RingHom

namespace TauCeti.IsLocalRing

variable {A A' : Type*} [CommRing A] [IsLocalRing A] [CommRing A'] [IsLocalRing A']
  [Algebra A A']

/-- For a surjection of local rings `A → A'`, the closed point is the only point of `Spec A'`
over the closed point of `Spec A`. -/
theorem radical_map_maximalIdeal_of_surjective (hf : Function.Surjective (algebraMap A A')) :
    ((IsLocalRing.maximalIdeal A).map (algebraMap A A')).radical =
      IsLocalRing.maximalIdeal A' := by
  rw [IsLocalRing.map_maximalIdeal_of_surjective _ hf]
  exact (IsLocalRing.maximalIdeal.isMaximal _).isPrime.radical

/-- For an ideal `I` of `A` with `A ⧸ I` local, the closed point is the only point of
`Spec (A ⧸ I)` over the closed point of `Spec A`. -/
theorem radical_map_maximalIdeal_quotient (I : Ideal A) [IsLocalRing (A ⧸ I)] :
    ((IsLocalRing.maximalIdeal A).map (algebraMap A (A ⧸ I))).radical =
      IsLocalRing.maximalIdeal (A ⧸ I) :=
  radical_map_maximalIdeal_of_surjective (by
    rw [Ideal.Quotient.algebraMap_eq]
    exact Ideal.Quotient.mk_surjective)

/-- Let `A → A' → A''` be homomorphisms of local rings such that the closed point is the only
point of `Spec A'` over the closed point of `Spec A`. Then the closed point is the only point of
`Spec A''` over the closed point of `Spec A'` if and only if it is the only point of `Spec A''`
over the closed point of `Spec A`. -/
theorem radical_map_maximalIdeal_iff_of_isScalarTower {A'' : Type*} [CommRing A'']
    [IsLocalRing A''] [Algebra A' A''] [Algebra A A''] [IsScalarTower A A' A'']
    (h : ((IsLocalRing.maximalIdeal A).map (algebraMap A A')).radical =
      IsLocalRing.maximalIdeal A') :
    ((IsLocalRing.maximalIdeal A').map (algebraMap A' A'')).radical =
        IsLocalRing.maximalIdeal A'' ↔
      ((IsLocalRing.maximalIdeal A).map (algebraMap A A'')).radical =
        IsLocalRing.maximalIdeal A'' := by
  have hmap : (IsLocalRing.maximalIdeal A).map (algebraMap A A'') =
      ((IsLocalRing.maximalIdeal A).map (algebraMap A A')).map (algebraMap A' A'') := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  suffices ((IsLocalRing.maximalIdeal A').map (algebraMap A' A'')).radical =
      ((IsLocalRing.maximalIdeal A).map (algebraMap A A'')).radical by rw [this]
  refine le_antisymm ?_ (Ideal.radical_mono (hmap ▸ Ideal.map_mono (h ▸ Ideal.le_radical)))
  calc ((IsLocalRing.maximalIdeal A').map (algebraMap A' A'')).radical
      = ((((IsLocalRing.maximalIdeal A).map (algebraMap A A')).radical).map
          (algebraMap A' A'')).radical := by rw [h]
    _ ≤ ((((IsLocalRing.maximalIdeal A).map (algebraMap A A')).map
          (algebraMap A' A'')).radical).radical := Ideal.radical_mono (Ideal.map_radical_le _)
    _ = ((IsLocalRing.maximalIdeal A).map (algebraMap A A'')).radical := by
      rw [Ideal.radical_idem, hmap]

end TauCeti.IsLocalRing

/-- A ring homomorphism between local rings is local as soon as every element of the target is
congruent modulo the maximal ideal to an element of the image. -/
theorem IsLocalHom.of_forall_exists_sub_mem_maximalIdeal {R S : Type*} [CommRing R]
    [IsLocalRing R] [CommRing S] [IsLocalRing S] {f : R →+* S}
    (h : ∀ s, ∃ r, s - f r ∈ IsLocalRing.maximalIdeal S) : IsLocalHom f := by
  have : IsLocalHom ((IsLocalRing.residue S).comp f) := .of_surjective _ fun y ↦ by
    obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨r, hr⟩ := h s
    refine ⟨r, (sub_eq_zero.1 ?_).symm⟩
    rwa [RingHom.comp_apply, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  exact isLocalHom_of_comp f (IsLocalRing.residue S)

universe u

/-- A homomorphism of algebras from a domain `R` to a local ring `k` extends to a local domain that
contains `R`: the localization of `R` at the preimage of the maximal ideal of `k`. -/
theorem AlgHom.exists_isLocalRing_comp_eq {A k : Type*} {R : Type u} [CommRing A] [CommRing R]
    [IsDomain R] [CommRing k] [IsLocalRing k] [Algebra A R] [Algebra A k] (f : R →ₐ[A] k) :
    ∃ (L : Type u) (_ : CommRing L) (_ : IsDomain L) (_ : IsLocalRing L) (_ : Algebra A L)
      (i : R →ₐ[A] L) (g : L →ₐ[A] k), Function.Injective i ∧ g.comp i = f := by
  let P : Ideal R := (IsLocalRing.maximalIdeal k).comap f
  let g : Localization.AtPrime P →ₐ[A] k :=
    IsLocalization.liftAlgHom (M := P.primeCompl) (f := f) fun y ↦
      IsLocalRing.notMem_maximalIdeal.1 y.property
  exact ⟨Localization.AtPrime P, inferInstance,
    IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors, inferInstance,
    inferInstance, IsScalarTower.toAlgHom A R _, g,
    IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors, AlgHom.ext fun x ↦ by simp [g]⟩

/-- Let `k` be a local ring over `A`. Every prime ideal `𝔮` of `A` in the kernel of `A → k` is the kernel
of the structure map of a local domain over `A` that surjects onto `k`. -/
theorem Ideal.exists_isLocalRing_ker_algebraMap_eq {A k : Type u} [CommRing A] [CommRing k]
    [IsLocalRing k] [Algebra A k] {𝔮 : Ideal A} [𝔮.IsPrime] (h𝔮 : 𝔮 ≤ RingHom.ker (algebraMap A k)) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : IsLocalRing R) (_ : Algebra A R)
      (f : R →ₐ[A] k), Function.Surjective f ∧ RingHom.ker (algebraMap A R) = 𝔮 := by
  -- localize the polynomial ring over `A ⧸ 𝔮` in one variable for each element of `k`
  let f : MvPolynomial k (A ⧸ 𝔮) →ₐ[A] k :=
    MvPolynomial.aevalTower (Ideal.Quotient.liftₐ 𝔮 (Algebra.ofId A k) h𝔮) id
  obtain ⟨L, _, _, _, _, i, g, hi, hg⟩ := f.exists_isLocalRing_comp_eq
  refine ⟨L, _, inferInstance, inferInstance, _, g, fun x ↦ ⟨i (.X x), ?_⟩, ?_⟩
  · rw [← AlgHom.comp_apply, hg]
    simp [f]
  · rw [← i.comp_algebraMap, IsScalarTower.algebraMap_eq A (A ⧸ 𝔮)]
    exact (RingHom.ker_comp_of_injective _ hi).trans
      ((RingHom.ker_comp_of_injective _ (MvPolynomial.C_injective _ _)).trans 𝔮.mk_ker)

open Matrix in
/-- Let `f : R → S` be a surjective homomorphism of commutative rings that reflects units, for
instance a surjection between local rings. If the images of vectors `U i` of `R^κ`, for a finite
type `κ`, span `S^κ`, then the `U i` span `R^κ`. -/
theorem RingHom.span_range_eq_top_of_span_range_comp_eq_top {R S ι κ : Type*} [CommRing R]
    [CommRing S] [_root_.Finite κ] (f : R →+* S) [IsLocalHom f] (hf : Function.Surjective f)
    {U : ι → κ → R} (h : Submodule.span S (Set.range fun i ↦ f ∘ U i) = ⊤) :
    Submodule.span R (Set.range U) = ⊤ := by
  classical
  have := Fintype.ofFinite κ
  have : RingHomSurjective f := ⟨hf⟩
  let F : (κ → R) →ₛₗ[f] κ → S :=
    { toFun v := f ∘ v
      map_add' v w := by ext; simp
      map_smul' c v := by ext; simp }
  have hF : (Submodule.span R (Set.range U)).map F = ⊤ := by
    rw [Submodule.map_span, ← Set.range_comp]
    exact h
  -- lift the standard basis to the span of the `U i`; the matrix of the lifts has unit determinant
  have hM (j : κ) : ∃ v ∈ Submodule.span R (Set.range U), F v = Pi.single j 1 :=
    Submodule.mem_map.1 (hF ▸ Submodule.mem_top)
  choose M hMU hM using hM
  have hdet : IsUnit (of M).det := by
    refine isUnit_of_map_unit f _ ?_
    rw [RingHom.map_det, RingHom.mapMatrix_apply,
      show (of M).map f = 1 from Matrix.ext fun j l ↦ (congr_fun (hM j) l).trans
        one_eq_pi_single.symm, det_one]
    exact isUnit_one
  refine eq_top_iff.2 fun x _ ↦ ?_
  rw [← vecMul_one x, ← nonsing_inv_mul _ hdet, ← vecMul_vecMul, vecMul_eq_sum]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hMU j)
