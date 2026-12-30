/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Unramified.Basic
public import TauCeti.RingTheory.WittVector.Ramified.StrictLift.Map

import Mathlib.FieldTheory.Finiteness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Unramified.LocalRing
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Finite
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import TauCeti.RingTheory.Perfect.Basic

/-!
# Strict lifts and unramified extensions of coefficients

Let `O → O'` be a homomorphism of local rings, let `π ∈ O`, and suppose that `π` generates the
maximal ideal of both rings and that the residue fields have `q` and `q ^ f` elements, for instance
an unramified extension of rings of integers of nonarchimedean local fields. The notions of strict
lift over `O` and over `O'` then agree
(`TauCeti.IsStrictLift.restrictScalars_iff_of_natCard_eq_pow`): completeness, regularity and the
kernel only involve `π`, and `a ↦ a ^ (q ^ f)` is bijective exactly when `a ↦ a ^ q` is. So the
canonical map between strict lifts over `O` and over `O'` of the same algebra is an isomorphism
(`TauCeti.IsStrictLift.map_bijective`). For a perfect algebra `A` over the residue field of `O'`,
this applies to the rings of ramified Witt vectors of `A` over `O` and over `O'`, which are strict
lifts (`TauCeti.RamifiedWittVector.isStrictLift_ghostComponent_zero`).

Unramified extensions are themselves strict lifts: a strict lift `U` over `O` of a finite extension
`k'` of the residue field of `O` is a local ring with maximal ideal `(π)` and residue field `k'`
(`TauCeti.IsStrictLift.isLocalRing`, `TauCeti.IsStrictLift.maximalIdeal_eq`). It is formally
unramified over `O` if `O` is precomplete (`TauCeti.IsStrictLift.formallyUnramified`). For the ring
of integers `O` of a nonarchimedean local field, `U` is the ring of integers of the unramified
extension with residue field `k'`.

## Main results

* `TauCeti.IsStrictLift.restrictScalars_iff_of_natCard_eq_pow`,
  `TauCeti.IsStrictLift.restrictScalars_iff`: strict lifts over `O'` are strict lifts over `O`, and
  conversely, when `O'` is unramified over `O`.
* `TauCeti.IsStrictLift.map_bijective`: the canonical map between strict lifts is bijective when
  `O'` is unramified over `O`.
* `TauCeti.IsStrictLift.isLocalRing`, `TauCeti.IsStrictLift.maximalIdeal_eq`,
  `TauCeti.IsStrictLift.natCard_residueField`: the strict lift of a field is a local ring.
* `TauCeti.IsStrictLift.formallyUnramified`: the strict lift of a finite extension of the residue
  field of a precomplete `O` is formally unramified over `O`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge `p`-adique*,
  Astérisque 406 (2018), §1.2.1.
* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979), Chapter III, §5,
  for unramified extensions.
-/

public section

open IsLocalRing

namespace TauCeti.IsStrictLift

section RestrictScalars

variable {O O' : Type*} [CommRing O] [IsLocalRing O] [CommRing O'] [IsLocalRing O'] [Algebra O O']
  {π : O} {π' : O'} {S A : Type*} [CommRing S] [Algebra O' S] [Algebra O S] [IsScalarTower O O' S]
  [CommRing A] [Algebra O' A] [Algebra O A] [IsScalarTower O O' A] {ρ : S →ₐ[O'] A}

/-- **Strict lifts along unramified extensions.** Let `π` and `π'` agree up to a unit of `O'`, and
let the residue fields of `O` and `O'` have `q` and `q ^ f` elements. A map is a strict lift over
`O` exactly when it is one over `O'`. -/
theorem restrictScalars_iff_of_natCard_eq_pow (hπ : Associated (algebraMap O O' π) π') {f : ℕ}
    (hcard : Nat.card (ResidueField O') = Nat.card (ResidueField O) ^ f) :
    IsStrictLift π (ρ.restrictScalars O) ↔ IsStrictLift π' ρ := by
  have hassoc : Associated (algebraMap O S π) (algebraMap O' S π') := by
    simpa [← IsScalarTower.algebraMap_apply] using hπ.map (algebraMap O' S)
  have hspan : Ideal.span {algebraMap O S π} = Ideal.span {algebraMap O' S π'} :=
    le_antisymm (Ideal.span_singleton_le_span_singleton.2 hassoc.dvd')
      (Ideal.span_singleton_le_span_singleton.2 hassoc.dvd)
  have hreg : algebraMap O S π ∈ nonZeroDivisors S ↔ algebraMap O' S π' ∈ nonZeroDivisors S := by
    obtain ⟨u, hu⟩ := hassoc
    rw [← hu, mul_mem_nonZeroDivisors, and_iff_left u.isUnit.mem_nonZeroDivisors]
  have hf : f ≠ 0 := by
    rintro rfl
    obtain ⟨_, _⟩ := Nat.card_eq_one_iff_unique.1 (hcard.trans (pow_zero _))
    exact not_subsingleton (ResidueField O') inferInstance
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    exact ⟨hspan ▸ h₁, hreg.1 h₂, h₃, h₄.trans hspan, hcard ▸ inferInstance⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    rw [hcard] at h₅
    exact ⟨hspan ▸ h₁, hreg.2 h₂, h₃, h₄.trans hspan.symm, .of_dvd (dvd_pow_self _ hf)⟩

/-- **Strict lifts along finite unramified extensions.** Let `O → O'` be a local homomorphism with
finite extension of residue fields, such that `π` and `π'` agree up to a unit of `O'`. A map is a
strict lift over `O` exactly when it is one over `O'`. -/
theorem restrictScalars_iff [IsLocalHom (algebraMap O O')]
    [Module.Finite (ResidueField O) (ResidueField O')] (hπ : Associated (algebraMap O O' π) π') :
    IsStrictLift π (ρ.restrictScalars O) ↔ IsStrictLift π' ρ :=
  restrictScalars_iff_of_natCard_eq_pow hπ Module.natCard_eq_pow_finrank

/-- **The canonical map is an isomorphism for unramified extensions.** Let `S` be a strict lift over
`O` and `S'` one over `O'`, where `π` and `π'` agree up to a unit of `O'` and the residue fields
have `q` and `q ^ f` elements. The lift `S → S'` of a bijective map of residue algebras is
bijective. -/
theorem map_bijective [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
    [Fact (π ∈ nonZeroDivisors O)] {T B : Type*} [CommRing T] [Algebra O T] [CommRing B]
    [Algebra O B] {τ : T →ₐ[O] B} (hτ : IsStrictLift π τ) (hρ : IsStrictLift π' ρ)
    {ψ : B →ₐ[O] A} (hψ : Function.Bijective ψ) (hπ : Associated (algebraMap O O' π) π') {f : ℕ}
    (hcard : Nat.card (ResidueField O') = Nat.card (ResidueField O) ^ f) :
    Function.Bijective (hτ.map hρ ψ) := by
  let e : B ≃ₐ[O] A := .ofBijective ψ hψ
  have hτ' := hτ.algEquiv_comp e
  have hρ' := (restrictScalars_iff_of_natCard_eq_pow hπ hcard).2 hρ
  have h : hτ.map hρ ψ = hτ'.algEquiv hρ' :=
    (hτ.eq_map hρ fun s ↦ hτ'.apply_algEquiv hρ' s).symm
  rw [h]
  exact (hτ'.algEquiv hρ').bijective

end RestrictScalars

section Field

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {U K : Type*} [CommRing U] [Algebra O U]
  [Field K] [Algebra O K] {ρ : U →ₐ[O] K}

/-- A strict lift of a field is a local ring. -/
theorem isLocalRing (hρ : IsStrictLift π ρ) : IsLocalRing U := by
  have := hρ.isAdicComplete
  have : (Ideal.span {algebraMap O U π}).IsMaximal :=
    hρ.ker_eq ▸ RingHom.ker_isMaximal_of_surjective (ρ : U →+* K) hρ.surjective
  exact isLocalRing_of_isAdicComplete_maximal (Ideal.span {algebraMap O U π})

variable [IsLocalRing U]

/-- The maximal ideal of a strict lift of a field is generated by `π`. -/
theorem maximalIdeal_eq (hρ : IsStrictLift π ρ) :
    maximalIdeal U = Ideal.span {algebraMap O U π} := by
  rw [← hρ.ker_eq, ker_eq_maximalIdeal (ρ : U →+* K) hρ.surjective]

/-- The residue field of a strict lift of a field `K` has as many elements as `K`. -/
theorem natCard_residueField (hρ : IsStrictLift π ρ) :
    Nat.card (ResidueField U) = Nat.card K :=
  (natCard_eq_natCard_residueField_of_surjective (f := (ρ : U →+* K)) hρ.surjective).symm

omit [IsLocalRing U] in
/-- Over a `π`-adically precomplete `O`, a strict lift along `π` of a field that is finite over `O`
is formally unramified. The element `π` need not generate the maximal ideal of `O`, and the residue
field of `O` is automatically finite. -/
theorem formallyUnramified [IsPrecomplete (Ideal.span {π}) O] [Module.Finite O K]
    (hρ : IsStrictLift π ρ) : Algebra.FormallyUnramified O U := by
  have := hρ.moduleFinite
  have := hρ.isLocalRing
  have : IsLocalHom (algebraMap O U) := IsLocalRing.isLocalHom_algebraMap_of_isIntegral O U
  -- If the residue field were infinite, `a ↦ a ^ 0` would be injective on `K`.
  have : Finite (ResidueField O) := Nat.finite_of_card_ne_zero fun h ↦ zero_ne_one <|
    hρ.perfectRing.bijective_frobenius.injective (a₁ := (0 : K)) (a₂ := 1) (by simp [h])
  refine .of_map_maximalIdeal (le_antisymm (IsLocalRing.map_maximalIdeal_le_of_isMaximal
    (maximalIdeal.isMaximal U)) ?_)
  rw [hρ.maximalIdeal_eq, Ideal.span_singleton_le_iff_mem]
  refine Ideal.mem_map_of_mem _ ((mem_maximalIdeal π).2 fun h ↦ ?_)
  simpa [hρ.algebraMap_eq_zero] using h.map (algebraMap O K)

end Field

end TauCeti.IsStrictLift
