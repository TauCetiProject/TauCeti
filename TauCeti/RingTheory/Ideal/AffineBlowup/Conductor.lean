/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.AffineBlowup.Basic
public import TauCeti.RingTheory.Conductor
import TauCeti.RingTheory.Ideal.Colon

/-!
# The conductor of an affine blowup chart

For a nonzerodivisor `a`, `Ideal.conductor_affineBlowup_le_colon` bounds the conductor of
`A[I/a]` by `((a) : I)`. If `I² ⊆ (a)(I + (a))`, `Ideal.conductor_affineBlowup_eq_colon`
proves equality using Mathlib's colon API and the single-denominator formula
`Ideal.mem_affineBlowup_iff_exists_mul_eq`.
The reverse inclusion needs no nonzerodivisor hypothesis
(`Ideal.colon_le_conductor_affineBlowup`). The conductor is the maximal ideal in the nonprincipal
nodal case by `Ideal.conductor_affineBlowup_eq_of_isMaximal`; without a nonzerodivisor hypothesis,
a maximal ideal `I` with `I² ⊆ (a)(I + (a))` is the conductor as soon as `A → A[I/a]` is not
surjective (`Ideal.conductor_affineBlowup_eq_of_isMaximal_of_not_surjective`). For a
two-generated maximal ideal `𝔪 = (a, b)` of a local ring with `b² ∈ a𝔪`, the conductor of
`A[𝔪/a]` is therefore `𝔪` as soon as the closed fibre of the chart has rank greater than one
(`TauCeti.conductor_affineBlowup_eq_maximalIdeal`); this is the form in which the local
structure of a node supplies its hypotheses.

See the Stacks Project, Tags 052P (blowup algebras) and 0C46 (nodal curves).

The results without a nonzerodivisor hypothesis are adapted from
[QPainleve (Apache-2.0)][QPainleve].

[QPainleve]: https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/RingTheory/Ideal/AffineBlowup/Conductor.lean
-/

public section

open TauCeti.Localization IsLocalRing
open scoped TensorProduct

namespace Ideal

variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]
  {I : Ideal A} {a : A} [IsLocalization.Away a S]

/-- If `a` is a nonzerodivisor, the conductor of `A → A[I/a]` is contained in
`((a) : I)`, since every `b/a` for `b ∈ I` lies in the chart. -/
theorem conductor_affineBlowup_le_colon (ha₀ : a ∈ nonZeroDivisors A) :
    TauCeti.Algebra.conductor A (I.affineBlowup a S) ≤ (span {a}).colon (I : Set A) := by
  intro r hr
  refine Submodule.mem_colon.mpr fun b hb ↦ ?_
  let z : I.affineBlowup a S := ⟨divBy b a, divBy_mem_affineBlowup hb⟩
  obtain ⟨c, hc⟩ := TauCeti.Algebra.mem_conductor_iff.mp hr z
  have hcz : algebraMap A S c = algebraMap A S r * divBy b a := by
    simpa only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap] using congrArg Subtype.val hc
  rw [← divBy_mul, divBy_def] at hcz
  refine mem_span_singleton'.mpr ⟨c, IsLocalization.injective S
    (Submonoid.powers_le.mpr ha₀) ?_⟩
  simpa only [smul_eq_mul, map_mul, Subtype.coe_mk] using
    IsLocalization.eq_mk'_iff_mul_eq.mp hcz

/-- If `I² ⊆ (a)(I + (a))`, the colon ideal `((a) : I)` lies in the conductor of `A → A[I/a]`:
every element of the chart is `b/a` for some `b ∈ I + (a)`. No nonzerodivisor hypothesis on `a`
is needed. -/
theorem colon_le_conductor_affineBlowup (hI : I ^ 2 ≤ span {a} * (I ⊔ span {a})) :
    (span {a}).colon (I : Set A) ≤ TauCeti.Algebra.conductor A (I.affineBlowup a S) := by
  have hprod : (span {a}).colon (I : Set A) * (I ⊔ span {a}) ≤ span {a} := by
    rw [Ideal.mul_sup]
    exact sup_le (Ideal.le_colon_iff.mp le_rfl) Ideal.mul_le_right
  intro r hr
  refine TauCeti.Algebra.mem_conductor_iff.mpr fun z ↦ ?_
  obtain ⟨b, hb, hz⟩ := (mem_affineBlowup_iff_exists_mul_eq hI).mp z.property
  have hz' : (z : S) = divBy b a := by
    rw [divBy_def, IsLocalization.eq_mk'_iff_mul_eq, Subtype.coe_mk, mul_comm]
    exact hz
  obtain ⟨c, hc⟩ := mem_span_singleton'.mp (hprod (Ideal.mul_mem_mul hr hb))
  refine ⟨c, Subtype.ext ?_⟩
  simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
  rw [hz', ← divBy_mul, ← hc, divBy_mul_cancel_right]

/-- For a nonzerodivisor `a` with `I² ⊆ (a)(I + (a))`, the conductor of `A → A[I/a]`
is the colon ideal `((a) : I)`. -/
theorem conductor_affineBlowup_eq_colon (ha₀ : a ∈ nonZeroDivisors A)
    (hI : I ^ 2 ≤ span {a} * (I ⊔ span {a})) :
    TauCeti.Algebra.conductor A (I.affineBlowup a S) = (span {a}).colon (I : Set A) :=
  le_antisymm (conductor_affineBlowup_le_colon ha₀) (colon_le_conductor_affineBlowup hI)

private theorem le_span_singleton_colon_of_sq_le
    (hI : I ^ 2 ≤ span {a} * (I ⊔ span {a})) : I ≤ (span {a}).colon (I : Set A) := by
  rw [Ideal.le_colon_iff, ← pow_two]
  exact hI.trans Ideal.mul_le_left

/-- A maximal ideal `I` with `I² ⊆ (a)(I + (a))` not contained in `(a)` is the conductor of
`A[I/a]` for a nonzerodivisor `a`. At a node, `I` is nonprincipal and `a ∈ I`,
so `I` is not contained in `(a)` (Stacks, Tag 0C46). -/
theorem conductor_affineBlowup_eq_of_isMaximal [I.IsMaximal] (ha₀ : a ∈ nonZeroDivisors A)
    (hI : I ^ 2 ≤ span {a} * (I ⊔ span {a})) (hle : ¬ I ≤ span {a}) :
    TauCeti.Algebra.conductor A (I.affineBlowup a S) = I := by
  refine (conductor_affineBlowup_eq_colon (S := S) ha₀ hI).trans ?_
  have htop : (span {a}).colon (I : Set A) ≠ ⊤ := fun h ↦
    hle (Submodule.colon_eq_top_iff_subset.mp h)
  exact (‹I.IsMaximal›.eq_of_le htop (le_span_singleton_colon_of_sq_le hI)).symm

/-- A maximal ideal `I` with `I² ⊆ (a)(I + (a))` is the conductor of `A → A[I/a]` as soon as
this map is not surjective. No nonzerodivisor hypothesis on `a` is needed. -/
theorem conductor_affineBlowup_eq_of_isMaximal_of_not_surjective [I.IsMaximal]
    (hI : I ^ 2 ≤ span {a} * (I ⊔ span {a}))
    (hs : ¬ Function.Surjective (algebraMap A (I.affineBlowup a S))) :
    TauCeti.Algebra.conductor A (I.affineBlowup a S) = I := by
  refine (‹I.IsMaximal›.eq_of_le (mt TauCeti.Algebra.conductor_eq_top_iff.mp hs) ?_).symm
  exact (le_span_singleton_colon_of_sq_le hI).trans (colon_le_conductor_affineBlowup hI)

end Ideal

namespace TauCeti

open Ideal

/-- **The conductor of the blowup chart of a node.** Let `𝔪 = (a, b)` be the maximal ideal of a
local ring `R` with `b² ∈ a𝔪`. If the closed fibre `κ ⊗ R[𝔪/a]` of the chart has rank greater
than one over the residue field `κ`, then the conductor of `R → R[𝔪/a]` is `𝔪`. -/
theorem conductor_affineBlowup_eq_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R]
    {a b : R} {T : Type*} [CommRing T] [Algebra R T] [IsLocalization.Away a T]
    (hI : span {a, b} = maximalIdeal R)
    (hb : b ^ 2 ∈ span {a} * maximalIdeal R)
    (hr : 1 < Module.finrank (ResidueField R)
      (ResidueField R ⊗[R] (maximalIdeal R).affineBlowup a T)) :
    TauCeti.Algebra.conductor R ((maximalIdeal R).affineBlowup a T) = maximalIdeal R := by
  have hsq : maximalIdeal R ^ 2 ≤ span {a} * maximalIdeal R := by
    have ha : a ∈ maximalIdeal R := hI ▸ subset_span (Set.mem_insert a _)
    have hbm : b ∈ maximalIdeal R := hI ▸ subset_span (by simp)
    rw [pow_two, ← hI, span_pair_mul_span_pair, hI]
    refine span_le.mpr ?_
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
    exact ⟨mul_mem_mul (mem_span_singleton_self a) ha,
      mul_mem_mul (mem_span_singleton_self a) hbm,
      mul_comm a b ▸ mul_mem_mul (mem_span_singleton_self a) hbm, pow_two b ▸ hb⟩
  refine conductor_affineBlowup_eq_of_isMaximal_of_not_surjective
    (hsq.trans (mul_mono_right le_sup_left)) fun hs ↦ ?_
  -- a surjective chart map would make the closed fibre a quotient of the residue field
  let κ := ResidueField R
  have hf := LinearMap.finrank_le_finrank_of_surjective
    (f := (Algebra.TensorProduct.includeLeft : κ →ₐ[κ] κ ⊗[R] _).toLinearMap)
    (Algebra.TensorProduct.includeLeft_surjective κ κ hs)
  rw [Module.finrank_self] at hf
  exact (not_lt_of_ge hf) hr

end TauCeti
