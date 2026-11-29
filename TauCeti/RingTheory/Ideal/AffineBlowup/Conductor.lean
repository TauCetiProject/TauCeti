/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.AffineBlowup.Basic
public import TauCeti.RingTheory.Conductor

/-!
# The conductor of an affine blowup chart

For a nonzerodivisor `a`, `Ideal.conductor_affineBlowup_le_colon` bounds the conductor of
`A[I/a]` by `((a) : I)`. If `I² ⊆ aI`, `Ideal.conductor_affineBlowup_eq_colon` proves
equality using Mathlib's colon API and the chart identities
`Ideal.affineBlowup_sup_span_singleton` and `Ideal.mem_affineBlowup_iff_exists_mul_eq`.
The conductor is the maximal ideal in the nonprincipal nodal case by
`Ideal.conductor_affineBlowup_eq_of_isMaximal`.

See the Stacks Project, Tags 052P (blowup algebras) and 0C46 (nodal curves).
-/

public section

open TauCeti.Localization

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
  refine mem_span_singleton'.mpr ⟨c, IsLocalization.injective S
    (Submonoid.powers_le.mpr ha₀) ?_⟩
  simp only [smul_eq_mul, map_mul, hcz]
  rw [mul_right_comm, mul_assoc, algebraMap_mul_divBy]

/-- For a nonzerodivisor `a` with `I² ⊆ aI`, the conductor of `A → A[I/a]`
is the colon ideal `((a) : I)`. -/
theorem conductor_affineBlowup_eq_colon (ha₀ : a ∈ nonZeroDivisors A)
    (hI : I ^ 2 ≤ span {a} * I) :
    TauCeti.Algebra.conductor A (I.affineBlowup a S) = (span {a}).colon (I : Set A) := by
  refine le_antisymm (conductor_affineBlowup_le_colon ha₀) ?_
  intro r hr
  have hrI := Submodule.mem_colon.mp hr
  refine TauCeti.Algebra.mem_conductor_iff.mpr fun z ↦ ?_
  let J := I ⊔ span {a}
  have haJ : a ∈ J := mem_sup_right (mem_span_singleton_self a)
  have hJ : J ^ 2 ≤ span {a} * J := by
    have hmul : span {a} * I ≤ span {a} * J := Ideal.mul_mono_right le_sup_left
    rw [pow_two, sup_mul, mul_sup I]
    exact sup_le (sup_le ((pow_two I ▸ hI).trans hmul)
      ((mul_comm I (span {a})).le.trans hmul)) le_rfl
  have hzJ : (z : S) ∈ J.affineBlowup a S := by
    simpa only [J, affineBlowup_sup_span_singleton] using z.property
  obtain ⟨b, hb, hz⟩ := (mem_affineBlowup_iff_exists_mul_eq haJ hJ).mp hzJ
  have hb' : r * b ∈ span {a} := by
    obtain ⟨i, hi, j, hj, rfl⟩ := Submodule.mem_sup.mp hb
    rw [mul_add]
    exact Ideal.add_mem _ (hrI i hi) (Ideal.mul_mem_left _ _ hj)
  obtain ⟨c, hc⟩ := mem_span_singleton'.mp hb'
  have hu := IsLocalization.Away.algebraMap_isUnit (S := S) a
  refine ⟨c, Subtype.ext (hu.mul_left_cancel ?_)⟩
  have hmul : a * c = r * b := (mul_comm a c).trans hc
  simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
  rw [← map_mul, hmul, map_mul, ← hz, mul_left_comm]

/-- A maximal ideal `I` with `I² ⊆ aI` not contained in `(a)` is the conductor of
`A[I/a]` for a nonzerodivisor `a`. At a node, `I` is nonprincipal and `a ∈ I`,
so `I` is not contained in `(a)` (Stacks, Tag 0C46). -/
theorem conductor_affineBlowup_eq_of_isMaximal [I.IsMaximal] (ha₀ : a ∈ nonZeroDivisors A)
    (hI : I ^ 2 ≤ span {a} * I) (hle : ¬ I ≤ span {a}) :
    TauCeti.Algebra.conductor A (I.affineBlowup a S) = I := by
  refine (conductor_affineBlowup_eq_colon (S := S) ha₀ hI).trans ?_
  have htop : (span {a}).colon (I : Set A) ≠ ⊤ := fun h ↦
    hle (Submodule.colon_eq_top_iff_subset.mp h)
  refine (‹I.IsMaximal›.eq_of_le htop ?_).symm
  intro r hr
  refine Submodule.mem_colon.mpr fun b hb ↦ ?_
  have hrb : r * b ∈ I ^ 2 := by
    rw [pow_two]
    exact mul_mem_mul hr hb
  exact Ideal.mul_le_left (hI hrb)

end Ideal
