/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Patching.Data
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Comparison maps for Beauville–Laszlo patching

Consider patching data over the localization square of `R → R'` at `f ∈ R`.
The sections recover the `R[1/f]` piece after inverting `f`. If elements of `R'` can
be approximated by elements of `R` modulo every power of `f`, the sections generate
the `R'` piece. In particular a glueing pair satisfies the universal surjectivity
condition for finite projective patching.

The denominator clearing and coefficient approximation follow the beginning of
[Stacks, Theorem 15.92.16](https://stacks.math.columbia.edu/tag/0BP2).
-/

public section

open TensorProduct

namespace TauCeti
namespace PatchingData

universe u

variable {R R' R₂ L : Type u} [CommRing R] [CommRing R'] [CommRing R₂] [CommRing L]
  [Algebra R R'] [Algebra R R₂] [Algebra R L] [Algebra R' L] [Algebra R₂ L]
  [IsScalarTower R R' L] [IsScalarTower R R₂ L]
  {f : R}
  [hlocLeft : IsLocalization.Away (algebraMap R R' f) L]
  (D : PatchingData R R' R₂ L)

include hlocLeft in
private theorem exists_section_snd_eq_pow_smul (y : D.right) :
    ∃ (n : ℕ) (x : D.sections), x.val.2 = f ^ n • y := by
  obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, hx⟩ := IsLocalizedModule.surj
    (Submonoid.powers (algebraMap R R' f)) (TensorProduct.mk R' L D.left 1)
    (D.transition.symm (1 ⊗ₜ[R₂] y))
  have hx' : f ^ n • D.transition.symm (1 ⊗ₜ[R₂] y) = 1 ⊗ₜ[R'] x := by
    simpa only [Submonoid.smul_def, ← map_pow, IsScalarTower.algebraMap_smul R',
      TensorProduct.mk_apply] using hx
  refine ⟨n, ⟨(x, f ^ n • y), (D.mem_sections_iff _).mpr ?_⟩, rfl⟩
  rw [tmul_smul, ← hx']
  calc
    _ = f ^ n • D.transition (D.transition.symm (1 ⊗ₜ[R₂] y)) :=
      D.transition.map_smul_of_tower (f ^ n) _
    _ = _ := by rw [LinearEquiv.apply_symm_apply]

include hlocLeft in
/-- Localizing the second projection of the sections of a datum over the localization
square recovers its localized piece. -/
theorem bijective_compareRight_of_isLocalization [IsLocalization.Away f R₂] :
    Function.Bijective D.compareRight := by
  let π := LinearMap.snd R D.left D.right ∘ₗ D.sections.subtype
  have hloc : IsLocalizedModule (Submonoid.powers f) π := by
    constructor
    · intro s
      rw [← (Algebra.lsmul R R D.right (A := R₂)).commutes]
      exact (IsLocalization.map_units R₂ s).map _
    · intro y
      obtain ⟨n, x, hx⟩ := D.exists_section_snd_eq_pow_smul (f := f) y
      exact ⟨(x, ⟨f ^ n, n, rfl⟩), hx.symm⟩
    · intro x y hxy
      have hright : x.val.2 = y.val.2 := hxy
      have hleft := (D.mem_sections_iff _).mp x.property
      rw [hright, ← (D.mem_sections_iff _).mp y.property] at hleft
      obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_iff_exists
        (Submonoid.powers (algebraMap R R' f)) (TensorProduct.mk R' L D.left 1)).mp
        (D.transition.injective hleft)
      refine ⟨⟨f ^ n, n, rfl⟩, D.sections_ext ?_ (congrArg (f ^ n • ·) hxy)⟩
      simpa only [Submonoid.smul_def, ← map_pow, IsScalarTower.algebraMap_smul R',
        Submodule.coe_smul, Prod.smul_fst] using hn
  have hbase := (isLocalizedModule_iff_isBaseChange (Submonoid.powers f) R₂ π).mp hloc
  have heq : hbase.equiv.toLinearMap = D.compareRight := by
    ext x
    simp [IsBaseChange.equiv_tmul, π]
  rw [← heq]
  exact hbase.equiv.bijective

include hlocLeft in
private theorem exists_tmul_eq_smul (hf : IsUnit (algebraMap R R₂ f)) (l : L) (y : D.right) :
    ∃ (a : R') (z : D.right), l ⊗ₜ[R₂] y = a • (1 ⊗ₜ[R₂] z : L ⊗[R₂] D.right) := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (algebraMap R R' f) l
  have hun : IsUnit (algebraMap R R₂ (f ^ n)) := by simpa only [map_pow] using hf.pow n
  obtain ⟨z, hz⟩ := (hun.smul_bijective (β := D.right)).2 y
  have hl : algebraMap R₂ L (algebraMap R R₂ (f ^ n)) * l = algebraMap R' L a := by
    rw [← IsScalarTower.algebraMap_apply, map_pow, IsScalarTower.algebraMap_apply R R' L,
      mul_comm, ha]
  refine ⟨a, z, ?_⟩
  rw [← hz, tmul_smul, smul_tmul', Algebra.smul_def, hl, smul_tmul', Algebra.smul_def, mul_one]

include hlocLeft in
private theorem exists_compareLeft_add_tmul
    (hf : IsUnit (algebraMap R R₂ f))
    (hs : ∀ (n : ℕ) (a : R'), ∃ r : R,
      a - algebraMap R R' r ∈ Ideal.span {algebraMap R R' f ^ n})
    (t : L ⊗[R₂] D.right) :
    ∃ (v : R' ⊗[R] D.sections) (y : D.right),
      t = D.transition (1 ⊗ₜ D.compareLeft v) + 1 ⊗ₜ y := by
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ =>
    obtain ⟨v₁, y₁, rfl⟩ := h₁
    obtain ⟨v₂, y₂, rfl⟩ := h₂
    exact ⟨v₁ + v₂, y₁ + y₂, by simp only [map_add, tmul_add]; abel⟩
  | tmul l y =>
    -- Absorb the denominator of `l` in the right piece, where `f` is a unit.
    obtain ⟨a, z, hz⟩ := D.exists_tmul_eq_smul hf l y
    obtain ⟨n, x, hx⟩ := D.exists_section_snd_eq_pow_smul (f := f) z
    -- Split the coefficient into one from `R` and a multiple of the clearing power.
    obtain ⟨r, hr⟩ := hs n a
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hr
    refine ⟨b ⊗ₜ x, r • z, ?_⟩
    have ha : a = b * (algebraMap R R' f) ^ n + algebraMap R R' r := by
      rw [hb, sub_add_cancel]
    have hbx : D.transition (1 ⊗ₜ (b • x.val.1)) = b • (f ^ n • (1 ⊗ₜ[R₂] z)) := calc
      _ = D.transition (b • (1 ⊗ₜ x.val.1)) := congrArg D.transition (tmul_smul b 1 x.val.1)
      _ = b • D.transition (1 ⊗ₜ x.val.1) := D.transition.map_smul_of_tower b _
      _ = _ := by rw [(D.mem_sections_iff _).mp x.property, hx, tmul_smul]
    rw [hz, ha, add_smul, compareLeft_tmul, hbx, mul_smul, ← map_pow,
      IsScalarTower.algebraMap_smul R', IsScalarTower.algebraMap_smul R']
    simp only [tmul_smul]

include hlocLeft in
/-- Sections generate the first piece of a datum over a localization square if every
element of `R'` is congruent to one from `R` modulo each power of the image of `f`. -/
theorem surjective_compareLeft_of_quotient_surjective
    (hf : IsUnit (algebraMap R R₂ f))
    (hs : ∀ (n : ℕ) (a : R'), ∃ r : R,
      a - algebraMap R R' r ∈ Ideal.span {algebraMap R R' f ^ n}) :
    Function.Surjective D.compareLeft := by
  intro x
  obtain ⟨v, y, h⟩ := D.exists_compareLeft_add_tmul hf hs (D.transition (1 ⊗ₜ x))
  have hy : (x - D.compareLeft v, y) ∈ D.sections := by
    rw [mem_sections_iff, tmul_sub, map_sub, h, add_sub_cancel_left]
  refine ⟨v + 1 ⊗ₜ ⟨_, hy⟩, ?_⟩
  simp

end PatchingData
end TauCeti
