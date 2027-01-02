/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Gluing
public import TauCeti.RingTheory.IntegralOrder.Maximal
public import TauCeti.RingTheory.TensorProduct.Maps
import TauCeti.Algebra.Module.Submodule.Saturation
import TauCeti.LinearAlgebra.TensorProduct.Finiteness

/-!
# Completions of orders and of the integral closure

Let `A` be a Dedekind domain with fraction field `F`, and for a height-one prime `v` of `A` let
`𝒪_v` be the ring of integers of the completion `F_v`. The completion of an `A`-order `Λ` in an
`F`-algebra `E` is `Λ_v = 𝒪_v Λ` in `E_v = 𝒪_v ⊗[A] E`, which is canonically `F_v ⊗[F] E`.

Maximality is a local property: `Λ` is a maximal order if and only if, for every `v`, no
`𝒪_v`-subalgebra of `E_v` that is finitely generated as an `𝒪_v`-module properly contains `Λ_v`.
Read in an `F_v`-algebra isomorphic to `E_v`, this says that the completion of `Λ` is a maximal
`𝒪_v`-order (`TauCeti.IntegralOrder.maximal_baseChange_iff_isMaximalOrder_map`). Finite generation
as an algebra would not be enough: for the maximal order `ℤ` of `ℚ`, the finitely generated
`ℤ_p`-algebra `ℚ_p = ℤ_p[1/p]` properly contains the completion `ℤ_p`.

If `E` is commutative and admits an `A`-order, the image of the integral closure in the completed
algebra generates the local integral closure over the completed integers. This identifies the
reference lattice for testing local maximality, including at split primes.

Both results rest on the approximation theorem
`TauCeti.exists_sub_tmul_mem_baseChange_and_forall_ne`, which reduces a comparison at one place to a
global element lying in the given order everywhere else. An `𝒪_v`-subalgebra `Γ ⊇ Λ_v` that is
finitely generated as an `𝒪_v`-module is the completion of the global order of the elements lying in
`Γ` at `v` and in `Λ_w` at `w ≠ v` (`TauCeti.IntegralOrder.glueAt`). For the integral closure, the
local monic relation bounds the powers of the global element needed at the remaining place, and
adding just these powers to the order bounds all powers globally.

## Main definitions

* `TauCeti.IntegralOrder.glueAt`: the algebra of the elements lying in `Γ` at `v` and in the
  completion of `Λ` at the other places. It is the largest subalgebra with such completions
  (`TauCeti.IntegralOrder.le_glueAt_iff`).

## Main results

* `TauCeti.IntegralOrder.isOrder_glueAt`: if `Λ` is an order and `Γ` contains `Λ_v` and is finitely
  generated as an `𝒪_v`-module, the glued algebra is an order. Its completions are `Γ` at `v`
  (`TauCeti.IntegralOrder.baseChange_glueAt_self`) and those of `Λ` elsewhere
  (`TauCeti.IntegralOrder.baseChange_glueAt_of_ne`).
* `TauCeti.IntegralOrder.isMaximalOrder_iff_forall_maximal_baseChange`: an order is maximal exactly
  when all its completions are maximal among the `𝒪_v`-subalgebras that are finitely generated as
  `𝒪_v`-modules.
* `Subalgebra.isIntegral_of_mem_baseChange_away`: an element lying in an order away from one place
  and integral there is integral.
* `TauCeti.IntegralOrder.IsOrder.baseChange_integralClosure`: completion commutes with the integral
  closure.

## References

* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288 (2021), §9.4 and §10.4 (the
  local–global dictionary for lattices and for maximal orders).
-/

public section

open Submodule TensorProduct IsDedekindDomain

namespace Subalgebra

open TauCeti

variable {A F E : Type*} [CommRing A] [IsDedekindDomain A] [Field F] [Algebra A F]
  [IsFractionRing A F] [Ring E] [Algebra A E]

/-- An element in the completions of a finite subalgebra away from one place is integral
if it is integral at the remaining place. -/
theorem isIntegral_of_mem_baseChange_away (O : Subalgebra A E) [Module.Finite A O]
    (v : HeightOneSpectrum A) {x : E}
    (hv : IsIntegral (v.adicCompletionIntegers F) ((1 : v.adicCompletionIntegers F) ⊗ₜ[A] x))
    (haway : ∀ w : HeightOneSpectrum A, w ≠ v →
      (1 : w.adicCompletionIntegers F) ⊗ₜ[A] x ∈ O.baseChange (w.adicCompletionIntegers F)) :
    IsIntegral A x := by
  classical
  obtain ⟨f, hf, hfx⟩ := hv
  let s := (Finset.range f.natDegree).image (x ^ ·)
  let N := O.toSubmodule ⊔ span A (s : Set E)
  have hlocal : (Algebra.adjoin (v.adicCompletionIntegers F)
      {(1 : v.adicCompletionIntegers F) ⊗ₜ[A] x}).toSubmodule ≤
      N.baseChange (v.adicCompletionIntegers F) := by
    rw [← span_range_natDegree_eq_adjoin hf (by rwa [Polynomial.aeval_def]), span_le]
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    rw [Algebra.TensorProduct.tmul_pow, one_pow]
    exact tmul_mem_baseChange_of_mem _ (mem_sup_right (subset_span (Finset.mem_image_of_mem _ hi)))
  have hA : ¬IsField A := _root_.Ring.not_isField_of_ne_of_ne v.ne_bot v.isPrime.ne_top
  have hfg : O.toSubmodule.FG := Module.Finite.iff_fg.mp inferInstance
  have hN : N.FG := hfg.sup (fg_span s.finite_toSet)
  refine IsIntegral.of_mem_of_fg (Algebra.adjoin A {x})
    (hN.of_le ?_) x
    (Algebra.self_mem_adjoin_singleton _ _)
  rw [Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure, span_le]
  rintro _ ⟨n, rfl⟩
  rw [SetLike.mem_coe, ← glueCompletions_baseChange (K := F) hA N, mem_glueCompletions]
  intro w
  rw [← one_pow n, ← Algebra.TensorProduct.tmul_pow]
  by_cases hw : w = v
  · subst w
    exact hlocal (pow_mem (Algebra.self_mem_adjoin_singleton _ _) _)
  · apply Submodule.baseChange_mono _ (le_sup_left (a := O.toSubmodule))
    rw [← Subalgebra.toSubmodule_baseChange]
    exact pow_mem (haway w hw) _

end Subalgebra

namespace TauCeti.IntegralOrder.IsOrder

variable {A F E : Type*} [CommRing A] [IsDedekindDomain A] [Field F] [Algebra A F]
  [IsFractionRing A F] [CommRing E] [Algebra A E] [Algebra F E] [IsScalarTower A F E]
  {O : Subalgebra A E}

/-- For a commutative algebra admitting an order, completing the integral closure gives
precisely the integral closure of the completed integers in the completed algebra. -/
theorem baseChange_integralClosure (hO : IsOrder F O) (v : HeightOneSpectrum A) :
    (integralClosure A E).baseChange (v.adicCompletionIntegers F) =
      integralClosure (v.adicCompletionIntegers F) (v.adicCompletionIntegers F ⊗[A] E) := by
  have hle : (integralClosure A E).baseChange (v.adicCompletionIntegers F) ≤
      integralClosure (v.adicCompletionIntegers F) (v.adicCompletionIntegers F ⊗[A] E) := by
    rw [← Subalgebra.toSubmodule.le_iff_le, Subalgebra.toSubmodule_baseChange,
      baseChange_le_iff_le_comap]
    exact fun x hx ↦ IsIntegral.tmul _ ((mem_integralClosure_iff _ _).mp hx)
  refine le_antisymm hle fun y hy ↦ ?_
  obtain ⟨x, hx, haway⟩ := exists_sub_tmul_mem_baseChange_and_forall_ne
    (N := O.toSubmodule) hO.span_eq_top v y
  simp only [← Subalgebra.toSubmodule_baseChange, Subalgebra.mem_toSubmodule] at hx haway
  have hdiff := Subalgebra.baseChange_mono _ hO.le_integralClosure hx
  have hv := sub_mem hy (hle hdiff)
  rw [sub_sub_cancel] at hv
  have := hO.finite
  have hi := O.isIntegral_of_mem_baseChange_away v ((mem_integralClosure_iff _ _).mp hv) haway
  simpa using add_mem hdiff
    (Subalgebra.tmul_mem_baseChange ((mem_integralClosure_iff _ _).mpr hi) 1)

end TauCeti.IntegralOrder.IsOrder

/-! ### Maximality is local -/

namespace TauCeti.IntegralOrder

variable {A F E : Type*} [CommRing A] [IsDedekindDomain A] [Field F] [Algebra A F]
  [IsFractionRing A F] [Ring E] [Algebra A E] {Λ : Subalgebra A E}

section Glue

variable (F) in
/-- **Changing an order at one place.** The subalgebra of `E` of the elements lying in `Γ` at the
place `v` and in the completion of `Λ` at every other place. If `Λ` is an order and `Γ` contains its
completion, the completion at `v` is `Γ` (`TauCeti.IntegralOrder.baseChange_glueAt_self`) and the
other completions are those of `Λ` (`TauCeti.IntegralOrder.baseChange_glueAt_of_ne`). -/
noncomputable def glueAt (Λ : Subalgebra A E) (v : HeightOneSpectrum A)
    (Γ : Subalgebra (v.adicCompletionIntegers F) (v.adicCompletionIntegers F ⊗[A] E)) :
    Subalgebra A E :=
  (Γ.restrictScalars A).comap Algebra.TensorProduct.includeRight ⊓
    ⨅ (w : HeightOneSpectrum A) (_ : w ≠ v),
      ((Λ.baseChange (w.adicCompletionIntegers F)).restrictScalars A).comap
        Algebra.TensorProduct.includeRight

variable {v : HeightOneSpectrum A}
  {Γ : Subalgebra (v.adicCompletionIntegers F) (v.adicCompletionIntegers F ⊗[A] E)}

/-- An element lies in the glued algebra exactly when it lies in `Γ` at `v` and in the completion of
`Λ` at every other place. -/
@[simp]
theorem mem_glueAt {x : E} :
    x ∈ glueAt F Λ v Γ ↔ (1 : v.adicCompletionIntegers F) ⊗ₜ[A] x ∈ Γ ∧
      ∀ w : HeightOneSpectrum A, w ≠ v →
        (1 : w.adicCompletionIntegers F) ⊗ₜ[A] x ∈ Λ.baseChange (w.adicCompletionIntegers F) := by
  simp [glueAt, Algebra.mem_inf, Algebra.mem_iInf]

/-- As a submodule, the glued algebra is the gluing of the completions of `Λ` with the one at `v`
replaced by `Γ`. -/
theorem toSubmodule_glueAt [DecidableEq (HeightOneSpectrum A)] :
    Subalgebra.toSubmodule (glueAt F Λ v Γ) = glueCompletions F (Function.update
      (fun w ↦ Subalgebra.toSubmodule (Λ.baseChange (w.adicCompletionIntegers F))) v
      (Subalgebra.toSubmodule Γ)) := by
  ext x
  rw [Subalgebra.mem_toSubmodule, mem_glueAt, mem_glueCompletions]
  simp only [← Subalgebra.mem_toSubmodule]
  exact (Function.forall_update_iff
    (fun w : HeightOneSpectrum A ↦ Subalgebra.toSubmodule
      (Λ.baseChange (w.adicCompletionIntegers F)))
    (p := fun (w : HeightOneSpectrum A) (L : Submodule (w.adicCompletionIntegers F) _) ↦
      (1 : w.adicCompletionIntegers F) ⊗ₜ[A] x ∈ L)).symm

/-- The glued algebra is the largest subalgebra whose completion lies in `Γ` at `v` and in the
completion of `Λ` at every other place. -/
theorem le_glueAt_iff {Δ : Subalgebra A E} :
    Δ ≤ glueAt F Λ v Γ ↔ Δ.baseChange (v.adicCompletionIntegers F) ≤ Γ ∧
      ∀ w : HeightOneSpectrum A, w ≠ v →
        Δ.baseChange (w.adicCompletionIntegers F) ≤ Λ.baseChange (w.adicCompletionIntegers F) := by
  classical
  rw [← Subalgebra.toSubmodule.le_iff_le, toSubmodule_glueAt, le_glueCompletions_iff]
  simp only [← Subalgebra.toSubmodule_baseChange]
  exact Function.forall_update_iff
    (fun w : HeightOneSpectrum A ↦ Subalgebra.toSubmodule
      (Λ.baseChange (w.adicCompletionIntegers F)))
    (p := fun (w : HeightOneSpectrum A) (L : Submodule (w.adicCompletionIntegers F) _) ↦
      Subalgebra.toSubmodule (Δ.baseChange (w.adicCompletionIntegers F)) ≤ L)

/-- If `Γ` contains the completion of `Λ` at `v`, the glued algebra contains `Λ`. -/
theorem le_glueAt (hle : Λ.baseChange (v.adicCompletionIntegers F) ≤ Γ) : Λ ≤ glueAt F Λ v Γ :=
  le_glueAt_iff.2 ⟨hle, fun _ _ ↦ le_rfl⟩

/-- The glued algebra has the same completions as `Λ` at the places other than `v`. -/
theorem baseChange_glueAt_of_ne (hle : Λ.baseChange (v.adicCompletionIntegers F) ≤ Γ)
    {w : HeightOneSpectrum A} (hw : w ≠ v) :
    (glueAt F Λ v Γ).baseChange (w.adicCompletionIntegers F) =
      Λ.baseChange (w.adicCompletionIntegers F) :=
  ((le_glueAt_iff.1 le_rfl).2 w hw).antisymm (Subalgebra.baseChange_mono _ (le_glueAt hle))

variable [Algebra F E] [IsScalarTower A F E]

/-- The completion at `v` of the algebra glued from an algebra `Λ` spanning `E`, for instance an
order, and an algebra `Γ` containing the completion of `Λ` is `Γ`. -/
theorem baseChange_glueAt_self (hΛ : span F (Λ : Set E) = ⊤)
    (hle : Λ.baseChange (v.adicCompletionIntegers F) ≤ Γ) :
    (glueAt F Λ v Γ).baseChange (v.adicCompletionIntegers F) = Γ := by
  classical
  apply Subalgebra.toSubmodule_injective
  rw [Subalgebra.toSubmodule_baseChange, toSubmodule_glueAt, baseChange_glueCompletions,
    Function.update_self]
  rw [← toSubmodule_glueAt, Subalgebra.coe_toSubmodule]
  exact eq_top_mono (span_mono (le_glueAt hle)) hΛ

/-- Gluing an `𝒪_v`-subalgebra that contains the completion of an order and is finitely generated as
an `𝒪_v`-module gives an order. -/
theorem isOrder_glueAt (hΛ : IsOrder F Λ) (hle : Λ.baseChange (v.adicCompletionIntegers F) ≤ Γ)
    (hΓ : (Subalgebra.toSubmodule Γ).FG) : IsOrder F (glueAt F Λ v Γ) := by
  have hA : ¬IsField A := _root_.Ring.not_isField_of_ne_of_ne v.ne_bot v.isPrime.ne_top
  -- some nonzero `a ∈ A` satisfies `a Γ ⊆ Λ_v`
  obtain ⟨_, ⟨a, ha, rfl⟩, haΓ⟩ := hΓ.exists_smul_mem_of_le_saturation
    (M := Algebra.algebraMapSubmonoid (v.adicCompletionIntegers F) (nonZeroDivisors A))
    (Q := Subalgebra.toSubmodule (Λ.baseChange (v.adicCompletionIntegers F))) fun y _ ↦ by
      obtain ⟨a, ha, hay⟩ := (Subalgebra.toSubmodule Λ).exists_ne_zero_smul_mem_baseChange
        F hΛ.span_eq_top y
      refine mem_saturation_iff.2 ⟨_, ⟨a, mem_nonZeroDivisors_of_ne_zero ha, rfl⟩, ?_⟩
      rwa [algebraMap_smul, Subalgebra.toSubmodule_baseChange]
  simp only [algebraMap_smul] at haΓ
  -- so `a` maps the glued algebra into `Λ`, which is a finitely generated lattice
  have hinj : Function.Injective (LinearMap.lsmul A E a) := fun x y hxy ↦ by
    rw [LinearMap.lsmul_apply, LinearMap.lsmul_apply, ← algebraMap_smul F a x,
      ← algebraMap_smul F a y] at hxy
    exact smul_right_injective E ((map_ne_zero_iff _ (IsFractionRing.injective A F)).2
      (nonZeroDivisors.ne_zero ha)) hxy
  have : Module.Finite A (glueAt F Λ v Γ) := by
    refine (Module.Finite.iff_fg (N := Subalgebra.toSubmodule (glueAt F Λ v Γ))).2 <|
      fg_of_fg_map_injective _ hinj ((isOrder_iff_isFullLattice.1 hΛ).fg.of_le ?_)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hxv, hxw⟩ := mem_glueAt.1 hx
    rw [← glueCompletions_baseChange (K := F) hA (Subalgebra.toSubmodule Λ), mem_glueCompletions]
    intro w
    rw [LinearMap.lsmul_apply, tmul_smul, ← Subalgebra.toSubmodule_baseChange]
    by_cases hw : w = v
    · subst hw
      exact haΓ _ hxv
    · exact (Λ.baseChange _).toSubmodule.smul_of_tower_mem _ (hxw w hw)
  exact hΛ.of_le (le_glueAt hle)

end Glue

variable [Algebra F E] [IsScalarTower A F E]

/-- **Maximality is a local property.** An `A`-order `Λ` in `E` is maximal if and only if, at every
height-one prime `v` of `A`, its completion is maximal among the `𝒪_v`-subalgebras of
`𝒪_v ⊗[A] E` that are finitely generated as `𝒪_v`-modules. -/
theorem isMaximalOrder_iff_forall_maximal_baseChange (hΛ : IsOrder F Λ) :
    IsMaximalOrder F Λ ↔ ∀ v : HeightOneSpectrum A,
      Maximal (fun Γ : Subalgebra (v.adicCompletionIntegers F) (v.adicCompletionIntegers F ⊗[A] E) ↦
        (Subalgebra.toSubmodule Γ).FG) (Λ.baseChange (v.adicCompletionIntegers F)) := by
  have hfg {Γ : Subalgebra A E} (hΓ : IsOrder F Γ) (v : HeightOneSpectrum A) :
      (Subalgebra.toSubmodule (Γ.baseChange (v.adicCompletionIntegers F))).FG := by
    rw [Subalgebra.toSubmodule_baseChange]
    exact (isOrder_iff_isFullLattice.1 hΓ).fg.baseChange _
  refine ⟨fun h v ↦ ⟨hfg hΛ v, fun Γ hΓ hle ↦ ?_⟩, fun h ↦ ⟨hΛ, fun Γ hΓ hle ↦ ?_⟩⟩
  · -- `Γ` is the completion of the global order glued from `Γ` and `Λ`, which lies in `Λ`
    rw [← baseChange_glueAt_self hΛ.span_eq_top hle]
    exact Subalgebra.baseChange_mono _ (h.2 (isOrder_glueAt hΛ hle hΓ) (le_glueAt hle))
  · by_cases hA : IsField A
    · -- over a field every spanning submodule is everything
      have hs := (IsFractionRing.surjective_iff_isField (R := A) (K := F)).2 hA
      have ht := restrictScalars_span A F hs (Λ : Set E)
      rw [hΛ.span_eq_top, restrictScalars_top, ← Subalgebra.coe_toSubmodule, span_eq] at ht
      exact fun x _ ↦ (Subalgebra.mem_toSubmodule Λ).1 (ht ▸ mem_top)
    rw [← Subalgebra.toSubmodule.le_iff_le, le_iff_forall_baseChange_adicCompletionIntegers_le F hA]
    intro v
    rw [← Subalgebra.toSubmodule_baseChange, ← Subalgebra.toSubmodule_baseChange,
      Subalgebra.toSubmodule.le_iff_le]
    exact (h v).2 (hfg hΓ v) (Subalgebra.baseChange_mono _ hle)

end TauCeti.IntegralOrder
