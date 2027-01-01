/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Gluing
public import TauCeti.RingTheory.IntegralOrder.Maximal
public import TauCeti.RingTheory.TensorProduct.Maps
import TauCeti.Algebra.Module.Lattice

/-!
# Completions of orders and of the integral closure

Let `A` be a Dedekind domain with fraction field `F`, and for a height-one prime `v` of `A` let
`𝒪_v` be the ring of integers of the completion `F_v`. The completion of an `A`-order `Λ` in an
`F`-algebra `E` is `Λ_v = 𝒪_v Λ` in `E_v = 𝒪_v ⊗[A] E`, which is canonically `F_v ⊗[F] E`.

Maximality is a local property: `Λ` is a maximal order if and only if, for every `v`, no
`𝒪_v`-subalgebra of `E_v` that is finitely generated as an `𝒪_v`-module properly contains `Λ_v`.
Read in an `F_v`-algebra isomorphic to `E_v`, this says that the completion of `Λ` is a maximal
`𝒪_v`-order. Finite generation as an algebra would not be enough: for the maximal order `ℤ` of `ℚ`,
the finitely generated `ℤ_p`-algebra `ℚ_p = ℤ_p[1/p]` properly contains the completion `ℤ_p`.

If `E` is commutative and admits an `A`-order, the image of the integral closure in the completed
algebra generates the local integral closure over the completed integers. This identifies the
reference lattice for testing local maximality, including at split primes.

Both results rest on the approximation theorem
`TauCeti.exists_sub_tmul_mem_baseChange_and_forall_ne`, which reduces a comparison at one place to a
global element lying in the given order everywhere else. An `𝒪_v`-subalgebra `Γ ⊇ Λ_v` that is
finitely generated as an `𝒪_v`-module is the completion of the global order of the elements lying in
`Γ` at `v` and in `Λ_w` at `w ≠ v`. For the integral closure, the local monic relation bounds the
powers of the global element needed at the remaining place, and adding just these powers to the
order bounds all powers globally.

## Main results

* `TauCeti.IntegralOrder.isMaximalOrder_iff_forall_maximal_baseChange`: an order is maximal exactly
  when all its completions are maximal among the `𝒪_v`-subalgebras that are finitely generated as
  `𝒪_v`-modules.
* `TauCeti.IntegralOrder.IsOrder.map_baseChange`: the completion of an order, read in an
  `F_v`-algebra isomorphic to `E_v`, is an `𝒪_v`-order, and
  `TauCeti.IntegralOrder.maximal_baseChange_iff_isMaximalOrder_map`: the local condition of the
  previous result says that it is a maximal `𝒪_v`-order.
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
/-- The subalgebra of `E` of the elements lying in `Γ` at the place `v` and in the completion of `Λ`
at every other place. -/
private noncomputable def glueAt (Λ : Subalgebra A E) (v : HeightOneSpectrum A)
    (Γ : Subalgebra (v.adicCompletionIntegers F) (v.adicCompletionIntegers F ⊗[A] E)) :
    Subalgebra A E :=
  (Γ.restrictScalars A).comap Algebra.TensorProduct.includeRight ⊓
    ⨅ (w : HeightOneSpectrum A) (_ : w ≠ v),
      ((Λ.baseChange (w.adicCompletionIntegers F)).restrictScalars A).comap
        Algebra.TensorProduct.includeRight

private theorem mem_glueAt {v : HeightOneSpectrum A}
    {Γ : Subalgebra (v.adicCompletionIntegers F) (v.adicCompletionIntegers F ⊗[A] E)} {x : E} :
    x ∈ glueAt F Λ v Γ ↔ (1 : v.adicCompletionIntegers F) ⊗ₜ[A] x ∈ Γ ∧
      ∀ w : HeightOneSpectrum A, w ≠ v →
        (1 : w.adicCompletionIntegers F) ⊗ₜ[A] x ∈ Λ.baseChange (w.adicCompletionIntegers F) := by
  simp [glueAt, Algebra.mem_inf, Algebra.mem_iInf]

variable [Algebra F E] [IsScalarTower A F E]

/-- Gluing an `𝒪_v`-subalgebra that contains the completion of an order and is finitely generated as
an `𝒪_v`-module gives an order. -/
private theorem isOrder_glueAt (hΛ : IsOrder F Λ) {v : HeightOneSpectrum A}
    {Γ : Subalgebra (v.adicCompletionIntegers F) (v.adicCompletionIntegers F ⊗[A] E)}
    (hle : Λ.baseChange (v.adicCompletionIntegers F) ≤ Γ) (hΓ : (Subalgebra.toSubmodule Γ).FG) :
    Λ ≤ glueAt F Λ v Γ ∧ IsOrder F (glueAt F Λ v Γ) := by
  classical
  have hΛle : Λ ≤ glueAt F Λ v Γ := fun x hx ↦ mem_glueAt.2
    ⟨hle (Subalgebra.tmul_mem_baseChange hx 1), fun _ _ ↦ Subalgebra.tmul_mem_baseChange hx 1⟩
  have hA : ¬IsField A := _root_.Ring.not_isField_of_ne_of_ne v.ne_bot v.isPrime.ne_top
  -- some nonzero `a ∈ A` satisfies `a Γ ⊆ Λ_v`
  obtain ⟨a, ha, haΓ⟩ : ∃ a : A, a ≠ 0 ∧ ∀ y ∈ Γ,
      a • y ∈ Λ.baseChange (v.adicCompletionIntegers F) := by
    obtain ⟨s, hs⟩ := hΓ
    choose c hc0 hc using fun y ↦
      (Subalgebra.toSubmodule Λ).exists_ne_zero_smul_mem_baseChange
        (T := v.adicCompletionIntegers F) F hΛ.span_eq_top y
    refine ⟨∏ y ∈ s, c y, Finset.prod_ne_zero_iff.2 fun y _ ↦ hc0 y, fun y hy ↦ ?_⟩
    rw [← Subalgebra.mem_toSubmodule, ← hs] at hy
    induction hy using span_induction with
    | mem y hy =>
      rw [← Finset.prod_erase_mul s c hy, mul_smul]
      exact (Λ.baseChange _).toSubmodule.smul_of_tower_mem _ (hc y)
    | zero => simp
    | add y z _ _ hy hz => simpa using add_mem hy hz
    | smul t y _ hy =>
      rw [smul_comm]
      exact (Λ.baseChange _).smul_mem hy t
  -- so `a` maps the glued algebra into `Λ`, which is a finitely generated lattice
  have hinj : Function.Injective (LinearMap.lsmul A E a) := fun x y hxy ↦ by
    rw [LinearMap.lsmul_apply, LinearMap.lsmul_apply, ← algebraMap_smul F a x,
      ← algebraMap_smul F a y] at hxy
    exact smul_right_injective E ((map_ne_zero_iff _ (IsFractionRing.injective A F)).2 ha) hxy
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
  exact ⟨hΛle, hΛ.of_le hΛle⟩

end Glue

variable [Algebra F E] [IsScalarTower A F E]

/-- The completion of an order is finitely generated as an `𝒪_v`-module. -/
private theorem fg_toSubmodule_baseChange (hΛ : IsOrder F Λ) (v : HeightOneSpectrum A) :
    (Subalgebra.toSubmodule (Λ.baseChange (v.adicCompletionIntegers F))).FG := by
  obtain ⟨s, hs⟩ := (isOrder_iff_isFullLattice.1 hΛ).fg
  rw [Subalgebra.toSubmodule_baseChange, ← hs, baseChange_span]
  exact fg_span (s.finite_toSet.image _)

/-- **Maximality is a local property.** An `A`-order `Λ` in `E` is maximal if and only if, at every
height-one prime `v` of `A`, its completion is maximal among the `𝒪_v`-subalgebras of
`𝒪_v ⊗[A] E` that are finitely generated as `𝒪_v`-modules. -/
theorem isMaximalOrder_iff_forall_maximal_baseChange (hΛ : IsOrder F Λ) :
    IsMaximalOrder F Λ ↔ ∀ v : HeightOneSpectrum A,
      Maximal (fun Γ : Subalgebra (v.adicCompletionIntegers F) (v.adicCompletionIntegers F ⊗[A] E) ↦
        (Subalgebra.toSubmodule Γ).FG) (Λ.baseChange (v.adicCompletionIntegers F)) := by
  refine ⟨fun h v ↦ ⟨fg_toSubmodule_baseChange hΛ v, fun Γ hΓ hle y hy ↦ ?_⟩,
    fun h ↦ ⟨hΛ, fun Γ hΓ hle ↦ ?_⟩⟩
  · -- approximate `y ∈ Γ` by an element `x` of the global order glued from `Γ` and `Λ`
    obtain ⟨hΛle, hord⟩ := isOrder_glueAt hΛ hle hΓ
    obtain ⟨x, hxv, hxw⟩ := exists_sub_tmul_mem_baseChange_and_forall_ne
      (N := Subalgebra.toSubmodule Λ) hΛ.span_eq_top v y
    simp only [← Subalgebra.toSubmodule_baseChange, Subalgebra.mem_toSubmodule] at hxv hxw
    have hx : x ∈ Λ := h.2 hord hΛle <| mem_glueAt.2
      ⟨by simpa using sub_mem hy (hle hxv), hxw⟩
    simpa using add_mem hxv (Subalgebra.tmul_mem_baseChange hx 1)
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
    exact (h v).2 (fg_toSubmodule_baseChange hΓ v) (Subalgebra.baseChange_mono _ hle)

section Transport

variable {v : HeightOneSpectrum A} {E' : Type*} [Ring E'] [Algebra (v.adicCompletion F) E']
  [Algebra (v.adicCompletionIntegers F) E']
  [IsScalarTower (v.adicCompletionIntegers F) (v.adicCompletion F) E']

/-- **The completion of an order is an order.** If the `F_v`-algebra `E'` is the completion
`𝒪_v ⊗[A] E`, the completion of an `A`-order of `E` is an `𝒪_v`-order of `E'`. -/
theorem IsOrder.map_baseChange (hΛ : IsOrder F Λ)
    (e : v.adicCompletionIntegers F ⊗[A] E ≃ₐ[v.adicCompletionIntegers F] E') :
    IsOrder (v.adicCompletion F) ((Λ.baseChange (v.adicCompletionIntegers F)).map
      (e : v.adicCompletionIntegers F ⊗[A] E →ₐ[v.adicCompletionIntegers F] E')) := by
  refine isOrder_iff.2 ⟨(Module.Finite.iff_fg (N := Subalgebra.toSubmodule
    ((Λ.baseChange _).map (e : _ →ₐ[v.adicCompletionIntegers F] E')))).2 ?_,
    eq_top_iff.2 fun y _ ↦ ?_⟩
  · rw [Subalgebra.map_toSubmodule]
    exact (fg_toSubmodule_baseChange hΛ v).map _
  · obtain ⟨z, rfl⟩ := e.surjective y
    obtain ⟨a, ha, haz⟩ := (Subalgebra.toSubmodule Λ).exists_ne_zero_smul_mem_baseChange F
      hΛ.span_eq_top z
    have ha' : algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)
        (algebraMap A _ a) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 <|
        (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A _)).2 ha
    refine (smul_mem_iff _ ha').1 (subset_span ?_)
    rw [algebraMap_smul, ← map_smul, algebraMap_smul]
    exact Subalgebra.mem_map.2 ⟨_, haz, rfl⟩

/-- The completion of an order is maximal among the `𝒪_v`-subalgebras of `𝒪_v ⊗[A] E` that are
finitely generated as `𝒪_v`-modules exactly when, read in an `F_v`-algebra `E'` isomorphic to
`𝒪_v ⊗[A] E`, it is a maximal `𝒪_v`-order. -/
theorem maximal_baseChange_iff_isMaximalOrder_map (hΛ : IsOrder F Λ)
    (e : v.adicCompletionIntegers F ⊗[A] E ≃ₐ[v.adicCompletionIntegers F] E') :
    Maximal (fun Γ : Subalgebra (v.adicCompletionIntegers F) (v.adicCompletionIntegers F ⊗[A] E) ↦
        (Subalgebra.toSubmodule Γ).FG) (Λ.baseChange (v.adicCompletionIntegers F)) ↔
      IsMaximalOrder (v.adicCompletion F) ((Λ.baseChange (v.adicCompletionIntegers F)).map
        (e : v.adicCompletionIntegers F ⊗[A] E →ₐ[v.adicCompletionIntegers F] E')) := by
  refine ⟨fun h ↦ ⟨hΛ.map_baseChange e, fun Γ hΓ hle y hy ↦ ?_⟩,
    fun h ↦ ⟨fg_toSubmodule_baseChange hΛ v, fun Γ hΓ hle x hx ↦ ?_⟩⟩
  · -- the preimage of `Γ` is finitely generated as an `𝒪_v`-module
    have hcomap : Γ.comap (e : v.adicCompletionIntegers F ⊗[A] E →ₐ[_] E') ≤
        Λ.baseChange (v.adicCompletionIntegers F) := by
      refine h.2 ?_ (Subalgebra.map_le.1 hle)
      convert (isOrder_iff_isFullLattice.1 hΓ).fg.map e.symm.toLinearMap using 1
      ext x
      exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
    exact Subalgebra.mem_map.2 ⟨e.symm y, hcomap (by simpa using hy), by simp⟩
  · -- the image of `Γ` is an order, since it contains the completion of `Λ`
    have hle' := Subalgebra.map_mono
      (f := (e : v.adicCompletionIntegers F ⊗[A] E →ₐ[v.adicCompletionIntegers F] E')) hle
    have : Module.Finite (v.adicCompletionIntegers F)
        (Γ.map (e : v.adicCompletionIntegers F ⊗[A] E →ₐ[v.adicCompletionIntegers F] E')) :=
      (Module.Finite.iff_fg (N := Subalgebra.toSubmodule
        (Γ.map (e : _ →ₐ[v.adicCompletionIntegers F] E')))).2 <| by
          rw [Subalgebra.map_toSubmodule]
          exact hΓ.map _
    obtain ⟨y, hy, hyx⟩ := h.2 ((hΛ.map_baseChange e).of_le hle') hle'
      (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩)
    exact e.injective hyx ▸ hy

end Transport

end TauCeti.IntegralOrder
