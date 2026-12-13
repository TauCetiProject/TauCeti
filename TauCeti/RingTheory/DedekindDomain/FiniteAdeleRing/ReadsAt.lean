/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Decomposition
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.MulIndicator

/-!
# Ring maps reading a set of places, and the character they induce

Let `𝔸_f` be the finite adeles of a Dedekind domain, `Ô` its integral finite adeles, and `e_A`
the indicator of a set `A` of finite places. Let `O` be a subring of a topological ring `F`, such
as the integers of a finite product of non-archimedean local fields. A ring homomorphism
`π : 𝔸_f → F` **reads `A`** (`TauCeti.ReadsAt`) if `π x ∈ O` exactly when `e_A x ∈ Ô`, and `π` is
continuous with a continuous additive section `σ` such that `σ (π x) = e_A x`. The model case is
the projection onto the completions at a finite set `A`, with extension by zero as section.

Let `ψ₀` be a character of `𝔸_f` for which `Ô` is self-dual, such as the character
`TauCeti.WeilData.selfDualAddChar` of a CM field. The character `ψ_F = ψ₀ ∘ σ` of `F`
(`TauCeti.ReadsAt.addChar`) satisfies `ψ_F (π z) = ψ₀ (e_A z)` and has conductor `O`:
`ψ_F (t s) = 1` for all `s ∈ O` exactly when `t ∈ O`.

## Main definitions

* `TauCeti.ReadsAt O A π`: `π` reads the components at `A`.
* `TauCeti.ReadsAt.lift`: the additive section `σ` with `σ (π x) = e_A x`.
* `TauCeti.ReadsAt.addChar`: the character `ψ_F = ψ₀ ∘ σ` of `F`.
* `IsDedekindDomain.FiniteAdeleRing.extendByZero`: extension by zero from the finite adeles away
  from a finite set `S`, the section of `restrictAway` used by `TauCeti.readsAt_restrictAway`.

## Main results

* `TauCeti.ReadsAt.addChar_apply_map`: `ψ_F (π z) = ψ₀ (e_A z)`.
* `TauCeti.ReadsAt.forall_addChar_mul_eq_one_iff`: if `Ô` is self-dual for `ψ₀`, then `ψ_F` has
  conductor `O`.
* `TauCeti.readsAt_restrictAway`: forgetting the places of a finite set `S` reads `Sᶜ`; the away
  character `TauCeti.GlobalNumberFields.shiftedFiniteAdeleAddCharAway` is its `addChar`.

## Attribution

`TauCeti.ReadsAt` is adapted from `New.Exchange.ReadsAt` in
`src/Lib/ClassField/HeckeCharacter/SplitTameCharacters.lean`, and `TauCeti.ReadsAt.lift`,
`TauCeti.ReadsAt.addChar` and their lemmas from `New.Exchange.ReadsAt.lift`,
`New.Exchange.ReadsAt.ψ` and their lemmas in `src/Lib/Weil/MixedModel/Slices.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic,
PBC). Here the Dedekind domain, the subring `O` and the self-dual character `ψ₀` are arbitrary, and
`A` need not be disjoint from its conjugate.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing

namespace TauCeti

variable {R K F : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Ring F] [TopologicalSpace F]

/-- A ring homomorphism `π : 𝔸_f → F` **reads the components at** a set `A` of finite places:
`π x ∈ O` exactly when `e_A x` is integral, and `π` is continuous with a continuous additive
section `σ` such that `σ (π x) = e_A x`, where `e_A` is the indicator of `A`. -/
structure ReadsAt (O : Subring F) (A : Set (HeightOneSpectrum R))
    (π : FiniteAdeleRing R K →+* F) : Prop where
  /-- `π x ∈ O` exactly when `e_A x` is integral. -/
  mem_iff (x : FiniteAdeleRing R K) : π x ∈ O ↔ indicatorOne A * x ∈ integralAdeles R K
  /-- `π` is continuous. -/
  continuous : Continuous π
  /-- `π` has a continuous additive section `σ` with `σ (π x) = e_A x`. -/
  exists_section : ∃ σ : F →+ FiniteAdeleRing R K,
    Continuous σ ∧ (∀ y, π (σ y) = y) ∧ ∀ x, σ (π x) = indicatorOne A * x

namespace ReadsAt

variable {O : Subring F} {A : Set (HeightOneSpectrum R)} {π : FiniteAdeleRing R K →+* F}
  (h : ReadsAt O A π) {M : Type*} [Monoid M] (ψ₀ : AddChar (FiniteAdeleRing R K) M)

/-- The additive section `σ` of `π` with `σ (π x) = e_A x`. It is unique, since `π` is
surjective. -/
noncomputable def lift : F →+ FiniteAdeleRing R K := h.exists_section.choose

theorem continuous_lift : Continuous h.lift := h.exists_section.choose_spec.1

@[simp]
theorem apply_lift (y : F) : π (h.lift y) = y := h.exists_section.choose_spec.2.1 y

@[simp]
theorem lift_apply_map (x : FiniteAdeleRing R K) : h.lift (π x) = indicatorOne A * x :=
  h.exists_section.choose_spec.2.2 x

include h in
/-- A map reading a set of places is surjective, since it has a section. -/
theorem surjective : Function.Surjective π := fun y ↦ ⟨h.lift y, h.apply_lift y⟩

/-- The section `σ` of `π` with `σ (π x) = e_A x` is unique. -/
theorem eq_lift (σ : F →+ FiniteAdeleRing R K) (hσ : ∀ x, σ (π x) = indicatorOne A * x) :
    σ = h.lift :=
  AddMonoidHom.ext fun y ↦ by obtain ⟨x, rfl⟩ := h.surjective y; rw [hσ, lift_apply_map]

/-- The character `ψ_F = ψ₀ ∘ σ` of `F`, where `σ = h.lift` is the section of `π`. -/
noncomputable def addChar : AddChar F M := ψ₀.compAddMonoidHom h.lift

/-- The defining formula `ψ_F y = ψ₀ (σ y)`. -/
@[simp] theorem addChar_apply (y : F) : h.addChar ψ₀ y = ψ₀ (h.lift y) := (rfl)

/-- `ψ_F = ψ₀ ∘ σ` for any additive section `σ` with `σ (π x) = e_A x`. -/
theorem compAddMonoidHom_eq_addChar (σ : F →+ FiniteAdeleRing R K)
    (hσ : ∀ x, σ (π x) = indicatorOne A * x) : ψ₀.compAddMonoidHom σ = h.addChar ψ₀ := by
  rw [h.eq_lift σ hσ, addChar]

/-- `ψ_F (π z) = ψ₀ (e_A z)`. -/
theorem addChar_apply_map (z : FiniteAdeleRing R K) :
    h.addChar ψ₀ (π z) = ψ₀ (indicatorOne A * z) := by
  rw [addChar_apply, lift_apply_map]

/-- `ψ_F` is continuous if `ψ₀` is. -/
theorem continuous_addChar [TopologicalSpace M] (hψ₀ : Continuous ψ₀) :
    Continuous (h.addChar ψ₀) :=
  hψ₀.comp h.continuous_lift

/-- **`ψ_F` has conductor `O`**: if `Ô` is self-dual for `ψ₀`, then `ψ_F (t s) = 1` for every
`s ∈ O` exactly when `t ∈ O`. -/
theorem forall_addChar_mul_eq_one_iff
    (hψ₀ : ∀ z, (∀ u ∈ integralAdeles R K, ψ₀ (z * u) = 1) ↔ z ∈ integralAdeles R K) (t : F) :
    (∀ s ∈ O, h.addChar ψ₀ (t * s) = 1) ↔ t ∈ O := by
  obtain ⟨x, rfl⟩ := h.surjective t
  rw [h.mem_iff, ← hψ₀]
  refine ⟨fun h_triv u hu ↦ ?_, fun h_triv s hs ↦ ?_⟩
  · have hu_mem : π u ∈ O :=
      (h.mem_iff u).2 (mul_mem (indicatorOne_mem_integralAdeles A) hu)
    simpa [← map_mul, h.addChar_apply_map, mul_assoc] using h_triv (π u) hu_mem
  · obtain ⟨u, rfl⟩ := h.surjective s
    rw [← map_mul, h.addChar_apply_map, ← (isIdempotentElem_indicatorOne A).eq,
      mul_mul_mul_comm]
    exact h_triv _ ((h.mem_iff u).1 hs)

end ReadsAt

end TauCeti

namespace IsDedekindDomain.FiniteAdeleRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {S : Set (HeightOneSpectrum R)} (hS : S.Finite)

/-- Extending by zero the restriction away from a finite set `S` multiplies by `e_{Sᶜ}`. -/
@[simp]
theorem awayEquiv_symm_zero_restrictAway (x : FiniteAdeleRing R K) :
    (awayEquiv R K hS).symm (0, restrictAway K S x) = indicatorOne Sᶜ * x :=
  ext K fun v ↦ by by_cases hv : v ∈ S <;> simp [hv]

/-- Extension by zero `𝔸_f^S → 𝔸_f`, `y ↦ (awayEquiv R K hS).symm (0, y)`, as an additive map. -/
noncomputable def extendByZero : Away R K S →+ FiniteAdeleRing R K :=
  AddMonoidHom.mk' (fun y ↦ (awayEquiv R K hS).symm (0, y)) fun y z ↦ by
    rw [← map_add, Prod.mk_add_mk, add_zero]

/-- `extendByZero hS` is the map `y ↦ (awayEquiv R K hS).symm (0, y)`. -/
theorem coe_extendByZero :
    ⇑(extendByZero (K := K) hS) = fun y ↦ (awayEquiv R K hS).symm (0, y) := by
  rw [extendByZero, AddMonoidHom.mk'_apply]

/-- The defining formula `extendByZero hS y = (awayEquiv R K hS).symm (0, y)`. -/
@[simp]
theorem extendByZero_apply (y : Away R K S) :
    extendByZero hS y = (awayEquiv R K hS).symm (0, y) := by
  rw [coe_extendByZero]

/-- Extension by zero is continuous. -/
@[fun_prop]
theorem continuous_extendByZero : Continuous (extendByZero (K := K) hS) := by
  rw [coe_extendByZero]
  fun_prop

/-- Extension by zero is a section of `restrictAway`. -/
theorem restrictAway_extendByZero (y : Away R K S) : restrictAway K S (extendByZero hS y) = y := by
  rw [extendByZero_apply, ← awayEquiv_apply_snd R K hS, ContinuousAlgEquiv.apply_symm_apply]

/-- Extending by zero the restriction away from `S` multiplies by `e_{Sᶜ}`. -/
theorem extendByZero_restrictAway (x : FiniteAdeleRing R K) :
    extendByZero hS (restrictAway K S x) = indicatorOne Sᶜ * x := by
  rw [extendByZero_apply, awayEquiv_symm_zero_restrictAway]

end IsDedekindDomain.FiniteAdeleRing

namespace TauCeti

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {S : Set (HeightOneSpectrum R)} (hS : S.Finite)

include hS in
/-- Forgetting the places of a finite set `S` reads the places outside `S`, with extension by zero
as section. -/
theorem readsAt_restrictAway : ReadsAt Away.integers Sᶜ
    (FiniteAdeleRing.restrictAway K S : FiniteAdeleRing R K →+* Away R K S) where
  mem_iff x := by
    rw [RingHom.coe_coe, ← awayEquiv_symm_zero_restrictAway hS x,
      awayEquiv_symm_zero_mem_integralAdeles_iff]
  continuous := (FiniteAdeleRing.restrictAway K S).continuous
  exists_section := ⟨extendByZero hS, continuous_extendByZero hS,
    fun y ↦ by rw [RingHom.coe_coe, restrictAway_extendByZero],
    fun x ↦ by rw [RingHom.coe_coe, extendByZero_restrictAway]⟩

end TauCeti
