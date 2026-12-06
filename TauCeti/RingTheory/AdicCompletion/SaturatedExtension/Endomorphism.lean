/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.SaturatedExtension

import Mathlib.RingTheory.Ideal.Operations

/-!
# Endomorphism extension algebra from `r`-saturated dense submodules

Let `S` be a commutative ring, `r : S`, `I : Ideal S`, and `i : A →ₗ[S] M` an `S`-linear map into
an `(r)`-adically complete, `r`-torsion-free `S`-module `M` such that the `r`-saturation of `i(A)`
is dense in `M` modulo `r`, and `(∃ x : M, i a = r ^ n • x) ↔ a ∈ (I ^ n • ⊤ : Submodule S A)`.
Then every `f : Module.End S A` preserves `r ^ n`-divisibility along `i` and extends uniquely to
`Module.End S M` and to a `Set.range l`-preserving endomorphism of any `r`-localization
`l : M →ₗ[S] Mᵣ`, giving `S`-algebra homomorphisms `TauCeti.extendEnd` and
`IsLocalizedModule.extendEnd`.

## Main definitions and results

* `TauCeti.exists_smul_eq_map_of_ideal_smul_iff`: `S`-linear endomorphisms preserve `s`-divisibility
  along `i` whenever `s`-divisibility is detected by `J • ⊤`.
* `TauCeti.existsUnique_end_comp_eq_of_ideal_pow_iff`, `TauCeti.extendEnd`,
  `TauCeti.extendEnd_comp_eq`, `TauCeti.extendEnd_apply`, `TauCeti.extendEnd_injective`: unique
  endomorphism extension algebra on `M`.
* `IsLocalizedModule.eq_zero_of_mapsTo_range_of_comp_eq_zero_of_natCast`: additive density
  vanishing on `Mᵣ →+ Cᵣ` for a natural-number localization scalar `n : ℕ`.
* `IsLocalizedModule.existsUnique_end_comp_eq_of_ideal_pow_iff`, `IsLocalizedModule.extendEnd`,
  `IsLocalizedModule.extendEnd_apply_localized`, `IsLocalizedModule.extendEnd_apply`,
  `IsLocalizedModule.extendEnd_mapsTo_range`, `IsLocalizedModule.extendEnd_injective`: unique
  `Set.range l`-preserving extension algebra on `Mᵣ`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicHodge/Kisin/Bicommutant.lean` (`p_pow_dvd_map_of_dvd`, `exists_extendToAmax`,
`exists_extendToBPlus`, `extendToBPlus`, `eq_zero_of_map_ainfToBPlus_eq_zero`).
-/

public section

open Submodule

namespace TauCeti

/-- If `s`-divisibility along `i : A →ₗ[S] M` is characterized by membership in `J • ⊤` for an
ideal `J : Ideal S`, then every `S`-linear endomorphism `f` of `A` preserves `s`-divisibility. -/
theorem exists_smul_eq_map_of_ideal_smul_iff {S A M : Type*} [CommSemiring S] [AddCommMonoid A]
    [Module S A] [AddCommMonoid M] [Module S M] {s : S} {J : Ideal S} {i : A →ₗ[S] M}
    (hJ : ∀ a : A, (∃ x : M, i a = s • x) ↔ a ∈ (J • ⊤ : Submodule S A))
    (f : Module.End S A) {a : A} {x : M} (ha : i a = s • x) :
    ∃ z : M, i (f a) = s • z := by
  have hmem : f a ∈ Submodule.map f (J • (⊤ : Submodule S A)) :=
    Submodule.mem_map_of_mem ((hJ a).mp ⟨x, ha⟩)
  rw [Submodule.map_smul''] at hmem
  exact (hJ (f a)).mpr (Submodule.smul_mono le_rfl le_top hmem)

section ExtendEnd

variable {S A M : Type*} [CommRing S] [AddCommGroup A] [Module S A] [AddCommGroup M] [Module S M]
  {r : S} {I : Ideal S} [IsAdicComplete (Ideal.span {r}) M] (hr : IsSMulRegular M r)
  {i : A →ₗ[S] M} (hdense : ∀ y : M, ∃ (d : ℕ) (a : A) (w : M), i a = r ^ d • (y - r • w))
  (hpow : ∀ (n : ℕ) (a : A), (∃ x : M, i a = r ^ n • x) ↔ a ∈ (I ^ n • ⊤ : Submodule S A))

include hr hdense hpow in
/-- Every `S`-linear endomorphism `f` of `A` extends uniquely along `i` to `Module.End S M`. -/
theorem existsUnique_end_comp_eq_of_ideal_pow_iff (f : Module.End S A) :
    ∃! G : Module.End S M, G ∘ₗ i = i ∘ₗ f :=
  existsUnique_linearMap_comp_eq_of_saturated_dense hr hdense
    fun n _ _ ha ↦ exists_smul_eq_map_of_ideal_smul_iff (hpow n) f ha

/-- The unique `S`-algebra homomorphism `Module.End S A →ₐ[S] Module.End S M` extending each
`S`-linear endomorphism of `A` along `i`. -/
noncomputable def extendEnd : Module.End S A →ₐ[S] Module.End S M :=
  let ext := fun f ↦ (existsUnique_end_comp_eq_of_ideal_pow_iff hr hdense hpow f).choose
  have hext (f : Module.End S A) (a : A) : ext f (i a) = i (f a) := LinearMap.congr_fun
    (existsUnique_end_comp_eq_of_ideal_pow_iff hr hdense hpow f).choose_spec.left a
  { toFun := ext
    map_one' := ext_of_comp_eq_of_saturated_dense hr hdense (by ext a; simp [hext])
    map_mul' f g := ext_of_comp_eq_of_saturated_dense hr hdense (by
      ext a; simp [mul_apply_eq_comp, hext])
    map_zero' := ext_of_comp_eq_of_saturated_dense hr hdense (by ext a; simp [hext])
    map_add' f g := ext_of_comp_eq_of_saturated_dense hr hdense (by ext a; simp [hext])
    commutes' s := ext_of_comp_eq_of_saturated_dense hr hdense (by
      ext a; simp [hext, Module.algebraMap_end_apply]) }

/-- `TauCeti.extendEnd` satisfies `extendEnd ... f ∘ₗ i = i ∘ₗ f`. -/
theorem extendEnd_comp_eq (f : Module.End S A) : extendEnd hr hdense hpow f ∘ₗ i = i ∘ₗ f :=
  (existsUnique_end_comp_eq_of_ideal_pow_iff hr hdense hpow f).choose_spec.left

/-- `TauCeti.extendEnd` agrees with `f` on `i(A)`. -/
@[simp]
theorem extendEnd_apply (f : Module.End S A) (a : A) :
    extendEnd hr hdense hpow f (i a) = i (f a) :=
  LinearMap.congr_fun (extendEnd_comp_eq hr hdense hpow f) a

/-- If `i` is injective, then `TauCeti.extendEnd` is injective. -/
theorem extendEnd_injective (hi : Function.Injective i) :
    Function.Injective (extendEnd hr hdense hpow) := fun f₁ f₂ h ↦ LinearMap.ext fun a ↦ hi <| by
  rw [← extendEnd_apply hr hdense hpow f₁ a, h, extendEnd_apply hr hdense hpow f₂ a]

end ExtendEnd
end TauCeti

namespace IsLocalizedModule

variable {S A M Mᵣ : Type*} [CommRing S] [AddCommGroup A] [Module S A]
  [AddCommGroup M] [Module S M] [AddCommGroup Mᵣ] [Module S Mᵣ]

/-- Additive density vanishing for a natural-number localization scalar `n : ℕ`: every additive map
`H : Mᵣ →+ Cᵣ` preserving `Set.range lM → Set.range lC` and vanishing on `lM ∘ i` is zero. -/
theorem eq_zero_of_mapsTo_range_of_comp_eq_zero_of_natCast {C Cᵣ : Type*} [AddCommGroup C]
    [Module S C] [AddCommGroup Cᵣ] [Module S Cᵣ] {n : ℕ} (lM : M →ₗ[S] Mᵣ) (lC : C →ₗ[S] Cᵣ)
    [IsLocalizedModule (.powers (n : S)) lM] [IsLocalizedModule (.powers (n : S)) lC]
    [IsHausdorff (Ideal.span {(n : S)}) C] (hn : IsSMulRegular C (n : S)) {i : A →ₗ[S] M}
    (hdense : ∀ y : M, ∃ (d : ℕ) (a : A) (w : M), i a = (n : S) ^ d • (y - (n : S) • w))
    {H : Mᵣ →+ Cᵣ} (hmaps : Set.MapsTo H (Set.range lM) (Set.range lC))
    (hHi : ∀ a : A, H (lM (i a)) = 0) : H = 0 :=
  eq_zero_of_mapsTo_range_of_comp_eq_zero_of_saturated_dense lM lC hn hdense
    (fun x ↦ by rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]) hmaps hHi

section ExtendEnd

variable {r : S} {I : Ideal S} (l : M →ₗ[S] Mᵣ) [IsLocalizedModule (.powers r) l]
  [IsAdicComplete (Ideal.span {r}) M] (hr : IsSMulRegular M r) {i : A →ₗ[S] M}
  (hdense : ∀ y : M, ∃ (d : ℕ) (a : A) (w : M), i a = r ^ d • (y - r • w))
  (hpow : ∀ (n : ℕ) (a : A), (∃ x : M, i a = r ^ n • x) ↔ a ∈ (I ^ n • ⊤ : Submodule S A))

include hr hdense hpow in
/-- Every `S`-linear endomorphism `f` of `A` extends uniquely to a `Set.range l`-preserving
endomorphism `G : Module.End S Mᵣ` with `G ∘ₗ l ∘ₗ i = l ∘ₗ i ∘ₗ f`. -/
theorem existsUnique_end_comp_eq_of_ideal_pow_iff (f : Module.End S A) :
    ∃! G : Module.End S Mᵣ,
      G ∘ₗ l ∘ₗ i = l ∘ₗ i ∘ₗ f ∧ Set.MapsTo G (Set.range l) (Set.range l) :=
  existsUnique_linearMap_comp_eq_of_saturated_dense l l hr hdense
    fun n _ _ ha ↦ TauCeti.exists_smul_eq_map_of_ideal_smul_iff (hpow n) f ha

/-- The unique `S`-algebra homomorphism `Module.End S A →ₐ[S] Module.End S Mᵣ` extending each
`S`-linear endomorphism of `A` to a `Set.range l`-preserving endomorphism of `Mᵣ`. -/
noncomputable def extendEnd : Module.End S A →ₐ[S] Module.End S Mᵣ :=
  let ext (f : Module.End S A) : Module.End S Mᵣ :=
    map (.powers r) l l (TauCeti.extendEnd hr hdense hpow f)
  have hmaps (f : Module.End S A) : Set.MapsTo (ext f) (Set.range l) (Set.range l) :=
    fun _ ⟨x, hx⟩ ↦ ⟨TauCeti.extendEnd hr hdense hpow f x, by rw [← hx, map_apply]⟩
  have hcomp (f : Module.End S A) (a : A) : ext f (l (i a)) = l (i (f a)) := by
    simp [ext, map_apply]
  { toFun := ext
    map_one' := ext_of_comp_eq_of_saturated_dense l l hr hdense (hmaps 1) (Set.mapsTo_id _)
      (by ext a; simp [hcomp])
    map_mul' f g := ext_of_comp_eq_of_saturated_dense l l hr hdense (hmaps (f * g))
      ((hmaps f).comp (hmaps g)) (by ext a; simp [mul_apply_eq_comp, hcomp])
    map_zero' := ext_of_comp_eq_of_saturated_dense l l hr hdense (hmaps 0)
      (fun _ _ ↦ ⟨0, map_zero l⟩) (by ext a; simp [hcomp])
    map_add' f g := ext_of_comp_eq_of_saturated_dense l l hr hdense (hmaps (f + g))
      (fun _ hx ↦ by
        obtain ⟨x₁, hx₁⟩ := hmaps f hx; obtain ⟨x₂, hx₂⟩ := hmaps g hx
        exact ⟨x₁ + x₂, by simp [map_add, hx₁, hx₂]⟩)
      (by ext a; simp [hcomp])
    commutes' s := ext_of_comp_eq_of_saturated_dense l l hr hdense
      (hmaps (algebraMap S (Module.End S A) s))
      (fun _ ⟨x, hx⟩ ↦ ⟨s • x, by rw [← hx, map_smul, Module.algebraMap_end_apply]⟩)
      (by ext a; simp [hcomp, Module.algebraMap_end_apply]) }

/-- On `Set.range l`, `IsLocalizedModule.extendEnd` agrees with `TauCeti.extendEnd`. -/
theorem extendEnd_apply_localized (f : Module.End S A) (x : M) :
    extendEnd l hr hdense hpow f (l x) = l (TauCeti.extendEnd hr hdense hpow f x) :=
  map_apply (.powers r) l l (TauCeti.extendEnd hr hdense hpow f) x

/-- `IsLocalizedModule.extendEnd` agrees with `f` on `l(i(A))`. -/
@[simp]
theorem extendEnd_apply (f : Module.End S A) (a : A) :
    extendEnd l hr hdense hpow f (l (i a)) = l (i (f a)) := by
  rw [extendEnd_apply_localized, TauCeti.extendEnd_apply]

/-- `IsLocalizedModule.extendEnd` maps `Set.range l` into itself. -/
theorem extendEnd_mapsTo_range (f : Module.End S A) :
    Set.MapsTo (extendEnd l hr hdense hpow f) (Set.range l) (Set.range l) :=
  fun _ ⟨x, hx⟩ ↦ ⟨TauCeti.extendEnd hr hdense hpow f x, by rw [← hx, extendEnd_apply_localized]⟩

/-- If `i` is injective, then `IsLocalizedModule.extendEnd` is injective. -/
theorem extendEnd_injective (hi : Function.Injective i) :
    Function.Injective (extendEnd l hr hdense hpow) := fun f₁ f₂ h ↦ by
  have hl_inj : Function.Injective l :=
    (injective_iff_isRegular (.powers r) l).mpr fun s x y hxy ↦ by
      obtain ⟨d, hd⟩ := (Submonoid.mem_powers_iff (s : S) r).mp s.property
      simp only [Submonoid.smul_def, ← hd] at hxy
      exact hr.pow d hxy
  exact LinearMap.ext fun a ↦ hi (hl_inj <| by
    rw [← extendEnd_apply l hr hdense hpow f₁ a, h, extendEnd_apply l hr hdense hpow f₂ a])

end ExtendEnd
end IsLocalizedModule
