/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CyclicCohomology.Normalized.HKR.Antisymmetrization
public import TauCeti.RingTheory.CyclicCohomology.Normalized.Map
public import TauCeti.RingTheory.DeRham.Pullback
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Naturality of the HKR maps

For a homomorphism `f : A →ₐ[R] A'` of commutative `R`-algebras, the antisymmetrization map
`ε_n : ⋀[A]^n Ω[A⁄R] → HH_n(A/R)` and the HKR projection `π_n` are natural: the map induced by
`f` on normalized Hochschild homology sends `ε_n ω` to `ε_n (f^* ω)`, where `f^*` is the pullback
of differential forms, and `π_n` intertwines the map induced on chains with `f^*`.

## Main results

* `TauCeti.normalizedHochschildChains.map_antisymmetrizedChain`,
  `TauCeti.normalizedHochschildChains.homologyMap_antisymmetrizedClass`: naturality of the
  antisymmetrized chains and classes.
* `TauCeti.normalizedHochschildChains.homologyMap_hkrAntisymmetrization`: naturality of `ε_n`.
* `TauCeti.normalizedHochschildChains.hkrProjection_map`,
  `TauCeti.normalizedHochschildChains.hkrHomologyProjection_homologyMap`: naturality of `π_n`.
* `TauCeti.normalizedHochschildChains.hkrZeroEquiv_homologyMap`: naturality of `HH₀(A/R) ≃ A`.
-/

public section

open Function
open scoped KaehlerDifferential

noncomputable section

namespace TauCeti.normalizedHochschildChains

universe u v w

section Chains

variable {R : Type u} {A : Type v} {A' : Type w} [CommRing R] [CommRing A] [CommRing A']
  [Algebra R A] [Algebra R A'] (f : A →ₐ[R] A')

/-- The map induced by `f` sends the antisymmetrized chain of `a₀, a₁, …, aₙ` to that of
`f a₀, f a₁, …, f aₙ`. -/
@[simp]
theorem map_antisymmetrizedChain (n : ℕ) (a₀ : A) (a : Fin n → A) :
    map f n (antisymmetrizedChain R A n a₀ a) = antisymmetrizedChain R A' n (f a₀) (f ∘ a) := by
  rw [antisymmetrizedChain_apply, antisymmetrizedChain_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul, map_tensor, Fin.comp_cons, comp_assoc]

/-- **Naturality of the HKR projection** on chains: `π_n (f x) = f^* (π_n x)`. -/
@[simp]
theorem hkrProjection_map (n : ℕ) (x : normalizedHochschildChains R A n) :
    hkrProjection R A' n (map f n x) = TauCeti.DeRham.pullback f n (hkrProjection R A n x) := by
  have h : hkrProjection R A' n ∘ₗ map f n =
      TauCeti.DeRham.pullbackLinear f n ∘ₗ hkrProjection R A n := by
    apply hom_ext
    intro a
    simp only [LinearMap.comp_apply, map_tensor, hkrProjection_tensor,
      TauCeti.DeRham.pullbackLinear_apply, map_smulₛₗ, RingHom.coe_coe,
      TauCeti.DeRham.pullback_ιMulti, KaehlerDifferential.mapSemilinear_D, Function.comp_def]
  have hx := LinearMap.congr_fun h x
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, TauCeti.DeRham.pullbackLinear_apply] at hx

end Chains

section Complex

variable {R : Type u} {A A' : Type v} [CommRing R] [CommRing A] [CommRing A']
  [Algebra R A] [Algebra R A'] (f : A →ₐ[R] A')

/-- The map induced by `f` on homology sends `ε(a₀; a₁, …, aₙ)` to `ε(f a₀; f a₁, …, f aₙ)`. -/
@[simp]
theorem homologyMap_antisymmetrizedClass (n : ℕ) (a₀ : A) (a : Fin n → A) :
    homologyMap f n (antisymmetrizedClass R A n a₀ a) =
      antisymmetrizedClass R A' n (f a₀) (f ∘ a) := by
  rw [antisymmetrizedClass_apply, antisymmetrizedClass_apply]
  refine homologyMap_homologyπ_of_chain f ?_
  rw [iCycles_antisymmetrizedCycle, iCycles_antisymmetrizedCycle, map_antisymmetrizedChain]

/-- **Naturality of the antisymmetrization map**: the map induced by `f` on Hochschild homology
sends `ε_n ω` to `ε_n (f^* ω)`. -/
@[simp]
theorem homologyMap_hkrAntisymmetrization (n : ℕ) (ω : ⋀[A]^n (Ω[A⁄R])) :
    homologyMap f n (hkrAntisymmetrization R A n ω) =
      hkrAntisymmetrization R A' n (TauCeti.DeRham.pullback f n ω) := by
  induction ω using TauCeti.DeRham.induction_elementary with
  | add ω η hω hη => rw [map_add, map_add, hω, hη, map_add, map_add]
  | elem a₀ a =>
    rw [TauCeti.DeRham.pullback_elementary, TauCeti.DeRham.elementary_def,
      TauCeti.DeRham.elementary_def, hkrAntisymmetrization_smul_ιMulti,
      hkrAntisymmetrization_smul_ιMulti, homologyMap_antisymmetrizedClass]

/-- **Naturality of the HKR projection** on homology: `π_n (f h) = f^* (π_n h)`. -/
@[simp]
theorem hkrHomologyProjection_homologyMap (n : ℕ) (h : (chainComplex R A).homology n) :
    hkrHomologyProjection R A' n (homologyMap f n h) =
      TauCeti.DeRham.pullback f n (hkrHomologyProjection R A n h) := by
  obtain ⟨z, rfl⟩ := (chainComplex R A).moduleCat_homologyπ_surjective n h
  rw [homologyMap_homologyπ, hkrHomologyProjection_homologyπ, hkrHomologyProjection_homologyπ,
    iCycles_cyclesMap_chainMap, hkrProjection_map]

/-- Under `HH₀(A/R) ≃ A`, the map induced by `f` is `f`. -/
@[simp]
theorem hkrZeroEquiv_homologyMap (x : (chainComplex R A).homology 0) :
    hkrZeroEquiv R A' (homologyMap f 0 x) = f (hkrZeroEquiv R A x) := by
  obtain ⟨a, rfl⟩ := (hkrZeroEquiv R A).symm.surjective x
  rw [LinearEquiv.apply_symm_apply, hkrZeroEquiv_symm_apply, homologyMap_antisymmetrizedClass,
    hkrZeroEquiv_antisymmetrizedClass]

end Complex

end TauCeti.normalizedHochschildChains
