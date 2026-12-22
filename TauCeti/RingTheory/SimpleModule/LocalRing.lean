/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Maps to simple modules over a local ring

Over a commutative local ring `R` every simple module is isomorphic to the residue field
`R ⧸ 𝔪`, and every nontrivial finite module has a simple quotient. Hence a nontrivial finite
module has a nonzero linear map to every simple module
(`TauCeti.IsLocalRing.exists_linearMap_ne_zero_of_isSimpleModule`). For a coherent sheaf this
provides, at a point of its support, a nonzero map from the stalk to any module isomorphic to the
residue field, which is how dévissage arguments peel a residue field off a stalk.
-/

public section

namespace TauCeti.IsLocalRing

variable {R M N : Type*} [CommRing R] [_root_.IsLocalRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- A nontrivial finite module over a commutative local ring has a nonzero linear map to every
simple module. -/
theorem exists_linearMap_ne_zero_of_isSimpleModule [Module.Finite R M] [Nontrivial M]
    [IsSimpleModule R N] : ∃ f : M →ₗ[R] N, f ≠ 0 := by
  -- A maximal submodule `N₀` gives a simple quotient `M ⧸ N₀`.
  obtain ⟨N₀, hN₀, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule R M)).resolve_left bot_ne_top
  have : IsSimpleModule R (M ⧸ N₀) := isSimpleModule_iff_isCoatom.mpr hN₀
  -- Both simple modules are isomorphic to the residue field.
  obtain ⟨I, hI, ⟨e₁⟩⟩ := (isSimpleModule_iff_quot_maximal (R := R) (M := M ⧸ N₀)).mp this
  obtain ⟨J, hJ, ⟨e₂⟩⟩ := (isSimpleModule_iff_quot_maximal (R := R) (M := N)).mp inferInstance
  obtain rfl := _root_.IsLocalRing.eq_maximalIdeal hI
  obtain rfl := _root_.IsLocalRing.eq_maximalIdeal hJ
  have : Nontrivial (M ⧸ N₀) := IsSimpleModule.nontrivial R _
  refine ⟨(e₂.symm.toLinearMap ∘ₗ e₁.toLinearMap) ∘ₗ N₀.mkQ, fun h ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : M ⧸ N₀)
  obtain ⟨m, rfl⟩ := N₀.mkQ_surjective v
  exact hv (by simpa using LinearMap.congr_fun h m)

end TauCeti.IsLocalRing
