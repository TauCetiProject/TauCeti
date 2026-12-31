/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisGerb.Linear
public import TauCeti.RepresentationTheory.GaloisGerb.Weight.Basic
public import Mathlib.CategoryTheory.Simple
import Mathlib.CategoryTheory.Preadditive.Schur
import TauCeti.RepresentationTheory.GaloisGerb.Kernel
import TauCeti.RepresentationTheory.GaloisGerb.OrbitProjection

/-!
# Weights of a simple gerb representation

Every weight of a simple gerb representation lies in the Galois orbit of any given weight.
`GroupExtension.GerbRep.weights_subset_orbit_of_simple` supplies this hypothesis to
`GroupExtension.GerbRep.finrank_eq_ncard_orbit_mul_of_weights_subset` and, over a finite
Galois extension, to `GroupExtension.GerbRep.finrank_eq_finrank_fixedField_mul_of_weights_subset`.
Both formulas compute the dimension from the weight space at the given weight.
-/

public section

open CategoryTheory MulAction TauCeti.DirectSum

namespace GroupExtension.GerbRep

variable {F K X E : Type*} [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    [DecidableEq X] {ρ : Representation ℤ (K ≃ₐ[F] K) X} (V : GerbRep S ρ)

/-- Every weight of a simple gerb representation lies in the Galois orbit of any given weight. -/
theorem weights_subset_orbit_of_simple [Simple V] {x : X} (hx : x ∈ V.weights) :
    letI := MulAction.compHom X ρ
    ∀ y ∈ V.weights, y ∈ orbit (K ≃ₐ[F] K) x := by
  let := MulAction.compHom X ρ
  let := MulSemiringAction.compHom K S.rightHom
  have hp : V.orbitProj x ≠ 0 := by
    obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ((V.mem_weights_iff x).mp hx)
    intro h
    apply hne
    have hfix : (V.orbitProj x).hom.hom v = v := by
      rw [V.orbitProj_hom_hom, supportedProj_of_mem hv (mem_orbit_self x)]
    rw [h, zero_hom, TauCeti.EquivariantModuleCat.zero_hom, LinearMap.zero_apply] at hfix
    exact hfix.symm
  have := mono_of_ne_zero_from_simple hp
  have hid : V.orbitProj x = 𝟙 V := by
    rw [← cancel_mono (V.orbitProj x), V.orbitProj_idem, Category.id_comp]
  intro y hy
  by_contra hout
  obtain ⟨w, hw, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ((V.mem_weights_iff y).mp hy)
  apply hne
  have hzero : (V.orbitProj x).hom.hom w = 0 := by
    rw [V.orbitProj_hom_hom, supportedProj_of_notMem hw hout]
  rw [hid, id_hom, TauCeti.EquivariantModuleCat.id_hom, LinearMap.id_apply] at hzero
  exact hzero

end GroupExtension.GerbRep
