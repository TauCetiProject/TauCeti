/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
import TauCeti.RingTheory.Flat.Extensions
import TauCeti.RingTheory.Flat.Fiber.Basic

/-!
# Projective dimension and the closed fibre

`Module.Finite.hasProjectiveDimensionLE_of_flat_fiber` lifts a projective dimension bound
from the fibre using `Module.Free.of_flat_fiber` and dimension shifting.
`Module.Finite.projectiveDimension_le_closedFiber_dimension_of_flat` applies this to
a regular closed fibre using
`TauCeti.IsRegularLocalRing.hasProjectiveDimensionLE_spanFinrank_maximalIdeal`.
-/

public section

open CategoryTheory IsLocalRing TensorProduct

namespace Module.Finite

universe u v w

variable {A : Type u} {B : Type v} {N : Type w} [CommRing A] [CommRing B] [Algebra A B]
  [Small.{w} B]
  [IsNoetherianRing B] [IsLocalRing B] [Module.Flat A B]
  [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
  [Module.Finite B N] [Module.Flat A N]

local notation "F" => B ⊗[A] Ideal.ResidueField (Ideal.comap (algebraMap A B) (maximalIdeal B))

/-- For a flat algebra `B` that is Noetherian local, a finite `B`-module `N` flat over the base
has projective dimension at most `n` if its fibre over the prime below `maximalIdeal B` does. -/
theorem hasProjectiveDimensionLE_of_flat_fiber {n : ℕ}
    (h : HasProjectiveDimensionLE (ModuleCat.of F (F ⊗[B] N)) n) :
    HasProjectiveDimensionLE (ModuleCat.of B N) n := by
  induction n generalizing N with
  | zero =>
    have : CategoryTheory.Projective (ModuleCat.of F (F ⊗[B] N)) :=
      (projective_iff_hasProjectiveDimensionLE_zero (X := ModuleCat.of F (F ⊗[B] N))).2 h
    have : Module.Projective F (F ⊗[B] N) := by
      rwa [IsProjective.iff_projective]
    have : Module.FinitePresentation B N := Module.finitePresentation_of_finite B N
    have : Module.Free B N := Module.Free.of_flat_fiber
      (inferInstance : Module.Flat F (F ⊗[B] N))
    exact (projective_iff_hasProjectiveDimensionLE_zero (X := ModuleCat.of B N)).1 inferInstance
  | succ n ih =>
    obtain ⟨P, _, _, _, _, f, hf⟩ := Module.exists_finite_presentation B N
    let : Module A P := Module.compHom P (algebraMap A B)
    have : IsScalarTower A B P := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    have : Module.Flat A P := Module.Flat.trans A B P
    have hex := f.exact_subtype_ker_map
    have : Module.Flat A (LinearMap.ker f) :=
      (f.restrictScalars A).exact_subtype_ker_map.flat_left_of_injective_of_surjective
        Subtype.val_injective hf
    let g := f.baseChange F
    have hg : Function.Surjective g := LinearMap.lTensor_surjective F hf
    have hshift : HasProjectiveDimensionLE (ModuleCat.of F (LinearMap.ker g)) n :=
      (g.hasProjectiveDimensionLE_succ_iff_ker hg n).mp h
    have hk : HasProjectiveDimensionLE (ModuleCat.of F (F ⊗[B] LinearMap.ker f)) n := by
      let i := (LinearMap.ker f).subtype
      have hi : Function.Injective (i.baseChange F) := by
        rw [LinearMap.baseChange_eq_lTensor]
        exact (LinearMap.injective_lTensor_iff_injective_lTensor_restrictScalars _ i).mpr <|
          LinearMap.lTensor_injective_of_exact_of_flat (f.restrictScalars A) hf _
            Subtype.val_injective hex _
      have hExact : Function.Exact (i.baseChange F) g := lTensor_exact F hex hf
      have hker := hExact.linearMap_ker_eq
      let e : (F ⊗[B] LinearMap.ker f) ≃ₗ[F] LinearMap.ker g :=
        (LinearEquiv.ofInjective _ hi).trans (LinearEquiv.ofEq _ _ hker.symm)
      have eIso : ModuleCat.of F (F ⊗[B] LinearMap.ker f) ≅
          ModuleCat.of F (LinearMap.ker g) := LinearEquiv.toModuleIso (by exact e)
      exact hasProjectiveDimensionLT_of_iso eIso.symm (n + 1)
    exact (f.hasProjectiveDimensionLE_succ_iff_ker hf n).mpr (ih hk)

/-- Under a flat local map `A → B` with `B` Noetherian, the projective dimension over `B`
of a finite module flat over `A` is bounded by the dimension of the regular closed fibre.
Regularity of the closed fibre in particular implies that it is nonzero, so the map is local. -/
theorem projectiveDimension_le_closedFiber_dimension_of_flat [IsLocalRing A]
    [IsRegularLocalRing (B ⊗[A] (maximalIdeal A).ResidueField)] :
    projectiveDimension (ModuleCat.of B N) ≤
      ringKrullDim (B ⊗[A] (maximalIdeal A).ResidueField) := by
  let C := B ⊗[A] (maximalIdeal A).ResidueField
  let d := (maximalIdeal C).spanFinrank
  have hd : (d : WithBot ℕ∞) = ringKrullDim C :=
    IsRegularLocalRing.spanFinrank_maximalIdeal
  have hC : HasProjectiveDimensionLE (ModuleCat.of C (C ⊗[B] N)) d :=
    TauCeti.IsRegularLocalRing.hasProjectiveDimensionLE_spanFinrank_maximalIdeal _
  have hp : Ideal.comap (algebraMap A B) (maximalIdeal B) = maximalIdeal A := by
    refine ((maximalIdeal.isMaximal A).eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_).symm
    intro x hx
    rw [Ideal.mem_comap, mem_maximalIdeal]
    intro hu
    have hxzero : algebraMap A (maximalIdeal A).ResidueField x = 0 :=
      RingHom.mem_ker.mp (by rwa [Ideal.ker_algebraMap_residueField])
    have hzero : algebraMap B C (algebraMap A B x) = 0 := by
      rw [← IsScalarTower.algebraMap_apply A B C]
      let ι : (maximalIdeal A).ResidueField →ₐ[A] C := Algebra.TensorProduct.includeRight
      rw [← ι.commutes x, hxzero, map_zero]
    exact (hu.map (algebraMap B C)).ne_zero hzero
  have hF (p : Ideal A) [p.IsPrime] (hp : p = maximalIdeal A) :
      HasProjectiveDimensionLE
        (ModuleCat.of (B ⊗[A] p.ResidueField) ((B ⊗[A] p.ResidueField) ⊗[B] N)) d := by
    subst p
    exact hC
  exact hd ▸ (projectiveDimension_le_iff _ d).mpr (hasProjectiveDimensionLE_of_flat_fiber (hF _ hp))

end Module.Finite
