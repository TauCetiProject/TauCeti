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

For a flat Noetherian local `A`-algebra `B`, a finite `B`-module that is flat over `A` inherits
any projective dimension bound from its fibre over the prime below the maximal ideal of `B`
(`TauCeti.hasProjectiveDimensionLE_of_flat_fiber`). In particular, when `A` is local and the
closed fibre is regular, its Krull dimension bounds the projective dimension of every such
module (`TauCeti.projectiveDimension_le_ringKrullDim_of_isRegularLocalRing_fiber`).
-/

public section

open CategoryTheory IsLocalRing TensorProduct

namespace TauCeti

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
    have : Module.Flat A (LinearMap.ker f) :=
      (f.restrictScalars A).exact_subtype_ker_map.flat_left_of_injective_of_surjective
        Subtype.val_injective hf
    let g := f.baseChange F
    have hg : Function.Surjective g := LinearMap.lTensor_surjective F hf
    have hshift : HasProjectiveDimensionLE (ModuleCat.of F (LinearMap.ker g)) n :=
      (g.hasProjectiveDimensionLE_succ_iff_ker hg n).mp h
    have hk : HasProjectiveDimensionLE (ModuleCat.of F (F ⊗[B] LinearMap.ker f)) n := by
      let i := (LinearMap.ker f).subtype
      have hi : Function.Injective (i.baseChange F) :=
        f.baseChange_ker_subtype_injective_of_surjective_of_flat hf _
      have hExact : Function.Exact (i.baseChange F) g := lTensor_exact F f.exact_subtype_ker_map hf
      let e : (F ⊗[B] LinearMap.ker f) ≃ₗ[F] LinearMap.ker g :=
        (LinearEquiv.ofInjective _ hi).trans (LinearEquiv.ofEq _ _ hExact.linearMap_ker_eq.symm)
      have eIso : ModuleCat.of F (F ⊗[B] LinearMap.ker f) ≅
          ModuleCat.of F (LinearMap.ker g) := e.toModuleIso
      exact hasProjectiveDimensionLT_of_iso eIso.symm (n + 1)
    exact (f.hasProjectiveDimensionLE_succ_iff_ker hf n).mpr (ih hk)

/-- Let `A` be local and `B` a Noetherian local algebra flat over `A`. If the closed fibre
`B ⊗[A] (maximalIdeal A).ResidueField` is regular, its Krull dimension bounds the projective
dimension over `B` of any finite `B`-module flat over `A`. Regularity makes the closed fibre
nontrivial, so `algebraMap A B` is automatically local. -/
theorem projectiveDimension_le_ringKrullDim_of_isRegularLocalRing_fiber [IsLocalRing A]
    [IsRegularLocalRing (B ⊗[A] (maximalIdeal A).ResidueField)] :
    projectiveDimension (ModuleCat.of B N) ≤
      ringKrullDim (B ⊗[A] (maximalIdeal A).ResidueField) := by
  let C := B ⊗[A] (maximalIdeal A).ResidueField
  let d := (maximalIdeal C).spanFinrank
  have hd : (d : WithBot ℕ∞) = ringKrullDim C :=
    IsRegularLocalRing.spanFinrank_maximalIdeal
  have hC : HasProjectiveDimensionLE (ModuleCat.of C (C ⊗[B] N)) d :=
    TauCeti.IsRegularLocalRing.hasProjectiveDimensionLE_spanFinrank_maximalIdeal _
  have : IsLocalHom (algebraMap A B) :=
    isLocalHom_algebraMap_of_nontrivial_tensorProduct_residueField
  -- Generalize the prime together with its primality instance, on which the residue field depends.
  have hF (p : Ideal A) [p.IsPrime] (hp : p = maximalIdeal A) :
      HasProjectiveDimensionLE
        (ModuleCat.of (B ⊗[A] p.ResidueField) ((B ⊗[A] p.ResidueField) ⊗[B] N)) d := by
    subst p
    exact hC
  exact hd ▸ (projectiveDimension_le_iff _ d).mpr
    (hasProjectiveDimensionLE_of_flat_fiber (hF _ (maximalIdeal_comap (algebraMap A B))))

end TauCeti
