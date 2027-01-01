/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Unramified.LocalRing
import TauCeti.RingTheory.Ideal.GoingUp

/-!
# Finite algebras whose closed fibre is a field

Let `R` be a local ring with maximal ideal `𝔪`, and `S` a finite commutative `R`-algebra whose
closed fibre `S ⧸ 𝔪 S` is a field. Then `S` is a local ring with maximal ideal `𝔪 S`
(`TauCeti.isLocalRing_of_ker_eq_map_maximalIdeal`, `TauCeti.maximalIdeal_eq_map_of_ker_eq`). If
moreover `S` is flat over `R` and the residue field of `R` is perfect, then `S` is étale over `R`
(`TauCeti.etale_of_ker_eq_map_maximalIdeal`). The closed fibre is given by a surjective ring
homomorphism from `S` to a field with kernel `𝔪 S`.
-/

public section

open IsLocalRing

namespace TauCeti

variable {R S K : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [Algebra R S] [Field K]
  {f : S →+* K}

/-- An integral algebra `S` over a local ring `R` with maximal ideal `𝔪` is local if `S ⧸ 𝔪 S` is a
field. -/
theorem isLocalRing_of_ker_eq_map_maximalIdeal [Algebra.IsIntegral R S]
    (hf : Function.Surjective f) (hker : RingHom.ker f = (maximalIdeal R).map (algebraMap R S)) :
    IsLocalRing S := by
  have hmax : (RingHom.ker f).IsMaximal := RingHom.ker_isMaximal_of_surjective f hf
  refine .of_unique_max_ideal ⟨_, hmax, fun M hM ↦ (hmax.eq_of_le hM.ne_top ?_).symm⟩
  rw [hker]
  exact (Ideal.map_le_ringJacobson_of_isIntegral (ringJacobson_eq_maximalIdeal R).ge).trans
    (Ring.jacobson_le_of_isMaximal M)

/-- If `S` is a local algebra over a local ring `R` with maximal ideal `𝔪` and `S ⧸ 𝔪 S` is a field,
then the maximal ideal of `S` is `𝔪 S`. -/
theorem maximalIdeal_eq_map_of_ker_eq [IsLocalRing S] (hf : Function.Surjective f)
    (hker : RingHom.ker f = (maximalIdeal R).map (algebraMap R S)) :
    maximalIdeal S = (maximalIdeal R).map (algebraMap R S) := by
  rw [← hker, IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective f hf)]

/-- **A finite flat algebra whose closed fibre is a field is étale.** Let `R` be a local ring with
maximal ideal `𝔪` and perfect residue field, and `S` a finite flat commutative `R`-algebra. If
`S ⧸ 𝔪 S` is a field, then `S` is étale over `R`. -/
theorem etale_of_ker_eq_map_maximalIdeal [Module.Finite R S] [Module.Flat R S]
    [PerfectField (ResidueField R)] (hf : Function.Surjective f)
    (hker : RingHom.ker f = (maximalIdeal R).map (algebraMap R S)) : Algebra.Etale R S := by
  have := isLocalRing_of_ker_eq_map_maximalIdeal hf hker
  have hmax := maximalIdeal_eq_map_of_ker_eq hf hker
  have : IsLocalHom (algebraMap R S) :=
    ((IsLocalRing.local_hom_tfae (algebraMap R S)).out 1 3).mpr hmax.ge
  have : Module.Free R S := Module.free_of_flat_of_isLocalRing
  have : Module.FinitePresentation R S := Module.finitePresentation_of_projective R S
  have : Algebra.FormallyUnramified R S := .of_map_maximalIdeal hmax.symm
  exact Algebra.Etale.of_formallyUnramified_of_flat

end TauCeti
