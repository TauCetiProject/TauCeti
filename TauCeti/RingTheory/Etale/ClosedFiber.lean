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

Let `R` be a local ring with maximal ideal `𝔪` and perfect residue field, and `S` a finite flat
commutative `R`-algebra whose closed fibre `S ⧸ 𝔪 S` is a field, that is, such that the ideal `𝔪 S`
is maximal. Then `S` is étale over `R` (`TauCeti.etale_of_isMaximal_map_maximalIdeal`). It is a
local ring by `TauCeti.isLocalRing_iff_isMaximal_radical_map_maximalIdeal`.
-/

public section

open IsLocalRing

namespace TauCeti

/-- **A finite flat algebra whose closed fibre is a field is étale.** Let `R` be a local ring with
maximal ideal `𝔪` and perfect residue field, and `S` a finite flat commutative `R`-algebra. If the
ideal `𝔪 S` is maximal, then `S` is étale over `R`. -/
theorem etale_of_isMaximal_map_maximalIdeal {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S]
    [Algebra R S] [Module.Finite R S] [Module.Flat R S] [PerfectField (ResidueField R)]
    (h : ((maximalIdeal R).map (algebraMap R S)).IsMaximal) : Algebra.Etale R S := by
  have : IsLocalRing S := isLocalRing_iff_isMaximal_radical_map_maximalIdeal.mpr <| by
    rwa [h.isPrime.radical]
  have hmax : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S := eq_maximalIdeal h
  have : IsLocalHom (algebraMap R S) :=
    ((local_hom_tfae (algebraMap R S)).out 1 3).mpr hmax.le
  have : Module.Free R S := Module.free_of_flat_of_isLocalRing
  have : Module.FinitePresentation R S := Module.finitePresentation_of_projective R S
  have : Algebra.FormallyUnramified R S := .of_map_maximalIdeal hmax
  exact Algebra.Etale.of_formallyUnramified_of_flat

end TauCeti
