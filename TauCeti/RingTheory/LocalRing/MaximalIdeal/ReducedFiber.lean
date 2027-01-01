/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LocalRing.MaximalIdeal.Flat
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.Algebra.Module.SpanRankOperations
import TauCeti.RingTheory.Flat.Noetherian
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! Principality of the maximal ideal is preserved and reflected when
the corresponding closed fiber is reduced. -/

public section

namespace IsLocalRing

open Algebra.TensorProduct IsLocalRing

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [Module.Flat A B]

/-- Principality is equivalent at corresponding primes of a flat algebra with Artinian localization
and reduced fiber. The localized target is faithfully flat over the localized
source, so the latter is Noetherian without a global assumption on the source. -/
theorem isPrincipal_maximalIdeal_atPrime_iff_of_flat_of_isReduced_fiber
    (p : Ideal A) [p.IsPrime] (q : Ideal B) [q.IsPrime]
    [IsArtinianRing (Localization.AtPrime q)]
    (hq : q.comap (algebraMap A B) = p) [IsReduced (p.Fiber B)] :
    (maximalIdeal (Localization.AtPrime q)).IsPrincipal ↔
      (maximalIdeal (Localization.AtPrime p)).IsPrincipal := by
  obtain ⟨Q, _, rfl⟩ : ∃ Q : Ideal (p.Fiber B),
      Q.IsPrime ∧ Q.comap (RingHomClass.toRingHom includeRight) = q := by
    let e := PrimeSpectrum.preimageEquivFiber A B ⟨p, inferInstance⟩
    refine ⟨(e ⟨⟨q, inferInstance⟩, PrimeSpectrum.ext hq⟩).asIdeal, inferInstance, ?_⟩
    have H := congrArg Subtype.val (e.symm_apply_apply ⟨⟨q, inferInstance⟩, PrimeSpectrum.ext hq⟩)
    rwa [PrimeSpectrum.preimageEquivFiber_symm_apply_coe, PrimeSpectrum.ext_iff,
      PrimeSpectrum.comap_asIdeal] at H
  set r := Q.comap (RingHomClass.toRingHom includeRight)
  let Ap := Localization.AtPrime p
  let Br := Localization.AtPrime r
  let := Localization.AtPrime.algebraOfLiesOver p r
  have : Module.Flat Ap Br := by
    rw [←RingHom.flat_algebraMap_iff]
    exact RingHom.Flat.localRingHom (RingHom.flat_algebraMap_iff.mpr inferInstance) _ _ _
  let : IsArtinianRing Br := inferInstanceAs (IsArtinianRing (Localization.AtPrime r))
  let : IsNoetherianRing Br := inferInstance
  let J := p.map (algebraMap A Br)
  let e := (Ideal.Fiber.localizationAlgEquivQuotient p Q).toRingEquiv
  let : IsReduced (Br ⧸ J) := isReduced_of_injective e.symm e.symm.injective
  let : Nontrivial (Br ⧸ J) := e.symm.toEquiv.nontrivial
  let : IsLocalRing (Br ⧸ J) := IsLocalRing.of_surjective' e.toRingHom e.surjective
  have hJ : J = IsLocalRing.maximalIdeal Br :=
    IsLocalRing.eq_maximalIdeal (Ideal.Quotient.maximal_of_isField J
      (IsArtinianRing.isField_of_isReduced_of_isLocalRing (Br ⧸ J)))
  have hmap : (maximalIdeal Ap).map (algebraMap Ap Br) = maximalIdeal Br := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := p), Ideal.map_map,
      ← IsScalarTower.algebraMap_eq]
    exact hJ
  have : Module.FaithfullyFlat Ap Br := .of_flat_of_isLocalHom
  have : IsNoetherianRing Ap := .of_faithfullyFlat Br
  have he := TauCeti.IsLocalRing.spanFinrank_maximalIdeal_eq_of_flat_of_map_maximalIdeal_eq hmap
  rw [IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace,
    IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace] at he
  rw [← IsLocalRing.finrank_cotangentSpace_le_one_iff,
    ← IsLocalRing.finrank_cotangentSpace_le_one_iff, he]

end IsLocalRing
