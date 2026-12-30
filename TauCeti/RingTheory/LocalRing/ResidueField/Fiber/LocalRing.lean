/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic

import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Localization.Submodule
import TauCeti.RingTheory.LocalRing.Quotient
import TauCeti.RingTheory.LocalRing.ResidueField.Fiber.Basic

/-!
# The local ring of a fibre at a point

For a prime `q` of an `A`-algebra `B` lying over the prime `p` of `A`, the local ring of the fibre
of `Spec B → Spec A` at `q` is `B_q ⧸ p B_q`, the form in which it appears in Mathlib's
`Ideal.Fiber.algEquivAux₂` and in the local flatness criteria. This file records the instances that
make it a Noetherian local ring when `B` is of finite type, and that a fibre local ring of dimension
zero makes `q` a generic point of its fibre: no smaller prime of `B` lies over `p`
(`Ideal.eq_of_le_of_under_eq_of_ringKrullDim_eq_zero`).

## Main declarations

* `Ideal.isLocalRing_localization_atPrime_quotient_map`: `B_q ⧸ p B_q` is local.
* `Ideal.isNoetherianRing_localization_atPrime_quotient_map`: for `B` of finite type over `A`,
  `B_q ⧸ p B_q` is Noetherian, as a localization of the fibre ring `κ(p) ⊗[A] B`.
* `Ideal.eq_of_le_of_under_eq_of_ringKrullDim_eq_zero`: generic points from dimension zero.
-/

public section

open IsLocalRing

namespace Ideal

variable {A : Type*} {B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- The local ring `B_q ⧸ p B_q` of the fibre at a prime `q` of `B` over `p` is a local ring. -/
instance isLocalRing_localization_atPrime_quotient_map (q : Ideal B) [q.IsPrime] (p : Ideal A)
    [q.LiesOver p] : IsLocalRing (Localization.AtPrime q ⧸ p.map (algebraMap A
      (Localization.AtPrime q))) :=
  have hle : p.map (algebraMap A (Localization.AtPrime q)) ≤ maximalIdeal _ := by
    refine map_le_iff_le_comap.mpr fun a ha ↦ ?_
    rw [mem_comap, IsScalarTower.algebraMap_apply A B (Localization.AtPrime q),
      IsLocalization.AtPrime.to_map_mem_maximal_iff _ q]
    rw [q.over_def p] at ha
    exact ha
  TauCeti.isLocalRing_quotient (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top hle)

/-- The local ring `B_q ⧸ p B_q` of the fibre of a finite type algebra is Noetherian: it is a
localization of the fibre ring `κ(p) ⊗[A] B` (`Ideal.Fiber.algEquivAux₂`). -/
instance isNoetherianRing_localization_atPrime_quotient_map [Algebra.FiniteType A B]
    (q : Ideal B) [q.IsPrime] (p : Ideal A) [q.LiesOver p] :
    IsNoetherianRing (Localization.AtPrime q ⧸ p.map (algebraMap A (Localization.AtPrime q))) := by
  have : p.IsPrime := q.over_def p ▸ inferInstance
  obtain ⟨Q, _, rfl⟩ := exists_isPrime_comap_includeRight_eq p q
  have : IsNoetherianRing (p.Fiber B) := Algebra.FiniteType.isNoetherianRing p.ResidueField _
  exact isNoetherianRing_of_ringEquiv _ ((Fiber.algEquivAux₂ p Q).toRingEquiv.trans
    (quotEquivOfEq (by rw [map_map, ← IsScalarTower.algebraMap_eq])))

/-- If `B_Q ⧸ p B_Q` has dimension zero, then no prime `Q' < Q` lies over `p`. For `Q` over `p`
this ring is the local ring of the fibre at `Q`, and `Q` is then a generic point of its fibre. -/
theorem eq_of_le_of_under_eq_of_ringKrullDim_eq_zero (Q : Ideal B) [Q.IsPrime] (p : Ideal A)
    (hQ : ringKrullDim (Localization.AtPrime Q ⧸ p.map (algebraMap A (Localization.AtPrime Q))) = 0)
    {Q' : Ideal B} [Q'.IsPrime] (hle : Q' ≤ Q) (h : Q'.under A = p) : Q' = Q := by
  set P := p.map (algebraMap A (Localization.AtPrime Q))
  -- The quotient is not the zero ring, as its dimension is not `⊥`.
  have : IsLocalRing (Localization.AtPrime Q ⧸ P) := TauCeti.isLocalRing_quotient fun hP ↦ by
    have : Subsingleton (Localization.AtPrime Q ⧸ P) := Quotient.subsingleton_iff.mpr hP
    rw [ringKrullDim_eq_bot_of_subsingleton] at hQ
    exact WithBot.bot_ne_zero hQ
  have : Ring.KrullDimLE 0 (Localization.AtPrime Q ⧸ P) := Ring.krullDimLE_iff.mpr hQ.le
  set J := Q'.map (algebraMap B (Localization.AtPrime Q)) with hJdef
  have : J.IsPrime := isPrime_map_of_isLocalizationAtPrime Q hle
  have hPJ : P ≤ J := map_le_iff_le_comap.mpr fun a ha ↦ by
    rw [mem_comap, IsScalarTower.algebraMap_apply A B (Localization.AtPrime Q)]
    rw [← h] at ha
    exact mem_map_of_mem _ ha
  have hker : RingHom.ker (Quotient.mk P) ≤ J := by rwa [mk_ker]
  have := map_isPrime_of_surjective Quotient.mk_surjective hker
  have hJ : J = maximalIdeal (Localization.AtPrime Q) := by
    have hJ' : J = (J.map (Quotient.mk P)).comap (Quotient.mk P) := by
      rw [comap_map_of_surjective _ Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, mk_ker,
        sup_eq_left.mpr hPJ]
    rw [hJ', Ring.KrullDimLE.eq_maximalIdeal_of_isPrime (J.map (Quotient.mk P))]
    exact eq_maximalIdeal (comap_isMaximal_of_surjective (Quotient.mk P)
      (K := maximalIdeal (Localization.AtPrime Q ⧸ P)) Quotient.mk_surjective)
  rw [← under_map_of_isLocalizationAtPrime (S := Localization.AtPrime Q) Q hle, ← hJdef, hJ]
  exact Localization.AtPrime.under_maximalIdeal

end Ideal
