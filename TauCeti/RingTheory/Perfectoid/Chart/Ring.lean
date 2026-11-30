/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Chart

import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.WittVector.Domain
import TauCeti.RingTheory.WittVector.MapEquiv

/-!
# Injectivity and power-series isomorphism for the ring of a chart

Let `A` be a `p`-adically complete ring in which `p` is not a unit, with tilt `A♭ = PreTilt A p`,
and let `c : TauCeti.Perfectoid.Chart p A f` be a chart in `A_inf = W(A♭)` with constant ring
`Λ = W(frobeniusFixedSubring A♭ p f)` (equal to `W(𝔽_{p^f})` when `A♭` is absolutely integrally
closed, as for `A = O_C`), uniformizer `z = [ϖ♭]`, and chart ring `S = range c.seriesMap ⊆ A_inf`.

When `A♭` is a domain (for instance `A = O_C`, whose tilt `O_C♭` is a valuation ring) and
`(p : A) ≠ 0`, this file proves that `c.seriesMap : Λ⟦X⟧ →+* A_inf` is injective and therefore
induces a ring isomorphism `Λ⟦X⟧ ≃+* S`. The proof factors a nonzero power series as `X ^ n * G`
with nonzero constant term and reduces modulo a maximal ideal `M ⊆ A♭` containing the nonunit `ϖ♭`:
reduction kills `z = [ϖ♭]`, while it is injective on the field `frobeniusFixedSubring A♭ p f` and
hence on `Λ`.

## Main definitions

* `TauCeti.Perfectoid.Chart.seriesEquiv`: when `A♭` is a domain and `(p : A) ≠ 0`, the ring
  isomorphism `Λ⟦X⟧ ≃+* c.S` induced by `c.seriesMap`.

## Main results

* `TauCeti.Perfectoid.Chart.seriesMap_injective`: when `A♭` is a domain and `(p : A) ≠ 0`,
  `c.seriesMap : Λ⟦X⟧ →+* A_inf` is injective.
* `TauCeti.Perfectoid.Chart.coe_seriesEquiv_apply`, `TauCeti.Perfectoid.Chart.seriesEquiv_X`,
  `TauCeti.Perfectoid.Chart.seriesEquiv_symm_seriesMap`,
  `TauCeti.Perfectoid.Chart.seriesEquiv_symm_z`: evaluation of `seriesEquiv` and its inverse.

## References

* M. Kisin, *Crystalline representations and F-crystals*, in *Algebraic geometry and number
  theory*, Progr. Math. 253 (2006).
* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Publ. Math. IHÉS 128 (2018),
  §4.
* Adapted from `New.Lift.Chart.seriesMap_injective` and `New.Lift.Chart.seriesEquiv` in
  `src/Lib/PadicHodge/Kisin/Charts.lean` of grh-lean (https://github.com/lsernau/grh-lean,
  Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from `O_C` to a `p`-adically complete
  ring `A` with `¬IsUnit (p : A)`, `(p : A) ≠ 0`, and `PreTilt A p` a domain.
-/

public section

open Ideal PowerSeries _root_.WittVector

namespace TauCeti.Perfectoid.Chart

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A] {f : ℕ} (c : Chart p A f) [IsDomain (PreTilt A p)]

/-- **Injectivity of the chart map `Λ⟦X⟧ → A_inf`.** When `A♭` is a domain and `(p : A) ≠ 0`,
`c.seriesMap` is injective. -/
theorem seriesMap_injective (hp : (p : A) ≠ 0) : Function.Injective c.seriesMap := by
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (span {c.uniformizer})
    (by rw [ne_eq, span_singleton_eq_top]; exact c.not_isUnit_uniformizer)
  let res : PreTilt A p →+* PreTilt A p ⧸ M := Ideal.Quotient.mk M
  have hres_z : WittVector.map res c.z = 0 := by
    rw [c.z_def, map_teichmuller,
      Ideal.Quotient.eq_zero_iff_mem.mpr (hle (mem_span_singleton_self _)), teichmuller_zero]
  have hres_const : Function.Injective
      (WittVector.map (p := p) (res.comp (frobeniusFixedSubring (PreTilt A p) p f).subtype)) := by
    let : Field (frobeniusFixedSubring (PreTilt A p) p f) :=
      (isField_frobeniusFixedSubring (A := PreTilt A p) (p := p) c.f_ne_zero).toField
    exact WittVector.map_injective (p := p) _ (RingHom.injective _)
  refine (injective_iff_map_eq_zero _).mpr fun F hF ↦ ?_
  have hG : c.seriesMap F.divXPowOrder = 0 := by
    have hmul := congrArg c.seriesMap F.X_pow_order_mul_divXPowOrder
    rw [map_mul, map_pow, c.seriesMap_X_eq_z, hF] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ (c.z_ne_zero hp))
  have hconst : WittVector.map (p := p) (res.comp (frobeniusFixedSubring (PreTilt A p) p f).subtype)
      (constantCoeff F.divXPowOrder) = 0 := by
    have h1 := congrArg (WittVector.map res) (c.seriesMap_eq_const_add_z_mul F.divXPowOrder)
    rw [hG, map_zero, map_add, map_mul, hres_z, zero_mul, add_zero] at h1
    rw [WittVector.map_comp, RingHom.comp_apply]
    exact h1.symm
  exact constantCoeff_divXPowOrder_eq_zero_iff.mp
    (hres_const (hconst.trans (map_zero _).symm))

/-- When `A♭` is a domain and `(p : A) ≠ 0`, the ring isomorphism `Λ⟦X⟧ ≃+* S` induced by
`c.seriesMap`. -/
noncomputable def seriesEquiv (hp : (p : A) ≠ 0) :
    (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧ ≃+* c.S :=
  RingEquiv.ofBijective (c.seriesMap.codRestrict c.S c.seriesMap_mem_S)
    ⟨fun _ _ h ↦ c.seriesMap_injective hp (congrArg Subtype.val h),
      fun ⟨_, hs⟩ ↦ let ⟨F, hF⟩ := c.mem_S.mp hs; ⟨F, Subtype.ext hF⟩⟩

/-- Coercing `c.seriesEquiv hp F` to `W(A♭)` equals `c.seriesMap F`. -/
@[simp]
theorem coe_seriesEquiv_apply (hp : (p : A) ≠ 0)
    (F : (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧) :
    (c.seriesEquiv hp F : WittVector p (PreTilt A p)) = c.seriesMap F := by
  rfl

/-- `c.seriesEquiv hp` sends `X` to `⟨c.z, c.z_mem_S⟩`. -/
@[simp]
theorem seriesEquiv_X (hp : (p : A) ≠ 0) :
    c.seriesEquiv hp X = ⟨c.z, c.z_mem_S⟩ :=
  Subtype.ext (by rw [coe_seriesEquiv_apply, c.seriesMap_X_eq_z])

/-- The inverse of `c.seriesEquiv hp` sends `⟨c.seriesMap F, c.seriesMap_mem_S F⟩` back to `F`. -/
@[simp]
theorem seriesEquiv_symm_seriesMap (hp : (p : A) ≠ 0)
    (F : (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧) :
    (c.seriesEquiv hp).symm ⟨c.seriesMap F, c.seriesMap_mem_S F⟩ = F :=
  (RingEquiv.symm_apply_eq _).mpr (Subtype.ext (c.coe_seriesEquiv_apply hp F).symm)

/-- The inverse of `c.seriesEquiv hp` sends `⟨c.z, c.z_mem_S⟩` to `X`. -/
@[simp]
theorem seriesEquiv_symm_z (hp : (p : A) ≠ 0) :
    (c.seriesEquiv hp).symm ⟨c.z, c.z_mem_S⟩ = X := by
  rw [← c.seriesEquiv_symm_seriesMap hp X]
  congr 1
  exact Subtype.ext c.seriesMap_X_eq_z.symm

end TauCeti.Perfectoid.Chart
