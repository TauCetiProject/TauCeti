/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Chart

import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.WittVector.Domain

/-!
# Injectivity and algebraic structure of the ring of a chart

Let `A` be a `p`-adically complete ring in which `p` is not a unit, with tilt `A♭ = PreTilt A p`,
and let `c : TauCeti.Perfectoid.Chart p A f` be a chart in `A_inf = W(A♭)` with constant ring
`Λ = W(frobeniusFixedSubring A♭ p f)` (equal to `W(𝔽_{p^f})` when `A♭` is absolutely integrally
closed, as for `A = O_C`), uniformizer `z = [ϖ♭]`, Eisenstein element `E = z ^ e A(z) + p`, and
chart ring `S = range c.seriesMap ⊆ A_inf`.

This file establishes the basic algebraic properties of `S` and `c.seriesMap : Λ⟦X⟧ →+* A_inf`:
* For any chart, `z ∣ E - p`, `z ^ e ∈ (E, p)`, and every element of `S` decomposes as a constant
  in `Λ` plus `z` times an element of `S`.
* When `(p : A) ≠ 0`, the chart equation `θ(z) ^ e θ(A(z)) = -p` forces `ϖ♭ ≠ 0` and `z ≠ 0`.
* When `A♭` is a domain (for instance `A = O_C`, whose tilt `O_C♭` is a valuation ring) and
  `(p : A) ≠ 0`, the map `c.seriesMap : Λ⟦X⟧ →+* A_inf` is injective and therefore induces a ring
  isomorphism `Λ⟦X⟧ ≃+* S`. The proof factors a nonzero power series as `X ^ n * G` with nonzero
  constant term and reduces modulo a maximal ideal `M ⊆ A♭` containing the nonunit `ϖ♭`: reduction
  kills `z = [ϖ♭]`, while it is injective on the field `frobeniusFixedSubring A♭ p f` and hence
  on `Λ`.

## Main definitions

* `TauCeti.Perfectoid.Chart.seriesEquiv`: when `A♭` is a domain and `(p : A) ≠ 0`, the ring
  isomorphism `Λ⟦X⟧ ≃+* c.S` induced by `c.seriesMap`.

## Main results

* `TauCeti.Perfectoid.Chart.uniformizer_ne_zero`, `TauCeti.Perfectoid.Chart.z_ne_zero`:
  when `(p : A) ≠ 0`, both `ϖ♭` and `z = [ϖ♭]` are nonzero.
* `TauCeti.Perfectoid.Chart.z_dvd_E_sub_p`, `TauCeti.Perfectoid.Chart.z_pow_mem_span_E_p`,
  `TauCeti.Perfectoid.Chart.exists_eq_const_add_z_mul`:
  `z ∣ E - p`, `z ^ e ∈ (E, p)`, and every `s ∈ S` equals a constant in `Λ` plus `z * t` (`t ∈ S`).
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
* Adapted from `New.Lift.Chart.seriesMap_injective`, `New.Lift.Chart.seriesEquiv`,
  `New.Lift.Chart.z_dvd_E_sub_p`, `New.Lift.Chart.z_pow_mem_span`, and
  `New.Lift.Chart.exists_eq_const_add_z_mul` in `src/Lib/PadicHodge/Kisin/Charts.lean` of
  grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
  generalized from `O_C` to a `p`-adically complete ring `A` with `¬IsUnit (p : A)` (and, for
  injectivity, with `PreTilt A p` a domain and `(p : A) ≠ 0`).
-/

public section

open Ideal PowerSeries _root_.WittVector

namespace TauCeti.Perfectoid.Chart

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A] {f : ℕ} (c : Chart p A f)

/-- When `(p : A) ≠ 0`, the uniformizer `ϖ♭` of a chart is nonzero. -/
theorem uniformizer_ne_zero (hp : (p : A) ≠ 0) : c.uniformizer ≠ 0 := by
  intro h0
  have h := c.untilt_pow_mul_fontaineTheta_unitSeries
  rw [h0, PreTilt.untilt_zero, zero_pow c.e_ne_zero, zero_mul] at h
  exact hp (neg_eq_zero.mp h.symm)

/-- When `(p : A) ≠ 0`, the Teichmüller element `z = [ϖ♭]` of a chart is nonzero. -/
theorem z_ne_zero (hp : (p : A) ≠ 0) : c.z ≠ 0 := by
  intro h0
  apply c.uniformizer_ne_zero hp
  rw [← teichmuller_coeff_zero p c.uniformizer, ← c.z_def, h0, zero_coeff]

/-- The element `z` divides `E - p` in `W(A♭)`. -/
theorem z_dvd_E_sub_p : c.z ∣ c.E - p := by
  rw [c.E_def, add_sub_cancel_right]
  exact dvd_mul_of_dvd_left (dvd_pow_self c.z c.e_ne_zero) _

/-- The power `z ^ e` lies in the ideal `(E, p)` of `W(A♭)`. -/
theorem z_pow_mem_span_E_p : c.z ^ c.e ∈ span {c.E, (p : WittVector p (PreTilt A p))} := by
  have h : c.z ^ c.e = (c.E - p) * c.seriesMap (↑c.unitSeries⁻¹) := by
    rw [c.E_def, add_sub_cancel_right, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  rw [h]
  exact mul_mem_right _ _ (sub_mem (subset_span (by simp)) (subset_span (by simp)))

/-- Every element of the chart ring `S` is a constant in `Λ` plus `z` times an element of `S`. -/
theorem exists_eq_const_add_z_mul {s : WittVector p (PreTilt A p)} (hs : s ∈ c.S) :
    ∃ (a : WittVector p (frobeniusFixedSubring (PreTilt A p) p f))
      (t : WittVector p (PreTilt A p)),
      t ∈ c.S ∧
        s = WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype a + c.z * t := by
  obtain ⟨F, rfl⟩ := c.mem_S.mp hs
  refine ⟨constantCoeff F, c.seriesMap (PowerSeries.mk fun n ↦ coeff (n + 1) F),
    c.seriesMap_mem_S _, ?_⟩
  conv_lhs => rw [F.eq_X_mul_shift_add_const]
  rw [map_add, map_mul, c.seriesMap_X_eq_z, c.seriesMap_C, add_comm]

section Domain

variable [IsDomain (PreTilt A p)]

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
    have h1 := congrArg (WittVector.map res ∘ c.seriesMap) F.divXPowOrder.eq_X_mul_shift_add_const
    simp only [Function.comp_apply, map_add, map_mul, c.seriesMap_X_eq_z, c.seriesMap_C, hG,
      map_zero, hres_z, zero_mul, zero_add] at h1
    ext k
    simpa [map_coeff] using congrArg (fun w : WittVector p _ ↦ w.coeff k) h1.symm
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

end Domain

end TauCeti.Perfectoid.Chart
