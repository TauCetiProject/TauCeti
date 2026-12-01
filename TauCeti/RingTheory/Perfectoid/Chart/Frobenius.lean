/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.RingTheory.Perfectoid.Chart

import Mathlib.RingTheory.WittVector.Frobenius
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Perfectoid.Untilt
import TauCeti.RingTheory.PowerSeries.AdicHom
import TauCeti.RingTheory.WittVector.Teichmuller.Coeff

/-!
# Frobenius on the ring of a chart

Let `A` be a `p`-adically complete ring in which `p` is not a unit, with tilt `A♭ = PreTilt A p`,
and let `c : TauCeti.Perfectoid.Chart p A f` be a chart in `A_inf = W(A♭)` with constant ring
`Λ = W(frobeniusFixedSubring A♭ p f)`, uniformizer `z = [ϖ♭]`, Eisenstein element `E`, and
chart ring `S = range c.seriesMap ⊆ A_inf`.

From the chart axioms alone, `W(A♭)` is `(z)`-adically Hausdorff (`isHausdorff_span_z`). Using
this, the Witt-vector Frobenius `φ = WittVector.frobeniusEquiv p A♭` acts on chart power series by
applying Witt Frobenius to the coefficients and substituting `X ↦ X ^ p`. In particular, `φ`
preserves `c.S`, inducing a ring endomorphism `c.frobenius : c.S →+* c.S` and the shifted
Eisenstein elements `c.frobE n = (c.frobenius ^ n) ⟨c.E, c.E_mem_S⟩` satisfying
`z ∣ c.frobE n - p` in `c.S`.

## Main definitions

* `TauCeti.Perfectoid.Chart.frobenius`: the ring endomorphism `c.S →+* c.S` obtained by
  restricting `WittVector.frobeniusEquiv p (PreTilt A p)`.
* `TauCeti.Perfectoid.Chart.frobE`: the shifted Eisenstein element `φⁿ(E)` in `c.S`.

## Main results

* `TauCeti.Perfectoid.Chart.isHausdorff_span_z`: `W(A♭)` is `(c.z)`-adically Hausdorff.
* `TauCeti.Perfectoid.Chart.frobeniusEquiv_seriesMap`: `φ` acts on `c.seriesMap g` by applying
  Witt Frobenius to coefficients and `PowerSeries.expand p`.
* `TauCeti.Perfectoid.Chart.frobeniusEquiv_mem_S`: `c.S` is stable under `φ`.
* `TauCeti.Perfectoid.Chart.coe_frobenius_apply`, `TauCeti.Perfectoid.Chart.coe_frobenius_pow`,
  `TauCeti.Perfectoid.Chart.coe_frobE`: coercion lemmas back to `W(A♭)`.
* `TauCeti.Perfectoid.Chart.frobE_zero`, `TauCeti.Perfectoid.Chart.frobE_succ`: base-case and
  step equations for `c.frobE`.
* `TauCeti.Perfectoid.Chart.frobenius_z`, `TauCeti.Perfectoid.Chart.frobenius_pow_z`:
  `c.frobenius` sends `z` to `z ^ p` and its `n`-th iterate sends `z` to `z ^ p ^ n`.
* `TauCeti.Perfectoid.Chart.z_dvd_frobE_sub_p`: `⟨c.z, c.z_mem_S⟩ ∣ c.frobE n - p` in `c.S`.

## References

* M. Kisin, *Crystalline representations and F-crystals*, in *Algebraic geometry and number
  theory*, Progr. Math. 253 (2006).
* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Publ. Math. IHÉS 128 (2018),
  §4.
* Adapted from `New.Lift.Chart.frobEnd_seriesMap`, `New.Lift.Chart.φ`, `New.Lift.Chart.frobE`,
  and `New.Lift.Chart.z_dvd_frobE_sub_p` in `src/Lib/PadicHodge/Kisin/Charts.lean` of grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized
  from `O_C` to any `p`-adically complete ring `A` with `¬IsUnit (p : A)`.
-/

public section

open Ideal PowerSeries _root_.WittVector

namespace TauCeti.Perfectoid.Chart

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A] {f : ℕ} (c : Chart p A f)

/-- `W(PreTilt A p)` is `(c.z)`-adically Hausdorff for any chart `c`. -/
theorem isHausdorff_span_z : IsHausdorff (span {c.z}) (WittVector p (PreTilt A p)) where
  haus' x hx := by
    refine teichmullerCoeff_injective <| funext fun k ↦ PreTilt.ext fun m ↦ ?_
    have hz0 : (0 : WittVector p (PreTilt A p)).teichmullerCoeff k = 0 := by
      rw [teichmullerCoeff_eq_iff, zero_coeff,
        zero_pow (pow_ne_zero k (Nat.Prime.ne_zero Fact.out))]
    rw [hz0, map_zero, PreTilt.coeff_eq_mk_untilt_iterate]
    suffices h0 :
        (((_root_.frobeniusEquiv (PreTilt A p) p).symm^[m]) (x.teichmullerCoeff k)).untilt = 0 by
      rw [h0, map_zero]
    refine IsHausdorff.haus' (I := span {(p : A)}) _ fun r ↦ SModEq.zero.mpr ?_
    rw [Ideal.mem_span_singleton_pow_smul_top_iff]
    have hzn : teichmuller p (c.uniformizer ^ (p ^ m * c.e * r)) ∣ x := by
      simpa [c.z_def, map_pow] using
        (Ideal.mem_span_singleton_pow_smul_top_iff c.z x (p ^ m * c.e * r)).mp
          (SModEq.zero.mp (hx _))
    have hshift :
        (((_root_.frobeniusEquiv (PreTilt A p) p).symm^[m]) c.uniformizer) ^ (p ^ m * c.e * r) ∣
          ((_root_.frobeniusEquiv (PreTilt A p) p).symm^[m]) (x.teichmullerCoeff k) := by
      simpa [RingHom.coe_pow] using
        map_dvd ((_root_.frobeniusEquiv (PreTilt A p) p).symm.toRingHom ^ m)
          (teichmuller_dvd_iff.mp hzn k)
    obtain ⟨w, hw⟩ := hshift
    have hu_eq :
        (((_root_.frobeniusEquiv (PreTilt A p) p).symm^[m]) (x.teichmullerCoeff k)).untilt =
          (c.uniformizer.untilt ^ c.e) ^ r * w.untilt := by
      simpa [mul_assoc, pow_mul, PreTilt.untilt_iterate_frobeniusEquiv_symm_pow] using
        congrArg PreTilt.untilt hw
    exact (pow_dvd_pow_of_dvd c.natCast_dvd_untilt_uniformizer_pow r).trans ⟨w.untilt, hu_eq⟩

/-- The Witt-vector Frobenius `φ` acts on chart power series by applying Witt Frobenius to the
coefficients and substituting `X ^ p` for `X`. -/
theorem frobeniusEquiv_seriesMap
    (g : (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧) :
    frobeniusEquiv p (PreTilt A p) (c.seriesMap g) =
      c.seriesMap (PowerSeries.expand p (Nat.Prime.ne_zero Fact.out)
        (PowerSeries.map WittVector.frobenius g)) := by
  have := c.isHausdorff_span_z
  let F : (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧ →+*
      WittVector p (PreTilt A p) :=
    (frobeniusEquiv p (PreTilt A p)).toRingHom.comp c.seriesMap
  let G : (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧ →+*
      WittVector p (PreTilt A p) :=
    c.seriesMap.comp ((PowerSeries.expand p (Nat.Prime.ne_zero Fact.out)).toRingHom.comp
      (PowerSeries.map WittVector.frobenius))
  have hFX : F X = c.z ^ p := by
    simp [F, c.seriesMap_X_eq_z, c.z_def, WittVector.frobeniusEquiv_apply, frobenius_teichmuller]
  have hGX : G X = c.z ^ p := by
    simp [G, c.seriesMap_X_eq_z]
  have hC (a : WittVector p (frobeniusFixedSubring (PreTilt A p) p f)) : F (C a) = G (C a) := by
    simp only [F, G, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      PowerSeries.map_C, PowerSeries.expand_C, c.seriesMap_C, RingEquiv.toRingHom_eq_coe,
      WittVector.frobeniusEquiv_apply]
    exact (WittVector.map_frobenius (frobeniusFixedSubring (PreTilt A p) p f).subtype a).symm
  have hmem : F X ∈ span {c.z} := by
    rw [hFX, mem_span_singleton]
    exact dvd_pow_self c.z (Nat.Prime.ne_zero Fact.out)
  simpa [F, G] using RingHom.congr_fun
    (RingHom.ext_powerSeries_of_isHausdorff hC (hFX.trans hGX.symm) hmem) g

/-- The Frobenius `φ` of `W(A♭)` maps the chart ring `c.S` into itself. -/
theorem frobeniusEquiv_mem_S {x : WittVector p (PreTilt A p)} (hx : x ∈ c.S) :
    frobeniusEquiv p (PreTilt A p) x ∈ c.S := by
  obtain ⟨g, rfl⟩ := c.mem_S.mp hx
  rw [c.frobeniusEquiv_seriesMap g]
  exact c.seriesMap_mem_S _

/-- The ring endomorphism of `c.S` obtained by restricting `WittVector.frobeniusEquiv p A♭`. -/
noncomputable def frobenius : c.S →+* c.S :=
  ((frobeniusEquiv p (PreTilt A p)).toRingHom.comp c.S.subtype).codRestrict c.S
    fun s ↦ c.frobeniusEquiv_mem_S s.property

/-- Coercing `c.frobenius s` to `W(A♭)` applies `WittVector.frobeniusEquiv p A♭`. -/
@[simp]
theorem coe_frobenius_apply (s : c.S) :
    (c.frobenius s : WittVector p (PreTilt A p)) = frobeniusEquiv p (PreTilt A p) s := by
  rfl

/-- Coercing `(c.frobenius ^ n) s` to `W(A♭)` applies `WittVector.frobeniusEquiv p A♭ ^ n`. -/
@[simp]
theorem coe_frobenius_pow (n : ℕ) (s : c.S) :
    ((c.frobenius ^ n) s : WittVector p (PreTilt A p)) =
      (frobeniusEquiv p (PreTilt A p) ^ n) s := by
  simpa using Function.Semiconj.iterate_right c.coe_frobenius_apply n s

/-- `c.frobenius` raises the Teichmüller coordinate `z` to the `p`-th power. -/
@[simp]
theorem frobenius_z : c.frobenius ⟨c.z, c.z_mem_S⟩ = ⟨c.z, c.z_mem_S⟩ ^ p := by
  apply Subtype.ext
  simp [c.z_def, WittVector.frobeniusEquiv_apply, frobenius_teichmuller]

/-- Iterating `c.frobenius` `n` times sends `z` to `z ^ (p ^ n)`. -/
@[simp]
theorem frobenius_pow_z (n : ℕ) :
    (c.frobenius ^ n) ⟨c.z, c.z_mem_S⟩ = ⟨c.z, c.z_mem_S⟩ ^ p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc (c.frobenius ^ (n + 1)) ⟨c.z, c.z_mem_S⟩
        = c.frobenius ((c.frobenius ^ n) ⟨c.z, c.z_mem_S⟩) := by
          simp only [pow_succ', RingHom.mul_def, RingHom.comp_apply]
      _ = (c.frobenius ⟨c.z, c.z_mem_S⟩) ^ p ^ n := by rw [ih, map_pow]
      _ = (⟨c.z, c.z_mem_S⟩ ^ p) ^ p ^ n := by rw [frobenius_z]
      _ = ⟨c.z, c.z_mem_S⟩ ^ p ^ (n + 1) := by rw [← pow_mul, pow_succ']

/-- The shifted Eisenstein element `φⁿ(E)` in the chart ring `c.S`. -/
noncomputable def frobE (n : ℕ) : c.S :=
  (c.frobenius ^ n) ⟨c.E, c.E_mem_S⟩

/-- The `0`-th shifted Eisenstein element is `E`. -/
@[simp]
theorem frobE_zero : c.frobE 0 = ⟨c.E, c.E_mem_S⟩ := by
  simp [frobE]

/-- Stepping `c.frobE` applies `c.frobenius`. -/
theorem frobE_succ (n : ℕ) : c.frobE (n + 1) = c.frobenius (c.frobE n) := by
  simp [frobE, pow_succ', RingHom.mul_def]

/-- Coercing `c.frobE n` to `W(A♭)` yields `(WittVector.frobeniusEquiv p A♭ ^ n) c.E`. -/
@[simp]
theorem coe_frobE (n : ℕ) :
    (c.frobE n : WittVector p (PreTilt A p)) = (frobeniusEquiv p (PreTilt A p) ^ n) c.E :=
  c.coe_frobenius_pow n ⟨c.E, c.E_mem_S⟩

/-- In the chart ring `c.S`, `z` divides `φⁿ(E) - p` for every `n`. -/
theorem z_dvd_frobE_sub_p (n : ℕ) : ⟨c.z, c.z_mem_S⟩ ∣ c.frobE n - p := by
  have hzE : ⟨c.z, c.z_mem_S⟩ ∣ (⟨c.E, c.E_mem_S⟩ : c.S) - p := by
    have hEq : (⟨c.E, c.E_mem_S⟩ : c.S) - p =
        ⟨c.z, c.z_mem_S⟩ ^ c.e * ⟨c.seriesMap c.unitSeries, c.seriesMap_mem_S _⟩ := by
      apply Subtype.ext
      simp [c.E_def]
    rw [hEq]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ c.e_ne_zero) _
  have hmap := map_dvd (c.frobenius ^ n) hzE
  rw [frobenius_pow_z, map_sub, map_natCast] at hmap
  exact (dvd_pow_self _ (pow_ne_zero n (Nat.Prime.ne_zero Fact.out))).trans hmap

end TauCeti.Perfectoid.Chart
