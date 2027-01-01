/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.Algebra.CharP.Frobenius.Fixed
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.Basic
public import TauCeti.RingTheory.WittVector.Primitive.Basic
import TauCeti.RingTheory.AdicCompletion.Pow
import TauCeti.RingTheory.Perfectoid.FontaineTheta.RegularPair
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.Primitive.Torsion
import TauCeti.RingTheory.WittVector.Teichmuller.Coeff

/-!
# Charts in `A_inf`

Let `A` be a `p`-adically complete ring in which `p` is not a unit, `A♭ = PreTilt A p` its tilt,
`A_inf = W(A♭)` and `θ : A_inf → A` Fontaine's map. The motivating case is `A = O_C`, the valuation
ring of `ℂ_p`. For `f ≥ 1`, the *constants* `𝔽_{p^f} ⊆ A♭` are the elements fixed by the
`p ^ f`-power Frobenius (`TauCeti.frobeniusFixedSubring`), and `Λ = W(𝔽_{p^f})` maps into `A_inf`
by functoriality of Witt vectors. When `A` is a domain, `𝔽_{p^f}` is a finite field
(`TauCeti.isField_frobeniusFixedSubring`), with exactly `p ^ f` elements when `A♭` is absolutely
integrally closed, as it is for `A = O_C`
(`TauCeti.IsAbsolutelyIntegrallyClosed.natCard_frobeniusFixedSubring`).

A *chart* (`TauCeti.Perfectoid.Chart`) requires `f ≠ 0` and consists of a `Λ`-algebra map
`Λ⟦X⟧ → A_inf`, an element
`ϖ♭ ∈ A♭` with `X ↦ z = [ϖ♭]`, an integer `e ≥ 0` and a unit `A(X)` of `Λ⟦X⟧`, such that the image
`E = z ^ e A(z) + p` of `X ^ e A(X) + p` generates the kernel of `θ`. Its ring `S ⊆ A_inf` is the
image of `Λ⟦X⟧`. For `A = O_C` the condition on `E` says that `E` is a unit multiple of the period
`ξ` (`TauCeti.Perfectoid.Chart.associated_E_xi`). A chart stands in for the embedding
`W(k)⟦u⟧ → A_inf`, `u ↦ [π♭]`, attached to a uniformiser `π` of a `p`-adic field and compatible
`p`-power roots of it.

Applying `θ` to `E` gives `θ(z) ^ e θ(A(z)) = -p` with `θ(A(z))` a unit of `A`. Since `p` is not a
unit, this forces `e ≠ 0` and shows that `θ(z)`, and hence `z` and `ϖ♭`, are not units; so a
chart need not require `z` to be a nonunit, as this follows from the other conditions.

## Main definitions

* `TauCeti.Perfectoid.Chart`: a chart in `A_inf`.
* `TauCeti.Perfectoid.Chart.z`, `TauCeti.Perfectoid.Chart.E`, `TauCeti.Perfectoid.Chart.S`: the
  elements `z = [ϖ♭]` and `E = z ^ e A(z) + p` of `A_inf`, and the ring of the chart.

## Main results

* `TauCeti.Perfectoid.Chart.ext`: a chart is determined by its map, `e` and `A(X)`.
* `TauCeti.Perfectoid.Chart.ker_fontaineTheta_eq_span_E`: `E` generates the kernel of `θ`, and
  `TauCeti.Perfectoid.Chart.associated_E_of_isDistinguished`: `E` is a unit multiple of every
  distinguished element of the kernel.
* `TauCeti.Perfectoid.Chart.associated_E_xi_of_fontaineTheta_xi_eq_zero`: if `θ(ξ) = 0`, then `E` is
  a unit multiple of `ξ`; `TauCeti.Perfectoid.Chart.associated_E_xi` is the case of a primitive
  `p`-th root of unity in a domain `A`, such as `O_C`.
* `TauCeti.Perfectoid.Chart.ker_fontaineTheta_eq_span_xi`,
  `TauCeti.Perfectoid.Chart.ker_fontaineTheta_sup_span_natCast`: if `θ(ξ) = 0`, then `ξ` generates
  `ker θ`, and `ker θ + (p) = (p, ξ)`. If moreover `p, E` is weakly regular, then `ξ` is regular
  modulo `p` (`TauCeti.Perfectoid.Chart.isSMulRegular_xi`).
* `TauCeti.Perfectoid.Chart.associated_E_mul_frobeniusEquiv_symm_mu`: if `E` is a unit multiple of
  `ξ`, then `E φ⁻¹(μ)` is a unit multiple of `μ`.
* `TauCeti.Perfectoid.Chart.ker_fontaineThetaShifted_eq_span_frobeniusEquiv_pow_E`,
  `TauCeti.Perfectoid.Chart.frobeniusEquiv_pow_E_dvd_iff`: `φⁿ(E)` generates `ker θ_n`, so
  `φⁿ(E) ∣ a ↔ θ_n(a) = 0`.
* `TauCeti.Perfectoid.Chart.untilt_pow_mul_fontaineTheta_unitSeries`: `θ(z) ^ e θ(A(z)) = -p`,
  so `p ∣ θ(z) ^ e` (`TauCeti.Perfectoid.Chart.natCast_dvd_untilt_uniformizer_pow`).
* `TauCeti.Perfectoid.Chart.isAdicComplete_span_uniformizer`,
  `TauCeti.Perfectoid.Chart.isHausdorff_span_z`: `A♭` is `ϖ♭`-adically complete and `W(A♭)` is
  `z`-adically separated for every chart.
* `TauCeti.Perfectoid.Chart.isUnit_unitSeriesS`: `A(z)` is a unit of `S`.
* `TauCeti.Perfectoid.Chart.e_ne_zero`, `TauCeti.Perfectoid.Chart.not_isUnit_z`: `e ≠ 0` and `z`
  is not a unit.
* `TauCeti.Perfectoid.Chart.isDistinguished_E`: `E` is distinguished.
* `TauCeti.Perfectoid.Chart.isWeaklyRegular_natCast_E`: when `p` is a nonzerodivisor of `A`, the
  sequence `p, E` is weakly regular in `A_inf`.
* `TauCeti.Perfectoid.Chart.isWeaklyRegular_natCast_E_of_isPrimitiveRoot`: this holds in
  particular for a domain `A` with a primitive `p`-th root of unity.
* `TauCeti.Perfectoid.Chart.uniformizer_ne_zero`, `TauCeti.Perfectoid.Chart.z_ne_zero`:
  when `(p : A) ≠ 0`, both `ϖ♭` and `z` are nonzero.
  `TauCeti.Perfectoid.Chart.uniformizer_ne_zero_of_isWeaklyRegular` gives `ϖ♭ ≠ 0` when `p, E` is
  weakly regular in `A_inf`.
* `TauCeti.Perfectoid.Chart.z_dvd_E_sub_p`, `TauCeti.Perfectoid.Chart.z_pow_mem_span_natCast_E`,
  `TauCeti.Perfectoid.Chart.z_pow_mem_span_E_p`,
  `TauCeti.Perfectoid.Chart.seriesMap_eq_const_add_z_mul`,
  `TauCeti.Perfectoid.Chart.exists_eq_const_add_z_mul`:
  `z ∣ E - p`, `z ^ e ∈ (E, p)`, and every `s ∈ S` equals a constant in `Λ` plus `z * t`.
* `TauCeti.Perfectoid.Chart.z_dvd_of_dvd_natCast_mul`,
  `TauCeti.Perfectoid.Chart.z_dvd_of_dvd_E_mul`: `p` and `E` are regular modulo `z`.

## References

* M. Kisin, *Crystalline representations and F-crystals*, in *Algebraic geometry and number
  theory*, Progr. Math. 253 (2006), for the embedding `W(k)⟦u⟧ → A_inf`.
* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, Publ. Math. IHÉS 128 (2018),
  §4, for Breuil–Kisin rings inside `A_inf`.
* The definition follows `New.Lift.Chart` of the formal proof grh-lean
  (https://github.com/lsernau/grh-lean, `src/Lib/PadicHodge/Kisin/Charts.lean`, Apache 2.0,
  Copyright 2026 Anthropic, PBC), with the condition on `E` stated through the kernel of `θ`
  instead of a chosen `ξ`; `z_dvd_E_sub_p`, `z_pow_mem_span_E_p`, `seriesMap_eq_const_add_z_mul`,
  and `exists_eq_const_add_z_mul` are adapted from `New.Lift.Chart.z_dvd_E_sub_p`,
  `New.Lift.Chart.z_pow_mem_span`, and `New.Lift.Chart.exists_eq_const_add_z_mul` in the same file.
  `z_dvd_of_dvd_E_mul` is a step of `New.Lift.Chart.dvd_of_dvd_E_pow_mul` in
  `src/Lib/PadicHodge/Kisin/Bicommutant.lean` of the community Riemann Hypothesis project
  (https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
  descending from grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open PowerSeries WittVector

namespace TauCeti.Perfectoid

section Chart

variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (Ideal.span {(p : A)}) A]

/-- A *chart* in `A_inf = W(A♭)`, for `A♭ = PreTilt A p`, with constants `Λ = W(𝔽_{p^f})`, where
`𝔽_{p^f} ⊆ A♭` is the subring of elements fixed by the `p ^ f`-power Frobenius. It consists of a
`Λ`-algebra map `Λ⟦X⟧ → A_inf`, an element `ϖ♭ ∈ A♭` such that `X ↦ z = [ϖ♭]`, an integer
`e ≥ 0` and a unit `A(X)` of `Λ⟦X⟧`, such that the image `E` of `X ^ e A(X) + p` generates the
kernel of Fontaine's map `θ : A_inf → A`.

The image of `Λ⟦X⟧` is the ring `TauCeti.Perfectoid.Chart.S` of the chart. The conditions force
`e ≠ 0` and that `z` is not a unit (`TauCeti.Perfectoid.Chart.e_ne_zero`,
`TauCeti.Perfectoid.Chart.not_isUnit_z`). The constant-field exponent `f` is nonzero, so the
constants form a finite field when `A` is a domain. -/
structure Chart (f : ℕ) where
  /-- The constant-field exponent is positive. -/
  f_ne_zero : f ≠ 0
  /-- The map `Λ⟦X⟧ → A_inf` of the chart. -/
  seriesMap : (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧ →+*
    WittVector p (PreTilt A p)
  /-- The map of the chart is `Λ`-linear: on constants it is the inclusion `Λ → A_inf`. -/
  seriesMap_comp_C :
    seriesMap.comp C = WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype
  /-- The element `ϖ♭` of the tilt with `X ↦ [ϖ♭]`. For the chart of a uniformiser `π` of a
  `p`-adic field, `ϖ♭` is a compatible system of `p`-power roots of `π`. -/
  uniformizer : PreTilt A p
  /-- The map of the chart sends `X` to the Teichmüller lift `z = [ϖ♭]`. -/
  seriesMap_X : seriesMap X = teichmuller p uniformizer
  /-- The exponent `e` in `E = z ^ e A(z) + p`. -/
  e : ℕ
  /-- The unit `A(X)` in `E = z ^ e A(z) + p`. -/
  unitSeries : ((WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧)ˣ
  /-- The image `E = z ^ e A(z) + p` of `X ^ e A(X) + p` generates the kernel of `θ`. -/
  ker_fontaineTheta : RingHom.ker (fontaineTheta A p) =
    Ideal.span {teichmuller p uniformizer ^ e * seriesMap unitSeries + p}

namespace Chart

variable {p A} {f : ℕ} (c : Chart p A f)

/-- The element `z = [ϖ♭]` of `A_inf`, the image of `X` under the map of the chart. -/
noncomputable def z : WittVector p (PreTilt A p) :=
  teichmuller p c.uniformizer

/-- The element `E = z ^ e A(z) + p` of `A_inf`, the image of `X ^ e A(X) + p`. -/
noncomputable def E : WittVector p (PreTilt A p) :=
  c.z ^ c.e * c.seriesMap c.unitSeries + p

/-- The ring `S ⊆ A_inf` of the chart: the image of `Λ⟦X⟧`. -/
noncomputable def S : Subring (WittVector p (PreTilt A p)) :=
  c.seriesMap.range

/-- The element `z` is the Teichmüller lift of `ϖ♭`. -/
theorem z_def : c.z = teichmuller p c.uniformizer := (rfl)

/-- The element `E` is `z ^ e A(z) + p`. -/
theorem E_def : c.E = c.z ^ c.e * c.seriesMap c.unitSeries + p := (rfl)

/-- The ring of the chart is the image of `Λ⟦X⟧`. -/
theorem S_def : c.S = c.seriesMap.range := (rfl)

/-- The map of the chart sends a constant `a ∈ Λ` to its image in `A_inf`. -/
@[simp]
theorem seriesMap_C (a : WittVector p (frobeniusFixedSubring (PreTilt A p) p f)) :
    c.seriesMap (C a) = WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype a :=
  RingHom.congr_fun c.seriesMap_comp_C a

/-- The map of the chart sends `X` to `z`. -/
@[simp]
theorem seriesMap_X_eq_z : c.seriesMap X = c.z := by
  rw [c.seriesMap_X, z_def]

/-- The map of the chart sends `X ^ e A(X) + p` to `E`. -/
theorem seriesMap_X_pow_mul_add :
    c.seriesMap ((X : (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧) ^ c.e *
      c.unitSeries + p) = c.E := by
  rw [map_add, map_mul, map_pow, map_natCast, seriesMap_X_eq_z, E_def]

/-- **Extensionality for charts.** A chart is determined by its map, the exponent `e` and the unit
`A(X)`: the map determines `ϖ♭` as the zeroth Witt coordinate of the image of `X`. -/
@[ext]
theorem ext {c d : Chart p A f} (hmap : c.seriesMap = d.seriesMap) (he : c.e = d.e)
    (hA : c.unitSeries = d.unitSeries) : c = d := by
  have hϖ : c.uniformizer = d.uniformizer := by
    rw [← teichmuller_coeff_zero p c.uniformizer, ← teichmuller_coeff_zero p d.uniformizer,
      ← c.seriesMap_X, ← d.seriesMap_X, hmap]
  cases c
  cases d
  simp_all

/-- Membership in the ring of a chart: being the image of a power series. -/
@[simp]
theorem mem_S {x : WittVector p (PreTilt A p)} : x ∈ c.S ↔ ∃ g, c.seriesMap g = x := by
  rw [S_def, RingHom.mem_range]

/-- The image of a power series lies in the ring of the chart. -/
theorem seriesMap_mem_S (g : (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧) :
    c.seriesMap g ∈ c.S :=
  c.mem_S.mpr ⟨g, rfl⟩

/-- The unit power-series factor `A(z) = c.seriesMap c.unitSeries` as an element of `c.S`. -/
noncomputable def unitSeriesS : c.S :=
  ⟨c.seriesMap c.unitSeries, c.seriesMap_mem_S _⟩

/-- Coercing `c.unitSeriesS` to `W(A♭)` equals `c.seriesMap c.unitSeries`. -/
@[simp]
theorem coe_unitSeriesS :
    (c.unitSeriesS : WittVector p (PreTilt A p)) = c.seriesMap c.unitSeries := by
  simp [unitSeriesS]

/-- The factor `c.unitSeriesS = A(z)` is a unit in `c.S`. -/
theorem isUnit_unitSeriesS : IsUnit c.unitSeriesS :=
  c.unitSeries.isUnit.map (c.seriesMap.codRestrict c.S c.seriesMap_mem_S)

/-- The constants `Λ` lie in the ring of the chart. -/
theorem map_subtype_mem_S (a : WittVector p (frobeniusFixedSubring (PreTilt A p) p f)) :
    WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype a ∈ c.S :=
  c.seriesMap_C a ▸ c.seriesMap_mem_S (C a)

/-- The element `z` lies in the ring of the chart. -/
theorem z_mem_S : c.z ∈ c.S :=
  c.seriesMap_X_eq_z ▸ c.seriesMap_mem_S X

/-- The image of the chart generator `⟨c.z, c.z_mem_S⟩ : c.S` in `A_inf = W(A♭)` is the
Teichmüller lift `[c.uniformizer]`. -/
@[simp]
theorem algebraMap_z_S :
    algebraMap c.S (WittVector p (PreTilt A p)) ⟨c.z, c.z_mem_S⟩ = teichmuller p c.uniformizer := by
  simp [Algebra.algebraMap_eq_smul_one, Subring.smul_def, c.z_def]

/-- The element `E` lies in the ring of the chart. -/
theorem E_mem_S : c.E ∈ c.S :=
  c.seriesMap_X_pow_mul_add ▸ c.seriesMap_mem_S _

/-- **`E` generates the kernel of Fontaine's map.** -/
theorem ker_fontaineTheta_eq_span_E : RingHom.ker (fontaineTheta A p) = Ideal.span {c.E} := by
  rw [c.ker_fontaineTheta, E_def, z_def]

/-- For a chart `c`, `φⁿ(c.E)` generates the kernel of the `n`-fold shifted Fontaine map `θ_n`. -/
theorem ker_fontaineThetaShifted_eq_span_frobeniusEquiv_pow_E (n : ℕ) :
    RingHom.ker (TauCeti.WittVector.fontaineThetaShifted A p n) =
      Ideal.span {(frobeniusEquiv p (PreTilt A p) ^ n) c.E} :=
  TauCeti.WittVector.ker_fontaineThetaShifted_eq_span_frobeniusEquiv_pow
    c.ker_fontaineTheta_eq_span_E n

/-- For a chart `c`, `φⁿ(c.E)` divides `a` in `W(A♭)` if and only if `θ_n(a) = 0`. -/
theorem frobeniusEquiv_pow_E_dvd_iff (n : ℕ) {a : WittVector p (PreTilt A p)} :
    (frobeniusEquiv p (PreTilt A p) ^ n) c.E ∣ a ↔
      TauCeti.WittVector.fontaineThetaShifted A p n a = 0 :=
  TauCeti.WittVector.frobeniusEquiv_pow_dvd_iff_fontaineThetaShifted_eq_zero
    c.ker_fontaineTheta_eq_span_E n

/-- Fontaine's map kills `E`. -/
@[simp]
theorem fontaineTheta_E : fontaineTheta A p c.E = 0 := by
  rw [← RingHom.mem_ker, ker_fontaineTheta_eq_span_E]
  exact Ideal.mem_span_singleton_self c.E

/-- Fontaine's map sends `z = [ϖ♭]` to the untilt of `ϖ♭`. -/
@[simp]
theorem fontaineTheta_z : fontaineTheta A p c.z = c.uniformizer.untilt := by
  rw [z_def, fontaineTheta_teichmuller]

/-- Fontaine's map sends the unit `A(z)` to a unit of `A`. -/
theorem isUnit_fontaineTheta_unitSeries :
    IsUnit (fontaineTheta A p (c.seriesMap c.unitSeries)) :=
  (c.unitSeries.isUnit.map c.seriesMap).map (fontaineTheta A p)

/-- **The equation of a chart in `A`.** Applying Fontaine's map to `E` gives
`θ(z) ^ e θ(A(z)) = -p`, where `θ(z)` is the untilt of `ϖ♭` and `θ(A(z))` is a unit of `A`
(`TauCeti.Perfectoid.Chart.isUnit_fontaineTheta_unitSeries`). -/
theorem untilt_pow_mul_fontaineTheta_unitSeries :
    c.uniformizer.untilt ^ c.e * fontaineTheta A p (c.seriesMap c.unitSeries) = -p := by
  have h := c.fontaineTheta_E
  rw [E_def, map_add, map_mul, map_pow, map_natCast, fontaineTheta_z] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The chart equation `θ(z) ^ e θ(A(z)) = -p` shows that `p` divides `ϖ♭♯ ^ e` in `A`. -/
theorem natCast_dvd_untilt_uniformizer_pow : (p : A) ∣ c.uniformizer.untilt ^ c.e :=
  c.isUnit_fontaineTheta_unitSeries.dvd_mul_right.mp
    (c.untilt_pow_mul_fontaineTheta_unitSeries ▸ dvd_neg.mpr dvd_rfl)

/-- Every chart makes the tilt `A♭` `ϖ♭`-adically complete, since `p ∣ ϖ♭♯ ^ e`. -/
instance isAdicComplete_span_uniformizer :
    IsAdicComplete (Ideal.span {c.uniformizer}) (PreTilt A p) :=
  PreTilt.isAdicComplete_span_singleton_of_dvd_untilt_pow c.natCast_dvd_untilt_uniformizer_pow

/-- Every chart makes `W(A♭)` `z`-adically separated: `A♭` is `ϖ♭`-adically separated, so
`WittVector.isHausdorff_span_p_teichmuller` gives `(p, z)`-adic and hence `z`-adic
separatedness. -/
instance isHausdorff_span_z : IsHausdorff (Ideal.span {c.z}) (WittVector p (PreTilt A p)) := by
  have := isHausdorff_span_p_teichmuller (p := p) c.uniformizer
  have hle : Ideal.span {c.z} ≤
      Ideal.span {(p : WittVector p (PreTilt A p)), teichmuller p c.uniformizer} :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (c.z_def ▸ Ideal.subset_span (by simp)))
  exact IsHausdorff.of_le hle

/-- The untilt of `ϖ♭` is not a unit of `A`: otherwise `-p = θ(z) ^ e θ(A(z))` would be one. -/
theorem not_isUnit_untilt_uniformizer : ¬IsUnit c.uniformizer.untilt := fun h ↦
  (Fact.out : ¬IsUnit (p : A)) <| (IsUnit.neg_iff _).mp <|
    c.untilt_pow_mul_fontaineTheta_unitSeries ▸ (h.pow c.e).mul c.isUnit_fontaineTheta_unitSeries

/-- The element `ϖ♭` is not a unit of the tilt. -/
theorem not_isUnit_uniformizer : ¬IsUnit c.uniformizer := fun h ↦
  c.not_isUnit_untilt_uniformizer (h.map PreTilt.untilt)

/-- **The element `z` is not a unit of `A_inf`.** -/
theorem not_isUnit_z : ¬IsUnit c.z := fun h ↦
  c.not_isUnit_untilt_uniformizer (c.fontaineTheta_z ▸ h.map (fontaineTheta A p))

/-- **The exponent of a chart is nonzero.** For `e = 0` the equation of the chart would make
`-p = θ(A(z))` a unit of `A`. -/
theorem e_ne_zero : c.e ≠ 0 := fun he ↦ by
  have h := c.untilt_pow_mul_fontaineTheta_unitSeries
  rw [he, pow_zero, one_mul] at h
  exact (Fact.out : ¬IsUnit (p : A))
    ((IsUnit.neg_iff _).mp (h ▸ c.isUnit_fontaineTheta_unitSeries))

/-- The element `E = z ^ e A(z) + p` of a chart is distinguished. -/
theorem isDistinguished_E : c.E.IsDistinguished := by
  rw [c.E_def, c.z_def, add_comm, ← map_pow (teichmuller p)]
  exact WittVector.isDistinguished_p_add_teichmuller_mul_of_isAdicComplete
    ((Ideal.span {c.uniformizer}).pow_mem_of_mem (Ideal.mem_span_singleton_self _) c.e
      (Nat.pos_of_ne_zero c.e_ne_zero)) _

/-- When `(p : A) ≠ 0`, the uniformizer `ϖ♭` of a chart is nonzero. -/
theorem uniformizer_ne_zero (hp : (p : A) ≠ 0) : c.uniformizer ≠ 0 := by
  intro h0
  have h := c.untilt_pow_mul_fontaineTheta_unitSeries
  rw [h0, PreTilt.untilt_zero, zero_pow c.e_ne_zero, zero_mul] at h
  exact hp (neg_eq_zero.mp h.symm)

/-- If `p, E` is weakly regular in `A_inf`, then the uniformizer `ϖ♭` of the chart is nonzero. -/
theorem uniformizer_ne_zero_of_isWeaklyRegular
    (hpE : RingTheory.Sequence.IsWeaklyRegular (WittVector p (PreTilt A p))
      [(p : WittVector p (PreTilt A p)), c.E]) : c.uniformizer ≠ 0 := by
  intro h0
  have hE : c.E = p := by
    rw [c.E_def, c.z_def, h0, teichmuller_zero, zero_pow c.e_ne_zero, zero_mul, zero_add]
  have h := (RingTheory.Sequence.isWeaklyRegular_singleton_iff _ _).mp
    ((RingTheory.Sequence.isWeaklyRegular_cons_iff _ _ _).mp hpE).2
  -- `E · 1 = p · 1`, so regularity of `E` modulo `p` gives `1 ∈ p A_inf`
  obtain ⟨y, -, hy⟩ := isSMulRegular_quotSMulTop_iff.mp h 1 1 (by rw [hE])
  exact (Fact.out : ¬IsUnit (p : A)) (by
    simpa using (IsUnit.of_mul_eq_one y hy).map (fontaineTheta A p))

/-- If `p` is a nonzerodivisor of `A`, then `p, E` is a weakly regular sequence in `A_inf`. -/
theorem isWeaklyRegular_natCast_E (hp : IsSMulRegular A (p : A)) :
    RingTheory.Sequence.IsWeaklyRegular (WittVector p (PreTilt A p))
      [(p : WittVector p (PreTilt A p)), c.E] :=
  isWeaklyRegular_natCast_of_ker_fontaineTheta_eq_span c.ker_fontaineTheta_eq_span_E
    c.isDistinguished_E.mem_nonZeroDivisors hp

/-- If a domain `A` contains a primitive `p`-th root of unity, then `p ≠ 0` in `A`, so `p, E` is a
weakly regular sequence in `A_inf`. -/
theorem isWeaklyRegular_natCast_E_of_isPrimitiveRoot [IsDomain A] {ζ : A}
    (hζ : IsPrimitiveRoot ζ p) :
    RingTheory.Sequence.IsWeaklyRegular (WittVector p (PreTilt A p))
      [(p : WittVector p (PreTilt A p)), c.E] :=
  have := hζ.neZero'
  c.isWeaklyRegular_natCast_E (IsRegular.of_ne_zero (NeZero.ne (p : A))).left.isSMulRegular

/-- When `(p : A) ≠ 0`, the Teichmüller element `z = [ϖ♭]` of a chart is nonzero. -/
theorem z_ne_zero (hp : (p : A) ≠ 0) : c.z ≠ 0 :=
  c.z_def ▸ teichmuller_ne_zero p (c.uniformizer_ne_zero hp)

/-- The element `z` divides `E - p` in `W(A♭)`. -/
theorem z_dvd_E_sub_p : c.z ∣ c.E - p := by
  rw [c.E_def, add_sub_cancel_right]
  exact dvd_mul_of_dvd_left (dvd_pow_self c.z c.e_ne_zero) _

/-- `p` is regular modulo `z` in `A_inf`: if `z ∣ p x`, then `z ∣ x`. -/
theorem z_dvd_of_dvd_natCast_mul {x : WittVector p (PreTilt A p)} (h : c.z ∣ p * x) :
    c.z ∣ x := by
  rw [z_def] at h ⊢
  exact teichmuller_dvd_mul_natCast_pow_iff.mp (by rwa [pow_one, mul_comm])

/-- `E` is regular modulo `z` in `A_inf`: if `z ∣ E x`, then `z ∣ x`. -/
theorem z_dvd_of_dvd_E_mul {x : WittVector p (PreTilt A p)} (h : c.z ∣ c.E * x) : c.z ∣ x := by
  refine c.z_dvd_of_dvd_natCast_mul ?_
  have := dvd_sub h (c.z_dvd_E_sub_p.mul_right x)
  rwa [← sub_mul, sub_sub_cancel] at this

/-- The power `z ^ e` lies in the ideal `(p, E)` of the ring of the chart. -/
theorem z_pow_mem_span_natCast_E :
    (⟨c.z, c.z_mem_S⟩ : c.S) ^ c.e ∈ Ideal.span {(p : c.S), ⟨c.E, c.E_mem_S⟩} := by
  have h : (⟨c.E, c.E_mem_S⟩ : c.S) - p = ⟨c.z, c.z_mem_S⟩ ^ c.e * c.unitSeriesS :=
    Subtype.ext (by simp [c.E_def])
  rw [← Ideal.mul_unit_mem_iff_mem _ c.isUnit_unitSeriesS, ← h]
  exact sub_mem (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))

/-- The power `z ^ e` lies in the ideal `(E, p)` of `W(A♭)`. -/
theorem z_pow_mem_span_E_p : c.z ^ c.e ∈ Ideal.span {c.E, (p : WittVector p (PreTilt A p))} := by
  simpa [Ideal.map_span, Set.image_pair, Set.pair_comm] using
    Ideal.mem_map_of_mem c.S.subtype c.z_pow_mem_span_natCast_E

/-- The image of a power series `F ∈ Λ⟦X⟧` under `c.seriesMap` decomposes as the image of its
constant term plus `c.z` times the image of its shifted series. -/
theorem seriesMap_eq_const_add_z_mul
    (F : (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧) :
    c.seriesMap F =
      WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype (constantCoeff F) +
        c.z * c.seriesMap (PowerSeries.mk fun n ↦ coeff (n + 1) F) := by
  conv_lhs => rw [F.eq_X_mul_shift_add_const]
  rw [map_add, map_mul, c.seriesMap_X_eq_z, c.seriesMap_C, add_comm]

/-- Every element of the chart ring `S` is a constant in `Λ` plus `z` times an element of `S`. -/
theorem exists_eq_const_add_z_mul {s : WittVector p (PreTilt A p)} (hs : s ∈ c.S) :
    ∃ (a : WittVector p (frobeniusFixedSubring (PreTilt A p) p f))
      (t : WittVector p (PreTilt A p)),
      t ∈ c.S ∧
        s = WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype a + c.z * t := by
  obtain ⟨F, rfl⟩ := c.mem_S.mp hs
  exact ⟨constantCoeff F, c.seriesMap (PowerSeries.mk fun n ↦ coeff (n + 1) F),
    c.seriesMap_mem_S _, c.seriesMap_eq_const_add_z_mul F⟩

/-- The chart power-series map restricted in codomain to the chart ring `c.S`. -/
noncomputable def seriesMapS :
    (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧ →+* c.S :=
  (RingEquiv.subringCongr c.S_def.symm).toRingHom.comp c.seriesMap.rangeRestrict

/-- Coercing `c.seriesMapS F` to `W(A♭)` equals `c.seriesMap F`. -/
@[simp]
theorem coe_seriesMapS (F : (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧) :
    (c.seriesMapS F : WittVector p (PreTilt A p)) = c.seriesMap F := by
  rfl

/-- `c.seriesMapS` is surjective onto `c.S`. -/
theorem seriesMapS_surjective : Function.Surjective c.seriesMapS :=
  (RingEquiv.subringCongr c.S_def.symm).surjective.comp c.seriesMap.rangeRestrict_surjective

/-- `c.seriesMapS` sends `X` to `⟨c.z, c.z_mem_S⟩`. -/
@[simp]
theorem seriesMapS_X : c.seriesMapS X = ⟨c.z, c.z_mem_S⟩ :=
  Subtype.ext c.seriesMap_X_eq_z

/-- `E` is a unit multiple of every distinguished element of the kernel of Fontaine's map. -/
theorem associated_E_of_isDistinguished {x : WittVector p (PreTilt A p)}
    (hx : fontaineTheta A p x = 0) (hd : x.IsDistinguished) : Associated c.E x :=
  associated_of_ker_fontaineTheta_eq_span_of_isDistinguished c.ker_fontaineTheta_eq_span_E hx hd

/-- If Fontaine's map kills `ξ`, then `E` is a unit multiple of `ξ`. -/
theorem associated_E_xi_of_fontaineTheta_xi_eq_zero {ε : PreTilt A p}
    (hξ : fontaineTheta A p (xi p ε) = 0) : Associated c.E (xi p ε) :=
  c.associated_E_of_isDistinguished hξ <| ε.isDistinguished_xi <| by
    simpa using (PreTilt.untilt_iterate_frobeniusEquiv_symm_pow ε 1).trans
      (PreTilt.untilt_eq_one_of_fontaineTheta_xi_eq_zero hξ)

/-- **`E` is a unit multiple of `ξ`.** For a domain `A`, for instance the valuation ring `O_C` of a
complete perfectoid nonarchimedean field, and `ε ∈ A♭` such that the untilt of `ε ^ (1 / p)` is a
primitive `p`-th root of unity, the element `E` of a chart is a unit multiple of the period `ξ`
attached to `ε`. -/
theorem associated_E_xi [IsDomain A] (ε : PreTilt A p)
    (hε : IsPrimitiveRoot (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε)) p) :
    Associated c.E (xi p ε) :=
  c.associated_E_xi_of_fontaineTheta_xi_eq_zero (PreTilt.fontaineTheta_xi_eq_zero ε hε)

section Kernel

variable {ε : PreTilt A p} (hξ : fontaineTheta A p (xi p ε) = 0)

include c hξ

/-- If `θ` kills `ξ`, then `ξ` generates the kernel of `θ`. -/
theorem ker_fontaineTheta_eq_span_xi :
    RingHom.ker (fontaineTheta A p) = Ideal.span {xi p ε} := by
  obtain ⟨u, hu⟩ := c.associated_E_xi_of_fontaineTheta_xi_eq_zero hξ
  rw [c.ker_fontaineTheta_eq_span_E, ← hu, Ideal.span_singleton_mul_right_unit u.isUnit]

/-- If `θ` kills `ξ`, then `ker θ + (p) = (p, ξ)`. -/
theorem ker_fontaineTheta_sup_span_natCast :
    RingHom.ker (fontaineTheta A p) ⊔ Ideal.span {(p : WittVector p (PreTilt A p))} =
      Ideal.span {(p : WittVector p (PreTilt A p)), xi p ε} := by
  rw [c.ker_fontaineTheta_eq_span_xi hξ, sup_comm, ← Ideal.span_insert]

/-- If `p, E` is weakly regular and `θ` kills `ξ`, then `ξ` is regular modulo `p`. -/
theorem isSMulRegular_xi
    (hpE : RingTheory.Sequence.IsWeaklyRegular (WittVector p (PreTilt A p))
      [(p : WittVector p (PreTilt A p)), c.E]) :
    IsSMulRegular (WittVector p (PreTilt A p) ⧸ Ideal.span {(p : WittVector p (PreTilt A p))})
      (xi p ε) := by
  have hdvd := (c.associated_E_xi_of_fontaineTheta_xi_eq_zero hξ).symm.dvd
  have h := (hpE.of_dvd_right hdvd).isSMulRegular_quotient_pow_smul_top_left 1
  rwa [pow_one, smul_eq_mul, Ideal.mul_top] at h

end Kernel

/-- If `E` is a unit multiple of `ξ`, then `E φ⁻¹(μ)` is a unit multiple of `μ = ξ φ⁻¹(μ)`. -/
theorem associated_E_mul_frobeniusEquiv_symm_mu {ε : PreTilt A p}
    (hE : Associated c.E (xi p ε)) :
    Associated (c.E * (WittVector.frobeniusEquiv p (PreTilt A p)).symm (mu p ε)) (mu p ε) := by
  conv_rhs => rw [mu_eq_xi_mul_frobeniusEquiv_symm p ε]
  exact hE.mul_right _

end Chart

end Chart

end TauCeti.Perfectoid
