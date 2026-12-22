/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Chart.Constants

import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.PowerSeries.Weierstrass.Eisenstein

/-!
# The Eisenstein polynomial of a chart

Let `c : TauCeti.Perfectoid.Chart p A f` be a chart in `A_inf = W(A♭)`, with constant ring
`Λ = W(frobeniusFixedSubring (PreTilt A p) p f)`, `z = [ϖ♭]`, exponent `e` and unit series
`A(X)`, so that `E = z ^ e A(z) + p` generates the kernel of Fontaine's map `θ`. When `A♭` is a
domain, `Λ` is a complete discrete valuation ring with uniformizer `p`, and Weierstrass preparation
writes

```text
X ^ e A(X) + p = P(X) U(X),    U a unit of Λ⟦X⟧,
```

with `P ∈ Λ[X]` monic, of degree `e` and Eisenstein at `(p)`; in particular `P ≡ X ^ e` modulo
`p` and `P(0)` is `p` times a unit of `Λ`. Applying the map of the chart, `E` is a unit multiple
of `P(z)`, so `θ(P(z)) = 0`: the untilt `θ(z) = ϖ♭♯` is a root of the image of `P` under
`θ|_Λ = TauCeti.Perfectoid.Chart.thetaConst`.

Conversely, a monic Eisenstein polynomial killed by `θ` at a Teichmüller lift gives a chart
(`TauCeti.Perfectoid.Chart.exists_of_isEisensteinAt`).

## Main results

* `TauCeti.Perfectoid.Chart.exists_isEisensteinAt_mul_unit`: when `A♭` is a domain,
  `X ^ e A(X) + p = P * U` with `P` monic, Eisenstein at `(p)` and of degree `e`, and `U` a unit.
* `TauCeti.Perfectoid.Chart.associated_E_seriesMap`: for any such factorization, `E` is a unit
  multiple of `P(z)`.
* `TauCeti.Perfectoid.Chart.fontaineTheta_seriesMap_eq_zero`,
  `TauCeti.Perfectoid.Chart.isRoot_map_thetaConst_untilt`: `θ(P(z)) = 0`, and `ϖ♭♯ = θ(z)` is a
  root of the image of `P` under `θ|_Λ`.

## References

* M. Kisin, *Crystalline representations and F-crystals*, in *Algebraic geometry and number
  theory*, Progr. Math. 253 (2006), for the embedding `W(k)⟦u⟧ → A_inf` and the Eisenstein
  polynomial of a uniformiser.
* L. Washington, *Introduction to Cyclotomic Fields*, second edition, GTM 83, §7.1,
  Theorem 7.3 (Weierstrass preparation).
* The formal proof whose route is followed is the folder `grh` of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207
  (`Lib/PadicHodge/Kisin/Charts.lean`, `New.Lift.Chart`).
-/

public section

open Ideal IsLocalRing PowerSeries _root_.WittVector

namespace TauCeti.Perfectoid.Chart

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A] {f : ℕ} (c : Chart p A f)

local notation "Λ" => WittVector p (frobeniusFixedSubring (PreTilt A p) p f)

/-- **The Eisenstein polynomial of a chart.** When `A♭` is a domain, Weierstrass preparation writes
`X ^ e A(X) + p = P * U` over the constant ring `Λ` of the chart, with `U` a unit of `Λ⟦X⟧` and
`P` a monic polynomial of degree `e` that is Eisenstein at `(p)`. -/
theorem exists_isEisensteinAt_mul_unit [IsDomain (PreTilt A p)] :
    ∃ (P : Polynomial Λ) (U : Λ⟦X⟧ˣ), P.Monic ∧ P.IsEisensteinAt (span {(p : Λ)}) ∧
      P.natDegree = c.e ∧ (X : Λ⟦X⟧) ^ c.e * c.unitSeries + p = (P : Λ⟦X⟧) * U := by
  let : Field (frobeniusFixedSubring (PreTilt A p) p f) :=
    (isField_frobeniusFixedSubring (A := PreTilt A p) (p := p) c.f_ne_zero).toField
  let : PerfectRing (frobeniusFixedSubring (PreTilt A p) p f) p :=
    perfectRing_frobeniusFixedSubring (PreTilt A p) p f c.f_ne_zero
  have hirr : Irreducible (p : Λ) := WittVector.irreducible p
  have : IsAdicComplete (maximalIdeal Λ) Λ := by
    rw [hirr.maximalIdeal_eq]
    infer_instance
  rw [← hirr.maximalIdeal_eq, ← map_natCast C]
  exact exists_isEisensteinAt_X_pow_mul_add_C_eq c.e c.unitSeries
    (hirr.maximalIdeal_eq ▸ mem_span_singleton_self _) hirr.notMem_maximalIdeal_sq

variable {c} {P : Polynomial (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))}
  {U : (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧ˣ}

/-- If `X ^ e A(X) + p = P * U` with `U` a unit of `Λ⟦X⟧`, then `E = z ^ e A(z) + p` is a unit
multiple of `P(z)`. -/
theorem associated_E_seriesMap
    (h : (X : Λ⟦X⟧) ^ c.e * c.unitSeries + p = (P : Λ⟦X⟧) * (U : Λ⟦X⟧)) :
    Associated c.E (c.seriesMap P) := by
  rw [← c.seriesMap_X_pow_mul_add, h, map_mul]
  exact associated_mul_unit_left _ _ (U.isUnit.map c.seriesMap)

/-- If `X ^ e A(X) + p = P * U` with `U` a unit of `Λ⟦X⟧`, then Fontaine's map kills `P(z)`. -/
theorem fontaineTheta_seriesMap_eq_zero
    (h : (X : Λ⟦X⟧) ^ c.e * c.unitSeries + p = (P : Λ⟦X⟧) * (U : Λ⟦X⟧)) :
    fontaineTheta A p (c.seriesMap P) = 0 := by
  rw [← RingHom.mem_ker, c.ker_fontaineTheta_eq_span_E, mem_span_singleton]
  exact (associated_E_seriesMap h).dvd

/-- If `X ^ e A(X) + p = P * U` with `U` a unit of `Λ⟦X⟧`, then the untilt `θ(z) = ϖ♭♯` is a root
of the image of `P` under `θ|_Λ`. -/
theorem isRoot_map_thetaConst_untilt
    (h : (X : Λ⟦X⟧) ^ c.e * c.unitSeries + p = (P : Λ⟦X⟧) * (U : Λ⟦X⟧)) :
    (P.map (thetaConst p A f)).IsRoot c.uniformizer.untilt := by
  have hC : (fontaineTheta A p).comp (c.seriesMap.comp C) = thetaConst p A f :=
    RingHom.ext fun a ↦ by simp
  have h0 := fontaineTheta_seriesMap_eq_zero h
  -- Write `P(z)` as the evaluation of `P` at `z` and push `θ` through it.
  rw [← Polynomial.eval₂_C_X_eq_coe, Polynomial.hom_eval₂, Polynomial.hom_eval₂, hC,
    c.seriesMap_X_eq_z, fontaineTheta_z] at h0
  rwa [Polynomial.IsRoot.def, Polynomial.eval_map]

end TauCeti.Perfectoid.Chart
