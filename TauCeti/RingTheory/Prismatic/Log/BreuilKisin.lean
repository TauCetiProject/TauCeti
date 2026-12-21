/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.BreuilKisin.Prism
public import TauCeti.RingTheory.Prismatic.Crystalline
public import TauCeti.RingTheory.Prismatic.Log.Teichmuller
public import TauCeti.RingTheory.WittVector.KisinMap

/-!
# The Breuil–Kisin prelog prism

Let `k` be a perfect field of characteristic `p` and `E ∈ W(k)[u]` an Eisenstein polynomial at
`(p)` of positive degree. The **Breuil–Kisin prelog prism** is `(W(k)⟦u⟧, (E), ℕ)` with the
prelog structure `n ↦ u ^ n` and `δ_log = 0` (Koshikawa, Example 3.4 (4);
`TauCeti.PrelogPrism.breuilKisin`): the Breuil–Kisin prism `TauCeti.Prism.breuilKisin` with the
rank-one `δ_log`-structure `TauCeti.BreuilKisin.deltaLogStructure` of the chart, on whose image
`δ` vanishes since `φ(u) = u ^ p`. It is the base of the logarithmic prismatic cohomology of
semistable formal schemes over `O_K`, for `E` the Eisenstein polynomial of a uniformizer `π`.

It is related to the other standard prelog prisms by two maps of prelog prisms (Koshikawa,
Example 1.3 and Example 3.4).

* Setting `u = 0` maps it to the crystalline zero chart `(W(k), (p), ℕ → W(k), 1 ↦ 0)`
  (`TauCeti.PrelogPrism.Hom.constantCoeff`), the identity on `ℕ`; this is a map of prelog prisms
  because `E(0) ∈ (p)`. By rigidity `(E)` generates `(p)` in `W(k)`.
* For a perfect ring `R` of characteristic `p`, complete for the `ϖ`-adic filtration of some
  `ϖ ∈ R`, and a ring homomorphism `σ : k →+* R`, the Kisin map `W(k)⟦u⟧ → W(R)`, `u ↦ [ϖ]`
  (`TauCeti.WittVector.kisinMap`), together with `ℕ → R`, `n ↦ ϖ ^ n`, maps it to the
  Teichmüller prelog prism `(W(R), J, R)` of any prism `(W(R), J)` with `E([ϖ]) ∈ J`
  (`TauCeti.PrelogPrism.Hom.kisinMap`). For `R = O_C♭`, `ϖ = π♭` a compatible system of `p`-power
  roots of `π`, and `(W(R), J) = (A_inf, ker θ)`, this is the map `u ↦ [π♭]` to the prelog prism
  `(A_inf, ker θ, O_C♭)`: the condition `θ(E([π♭])) = E(π) = 0` is
  `TauCeti.WittVector.fontaineTheta_comp_kisinMap`. For a submonoid `S ∋ ϖ` of `R` the same ring
  map lands in the Teichmüller prelog prism `(W(R), J, S)`
  (`TauCeti.PrelogPrism.Hom.kisinMapSubmonoid`); for `S = O_C♭∖{0}` this is the map `u ↦ [π♭]`
  to `(A_inf, ker θ, O_C♭∖{0})`.

## Main definitions

* `TauCeti.PrelogPrism.breuilKisin`: the Breuil–Kisin prelog prism `(W(k)⟦u⟧, (E), ℕ)`.
* `TauCeti.PrelogPrism.Hom.constantCoeff`: the map `u ↦ 0` to `(W(k), (p), ℕ → W(k), 1 ↦ 0)`.
* `TauCeti.PrelogPrism.Hom.kisinMap`: the map `u ↦ [ϖ]` to a Teichmüller prelog prism on `W(R)`.
* `TauCeti.PrelogPrism.Hom.kisinMapSubmonoid`: the map `u ↦ [ϖ]` to the Teichmüller prelog prism
  on a submonoid `S ∋ ϖ` of `R`.

## Main results

* `TauCeti.PrelogPrism.isRankOne_breuilKisin`: the Breuil–Kisin prelog prism has rank one.
* `TauCeti.PrelogPrism.map_ideal_breuilKisin_le_iff`: a ring map out of `W(k)⟦u⟧` carries `(E)`
  into `J` exactly when it sends `E` into `J`.

## References

* T. Koshikawa, *Logarithmic prismatic cohomology I*, Example 1.3 and §3, Example 3.4.
* M. Kisin, *Crystalline representations and F-crystals*, in *Algebraic geometry and number
  theory*, Progr. Math. 253 (2006), §1.1.1.
-/

public section

noncomputable section

open scoped PowerSeries

namespace TauCeti

open DeltaRing

namespace PrelogPrism

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
  {E : Polynomial (WittVector p k)}
  (hE : E.IsEisensteinAt (Ideal.span {(p : WittVector p k)})) (hE₀ : 0 < E.natDegree)

/-- **The Breuil–Kisin prelog prism** `(W(k)⟦u⟧, (E), ℕ → W(k)⟦u⟧, n ↦ u ^ n)` for a perfect
field `k` of characteristic `p` and an Eisenstein polynomial `E` at `(p)` of positive degree, with
`δ_log = 0` (Koshikawa, Example 3.4 (4)). -/
def breuilKisin : PrelogPrism p (BreuilKisin.prelogChart p k) where
  toDeltaLogStructure := BreuilKisin.deltaLogStructure p k
  toPrism := Prism.breuilKisin hE hE₀

@[simp]
theorem toPrism_breuilKisin : (breuilKisin hE hE₀).toPrism = Prism.breuilKisin hE hE₀ :=
  (rfl)

@[simp]
theorem toDeltaLogStructure_breuilKisin :
    (breuilKisin hE hE₀).toDeltaLogStructure = BreuilKisin.deltaLogStructure p k :=
  (rfl)

/-- The Breuil–Kisin prelog prism has rank one. -/
theorem isRankOne_breuilKisin : (breuilKisin hE hE₀).IsRankOne :=
  BreuilKisin.isRankOne_deltaLogStructure p k

/-- A ring homomorphism out of `W(k)⟦u⟧` carries the ideal `(E)` of the Breuil–Kisin prelog prism
into an ideal `J` exactly when it sends `E` into `J`. -/
theorem map_ideal_breuilKisin_le_iff {B : Type*} [CommRing B] (f : (WittVector p k)⟦X⟧ →+* B)
    (J : Ideal B) : (breuilKisin hE hE₀).ideal.map f ≤ J ↔ f E ∈ J := by
  simp [Prism.breuilKisin_ideal, Ideal.map_span, Ideal.span_le]

namespace Hom

/-- **The map `u ↦ 0`** from the Breuil–Kisin prelog prism `(W(k)⟦u⟧, (E), ℕ)` to the crystalline
zero chart `(W(k), (p), ℕ → W(k), 1 ↦ 0)`, the identity on `ℕ` (Koshikawa, Example 1.3). It is a
map of prelog prisms since `E(0) ∈ (p)`. -/
def constantCoeff :
    Hom (breuilKisin hE hE₀) (PrelogPrism.zeroChart (Prism.wittVector (p := p) (k := k))) where
  ringHom := PowerSeries.constantCoeff
  monoidHom := MonoidHom.id _
  map_delta := constantCoeff_delta_powerSeries_wittVector
  apply_monoidHom n := by simp
  deltaLog_monoidHom n := by simp
  map_ideal_le := (map_ideal_breuilKisin_le_iff hE hE₀ _ _).2 (by simpa using hE.mem hE₀)

@[simp]
theorem constantCoeff_ringHom : (constantCoeff hE hE₀).ringHom = PowerSeries.constantCoeff :=
  (rfl)

@[simp]
theorem constantCoeff_monoidHom : (constantCoeff hE hE₀).monoidHom = MonoidHom.id _ :=
  (rfl)

end Hom

section KisinMap

variable {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p] (σ : k →+* R) (ϖ : R)
  [IsAdicComplete (Ideal.span {ϖ}) R]

/-- **The Kisin map `u ↦ [ϖ]` of prelog prisms** from the Breuil–Kisin prelog prism
`(W(k)⟦u⟧, (E), ℕ)` to the Teichmüller prelog prism `(W(R), J, R)` of a prism `(W(R), J)` with
`E([ϖ]) ∈ J`, the monoid map being `n ↦ ϖ ^ n` (Koshikawa, Example 1.3). For `(A_inf, ker θ)`,
`ϖ = π♭` and `E` the Eisenstein polynomial of `π`, this is the map `u ↦ [π♭]`. -/
def Hom.kisinMap (Q : Prism p (WittVector p R)) (hQ : WittVector.kisinMap p σ ϖ E ∈ Q.ideal) :
    Hom (breuilKisin hE hE₀) (teichmuller Q) where
  ringHom := WittVector.kisinMap p σ ϖ
  monoidHom := powersHom R ϖ
  map_delta := (WittVector.isDeltaMap_kisinMap σ ϖ).map_delta
  apply_monoidHom n := by simp
  deltaLog_monoidHom n := by simp
  map_ideal_le := (map_ideal_breuilKisin_le_iff hE hE₀ _ _).2 (by simpa using hQ)

variable (Q : Prism p (WittVector p R)) (hQ : WittVector.kisinMap p σ ϖ E ∈ Q.ideal)

@[simp]
theorem Hom.kisinMap_ringHom :
    (Hom.kisinMap hE hE₀ σ ϖ Q hQ).ringHom = WittVector.kisinMap p σ ϖ :=
  (rfl)

@[simp]
theorem Hom.kisinMap_monoidHom : (Hom.kisinMap hE hE₀ σ ϖ Q hQ).monoidHom = powersHom R ϖ :=
  (rfl)

/-- **The Kisin map `u ↦ [ϖ]` into the Teichmüller prelog prism on a submonoid** `S ∋ ϖ`: the map
of prelog prisms from the Breuil–Kisin prelog prism `(W(k)⟦u⟧, (E), ℕ)` to `(W(R), J, S)`, for a
prism `(W(R), J)` with `E([ϖ]) ∈ J`, the monoid map being `n ↦ ϖ ^ n` (Koshikawa, Example 1.3). For
a domain `R = O_C♭`, `ϖ = π♭` and `S = nonZeroDivisors R`, this is the map `u ↦ [π♭]` to
`(A_inf, ker θ, O_C♭∖{0})` with `ℕ → O_C♭∖{0}`, `1 ↦ π♭`. -/
def Hom.kisinMapSubmonoid (S : Submonoid R) (hϖ : ϖ ∈ S) :
    Hom (breuilKisin hE hE₀) (teichmullerSubmonoid Q S) where
  ringHom := WittVector.kisinMap p σ ϖ
  monoidHom := powersHom S ⟨ϖ, hϖ⟩
  map_delta := (WittVector.isDeltaMap_kisinMap σ ϖ).map_delta
  apply_monoidHom n := by simp
  deltaLog_monoidHom n := by simp
  map_ideal_le := (map_ideal_breuilKisin_le_iff hE hE₀ _ _).2 (by simpa using hQ)

variable (S : Submonoid R) (hϖ : ϖ ∈ S)

@[simp]
theorem Hom.kisinMapSubmonoid_ringHom :
    (Hom.kisinMapSubmonoid hE hE₀ σ ϖ Q hQ S hϖ).ringHom = WittVector.kisinMap p σ ϖ :=
  (rfl)

@[simp]
theorem Hom.kisinMapSubmonoid_monoidHom :
    (Hom.kisinMapSubmonoid hE hE₀ σ ϖ Q hQ S hϖ).monoidHom = powersHom S ⟨ϖ, hϖ⟩ :=
  (rfl)

end KisinMap

end PrelogPrism

end TauCeti
