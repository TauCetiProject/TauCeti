/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.Action
public import TauCeti.RingTheory.Perfectoid.AMax.AwayPeriod

import TauCeti.Algebra.Group.Action.MulDistribMulAction
import TauCeti.RingTheory.Localization.Action

/-!
# Group actions on `B_max`

Let a monoid `G` act on a perfect ring `S` of characteristic `p`, and let `ε : S` be such that `G`
acts on `B⁺_max` (`TauCeti.Perfectoid.BMaxPlus.mapMonoidHom`). When every `g` carries the period
`t = log[ε]` of `B⁺_max` to a unit of `B_max = B⁺_max[1/t]`, the action extends uniquely to
`B_max`. The extended action is `ℤ_p`-linear and commutes with Frobenius.

The main example is `S = 𝓞_ℂ_[p]♭` with the action of `Gal(PadicAlgCl p / K)`, for `ε` a compatible
system of primitive `p`-power roots of unity: `σ` multiplies `t` by the value `χ(σ)` of the
cyclotomic character, so the condition holds
(`TauCeti.PadicComplexInt.isUnit_algebraMap_mapMonoidHom_period`).

## Main definitions

* `TauCeti.Perfectoid.BMaxAwayPeriod.mapMonoidHom`: the action on `B_max`, as a monoid homomorphism
  to its ring endomorphisms.
* `TauCeti.Perfectoid.BMaxAwayPeriod.mulSemiringAction`: the same action as a `MulSemiringAction`.
* `TauCeti.Perfectoid.BMaxAwayPeriod.mulSemiringActionComp`: the action of a monoid `Γ` through a
  homomorphism `j : Γ →* G`.
* `TauCeti.Perfectoid.BMaxAwayPeriod.frobeniusPowMapMonoidHom`: the action of `ℕ × G` on `B_max`,
  `(n, g) ↦ φ ^ n ∘ g`, as a monoid homomorphism to its ring endomorphisms.

## Main results

* `TauCeti.Perfectoid.BMaxAwayPeriod.mapMonoidHom_mk'_spec`: the action on a fraction `x / tⁿ`.
* `TauCeti.Perfectoid.BMaxAwayPeriod.smulDistribClass`: the map `B⁺_max → B_max` is equivariant.
* `TauCeti.Perfectoid.BMaxAwayPeriod.smulCommClass_padicInt`,
  `TauCeti.Perfectoid.BMaxAwayPeriod.smulCommClass_padic`: the action is `ℤ_p`-linear and
  `ℚ_p`-linear.
* `TauCeti.Perfectoid.BMaxAwayPeriod.mapMonoidHom_unique`: an action on `B_max` by ring
  endomorphisms extending the action on `B⁺_max` is `mapMonoidHom`.
* `TauCeti.Perfectoid.BMaxAwayPeriod.frobenius_mapMonoidHom`: the action commutes with Frobenius.
* `TauCeti.Perfectoid.BMaxAwayPeriod.frobenius_pow_comp_mapMonoidHom_comp`: composing a group action
  followed by a Frobenius power with another such map multiplies the group elements and adds the
  Frobenius exponents.
* `TauCeti.Perfectoid.BMaxAwayPeriod.mapMonoidHom_periodUnit_zpow`: if `g` multiplies `t` by
  `a ∈ ℤ_pˣ`, then it multiplies `t ^ c` by `a ^ c`.
* `TauCeti.Perfectoid.BMaxAwayPeriod.zpow_smul_mapMonoidHom_periodUnit_zpow_neg`: in that case
  `a ^ c • g (t ^ (-c)) = t ^ (-c)`.

## Provenance

The action corresponds to `New.Period.actBmax` in
`src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descending from `grh-lean`, https://github.com/lsernau/grh-lean.

The composition formula adapts the scalar part of `New.Period.linearFrob_mul` in
`src/Lib/PadicHodge/Crystalline/Regularity.lean` of the same repository.

The bundled action `frobeniusPowMapMonoidHom` is modelled on `WittVector.frobeniusPowSMulHom` in
`TauCeti/RingTheory/WittVector/Action.lean`, which packages the same operators `φ ^ n ∘ g` on Witt
vectors with `MonoidHom.noncommCoprod`.

## References

* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  148 (1998), §III.
-/

public section

open _root_.WittVector

namespace TauCeti.Perfectoid.BMaxAwayPeriod

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  [Algebra ℤ_[p] (WittVector p S)] {G : Type*} [Monoid G] [MulSemiringAction G S] {ε : S}
  (hG : ∀ g : G, g • xi p ε ∈ Ideal.span {(p : WittVector p S), xi p ε})
  (ht : ∀ g : G, IsUnit (algebraMap (BMaxPlus p ε) (BMaxAwayPeriod p ε)
    (BMaxPlus.mapMonoidHom hG g (toBMaxPlus p ε (bCrisPlusPeriod p ε)))))

/-- The action of `G` on `B_max = B⁺_max[1/t]` by ring endomorphisms, extending its action on
`B⁺_max`, when every `g` carries `t` to a unit of `B_max`. -/
noncomputable def mapMonoidHom : G →* (BMaxAwayPeriod p ε →+* BMaxAwayPeriod p ε) :=
  letI := BMaxPlus.mulSemiringAction hG
  TauCeti.IsLocalization.localizationRingEnd
    (S := Submonoid.powers (toBMaxPlus p ε (bCrisPlusPeriod p ε))) (BMaxAwayPeriod p ε) <| by
      rintro g ⟨_, n, rfl⟩
      simpa only [BMaxPlus.smul_def, map_pow] using (ht g).pow n

/-- On `B⁺_max` the action on `B_max` is the action on `B⁺_max`. -/
@[simp]
theorem mapMonoidHom_algebraMap (g : G) (x : BMaxPlus p ε) :
    mapMonoidHom hG ht g (algebraMap (BMaxPlus p ε) (BMaxAwayPeriod p ε) x) =
      algebraMap (BMaxPlus p ε) (BMaxAwayPeriod p ε) (BMaxPlus.mapMonoidHom hG g x) := by
  let := BMaxPlus.mulSemiringAction hG
  rw [mapMonoidHom, TauCeti.IsLocalization.localizationRingEnd_algebraMap, BMaxPlus.smul_def]

/-- On `W(S)` the action on `B_max` is the action on Witt vectors. -/
@[simp]
theorem mapMonoidHom_algebraMap_wittVector (g : G) (a : WittVector p S) :
    mapMonoidHom hG ht g (algebraMap (WittVector p S) (BMaxAwayPeriod p ε) a) =
      algebraMap (WittVector p S) (BMaxAwayPeriod p ε) (g • a) := by
  rw [IsScalarTower.algebraMap_apply (WittVector p S) (BMaxPlus p ε) (BMaxAwayPeriod p ε),
    IsScalarTower.algebraMap_apply (WittVector p S) (AMax p ε) (BMaxPlus p ε),
    mapMonoidHom_algebraMap, BMaxPlus.mapMonoidHom_algebraMap, AMax.mapMonoidHom_algebraMap,
    ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

/-- An action of `G` on `B_max` by ring endomorphisms extending the action on `B⁺_max` is
`mapMonoidHom`. -/
theorem mapMonoidHom_unique (ρ : G →* (BMaxAwayPeriod p ε →+* BMaxAwayPeriod p ε))
    (hρ : ∀ (g : G) (x : BMaxPlus p ε), ρ g (algebraMap (BMaxPlus p ε) (BMaxAwayPeriod p ε) x) =
      algebraMap (BMaxPlus p ε) (BMaxAwayPeriod p ε) (BMaxPlus.mapMonoidHom hG g x)) :
    mapMonoidHom hG ht = ρ := by
  let := BMaxPlus.mulSemiringAction hG
  exact TauCeti.IsLocalization.localizationRingEnd_unique _ _ ρ fun g x ↦ by
    rw [hρ, BMaxPlus.smul_def]

/-- The action of `g` on a fraction `x / s` of `B_max`, `s` a power of `t`, is the element `v` with
`g • x = (g • s) v`. -/
theorem mapMonoidHom_mk'_spec (g : G) (x : BMaxPlus p ε)
    (s : Submonoid.powers (toBMaxPlus p ε (bCrisPlusPeriod p ε))) (v : BMaxAwayPeriod p ε) :
    mapMonoidHom hG ht g (IsLocalization.mk' (BMaxAwayPeriod p ε) x s) = v ↔
      algebraMap (BMaxPlus p ε) (BMaxAwayPeriod p ε) (BMaxPlus.mapMonoidHom hG g x) =
        algebraMap (BMaxPlus p ε) (BMaxAwayPeriod p ε) (BMaxPlus.mapMonoidHom hG g s) * v := by
  let := BMaxPlus.mulSemiringAction hG
  rw [mapMonoidHom, TauCeti.IsLocalization.localizationRingEnd_mk'_spec, BMaxPlus.smul_def,
    BMaxPlus.smul_def]

/-- The action on `B_max` commutes with Frobenius. -/
@[simp]
theorem frobenius_mapMonoidHom (g : G) (x : BMaxAwayPeriod p ε) :
    frobenius p ε (mapMonoidHom hG ht g x) = mapMonoidHom hG ht g (frobenius p ε x) := by
  refine RingHom.congr_fun (f := (frobenius p ε).comp (mapMonoidHom hG ht g))
    (g := (mapMonoidHom hG ht g).comp (frobenius p ε)) ?_ x
  exact IsLocalization.ringHom_ext (Submonoid.powers (toBMaxPlus p ε (bCrisPlusPeriod p ε)))
    (RingHom.ext fun y ↦ by simp)

/-- **The action of `ℕ × G` on `B_max`**: the monoid `ℕ × G`, with `ℕ` written multiplicatively,
acts on `B_max` by ring endomorphisms, `(n, g)` acting by `φ ^ n ∘ g` with `φ` the Frobenius. This
is an action because `φ` commutes with the action of `G`. -/
noncomputable def frobeniusPowMapMonoidHom :
    Multiplicative ℕ × G →* (BMaxAwayPeriod p ε →+* BMaxAwayPeriod p ε) :=
  MonoidHom.noncommCoprod (powersHom _ (frobenius p ε)) (mapMonoidHom hG ht) fun n g ↦ by
    rw [powersHom_apply]
    exact Commute.pow_left (RingHom.ext (frobenius_mapMonoidHom hG ht g)) n.toAdd

/-- `(n, g) ∈ ℕ × G` acts on `B_max` by `φ ^ n ∘ g`. -/
@[simp]
theorem frobeniusPowMapMonoidHom_apply (x : Multiplicative ℕ × G) :
    frobeniusPowMapMonoidHom hG ht x =
      (frobenius p ε ^ x.1.toAdd).comp (mapMonoidHom hG ht x.2) := by
  rw [frobeniusPowMapMonoidHom, MonoidHom.noncommCoprod_apply, powersHom_apply, RingHom.mul_def]

/-- On the localized period ring, maps given by a group action followed by a Frobenius power
compose by multiplying the group elements and adding the Frobenius exponents. This is
multiplicativity of `frobeniusPowMapMonoidHom`, stated for composition of ring homomorphisms. -/
theorem frobenius_pow_comp_mapMonoidHom_comp (s t : G) (m n : ℕ) :
    ((frobenius p ε ^ m).comp (mapMonoidHom hG ht s)).comp
        ((frobenius p ε ^ n).comp (mapMonoidHom hG ht t)) =
      (frobenius p ε ^ (m + n)).comp (mapMonoidHom hG ht (s * t)) := by
  simpa [RingHom.mul_def] using
    (map_mul (frobeniusPowMapMonoidHom hG ht) (.ofAdd m, s) (.ofAdd n, t)).symm

/-- The action on `B_max` fixes the image of `ℤ_p`. -/
@[simp]
theorem mapMonoidHom_algebraMap_padicInt (g : G) (c : ℤ_[p]) :
    mapMonoidHom hG ht g (algebraMap ℤ_[p] (BMaxAwayPeriod p ε) c) =
      algebraMap ℤ_[p] (BMaxAwayPeriod p ε) c := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] (BMaxPlus p ε) (BMaxAwayPeriod p ε),
    mapMonoidHom_algebraMap, BMaxPlus.mapMonoidHom_algebraMap_padicInt]

/-- The action of `G` on `B_max` by ring endomorphisms extending its action on `B⁺_max`, when every
`g` carries `t` to a unit of `B_max`. -/
@[instance_reducible]
noncomputable def mulSemiringAction : MulSemiringAction G (BMaxAwayPeriod p ε) :=
  MulSemiringAction.compHom (BMaxAwayPeriod p ε) (mapMonoidHom hG ht)

/-- The action on `B_max` is given by `mapMonoidHom`. -/
theorem smul_def (g : G) (x : BMaxAwayPeriod p ε) :
    letI := mulSemiringAction hG ht
    g • x = mapMonoidHom hG ht g x :=
  (rfl)

/-- The map `B⁺_max → B_max` is equivariant. -/
theorem smulDistribClass :
    letI := BMaxPlus.mulSemiringAction hG
    letI := mulSemiringAction hG ht
    SMulDistribClass G (BMaxPlus p ε) (BMaxAwayPeriod p ε) :=
  letI := BMaxPlus.mulSemiringAction hG
  letI := mulSemiringAction hG ht
  ⟨fun g a x ↦ by
    have h (b : BMaxPlus p ε) (y : BMaxAwayPeriod p ε) : b • y = algebraMap _ _ b * y :=
      Algebra.smul_def b y
    rw [smul_def, smul_def, BMaxPlus.smul_def, h, h, map_mul, mapMonoidHom_algebraMap]⟩

/-- The action on `B_max` is `ℤ_p`-linear. -/
theorem smulCommClass_padicInt :
    letI := mulSemiringAction hG ht
    SMulCommClass G ℤ_[p] (BMaxAwayPeriod p ε) :=
  letI := mulSemiringAction hG ht
  ⟨fun g c x ↦ by
    have h (y : BMaxAwayPeriod p ε) : c • y = algebraMap _ _ c * y := Algebra.smul_def c y
    rw [smul_def, smul_def, h, h, map_mul, mapMonoidHom_algebraMap_padicInt]⟩

/-- The action on `B_max` fixes the image of `ℚ_p`. -/
@[simp]
theorem mapMonoidHom_algebraMap_padic (g : G) (c : ℚ_[p]) :
    mapMonoidHom hG ht g (algebraMap ℚ_[p] (BMaxAwayPeriod p ε) c) =
      algebraMap ℚ_[p] (BMaxAwayPeriod p ε) c :=
  -- A ring endomorphism fixing `ℤ_p` fixes its localization `ℚ_p`.
  (({ toRingHom := mapMonoidHom hG ht g,
      commutes' := mapMonoidHom_algebraMap_padicInt hG ht g } :
      BMaxAwayPeriod p ε →ₐ[ℤ_[p]] BMaxAwayPeriod p ε).extendScalarsOfIsLocalization ℚ_[p]
    (Submonoid.powers (p : ℤ_[p]))).commutes c

/-- The action on `B_max` is `ℚ_p`-linear. -/
theorem smulCommClass_padic :
    letI := mulSemiringAction hG ht
    SMulCommClass G ℚ_[p] (BMaxAwayPeriod p ε) :=
  letI := mulSemiringAction hG ht
  ⟨fun g c x ↦ by
    have h (y : BMaxAwayPeriod p ε) : c • y = algebraMap _ _ c * y := Algebra.smul_def c y
    rw [smul_def, smul_def, h, h, map_mul, mapMonoidHom_algebraMap_padic]⟩

/-- If `g` multiplies `t` by `a ∈ ℤ_pˣ`, then it multiplies `t ^ c` by `a ^ c` for `c : ℤ`. -/
theorem mapMonoidHom_periodUnit_zpow {g : G} {a : ℤ_[p]ˣ}
    (ha : BMaxPlus.mapMonoidHom hG g (toBMaxPlus p ε (bCrisPlusPeriod p ε)) =
      algebraMap ℤ_[p] (BMaxPlus p ε) a * toBMaxPlus p ε (bCrisPlusPeriod p ε)) (c : ℤ) :
    mapMonoidHom hG ht g ((periodUnit p ε ^ c : (BMaxAwayPeriod p ε)ˣ) : BMaxAwayPeriod p ε) =
      algebraMap ℤ_[p] (BMaxAwayPeriod p ε) ((a ^ c : ℤ_[p]ˣ) : ℤ_[p]) *
        ((periodUnit p ε ^ c : (BMaxAwayPeriod p ε)ˣ) : BMaxAwayPeriod p ε) := by
  let := mulSemiringAction hG ht
  have h : g • (periodUnit p ε : BMaxAwayPeriod p ε) =
      (algebraMap ℤ_[p] (BMaxAwayPeriod p ε)).toMonoidHom a * periodUnit p ε := by
    rw [smul_def, coe_periodUnit, mapMonoidHom_algebraMap, ha, map_mul,
      ← IsScalarTower.algebraMap_apply]
    rfl
  exact TauCeti.smul_val_zpow_eq_map_zpow_mul (G := G) (u := a) (t := periodUnit p ε)
    (algebraMap ℤ_[p] (BMaxAwayPeriod p ε)).toMonoidHom h c

/-- If `g` multiplies `t` by `a ∈ ℤ_pˣ`, then `a ^ c • g (t ^ (-c)) = t ^ (-c)`. -/
theorem zpow_smul_mapMonoidHom_periodUnit_zpow_neg {g : G} {a : ℤ_[p]ˣ}
    (ha : BMaxPlus.mapMonoidHom hG g (toBMaxPlus p ε (bCrisPlusPeriod p ε)) =
      algebraMap ℤ_[p] (BMaxPlus p ε) a * toBMaxPlus p ε (bCrisPlusPeriod p ε)) (c : ℤ) :
    ((a ^ c : ℤ_[p]ˣ) : ℤ_[p]) • mapMonoidHom hG ht g
        ((periodUnit p ε ^ (-c) : (BMaxAwayPeriod p ε)ˣ) : BMaxAwayPeriod p ε) =
      ((periodUnit p ε ^ (-c) : (BMaxAwayPeriod p ε)ˣ) : BMaxAwayPeriod p ε) := by
  have h (b : ℤ_[p]) (y : BMaxAwayPeriod p ε) : b • y = algebraMap _ _ b * y :=
    Algebra.smul_def b y
  rw [mapMonoidHom_periodUnit_zpow hG ht ha, h, ← mul_assoc, ← map_mul, ← Units.val_mul,
    ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, map_one, one_mul]

section Comp

variable {Γ : Type*} [Monoid Γ] (j : Γ →* G)

/-- The action of `Γ` on `B_max` through a homomorphism `j : Γ →* G`. -/
@[instance_reducible]
noncomputable def mulSemiringActionComp : MulSemiringAction Γ (BMaxAwayPeriod p ε) :=
  MulSemiringAction.compHom (BMaxAwayPeriod p ε) ((mapMonoidHom hG ht).comp j)

/-- `γ` acts on `B_max` as `j γ`. -/
theorem mulSemiringActionComp_smul_def (γ : Γ) (x : BMaxAwayPeriod p ε) :
    letI := mulSemiringActionComp hG ht j
    γ • x = mapMonoidHom hG ht (j γ) x :=
  (rfl)

/-- The action on `B_max` through `j` is `ℤ_p`-linear. -/
theorem smulCommClass_mulSemiringActionComp :
    letI := mulSemiringActionComp hG ht j
    SMulCommClass Γ ℤ_[p] (BMaxAwayPeriod p ε) :=
  letI := mulSemiringAction hG ht
  haveI := smulCommClass_padicInt hG ht
  letI := mulSemiringActionComp hG ht j
  ⟨fun γ ↦ smul_comm (j γ)⟩

/-- The action on `B_max` through `j` is `ℚ_p`-linear. -/
theorem smulCommClass_mulSemiringActionComp_padic :
    letI := mulSemiringActionComp hG ht j
    SMulCommClass Γ ℚ_[p] (BMaxAwayPeriod p ε) :=
  letI := mulSemiringAction hG ht
  haveI := smulCommClass_padic hG ht
  letI := mulSemiringActionComp hG ht j
  ⟨fun γ ↦ smul_comm (j γ)⟩

end Comp

end TauCeti.Perfectoid.BMaxAwayPeriod
