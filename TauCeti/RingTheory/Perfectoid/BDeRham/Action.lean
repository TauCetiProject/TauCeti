/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Localization.Action
public import TauCeti.RingTheory.Perfectoid.BDeRham.Map
public import TauCeti.RingTheory.Perfectoid.PreTilt.Action

/-!
# Group actions on `B_dR⁺` and `B_dR`

Let a monoid `G` act on a `p`-adically complete commutative ring `R` by ring endomorphisms, with `p`
not a unit of `R`. By functoriality of `B_dR⁺` (`TauCeti.bDeRhamPlusMap`), `G` acts on
`B_dR⁺ = BDeRhamPlus R p` by ring endomorphisms, `g` acting by `bDeRhamPlusMap p g`. When `G` is a
group, each `g` acts on `R` by a ring isomorphism, which carries the kernel of `θ` onto the kernel
of `θ`, so the action extends to Mathlib's `B_dR = BDeRham R p` (`TauCeti.bDeRhamMap`). It carries a
generator `t` of the kernel of `θ` on `B_dR⁺` to another generator (an associate of `t` when
`B_dR⁺` is a domain), so it preserves the filtration `Fil^n = t^n B_dR⁺` of `B_dR`.

In the main example the absolute Galois group of `ℚ_p` acts on the valuation ring of `ℂ_p`.

## Main definitions

* `TauCeti.bDeRhamPlusMapMonoidHom`, `TauCeti.bDeRhamMapMonoidHom`: `g ↦ bDeRhamPlusMap p g` and
  `g ↦ bDeRhamMap p g`, monoid homomorphisms from `G` to the ring endomorphisms of `B_dR⁺` and
  `B_dR`.
* `BDeRhamPlus.instMulSemiringAction`, `BDeRham.instMulSemiringAction`: the
  actions of `G` on `B_dR⁺` and, for a group `G`, on `B_dR`.
* `TauCeti.bDeRhamFilSMul`: for a group `G`, the action of `g ∈ G` on `Filⁿ`, semilinear over its
  action on `B_dR⁺`.

## Main results

* `BDeRham.instSMulCommClassPadic`: the action on `B_dR` is `ℚ_p`-linear.
* `BDeRhamPlus.smul_toBDeRhamPlus`, `TauCeti.fontaineThetaBDeRhamPlus_smul`,
  `BDeRham.smul_algebraMap_eq_algebraMap_smul`: the maps `W(R♭) → B_dR⁺`, `θ : B_dR⁺ → R[1/p]` and
  `B_dR⁺ → B_dR` are equivariant.
* `BDeRham.instSMulDistribClass`: the action on `B_dR` is semilinear over the action on `B_dR⁺`.
* `TauCeti.ker_fontaineThetaBDeRhamPlus_eq_span_smul`,
  `TauCeti.associated_smul_of_ker_fontaineThetaBDeRhamPlus_eq_span`: `G` carries a generator of the
  kernel of `θ` on `B_dR⁺` to a generator, an associate when `B_dR⁺` is a domain.
* `TauCeti.smul_mem_bDeRhamFil`: `G` preserves the filtration of `B_dR`.
* `TauCeti.bDeRhamFilSMul_one`, `TauCeti.bDeRhamFilSMul_mul`: the maps `TauCeti.bDeRhamFilSMul`
  form a group action on `Filⁿ`.

## Provenance

Corresponds to the actions `New.Period.actBdRPlus` and `New.Period.actBdR` in
`src/Lib/PadicHodge/PeriodRings/DeRhamPeriods.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descending from `grh-lean`, https://github.com/lsernau/grh-lean.
Here they are constructed for any group acting on `R` and for Mathlib's `BDeRham`, from the
functoriality `bDeRhamPlusMap`, following `PreTilt.instMulSemiringAction`.

## References

* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), 485–571.
* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque **223** (1994), 59–111.
-/

public section

open Ideal

namespace TauCeti

variable (p : ℕ) [Fact p.Prime] {G R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (span {(p : R)}) R]

section Monoid

variable [Monoid G] [MulSemiringAction G R]

variable (G R) in
/-- A monoid acting on `R` by ring endomorphisms maps to the ring endomorphisms of
`B_dR⁺ = BDeRhamPlus R p`: `g` goes to the map `bDeRhamPlusMap p g` induced by `g`. -/
noncomputable def bDeRhamPlusMapMonoidHom : G →* (BDeRhamPlus R p →+* BDeRhamPlus R p) where
  toFun g := bDeRhamPlusMap p (MulSemiringAction.toRingHom G R g)
  map_one' := by
    rw [RingHom.one_def, ← bDeRhamPlusMap_id]
    exact congrArg (bDeRhamPlusMap p) (RingHom.ext (one_smul G))
  map_mul' g h := by
    rw [RingHom.mul_def, ← bDeRhamPlusMap_comp]
    exact congrArg (bDeRhamPlusMap p) (RingHom.ext (mul_smul g h))

@[simp]
theorem bDeRhamPlusMapMonoidHom_apply (g : G) :
    bDeRhamPlusMapMonoidHom p G R g = bDeRhamPlusMap p (MulSemiringAction.toRingHom G R g) :=
  (rfl)

/-- A monoid acting on `R` by ring endomorphisms acts on `B_dR⁺ = BDeRhamPlus R p` by ring
endomorphisms: `g` acts by the map `bDeRhamPlusMap p g` induced by `g`. -/
noncomputable instance _root_.BDeRhamPlus.instMulSemiringAction :
    MulSemiringAction G (BDeRhamPlus R p) :=
  MulSemiringAction.compHom (BDeRhamPlus R p) (bDeRhamPlusMapMonoidHom p G R)

theorem _root_.BDeRhamPlus.smul_def (g : G) (x : BDeRhamPlus R p) :
    g • x = bDeRhamPlusMap p (MulSemiringAction.toRingHom G R g) x :=
  (rfl)

/-- The map `W(R♭) → B_dR⁺` is equivariant. -/
@[simp]
theorem _root_.BDeRhamPlus.smul_toBDeRhamPlus (g : G) (w : WittVector p (PreTilt R p)) :
    g • toBDeRhamPlus R p w = toBDeRhamPlus R p (g • w) := by
  rw [BDeRhamPlus.smul_def, bDeRhamPlusMap_toBDeRhamPlus, WittVector.smul_def,
    PreTilt.toRingHom_eq_map]

/-- Fontaine's map `θ : B_dR⁺ → R[1/p]` is equivariant. -/
@[simp]
theorem fontaineThetaBDeRhamPlus_smul (g : G) (x : BDeRhamPlus R p) :
    fontaineThetaBDeRhamPlus R p (g • x) = Localization.awayNatCastMap p
      (MulSemiringAction.toRingHom G R g) (fontaineThetaBDeRhamPlus R p x) :=
  fontaineThetaBDeRhamPlus_bDeRhamPlusMap p _ x

end Monoid

section Group

variable [Group G] [MulSemiringAction G R]

/-- The map induced by `g ∈ G` carries the kernel of `θ` on `W(R♭)[1/p]` onto itself. -/
theorem map_ker_fontaineThetaInvertP_toRingHom (g : G) :
    (RingHom.ker (fontaineThetaInvertP R p)).map (Localization.awayNatCastMap p
        (WittVector.map (PreTilt.map p (MulSemiringAction.toRingHom G R g)))) =
      RingHom.ker (fontaineThetaInvertP R p) :=
  map_ker_fontaineThetaInvertP_ringEquiv p (MulSemiringAction.toRingEquiv G R g)

variable (G R) in
/-- A group acting on `R` by ring automorphisms maps to the ring endomorphisms of
`B_dR = BDeRham R p`, extending its action on `B_dR⁺` to the localization `B_dR`
(`TauCeti.IsLocalization.localizationRingEnd`): `g` goes to the map `bDeRhamMap p g` induced
by `g` (`bDeRhamMapMonoidHom_apply`). -/
noncomputable def bDeRhamMapMonoidHom : G →* (BDeRham R p →+* BDeRham R p) :=
  IsLocalization.localizationRingEnd (S := bDeRhamSubmonoid R p) (BDeRham R p) fun g s ↦
    IsLocalization.map_units (M := bDeRhamSubmonoid R p) (BDeRham R p)
      ⟨_, bDeRhamSubmonoid_le_comap_bDeRhamPlusMap p _
        (map_ker_fontaineThetaInvertP_toRingHom p g) s.property⟩

@[simp]
theorem bDeRhamMapMonoidHom_apply (g : G) :
    bDeRhamMapMonoidHom p G R g = bDeRhamMap p (MulSemiringAction.toRingHom G R g)
      (map_ker_fontaineThetaInvertP_toRingHom p g) :=
  IsLocalization.ringHom_ext (bDeRhamSubmonoid R p) <| RingHom.ext fun x ↦
    (IsLocalization.localizationRingEnd_algebraMap _ _ g x).trans
      (bDeRhamMap_algebraMap p _ _ x).symm

/-- A group acting on `R` by ring automorphisms acts on `B_dR = BDeRham R p` by ring
endomorphisms: `g` acts by the map `bDeRhamMap p g` induced by `g`. -/
noncomputable instance _root_.BDeRham.instMulSemiringAction : MulSemiringAction G (BDeRham R p) :=
  MulSemiringAction.compHom (BDeRham R p) (bDeRhamMapMonoidHom p G R)

theorem _root_.BDeRham.smul_def (g : G) (x : BDeRham R p) :
    g • x = bDeRhamMap p (MulSemiringAction.toRingHom G R g)
      (map_ker_fontaineThetaInvertP_toRingHom p g) x :=
  RingHom.congr_fun (bDeRhamMapMonoidHom_apply p g) x

/-- The action on `B_dR` is `ℚ_p`-linear. -/
instance _root_.BDeRham.instSMulCommClassPadic : SMulCommClass G ℚ_[p] (BDeRham R p) :=
  ⟨fun g a x ↦ by rw [BDeRham.smul_def, bDeRhamMap_smul, BDeRham.smul_def]⟩

/-- The map `B_dR⁺ → B_dR` is equivariant. -/
@[simp]
theorem _root_.BDeRham.smul_algebraMap_eq_algebraMap_smul (g : G) (x : BDeRhamPlus R p) :
    g • algebraMap (BDeRhamPlus R p) (BDeRham R p) x =
      algebraMap (BDeRhamPlus R p) (BDeRham R p) (g • x) :=
  IsLocalization.localizationRingEnd_algebraMap _ _ g x

/-- The action on `B_dR` is semilinear over the action on `B_dR⁺`: `g (a b) = g(a) g(b)` for
`a ∈ B_dR⁺` and `b ∈ B_dR`. -/
instance _root_.BDeRham.instSMulDistribClass : SMulDistribClass G (BDeRhamPlus R p) (BDeRham R p) :=
  ⟨fun g a b ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul', BDeRham.smul_algebraMap_eq_algebraMap_smul]⟩

/-- `G` carries a generator `t` of the kernel of `θ` on `B_dR⁺` to a generator. -/
theorem ker_fontaineThetaBDeRhamPlus_eq_span_smul {t : BDeRhamPlus R p}
    (ht : RingHom.ker (fontaineThetaBDeRhamPlus R p) = span {t}) (g : G) :
    RingHom.ker (fontaineThetaBDeRhamPlus R p) = span {g • t} :=
  ker_fontaineThetaBDeRhamPlus_eq_span_bDeRhamPlusMap p (MulSemiringAction.toRingEquiv G R g) ht

/-- If `B_dR⁺` is a domain, then `G` carries a generator `t` of the kernel of `θ` on `B_dR⁺` to an
associate of `t`. -/
theorem associated_smul_of_ker_fontaineThetaBDeRhamPlus_eq_span [IsDomain (BDeRhamPlus R p)]
    {t : BDeRhamPlus R p} (ht : RingHom.ker (fontaineThetaBDeRhamPlus R p) = span {t}) (g : G) :
    Associated (g • t) t :=
  span_singleton_eq_span_singleton.mp
    ((ker_fontaineThetaBDeRhamPlus_eq_span_smul p ht g).symm.trans ht)

/-- `G` preserves the filtration of `B_dR` defined by a generator `t` of the kernel of `θ` on
`B_dR⁺`. -/
theorem smul_mem_bDeRhamFil {t : BDeRhamPlus R p}
    (ht : IsUnit (algebraMap (BDeRhamPlus R p) (BDeRham R p) t))
    (hker : RingHom.ker (fontaineThetaBDeRhamPlus R p) = span {t}) (g : G) {n : ℤ}
    {x : BDeRham R p} (hx : x ∈ bDeRhamFil ht n) : g • x ∈ bDeRhamFil ht n :=
  BDeRham.smul_def p g x ▸ bDeRhamMap_mem_bDeRhamFil p _ _ ht ht
    ((ker_fontaineThetaBDeRhamPlus_eq_span_smul p hker g).symm.trans hker) hx

/-- The action of `g ∈ G` on `Filⁿ`: as `g` preserves the filtration of `B_dR`, `x ↦ g x`
restricts to a map `Filⁿ → Filⁿ`, semilinear over the action of `g` on `B_dR⁺`. -/
noncomputable def bDeRhamFilSMul {t : BDeRhamPlus R p}
    (ht : IsUnit (algebraMap (BDeRhamPlus R p) (BDeRham R p) t))
    (hker : RingHom.ker (fontaineThetaBDeRhamPlus R p) = span {t}) (g : G) (n : ℤ) :
    bDeRhamFil ht n →ₛₗ[MulSemiringAction.toRingHom G (BDeRhamPlus R p) g] bDeRhamFil ht n where
  toFun x := ⟨g • (x : BDeRham R p), smul_mem_bDeRhamFil p ht hker g x.property⟩
  map_add' x y := Subtype.ext (smul_add g (x : BDeRham R p) y)
  map_smul' a x := Subtype.ext <| by
    simp only [Submodule.coe_smul, smul_distrib_smul, MulSemiringAction.toRingHom_apply]

/-- The action `TauCeti.bDeRhamFilSMul` of `g` on `Filⁿ` is its action on `B_dR`. -/
@[simp]
theorem coe_bDeRhamFilSMul_apply {t : BDeRhamPlus R p}
    (ht : IsUnit (algebraMap (BDeRhamPlus R p) (BDeRham R p) t))
    (hker : RingHom.ker (fontaineThetaBDeRhamPlus R p) = span {t}) (g : G) (n : ℤ)
    (x : bDeRhamFil ht n) :
    (bDeRhamFilSMul p ht hker g n x : BDeRham R p) = g • (x : BDeRham R p) :=
  (rfl)

/-- The identity of `G` acts trivially on `Filⁿ`. -/
@[simp]
theorem bDeRhamFilSMul_one {t : BDeRhamPlus R p}
    (ht : IsUnit (algebraMap (BDeRhamPlus R p) (BDeRham R p) t))
    (hker : RingHom.ker (fontaineThetaBDeRhamPlus R p) = span {t}) (n : ℤ)
    (x : bDeRhamFil ht n) : bDeRhamFilSMul p ht hker (1 : G) n x = x :=
  Subtype.ext <| by rw [coe_bDeRhamFilSMul_apply, one_smul]

/-- A product `g * h` acts on `Filⁿ` as `h` followed by `g`. -/
theorem bDeRhamFilSMul_mul {t : BDeRhamPlus R p}
    (ht : IsUnit (algebraMap (BDeRhamPlus R p) (BDeRham R p) t))
    (hker : RingHom.ker (fontaineThetaBDeRhamPlus R p) = span {t}) (g h : G) (n : ℤ)
    (x : bDeRhamFil ht n) :
    bDeRhamFilSMul p ht hker (g * h) n x =
      bDeRhamFilSMul p ht hker g n (bDeRhamFilSMul p ht hker h n x) :=
  Subtype.ext <| by simp only [coe_bDeRhamFilSMul_apply, mul_smul]

end Group

section Residue

variable (C : Type*) [Field C] [CharZero C] (V : ValuationSubring C)
  [Fact ¬IsUnit (p : V)] [IsAdicComplete (span {(p : V)}) V]
  [Monoid G] [MulSemiringAction G C] [MulSemiringAction G V]

/-- The ambient residue map is equivariant for monoid actions on a field and its valuation ring
that commute with inclusion. -/
theorem bDeRhamPlusResidue_smul
    (hV : ∀ (g : G) (r : V), ((g • r : V) : C) = g • (r : C)) (g : G)
    (x : BDeRhamPlus V p) :
    bDeRhamPlusResidue V p C (g • x) = g • bDeRhamPlusResidue V p C x := by
  let e := bDeRhamPlusResidueEquiv V p C
  let f := MulSemiringAction.toRingHom G V g
  let fC := MulSemiringAction.toRingHom G C g
  have h : (e : Localization.Away (p : V) →+* C).comp (Localization.awayNatCastMap p f) =
      fC.comp (e : Localization.Away (p : V) →+* C) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : V))
    apply RingHom.ext
    intro r
    simpa only [RingHom.comp_apply, Localization.awayNatCastMap_algebraMap, RingHom.coe_coe,
      AlgEquiv.commutes, ValuationSubring.algebraMap_apply, f, fC,
      MulSemiringAction.toRingHom_apply] using hV g r
  rw [← bDeRhamPlusResidueEquiv_apply, ← bDeRhamPlusResidueEquiv_apply,
    fontaineThetaBDeRhamPlus_smul]
  exact DFunLike.congr_fun h (fontaineThetaBDeRhamPlus V p x)

end Residue

end TauCeti
