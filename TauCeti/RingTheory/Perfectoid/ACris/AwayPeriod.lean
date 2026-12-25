/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.ACris.Galois

import TauCeti.RingTheory.Localization.Action

/-!
# The Galois action on `B⁺_cris[1/t]`

Let `t = log[ε]` be the cyclotomic period of `B⁺_cris` (`TauCeti.Perfectoid.bCrisPlusPeriod`) and
let `B⁺_cris[1/t]` be the localization at `t`, the presentation of `B_cris` attached to `t`
(`TauCeti.Perfectoid.BCrisAwayPeriod`).

Let a monoid `G` act on a `p`-adically complete untilt `O` such that the element `ξ` attached to
`ε` generates the kernel of Fontaine's map. Then `G` acts on `B⁺_cris`
(`TauCeti.Perfectoid.BCrisPlus.Principal.galoisAction`). When every `g` carries `t` to a unit of
`B⁺_cris[1/t]`, the action extends uniquely to `B⁺_cris[1/t]`, and the extension is `ℚ_p`-linear.
For `ε` a compatible system of primitive `p`-power roots of unity in `𝓞_ℂ_[p]` and the Galois group
of a field `K` between `ℚ_p` and `PadicAlgCl p`, the condition holds because `σ t = χ(σ) t` for
the cyclotomic character `χ`.

## Main definitions

* `TauCeti.Perfectoid.BCrisAwayPeriod`: the localization `B⁺_cris[1/t]`.
* `TauCeti.Perfectoid.BCrisAwayPeriod.mapMonoidHom`,
  `TauCeti.Perfectoid.BCrisAwayPeriod.mulSemiringAction`,
  `TauCeti.Perfectoid.BCrisAwayPeriod.mulSemiringActionComp`: the action on `B⁺_cris[1/t]`, and
  the action of `Γ` through `j : Γ →* G`.

## Main results

* `TauCeti.Perfectoid.BCrisAwayPeriod.mapMonoidHom_unique`: an action on `B⁺_cris[1/t]` by ring
  endomorphisms extending the action on `B⁺_cris` is `mapMonoidHom`.
* `TauCeti.Perfectoid.BCrisAwayPeriod.mapMonoidHom_mk'_spec`: the action on fractions.
* `TauCeti.Perfectoid.BCrisAwayPeriod.smulDistribClass`: the map `B⁺_cris → B⁺_cris[1/t]` is
  equivariant.
* `TauCeti.Perfectoid.BCrisAwayPeriod.smulCommClass_padic`: the action is `ℚ_p`-linear.
* `TauCeti.PadicComplexInt.isUnit_algebraMap_galoisAction_bCrisPlusPeriod`: the Galois group
  carries `t` to units of `B⁺_cris[1/t]`.

## References

* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), §III.2; author-posted copy, p. 24: `B_cris = B⁺_cris[1/t]`.

## Provenance

Original formalization built on `TauCeti.RingTheory.Perfectoid.ACris.Galois` and
`TauCeti.RingTheory.Localization.Action`.
-/

public section

open _root_.WittVector

open scoped TauCeti.Perfectoid.ACris

namespace TauCeti.Perfectoid

/-- The localization `B⁺_cris[1/t]` of `B⁺_cris` at its cyclotomic period `t = log[ε]`. -/
noncomputable abbrev BCrisAwayPeriod (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p]
    [PerfectRing S p] [Algebra ℤ_[p] (WittVector p S)] (ε : S) :=
  Localization.Away (bCrisPlusPeriod p ε)

namespace BCrisAwayPeriod

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] {ε : PreTilt O p}
  (hker : RingHom.ker (fontaineTheta O p) = Ideal.span {xi p ε})
  {G : Type*} [Monoid G] [MulSemiringAction G O]
  (ht : ∀ g : G, IsUnit (algebraMap (BCrisPlus.Principal p (xi p ε)) (BCrisAwayPeriod p ε)
    (BCrisPlus.Principal.galoisAction hker g (bCrisPlusPeriod p ε))))

/-- The action of `G` on `B⁺_cris[1/t]` by ring endomorphisms, extending its action on `B⁺_cris`,
when every `g` carries `t` to a unit of `B⁺_cris[1/t]`. -/
noncomputable def mapMonoidHom : G →* (BCrisAwayPeriod p ε →+* BCrisAwayPeriod p ε) :=
  letI := BCrisPlus.Principal.mulSemiringAction (G := G) hker
  TauCeti.IsLocalization.localizationRingEnd
    (S := Submonoid.powers (bCrisPlusPeriod p ε)) (BCrisAwayPeriod p ε) <| by
      rintro g ⟨_, n, rfl⟩
      simpa only [BCrisPlus.Principal.smul_def, map_pow] using (ht g).pow n

/-- On `B⁺_cris` the action on `B⁺_cris[1/t]` is the action on `B⁺_cris`. -/
@[simp]
theorem mapMonoidHom_algebraMap (g : G) (x : BCrisPlus.Principal p (xi p ε)) :
    mapMonoidHom hker ht g (algebraMap (BCrisPlus.Principal p (xi p ε)) (BCrisAwayPeriod p ε) x) =
      algebraMap (BCrisPlus.Principal p (xi p ε)) (BCrisAwayPeriod p ε)
        (BCrisPlus.Principal.galoisAction hker g x) := by
  let := BCrisPlus.Principal.mulSemiringAction (G := G) hker
  rw [mapMonoidHom, TauCeti.IsLocalization.localizationRingEnd_algebraMap,
    BCrisPlus.Principal.smul_def]

/-- `g` sends a fraction `a / s` of `B⁺_cris[1/t]` to `v` exactly when `g a = (g s) v`. -/
theorem mapMonoidHom_mk'_spec (g : G) (a : BCrisPlus.Principal p (xi p ε))
    (s : Submonoid.powers (bCrisPlusPeriod p ε)) (v : BCrisAwayPeriod p ε) :
    mapMonoidHom hker ht g (IsLocalization.mk' (BCrisAwayPeriod p ε) a s) = v ↔
      algebraMap (BCrisPlus.Principal p (xi p ε)) (BCrisAwayPeriod p ε)
        (BCrisPlus.Principal.galoisAction hker g a) =
        algebraMap (BCrisPlus.Principal p (xi p ε)) (BCrisAwayPeriod p ε)
          (BCrisPlus.Principal.galoisAction hker g s) * v := by
  let := BCrisPlus.Principal.mulSemiringAction (G := G) hker
  rw [mapMonoidHom, TauCeti.IsLocalization.localizationRingEnd_mk'_spec,
    BCrisPlus.Principal.smul_def, BCrisPlus.Principal.smul_def]

/-- An action of `G` on `B⁺_cris[1/t]` by ring endomorphisms extending the action on `B⁺_cris` is
`mapMonoidHom`. -/
theorem mapMonoidHom_unique (ρ : G →* (BCrisAwayPeriod p ε →+* BCrisAwayPeriod p ε))
    (hρ : ∀ (g : G) (x : BCrisPlus.Principal p (xi p ε)),
      ρ g (algebraMap (BCrisPlus.Principal p (xi p ε)) (BCrisAwayPeriod p ε) x) =
        algebraMap (BCrisPlus.Principal p (xi p ε)) (BCrisAwayPeriod p ε)
          (BCrisPlus.Principal.galoisAction hker g x)) :
    mapMonoidHom hker ht = ρ := by
  let := BCrisPlus.Principal.mulSemiringAction (G := G) hker
  exact TauCeti.IsLocalization.localizationRingEnd_unique _ _ ρ fun g x ↦ by
    rw [hρ, BCrisPlus.Principal.smul_def]

/-- The action on `B⁺_cris[1/t]` fixes the image of `ℚ_p`. -/
@[simp]
theorem mapMonoidHom_algebraMap_padic (g : G) (c : ℚ_[p]) :
    mapMonoidHom hker ht g (algebraMap ℚ_[p] (BCrisAwayPeriod p ε) c) =
      algebraMap ℚ_[p] (BCrisAwayPeriod p ε) c := by
  rw [IsScalarTower.algebraMap_apply ℚ_[p] (BCrisPlus.Principal p (xi p ε)) (BCrisAwayPeriod p ε),
    mapMonoidHom_algebraMap, AlgHom.commutes]

/-- The action of `G` on `B⁺_cris[1/t]` by ring endomorphisms extending its action on `B⁺_cris`. -/
@[instance_reducible]
noncomputable def mulSemiringAction : MulSemiringAction G (BCrisAwayPeriod p ε) :=
  MulSemiringAction.compHom (BCrisAwayPeriod p ε) (mapMonoidHom hker ht)

/-- The action on `B⁺_cris[1/t]` is given by `mapMonoidHom`. -/
theorem smul_def (g : G) (x : BCrisAwayPeriod p ε) :
    letI := mulSemiringAction hker ht
    g • x = mapMonoidHom hker ht g x :=
  (rfl)

/-- The map `B⁺_cris → B⁺_cris[1/t]` is equivariant. -/
theorem smulDistribClass :
    letI := BCrisPlus.Principal.mulSemiringAction (G := G) hker
    letI := mulSemiringAction hker ht
    SMulDistribClass G (BCrisPlus.Principal p (xi p ε)) (BCrisAwayPeriod p ε) :=
  letI := BCrisPlus.Principal.mulSemiringAction (G := G) hker
  letI := mulSemiringAction hker ht
  ⟨fun g a x ↦ by
    have h (b : BCrisPlus.Principal p (xi p ε)) (y : BCrisAwayPeriod p ε) :
        b • y = algebraMap _ _ b * y :=
      Algebra.smul_def b y
    rw [smul_def, smul_def, BCrisPlus.Principal.smul_def, h, h, map_mul, mapMonoidHom_algebraMap]⟩

/-- The action on `B⁺_cris[1/t]` is `ℚ_p`-linear. -/
theorem smulCommClass_padic :
    letI := mulSemiringAction hker ht
    SMulCommClass G ℚ_[p] (BCrisAwayPeriod p ε) :=
  letI := mulSemiringAction hker ht
  ⟨fun g c x ↦ by
    have h (y : BCrisAwayPeriod p ε) : c • y = algebraMap _ _ c * y := Algebra.smul_def c y
    rw [smul_def, smul_def, h, h, map_mul, mapMonoidHom_algebraMap_padic]⟩

section Comp

variable {Γ : Type*} [Monoid Γ] (j : Γ →* G)

/-- The action of `Γ` on `B⁺_cris[1/t]` through a homomorphism `j : Γ →* G`. -/
@[instance_reducible]
noncomputable def mulSemiringActionComp : MulSemiringAction Γ (BCrisAwayPeriod p ε) :=
  MulSemiringAction.compHom (BCrisAwayPeriod p ε) ((mapMonoidHom hker ht).comp j)

/-- `γ` acts on `B⁺_cris[1/t]` as `j γ`. -/
theorem mulSemiringActionComp_smul_def (γ : Γ) (x : BCrisAwayPeriod p ε) :
    letI := mulSemiringActionComp hker ht j
    γ • x = mapMonoidHom hker ht (j γ) x :=
  (rfl)

/-- The action on `B⁺_cris[1/t]` through `j` is `ℚ_p`-linear. -/
theorem smulCommClass_mulSemiringActionComp_padic :
    letI := mulSemiringActionComp hker ht j
    SMulCommClass Γ ℚ_[p] (BCrisAwayPeriod p ε) :=
  letI := mulSemiringAction hker ht
  haveI := smulCommClass_padic hker ht
  letI := mulSemiringActionComp hker ht j
  ⟨fun γ ↦ smul_comm (j γ)⟩

end Comp

end BCrisAwayPeriod

end TauCeti.Perfectoid

namespace TauCeti.PadicComplexInt

open Perfectoid

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)] {ε : PreTilt 𝓞_ℂ_[p] p}
  (hε : ε.IsPrimitiveRootSystem)

/-- For `ε` a compatible system of primitive `p`-power roots of unity, every
`σ ∈ Gal(PadicAlgCl p / K)` carries `t` to a unit of `B⁺_cris[1/t]`, so the Galois group acts on
`B⁺_cris[1/t]` through `BCrisAwayPeriod.mapMonoidHom`. -/
theorem isUnit_algebraMap_galoisAction_bCrisPlusPeriod (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    IsUnit (algebraMap (BCrisPlus.Principal p (xi p ε)) (BCrisAwayPeriod p ε)
      (BCrisPlus.Principal.galoisAction (ker_fontaineTheta_eq_span_xi hε) σ
        (bCrisPlusPeriod p ε))) := by
  rw [galoisAction_bCrisPlusPeriod hε, map_mul]
  exact (((cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv).isUnit.map
    (algebraMap ℤ_[p] (BCrisPlus.Principal p (xi p ε)))).map _).mul
    (IsLocalization.Away.algebraMap_isUnit _)

end TauCeti.PadicComplexInt
