/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.RingHoms
public import TauCeti.RingTheory.Perfectoid.AMax.Map
public import TauCeti.RingTheory.Perfectoid.PreTilt.Action

import TauCeti.Algebra.Ring.Action.End

/-!
# Group actions on `A_max` and `B⁺_max`

Let a monoid `G` act by ring endomorphisms on a perfect ring `S` of characteristic `p`, let `ε : S`
and write `ξ = xi p ε`. Then `G` acts on `W(S)`, and when `g • ξ ∈ (p, ξ)` for every `g` this action
extends to Colmez's period rings `A_max` and `B⁺_max = A_max[1/p]`: `g` acts by the maps `AMax.map`
and `BMaxPlus.map` induced by its action on `W(S)`. The extended actions are compatible with
`W(S) → A_max → B⁺_max`, are `ℤ_p`-linear and commute with Frobenius.

For `S = A♭` the tilt of a `p`-adically complete ring `A` on which `G` acts, the condition on `ξ`
holds when `ξ` generates the kernel of Fontaine's map `θ : W(A♭) → A`, because `θ` is equivariant.
In that case the extensions of `θ` to `A_max` and `B⁺_max` are equivariant too. The main example is
the action of the absolute Galois group of a `p`-adic field on `A = O_C`.

The actions depend on the condition on `ξ`, which instance search cannot find, so they are
definitions and not instances.

## Main definitions

* `TauCeti.Perfectoid.AMax.mapMonoidHom`, `TauCeti.Perfectoid.BMaxPlus.mapMonoidHom`: the monoid
  homomorphisms from `G` to the ring endomorphisms of `A_max` and `B⁺_max`.
* `TauCeti.Perfectoid.AMax.mulSemiringAction`, `TauCeti.Perfectoid.BMaxPlus.mulSemiringAction`: the
  actions of `G` on `A_max` and `B⁺_max` by ring endomorphisms.

## Main results

* `TauCeti.Perfectoid.smul_xi_mem_span_pair`: the condition on `ξ` holds when `ker θ = (ξ)`.
* `TauCeti.Perfectoid.AMax.smulDistribClass`, `TauCeti.Perfectoid.BMaxPlus.smulDistribClass`: the
  maps `W(S) → A_max → B⁺_max` are equivariant.
* `TauCeti.Perfectoid.AMax.smulCommClass_padicInt`,
  `TauCeti.Perfectoid.BMaxPlus.smulCommClass_padicInt`: the actions are `ℤ_p`-linear.
* `TauCeti.Perfectoid.BMaxPlus.mapMonoidHom_algebraMap_padic`,
  `TauCeti.Perfectoid.BMaxPlus.smulCommClass_padic`: the action on `B⁺_max` fixes `ℚ_p` and is
  `ℚ_p`-linear.
* `TauCeti.Perfectoid.AMax.frobenius_mapMonoidHom`,
  `TauCeti.Perfectoid.BMaxPlus.frobenius_mapMonoidHom`: the actions commute with Frobenius.
* `TauCeti.Perfectoid.AMax.theta_mapMonoidHom`, `TauCeti.Perfectoid.BMaxPlus.theta_mapMonoidHom`:
  the extensions of Fontaine's map are equivariant.

## Provenance

The actions correspond to `New.Period.actAmax` and `New.Period.actBPlus` in
`src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descending from `grh-lean`, https://github.com/lsernau/grh-lean.
They are stated here for a monoid acting on any perfect ring instead of the Galois group acting on
`O_C♭`.

## References

* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  148 (1998), §III.
-/

public section

open _root_.WittVector

namespace TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Monoid G]

section Ker

variable {A : Type*} [CommRing A] [MulSemiringAction G A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (Ideal.span {(p : A)}) A] {ε : PreTilt A p}
  (hker : RingHom.ker (fontaineTheta A p) = Ideal.span {xi p ε})

include hker

/-- When `ξ` generates the kernel of Fontaine's map `θ : W(A♭) → A`, every element `g` of a monoid
acting on `A` carries `ξ` to a multiple of `ξ`, since `θ` is equivariant. -/
theorem smul_xi_mem_span_singleton (g : G) : g • xi p ε ∈ Ideal.span {xi p ε} := by
  rw [WittVector.smul_def, PreTilt.toRingHom_eq_map]
  exact Ideal.mem_span_singleton.mpr
    (_root_.WittVector.dvd_map_of_ker_fontaineTheta_eq_span p
      (PreTilt.fontaineTheta_xi_eq_zero_of_ker hker) hker _)

/-- When `ξ` generates the kernel of Fontaine's map `θ : W(A♭) → A`, every element `g` of a monoid
acting on `A` satisfies `g • ξ ∈ (p, ξ)`, the condition under which `g` acts on `A_max`. -/
theorem smul_xi_mem_span_pair (g : G) :
    g • xi p ε ∈ Ideal.span {(p : WittVector p (PreTilt A p)), xi p ε} :=
  Ideal.span_mono (Set.subset_insert _ _) (smul_xi_mem_span_singleton hker g)

end Ker

variable {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p] [MulSemiringAction G S] {ε : S}
  (hG : ∀ g : G, g • xi p ε ∈ Ideal.span {(p : WittVector p S), xi p ε})

namespace AMax

/-- A monoid `G` acting on `S` with `g • ξ ∈ (p, ξ)` for all `g` maps to the ring endomorphisms of
`A_max`: `g` goes to the extension `AMax.map` of its action on `W(S)`. -/
noncomputable def mapMonoidHom : G →* (AMax p ε →+* AMax p ε) where
  toFun g := map (MulSemiringAction.toRingHom G (WittVector p S) g) (by simpa using hG g)
  map_one' := by
    simp only [MulSemiringAction.toRingHom_one]
    exact map_id _
  map_mul' g h := by
    simp only [MulSemiringAction.toRingHom_mul]
    exact map_comp _ (by simpa using hG h) _ (by simpa using hG g)

theorem mapMonoidHom_apply (g : G) :
    mapMonoidHom hG g =
      map (MulSemiringAction.toRingHom G (WittVector p S) g) (by simpa using hG g) :=
  (rfl)

/-- On `W(S)` the action on `A_max` is the action on Witt vectors. -/
@[simp]
theorem mapMonoidHom_algebraMap (g : G) (a : WittVector p S) :
    mapMonoidHom hG g (algebraMap (WittVector p S) (AMax p ε) a) =
      algebraMap (WittVector p S) (AMax p ε) (g • a) := by
  rw [mapMonoidHom_apply, map_algebraMap, MulSemiringAction.toRingHom_apply]

/-- The action on `A_max` commutes with Frobenius. -/
@[simp]
theorem frobenius_mapMonoidHom (g : G) (x : AMax p ε) :
    frobenius p ε (mapMonoidHom hG g x) = mapMonoidHom hG g (frobenius p ε x) := by
  refine RingHom.congr_fun (f := (frobenius p ε).comp (mapMonoidHom hG g))
    (g := (mapMonoidHom hG g).comp (frobenius p ε)) ?_ x
  exact ringHom_ext_of_isSMulRegular p ε (isSMulRegular_natCast p ε) fun a ↦ by simp

/-- The action on `A_max` fixes the image of `ℤ_p`. -/
@[simp]
theorem mapMonoidHom_algebraMap_padicInt [Algebra ℤ_[p] (WittVector p S)] (g : G) (c : ℤ_[p]) :
    mapMonoidHom hG g (algebraMap ℤ_[p] (AMax p ε) c) = algebraMap ℤ_[p] (AMax p ε) c :=
  RingHom.congr_fun (PadicInt.ringHom_eq_of_isHausdorff
    ((mapMonoidHom hG g).comp (algebraMap ℤ_[p] (AMax p ε))) (algebraMap ℤ_[p] (AMax p ε))) c

/-- The action on `A_max` of a monoid `G` acting on `S` with `g • ξ ∈ (p, ξ)` for all `g`, by ring
endomorphisms extending its action on `W(S)`. -/
@[instance_reducible]
noncomputable def mulSemiringAction : MulSemiringAction G (AMax p ε) :=
  MulSemiringAction.compHom (AMax p ε) (mapMonoidHom hG)

theorem smul_def (g : G) (x : AMax p ε) :
    letI := mulSemiringAction hG
    g • x = mapMonoidHom hG g x :=
  (rfl)

/-- The map `W(S) → A_max` is equivariant. -/
theorem smulDistribClass :
    letI := mulSemiringAction hG
    SMulDistribClass G (WittVector p S) (AMax p ε) :=
  letI := mulSemiringAction hG
  ⟨fun g a x ↦ by simp only [Algebra.smul_def, smul_mul', smul_def, mapMonoidHom_algebraMap]⟩

/-- The action on `A_max` is `ℤ_p`-linear. -/
theorem smulCommClass_padicInt [Algebra ℤ_[p] (WittVector p S)] :
    letI := mulSemiringAction hG
    SMulCommClass G ℤ_[p] (AMax p ε) :=
  letI := mulSemiringAction hG
  ⟨fun g c x ↦ by
    simp only [Algebra.smul_def, smul_mul', smul_def, mapMonoidHom_algebraMap_padicInt]⟩

end AMax

namespace BMaxPlus

/-- A monoid `G` acting on `S` with `g • ξ ∈ (p, ξ)` for all `g` maps to the ring endomorphisms of
`B⁺_max`: `g` goes to the extension `BMaxPlus.map` of its action on `W(S)`. -/
noncomputable def mapMonoidHom : G →* (BMaxPlus p ε →+* BMaxPlus p ε) where
  toFun g := map (MulSemiringAction.toRingHom G (WittVector p S) g) (by simpa using hG g)
  map_one' := by
    simp only [MulSemiringAction.toRingHom_one]
    exact map_id _
  map_mul' g h := by
    simp only [MulSemiringAction.toRingHom_mul]
    exact map_comp _ (by simpa using hG h) _ (by simpa using hG g)

theorem mapMonoidHom_apply (g : G) :
    mapMonoidHom hG g =
      map (MulSemiringAction.toRingHom G (WittVector p S) g) (by simpa using hG g) :=
  (rfl)

/-- On `A_max` the action on `B⁺_max` is the action on `A_max`. -/
@[simp]
theorem mapMonoidHom_algebraMap (g : G) (x : AMax p ε) :
    mapMonoidHom hG g (algebraMap (AMax p ε) (BMaxPlus p ε) x) =
      algebraMap (AMax p ε) (BMaxPlus p ε) (AMax.mapMonoidHom hG g x) := by
  rw [mapMonoidHom_apply, map_algebraMap, AMax.mapMonoidHom_apply]

/-- The action on `B⁺_max` commutes with Frobenius. -/
@[simp]
theorem frobenius_mapMonoidHom (g : G) (x : BMaxPlus p ε) :
    frobenius p ε (mapMonoidHom hG g x) = mapMonoidHom hG g (frobenius p ε x) := by
  refine RingHom.congr_fun (f := (frobenius p ε).comp (mapMonoidHom hG g))
    (g := (mapMonoidHom hG g).comp (frobenius p ε)) ?_ x
  exact IsLocalization.ringHom_ext (Submonoid.powers (p : AMax p ε)) (RingHom.ext fun a ↦ by simp)

/-- The action on `B⁺_max` fixes the image of `ℤ_p`. -/
@[simp]
theorem mapMonoidHom_algebraMap_padicInt [Algebra ℤ_[p] (WittVector p S)] (g : G) (c : ℤ_[p]) :
    mapMonoidHom hG g (algebraMap ℤ_[p] (BMaxPlus p ε) c) = algebraMap ℤ_[p] (BMaxPlus p ε) c := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] (AMax p ε) (BMaxPlus p ε), mapMonoidHom_algebraMap,
    AMax.mapMonoidHom_algebraMap_padicInt]

/-- The action on `B⁺_max` fixes the image of `ℚ_p`. -/
@[simp]
theorem mapMonoidHom_algebraMap_padic [Algebra ℤ_[p] (WittVector p S)] (g : G) (c : ℚ_[p]) :
    mapMonoidHom hG g (algebraMap ℚ_[p] (BMaxPlus p ε) c) = algebraMap ℚ_[p] (BMaxPlus p ε) c :=
  -- A ring endomorphism fixing `ℤ_p` fixes its localization `ℚ_p`.
  (({ toRingHom := mapMonoidHom hG g, commutes' := mapMonoidHom_algebraMap_padicInt hG g } :
      BMaxPlus p ε →ₐ[ℤ_[p]] BMaxPlus p ε).extendScalarsOfIsLocalization ℚ_[p]
    (Submonoid.powers (p : ℤ_[p]))).commutes c

/-- The action on `B⁺_max` of a monoid `G` acting on `S` with `g • ξ ∈ (p, ξ)` for all `g`, by ring
endomorphisms extending its action on `A_max`. -/
@[instance_reducible]
noncomputable def mulSemiringAction : MulSemiringAction G (BMaxPlus p ε) :=
  MulSemiringAction.compHom (BMaxPlus p ε) (mapMonoidHom hG)

theorem smul_def (g : G) (x : BMaxPlus p ε) :
    letI := mulSemiringAction hG
    g • x = mapMonoidHom hG g x :=
  (rfl)

/-- The map `A_max → B⁺_max` is equivariant. -/
theorem smulDistribClass :
    letI := AMax.mulSemiringAction hG
    letI := mulSemiringAction hG
    SMulDistribClass G (AMax p ε) (BMaxPlus p ε) :=
  letI := AMax.mulSemiringAction hG
  letI := mulSemiringAction hG
  ⟨fun g a x ↦ by
    simp only [Algebra.smul_def, smul_mul', smul_def, AMax.smul_def, mapMonoidHom_algebraMap]⟩

/-- The action on `B⁺_max` is `ℤ_p`-linear. -/
theorem smulCommClass_padicInt [Algebra ℤ_[p] (WittVector p S)] :
    letI := mulSemiringAction hG
    SMulCommClass G ℤ_[p] (BMaxPlus p ε) :=
  letI := mulSemiringAction hG
  ⟨fun g c x ↦ by
    simp only [Algebra.smul_def, smul_mul', smul_def, mapMonoidHom_algebraMap_padicInt]⟩

/-- The action on `B⁺_max` is `ℚ_p`-linear. -/
theorem smulCommClass_padic [Algebra ℤ_[p] (WittVector p S)] :
    letI := mulSemiringAction hG
    SMulCommClass G ℚ_[p] (BMaxPlus p ε) :=
  letI := mulSemiringAction hG
  ⟨fun g c x ↦ by
    simp only [Algebra.smul_def, smul_mul', smul_def, mapMonoidHom_algebraMap_padic]⟩

end BMaxPlus

section Theta

variable {A : Type*} [CommRing A] [MulSemiringAction G A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (Ideal.span {(p : A)}) A] {ε : PreTilt A p}
  (hker : RingHom.ker (fontaineTheta A p) = Ideal.span {xi p ε})
  (hξ : IsSMulRegular (WittVector p (PreTilt A p) ⧸ Ideal.span {(p : WittVector p (PreTilt A p))})
    (xi p ε))
  (hθ : fontaineTheta A p (xi p ε) = 0)

/-- **Fontaine's map on `A_max` is equivariant** when `ξ` generates the kernel of
`θ : W(A♭) → A`. -/
theorem AMax.theta_mapMonoidHom (g : G) (x : AMax p ε) :
    theta p ε hξ hθ (mapMonoidHom (smul_xi_mem_span_pair hker) g x) = g • theta p ε hξ hθ x := by
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (smul_xi_mem_span_singleton hker g)
  refine RingHom.congr_fun
    (f := (theta p ε hξ hθ).comp (mapMonoidHom (smul_xi_mem_span_pair hker) g))
    (g := (MulSemiringAction.toRingHom G A g).comp (theta p ε hξ hθ))
    (ringHom_ext p ε (fun a ↦ by simp) ?_) x
  -- `g • ξ = b ξ`, so `g` sends `ξ / p` to `b (ξ / p)`, which `θ` kills.
  have hX := map_xiDivP_of_eq (MulSemiringAction.toRingHom G (WittVector p (PreTilt A p)) g)
    (by simpa using smul_xi_mem_span_pair hker g) 0 b (by simp [hb])
  simp [mapMonoidHom_apply, hX]

/-- **Fontaine's map on `B⁺_max` is equivariant** when `ξ` generates the kernel of
`θ : W(A♭) → A`; here `g` acts on `A[1/p]` by the localization of its action on `A`. -/
theorem BMaxPlus.theta_mapMonoidHom (g : G) (x : BMaxPlus p ε) :
    theta p ε hξ hθ (mapMonoidHom (smul_xi_mem_span_pair hker) g x) =
      Localization.awayNatCastMap p (MulSemiringAction.toRingHom G A g) (theta p ε hξ hθ x) := by
  refine RingHom.congr_fun
    (f := (theta p ε hξ hθ).comp (mapMonoidHom (smul_xi_mem_span_pair hker) g))
    (g := (Localization.awayNatCastMap p (MulSemiringAction.toRingHom G A g)).comp
      (theta p ε hξ hθ)) ?_ x
  exact IsLocalization.ringHom_ext (Submonoid.powers (p : AMax p ε)) (RingHom.ext fun a ↦ by
    simp [AMax.theta_mapMonoidHom hker hξ hθ])

end Theta

end TauCeti.Perfectoid
