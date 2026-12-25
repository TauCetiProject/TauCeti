/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.AwayPeriod.Action
public import TauCeti.RingTheory.Perfectoid.AMax.BDeRham.Basic
public import TauCeti.RingTheory.Perfectoid.BDeRham.Action

/-!
# Equivariance of crystalline comparison maps

The comparison map `B⁺_max → B_dR⁺` commutes with a monoid action preserving the Fontaine
kernel. For a group that carries the period to units of `B_max`, equivariance extends to
`B_max → B_dR`.
-/

public section

open _root_.WittVector Ideal

namespace TauCeti.Perfectoid

section Equivariance

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A] {G : Type*}
  {ε : PreTilt A p}

section Monoid

variable [Monoid G] [MulSemiringAction G A]

/-- The map `B⁺_max → B_dR⁺` is equivariant for a monoid acting on `A`. -/
theorem BMaxPlus.toBDeRhamPlus_mapMonoidHom
    (hξ : IsSMulRegular (WittVector p (PreTilt A p) ⧸ span {(p : WittVector p (PreTilt A p))})
      (xi p ε)) (hker : RingHom.ker (fontaineTheta A p) = span {xi p ε}) (g : G)
    (y : BMaxPlus p ε) :
    toBDeRhamPlus p hξ hker (mapMonoidHom (smul_xi_mem_span_pair hker) g y) =
      g • toBDeRhamPlus p hξ hker y := by
  have hg :
      MulSemiringAction.toRingHom G (WittVector p (PreTilt A p)) g =
        WittVector.map (PreTilt.map p (MulSemiringAction.toRingHom G A g)) := by
    apply RingHom.ext
    intro w
    rw [MulSemiringAction.toRingHom_apply, WittVector.smul_def, PreTilt.toRingHom_eq_map]
  have hmap {f f' : WittVector p (PreTilt A p) →+* WittVector p (PreTilt A p)}
      (h : f = f') (hf : f (xi p ε) ∈ span {(p : WittVector p (PreTilt A p)), xi p ε})
      (hf' : f' (xi p ε) ∈ span {(p : WittVector p (PreTilt A p)), xi p ε}) :
      map f hf = map f' hf' := by
    subst f'
    rfl
  have hσ : WittVector.map (PreTilt.map p (MulSemiringAction.toRingHom G A g)) (xi p ε) ∈
      span {(p : WittVector p (PreTilt A p)), xi p ε} :=
    hg ▸ smul_xi_mem_span_pair hker g
  rw [BDeRhamPlus.smul_def, mapMonoidHom_apply, hmap hg _ hσ]
  exact (bDeRhamPlusMap_toBDeRhamPlus p hξ hker hξ hker
    (MulSemiringAction.toRingHom G A g) hσ y).symm

end Monoid

variable [Group G] [MulSemiringAction G A]
variable [IsDomain A] (hp : (p : A) ≠ 0) (hker : RingHom.ker (fontaineTheta A p) = span {xi p ε})
  [Algebra ℤ_[p] (WittVector p (PreTilt A p))] [IsLocalRing (BDeRhamPlus A p)]
  (hmax : IsLocalRing.maximalIdeal (BDeRhamPlus A p) = RingHom.ker (fontaineThetaBDeRhamPlus A p))

/-- The map `B_max → B_dR` is equivariant for a group acting on `A` that carries the period `t`
to units of `B_max`. -/
theorem BMaxAwayPeriod.toBDeRham_mapMonoidHom
    (ht : ∀ g : G, IsUnit (algebraMap (BMaxPlus p ε) (BMaxAwayPeriod p ε)
      (BMaxPlus.mapMonoidHom (smul_xi_mem_span_pair hker) g
        (toBMaxPlus p ε (bCrisPlusPeriod p ε))))) (g : G) (y : BMaxAwayPeriod p ε) :
    toBDeRham hp hker hmax (mapMonoidHom (smul_xi_mem_span_pair hker) ht g y) =
      g • toBDeRham hp hker hmax y := by
  have h : ((MulSemiringAction.toRingHom G (BDeRham A p) g⁻¹).comp
      (toBDeRham hp hker hmax)).comp (mapMonoidHom (smul_xi_mem_span_pair hker) ht g) =
        toBDeRham hp hker hmax := eq_toBDeRham hp hker hmax fun y ↦ by
    simp [BMaxPlus.toBDeRhamPlus_mapMonoidHom]
  exact inv_smul_eq_iff.mp (RingHom.congr_fun h y)

end Equivariance

end TauCeti.Perfectoid
