/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.Perfectoid.PeriodRing.BCris.Plus
public import TauCeti.RingTheory.Perfectoid.PreTilt.Lift
public import TauCeti.RingTheory.WittVector.FractionRing.Lift

/-!
# Unramified constants in `A_cris` and `B⁺_cris`

Let `R` be a `p`-adically complete ring in which `p` is not a unit, `k` a perfect ring of
characteristic `p` and `ι : W(k) →+* R` a ring homomorphism. In the main case `R = O_C` for a
complete algebraically closed extension `C` of a `p`-adic field with residue field `k`, and `ι` is
the Cohen inclusion. By the adjunction `PreTilt.wittVectorHomEquiv`, `ι` is the composition of
Fontaine's map with the Witt vector map of a unique `k →+* R♭`. This gives a ring
homomorphism `W(k) → A_cris(R)`, which lifts `ι` through `θ_cris` if `p` is regular in `R`, and, if
`k` is a field, inverting `p` gives a ring homomorphism `K₀ = W(k)[1/p] → B⁺_cris(R)`.

These maps extend the `p`-adic scalars, are natural in `R`, and carry the Frobenius of `K₀` to the
Frobenius of `B⁺_cris`. If a monoid acts on `R` and fixes the image of `ι`, it fixes the constants.

## Main definitions

* `ACris.unramifiedConstants p ι`: the map `W(k) →+* A_cris(R)`.
* `BCrisPlus.unramifiedConstants p ι`: the map `K₀ →+* B⁺_cris(R)`.

## Main results

* `BCrisPlus.unramifiedConstants_injective`: `K₀` embeds in `B⁺_cris(R)`, for every `R`.
* `BCrisPlus.frobenius_unramifiedConstants`: the embedding is compatible with Frobenius.
* `BCrisPlus.smul_unramifiedConstants`: the constants are fixed by a monoid fixing `ι`.

## References

* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory*, §9.1.
-/

public noncomputable section

open _root_.WittVector

open scoped TauCeti.Perfectoid.ACris Isocrystal

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]
  [Fact ¬IsUnit (p : S)] [IsAdicComplete (Ideal.span {(p : S)}) S]

namespace ACris

variable {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p] (ι : WittVector p k →+* R)

/-- The ring homomorphism `W(k) →+* A_cris(R)` attached to a ring homomorphism `ι : W(k) →+* R`. It
is the Witt vector map of the homomorphism `k →+* R♭` adjoint to `ι`. If `p` is regular in `R`, so
that `θ_cris` is defined, it is a lift of `ι` through `θ_cris` (`theta_unramifiedConstants`). -/
def unramifiedConstants : WittVector p k →+* ACris p R :=
  (algebraMap (WittVector p (PreTilt R p)) (ACris p R)).comp
    (WittVector.map ((PreTilt.wittVectorHomEquiv p k R).symm ι))

theorem unramifiedConstants_apply (x : WittVector p k) :
    unramifiedConstants p ι x = algebraMap (WittVector p (PreTilt R p)) (ACris p R)
      (WittVector.map ((PreTilt.wittVectorHomEquiv p k R).symm ι) x) :=
  (rfl)

/-- The constants extend the `p`-adic integer scalars. -/
@[simp]
theorem unramifiedConstants_padicConstants (z : ℤ_[p]) :
    unramifiedConstants p ι (TauCeti.WittVector.padicConstants p k z) =
      algebraMap ℤ_[p] (ACris p R) z := by
  rw [unramifiedConstants_apply, TauCeti.WittVector.map_padicConstants,
    IsScalarTower.algebraMap_apply ℤ_[p] (WittVector p (PreTilt R p)) (ACris p R),
    TauCeti.WittVector.algebraMap_eq_padicConstants]

/-- The map `θ_cris` recovers `ι` from the constants. -/
@[simp]
theorem theta_unramifiedConstants (hp : IsSMulRegular R (p : R)) (x : WittVector p k) :
    theta p hp (unramifiedConstants p ι x) = ι x := by
  rw [unramifiedConstants_apply, theta_algebraMap, ← RingHom.comp_apply,
    ← PreTilt.wittVectorHomEquiv_apply, Equiv.apply_symm_apply]

/-- The constants are natural in the ring `R`. -/
@[simp]
theorem map_unramifiedConstants (f : R →+* S) (x : WittVector p k) :
    map p f (unramifiedConstants p ι x) = unramifiedConstants p (f.comp ι) x := by
  simp only [unramifiedConstants_apply, map_algebraMap,
    ← PreTilt.map_comp_wittVectorHomEquiv_symm, WittVector.map_comp, RingHom.comp_apply]

/-- The Frobenius of `A_cris` restricts to the Frobenius of `W(k)`. -/
@[simp]
theorem frobenius_unramifiedConstants (x : WittVector p k) :
    frobenius p R (unramifiedConstants p ι x) =
      unramifiedConstants p ι (WittVector.frobenius x) := by
  simp only [unramifiedConstants_apply, frobenius_algebraMap, WittVector.map_frobenius]

/-- An element of a monoid acting on `R` which fixes the image of `ι` fixes the constants. -/
theorem smul_unramifiedConstants {G : Type*} [Monoid G] [MulSemiringAction G R] {g : G}
    (hg : ∀ x, g • ι x = ι x) (x : WittVector p k) :
    g • unramifiedConstants p ι x = unramifiedConstants p ι x := by
  have h : (MulSemiringAction.toRingHom G R g).comp ι = ι := RingHom.ext hg
  rw [smul_def, map_unramifiedConstants, h]

end ACris

namespace BCrisPlus

variable {k : Type*} [Field k] [CharP k p] [PerfectRing k p] (ι : WittVector p k →+* R)

/-- The map `K₀ = W(k)[1/p] →+* B⁺_cris(R)` obtained from `ACris.unramifiedConstants` by
inverting `p`. -/
def unramifiedConstants : K(p, k) →+* BCrisPlus p R :=
  TauCeti.WittVector.FractionRing.liftAway p (ACris.unramifiedConstants p ι)

/-- The constants of `B⁺_cris` are the extension to `K₀` of the constants of `A_cris`. -/
theorem unramifiedConstants_def :
    unramifiedConstants p ι =
      TauCeti.WittVector.FractionRing.liftAway p (ACris.unramifiedConstants p ι) :=
  (rfl)

@[simp]
theorem unramifiedConstants_algebraMap (x : WittVector p k) :
    unramifiedConstants p ι (algebraMap (WittVector p k) K(p, k) x) =
      algebraMap (ACris p R) (BCrisPlus p R) (ACris.unramifiedConstants p ι x) :=
  TauCeti.WittVector.FractionRing.liftAway_algebraMap ..

/-- The constants extend the rational `p`-adic scalars. -/
@[simp]
theorem unramifiedConstants_padicMap (q : ℚ_[p]) :
    unramifiedConstants p ι (TauCeti.WittVector.FractionRing.padicMap p k q) =
      algebraMap ℚ_[p] (BCrisPlus p R) q :=
  TauCeti.WittVector.FractionRing.liftAway_padicMap p _
    (ACris.unramifiedConstants_padicConstants p ι) q

/-- The map `θ` on `B⁺_cris` recovers from the constants the extension of `ι` to `K₀`. -/
@[simp]
theorem theta_unramifiedConstants (hp : IsSMulRegular R (p : R)) (x : K(p, k)) :
    theta p hp (unramifiedConstants p ι x) =
      TauCeti.WittVector.FractionRing.liftAway p ι x := by
  rw [theta_def, unramifiedConstants, TauCeti.WittVector.FractionRing.awayNatCastMap_liftAway]
  congr 2
  exact RingHom.ext (ACris.theta_unramifiedConstants p ι hp)

/-- The constants are natural in the ring `R`. -/
@[simp]
theorem map_unramifiedConstants (f : R →+* S) (x : K(p, k)) :
    map p f (unramifiedConstants p ι x) = unramifiedConstants p (f.comp ι) x := by
  rw [map_def, unramifiedConstants, Localization.coe_awayNatCastMapₐ,
    TauCeti.WittVector.FractionRing.awayNatCastMap_liftAway, unramifiedConstants]
  congr 2
  exact RingHom.ext (ACris.map_unramifiedConstants p ι f)

/-- The Frobenius of `B⁺_cris` restricts to the Frobenius of `K₀`. -/
@[simp]
theorem frobenius_unramifiedConstants (x : K(p, k)) :
    frobenius p R (unramifiedConstants p ι x) = unramifiedConstants p ι (φ(p, k) x) := by
  rw [frobenius_def, Localization.coe_awayNatCastMapₐ]
  exact TauCeti.WittVector.FractionRing.awayNatCastMap_liftAway_frobenius p
    (ACris.frobenius_unramifiedConstants p ι) x

/-- An element of a monoid acting on `R` which fixes the image of `ι` fixes the constants. -/
theorem smul_unramifiedConstants {G : Type*} [Monoid G] [MulSemiringAction G R] {g : G}
    (hg : ∀ x, g • ι x = ι x) (x : K(p, k)) :
    g • unramifiedConstants p ι x = unramifiedConstants p ι x := by
  have h : (MulSemiringAction.toRingHom G R g).comp ι = ι := RingHom.ext hg
  rw [smul_def, map_unramifiedConstants, h]

/-- The field `K₀` embeds in `B⁺_cris(R)`. This needs no hypothesis on `R`, because `B⁺_cris(R)` is
never the zero ring. -/
theorem unramifiedConstants_injective : Function.Injective (unramifiedConstants p ι) :=
  (unramifiedConstants p ι).injective

end BCrisPlus

end TauCeti.Perfectoid
