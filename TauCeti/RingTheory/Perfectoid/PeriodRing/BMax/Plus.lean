/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PeriodRing.AMax
import TauCeti.Algebra.Ring.Action.End

/-!
# Structures on the period ring `B⁺_max`

Let `R` be a `p`-adically complete ring in which `p` is not a unit. The ring `B⁺_max = A_max[1/p]`
of `R` is a `ℚ_p`-algebra. This file extends to it, by inverting `p`, the functoriality in `R`, the
Frobenius, the map `θ` and the monoid actions of `A_max`.

## Main definitions

* `BMaxPlus.map p f`: the `ℚ_p`-algebra map `B⁺_max(R) → B⁺_max(S)` induced by `f : R →+* S`.
* `BMaxPlus.frobenius p R`: the Frobenius endomorphism, as a `ℚ_p`-algebra map.
* `BMaxPlus.theta p hp`: the map `B⁺_max(R) → R[1/p]` induced by Fontaine's map.
* `BMaxPlus.instMulSemiringAction`: the action on `B⁺_max(R)` of a monoid acting on `R`.

## Main results

* `BMaxPlus.algebraMap_injective`: `A_max` embeds in `B⁺_max`.
* `BMaxPlus.map_id`, `BMaxPlus.map_comp`: functoriality.
* `BMaxPlus.frobenius_map`, `BMaxPlus.theta_map`: naturality of the Frobenius and of `θ`.
* `BMaxPlus.frobenius_smul`, `BMaxPlus.theta_smul`: equivariance of the Frobenius and of `θ`.

## Provenance

The ring and its action correspond to `New.Period.BPlus` and `New.Period.actBPlus` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean`.

## References

* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), §III.2.
-/

public noncomputable section

open _root_.WittVector

open scoped TauCeti.Perfectoid.ACris

namespace TauCeti.Perfectoid.BMaxPlus

variable (p : ℕ) [Fact p.Prime] {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]
  [Fact ¬IsUnit (p : S)] [IsAdicComplete (Ideal.span {(p : S)}) S]
  [Fact ¬IsUnit (p : T)] [IsAdicComplete (Ideal.span {(p : T)}) T]

variable (R) in
/-- `p` is a unit of `B⁺_max`. -/
theorem isUnit_natCast : IsUnit (p : BMaxPlus p R) := by
  simpa only [map_natCast] using
    IsLocalization.Away.algebraMap_isUnit (S := BMaxPlus p R) (p : AMax p R)

variable (R) in
/-- The ring `A_max` embeds in `B⁺_max = A_max[1/p]`. -/
theorem algebraMap_injective : Function.Injective (algebraMap (AMax p R) (BMaxPlus p R)) :=
  periodMaxEnvelopeOfIdeal.Completion.algebraMap_localizationAway_injective p _

section Map

/-- The map `B⁺_max(R) → B⁺_max(S)` induced by a ring homomorphism `f : R →+* S`. -/
def map (f : R →+* S) : BMaxPlus p R →ₐ[ℚ_[p]] BMaxPlus p S :=
  Localization.awayNatCastMapₐ ℚ_[p] p (AMax.map p f)

/-- The map induced by `f` on `B⁺_max` is the localization of the map induced on `A_max`. -/
theorem map_def (f : R →+* S) : map p f = Localization.awayNatCastMapₐ ℚ_[p] p (AMax.map p f) :=
  (rfl)

@[simp]
theorem map_algebraMap (f : R →+* S) (x : AMax p R) :
    map p f (algebraMap (AMax p R) (BMaxPlus p R) x) =
      algebraMap (AMax p S) (BMaxPlus p S) (AMax.map p f x) := by
  simp [map]

@[simp]
theorem map_algebraMap_wittVector (f : R →+* S) (w : WittVector p (PreTilt R p)) :
    map p f (algebraMap (WittVector p (PreTilt R p)) (BMaxPlus p R) w) =
      algebraMap (WittVector p (PreTilt S p)) (BMaxPlus p S)
        (WittVector.map (PreTilt.map p f) w) := by
  rw [IsScalarTower.algebraMap_apply _ (AMax p R), map_algebraMap, AMax.map_algebraMap,
    ← IsScalarTower.algebraMap_apply]

/-- The map induced by the identity of `R` is the identity. -/
@[simp]
theorem map_id : map p (RingHom.id R) = AlgHom.id ℚ_[p] (BMaxPlus p R) :=
  DFunLike.ext _ _ fun x ↦ by simp [map]

/-- The map induced by a composite is the composite of the induced maps. -/
theorem map_comp (g : S →+* T) (f : R →+* S) : map p (g.comp f) = (map p g).comp (map p f) :=
  DFunLike.ext _ _ fun x ↦ by
    simp [map, AMax.map_comp, AlgHom.comp_toRingHom, Localization.awayNatCastMap_comp]

end Map

section Frobenius

variable (R) in
/-- The Frobenius endomorphism of `B⁺_max`, the localization of the Frobenius of `A_max`. -/
def frobenius : BMaxPlus p R →ₐ[ℚ_[p]] BMaxPlus p R :=
  Localization.awayNatCastMapₐ ℚ_[p] p (AMax.frobenius p R)

/-- The Frobenius of `B⁺_max` is the localization of the Frobenius of `A_max`. -/
theorem frobenius_def :
    frobenius p R = Localization.awayNatCastMapₐ ℚ_[p] p (AMax.frobenius p R) :=
  (rfl)

@[simp]
theorem frobenius_algebraMap (x : AMax p R) :
    frobenius p R (algebraMap (AMax p R) (BMaxPlus p R) x) =
      algebraMap (AMax p R) (BMaxPlus p R) (AMax.frobenius p R x) := by
  simp [frobenius]

@[simp]
theorem frobenius_algebraMap_wittVector (w : WittVector p (PreTilt R p)) :
    frobenius p R (algebraMap (WittVector p (PreTilt R p)) (BMaxPlus p R) w) =
      algebraMap (WittVector p (PreTilt R p)) (BMaxPlus p R) (WittVector.frobenius w) := by
  rw [IsScalarTower.algebraMap_apply _ (AMax p R), frobenius_algebraMap, AMax.frobenius_algebraMap,
    ← IsScalarTower.algebraMap_apply]

/-- The iterates of the Frobenius of `B⁺_max` extend those of the Witt vector Frobenius. -/
@[simp]
theorem iterate_frobenius_algebraMap_wittVector (k : ℕ) (w : WittVector p (PreTilt R p)) :
    (frobenius p R)^[k] (algebraMap (WittVector p (PreTilt R p)) (BMaxPlus p R) w) =
      algebraMap (WittVector p (PreTilt R p)) (BMaxPlus p R) (WittVector.frobenius^[k] w) :=
  (Function.Semiconj.iterate_right (fun x ↦ (frobenius_algebraMap_wittVector p x).symm) k w).symm

/-- The Frobenius of `B⁺_max` fixes `1 / p`. -/
@[simp]
theorem frobenius_invSelf :
    frobenius p R (IsLocalization.Away.invSelf (S := BMaxPlus p R) (p : AMax p R)) =
      IsLocalization.Away.invSelf (p : AMax p R) := by
  simp [frobenius]

/-- The Frobenius of `B⁺_max` is natural in the ring. -/
theorem frobenius_map (f : R →+* S) (x : BMaxPlus p R) :
    frobenius p S (map p f x) = map p f (frobenius p R x) := by
  simp only [frobenius, map, Localization.coe_awayNatCastMapₐ]
  exact Localization.awayNatCastMap_apply_eq_of_comp_eq p
    (RingHom.ext fun y ↦ AMax.frobenius_map p f y) x

end Frobenius

section Theta

variable (hp : IsSMulRegular R (p : R))

/-- The map `B⁺_max → R[1/p]` induced by Fontaine's map, for `R` without `p`-torsion. -/
def theta : BMaxPlus p R →+* Localization.Away (p : R) :=
  Localization.awayNatCastMap p (AMax.theta p hp)

/-- The map `θ` on `B⁺_max` is the localization of the map `θ` on `A_max`. -/
theorem theta_def : theta p hp = Localization.awayNatCastMap p (AMax.theta p hp) :=
  (rfl)

@[simp]
theorem theta_algebraMap (x : AMax p R) :
    theta p hp (algebraMap (AMax p R) (BMaxPlus p R) x) =
      algebraMap R (Localization.Away (p : R)) (AMax.theta p hp x) :=
  Localization.awayNatCastMap_algebraMap ..

@[simp]
theorem theta_algebraMap_wittVector (w : WittVector p (PreTilt R p)) :
    theta p hp (algebraMap (WittVector p (PreTilt R p)) (BMaxPlus p R) w) =
      algebraMap R (Localization.Away (p : R)) (fontaineTheta R p w) := by
  rw [IsScalarTower.algebraMap_apply _ (AMax p R), theta_algebraMap, AMax.theta_algebraMap]

/-- The map `θ` on `B⁺_max` is natural in the ring. -/
theorem theta_map (hpS : IsSMulRegular S (p : S)) (f : R →+* S) (x : BMaxPlus p R) :
    theta p hpS (map p f x) = Localization.awayNatCastMap p f (theta p hp x) := by
  simp only [theta, map, Localization.coe_awayNatCastMapₐ]
  exact Localization.awayNatCastMap_apply_eq_of_comp_eq p
    (RingHom.ext fun y ↦ AMax.theta_map p hp hpS f y) x

end Theta

section Action

variable {G H : Type*} [Monoid G] [MulSemiringAction G R] [Monoid H] [MulSemiringAction H S]

/-- An element `g` of a monoid acting on `R` acts on `B⁺_max(R)` by the map induced by `r ↦ g • r`.
This is a separate instance because otherwise the search for `SMul G (BMaxPlus p R)` first tries the
algebra structures of the completion. -/
instance instSMul : SMul G (BMaxPlus p R) where
  smul g := map p (MulSemiringAction.toRingHom G R g)

variable {p}

/-- An element `g` acts by the map induced by `r ↦ g • r`. -/
theorem smul_def (g : G) (x : BMaxPlus p R) :
    g • x = map p (MulSemiringAction.toRingHom G R g) x :=
  (rfl)

/-- A monoid acting on `R` by ring endomorphisms acts on `B⁺_max(R)` by functoriality. -/
instance instMulSemiringAction : MulSemiringAction G (BMaxPlus p R) where
  one_smul x := by rw [smul_def, MulSemiringAction.toRingHom_one, map_id, AlgHom.id_apply]
  mul_smul g h x := by
    rw [smul_def, MulSemiringAction.toRingHom_mul, map_comp, AlgHom.comp_apply, ← smul_def,
      ← smul_def]
  smul_zero _ := map_zero _
  smul_add _ := map_add _
  smul_one _ := map_one _
  smul_mul _ := map_mul _

theorem smul_algebraMap (g : G) (x : AMax p R) :
    g • algebraMap (AMax p R) (BMaxPlus p R) x =
      algebraMap (AMax p R) (BMaxPlus p R) (g • x) :=
  map_algebraMap ..

instance : SMulDistribClass G (AMax p R) (BMaxPlus p R) :=
  ⟨fun g a x ↦ by simp only [Algebra.smul_def, smul_mul', smul_algebraMap]⟩

instance : SMulCommClass G ℚ_[p] (BMaxPlus p R) :=
  ⟨fun g c x ↦ by simp only [smul_def, map_smul]⟩

instance : SMulCommClass G ℤ_[p] (BMaxPlus p R) :=
  ⟨fun g c x ↦ by rw [← algebraMap_smul ℚ_[p] c x, smul_comm, algebraMap_smul]⟩

/-- A ring homomorphism which intertwines actions on `R` and `S` induces a map which intertwines the
actions on `B⁺_max(R)` and `B⁺_max(S)`. -/
theorem map_smul_of_map_smul {f : R →+* S} {g : G} {h : H} (hf : ∀ r, f (g • r) = h • f r)
    (x : BMaxPlus p R) : map p f (g • x) = h • map p f x := by
  have hcomp : f.comp (MulSemiringAction.toRingHom G R g) =
      (MulSemiringAction.toRingHom H S h).comp f := RingHom.ext hf
  rw [smul_def, smul_def, ← AlgHom.comp_apply, ← AlgHom.comp_apply, ← map_comp, ← map_comp, hcomp]

/-- The Frobenius of `B⁺_max` commutes with the action. -/
@[simp]
theorem frobenius_smul (g : G) (x : BMaxPlus p R) :
    frobenius p R (g • x) = g • frobenius p R x :=
  frobenius_map p _ x

/-- The map `θ` on `B⁺_max` is equivariant. Here `g` acts on `R[1/p]` by the localization of its
action on `R`. -/
theorem theta_smul (hp : IsSMulRegular R (p : R)) (g : G) (x : BMaxPlus p R) :
    theta p hp (g • x) =
      Localization.awayNatCastMap p (MulSemiringAction.toRingHom G R g) (theta p hp x) :=
  theta_map p hp hp _ x

end Action

end TauCeti.Perfectoid.BMaxPlus
