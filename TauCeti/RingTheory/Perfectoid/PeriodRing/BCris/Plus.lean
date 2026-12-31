/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PeriodRing.ACris.Basic

/-!
# Structures on the period ring `B⁺_cris`

Let `R` be a `p`-adically complete ring in which `p` is not a unit. The ring `B⁺_cris = A_cris[1/p]`
of `R` is a `ℚ_p`-algebra. This file extends to it, by inverting `p`, the functoriality in `R`, the
Frobenius, the map `θ_cris` and the monoid actions of `A_cris`.

## Main definitions

* `BCrisPlus.map p f`: the `ℚ_p`-algebra map `B⁺_cris(R) → B⁺_cris(S)` induced by `f : R →+* S`.
* `BCrisPlus.frobenius p R`: the Frobenius endomorphism, as a `ℚ_p`-algebra map.
* `BCrisPlus.theta p hp`: the map `B⁺_cris(R) → R[1/p]` induced by Fontaine's map.
* `BCrisPlus.instMulSemiringAction`: the action on `B⁺_cris(R)` of a monoid acting on `R`.

## Main results

* `BCrisPlus.algebraMap_injective`: `A_cris` embeds in `B⁺_cris`.
* `BCrisPlus.map_id`, `BCrisPlus.map_comp`: functoriality.
* `BCrisPlus.frobenius_map`, `BCrisPlus.theta_map`: naturality of the Frobenius and of `θ`.
* `BCrisPlus.frobenius_smul`, `BCrisPlus.theta_smul`: equivariance of the Frobenius and of `θ`.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque **223** (1994), §2.3.
* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory*, §9.1.
-/

public noncomputable section

open _root_.WittVector

open scoped TauCeti.Perfectoid.ACris

namespace TauCeti.Perfectoid.BCrisPlus

variable (p : ℕ) [Fact p.Prime] {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]
  [Fact ¬IsUnit (p : S)] [IsAdicComplete (Ideal.span {(p : S)}) S]
  [Fact ¬IsUnit (p : T)] [IsAdicComplete (Ideal.span {(p : T)}) T]

variable (R) in
/-- The ring `A_cris` embeds in `B⁺_cris = A_cris[1/p]`. -/
theorem algebraMap_injective : Function.Injective (algebraMap (ACris p R) (BCrisPlus p R)) :=
  periodPDEnvelopeOfIdeal.Completion.algebraMap_localizationAway_injective p _

/-- The ring `B⁺_cris(R)` is not zero, because `A_cris(R)` is not zero. -/
instance instNontrivial : Nontrivial (BCrisPlus p R) :=
  (algebraMap_injective p R).nontrivial

variable (R) in
/-- `p` is a unit of `B⁺_cris`. -/
theorem isUnit_natCast : IsUnit (p : BCrisPlus p R) := by
  simpa only [map_natCast] using
    IsLocalization.Away.algebraMap_isUnit (S := BCrisPlus p R) (p : ACris p R)

section Map

/-- The map `B⁺_cris(R) → B⁺_cris(S)` induced by a ring homomorphism `f : R →+* S`. -/
def map (f : R →+* S) : BCrisPlus p R →ₐ[ℚ_[p]] BCrisPlus p S :=
  Localization.awayNatCastMapₐ ℚ_[p] p (ACris.map p f)

/-- The map induced by `f` on `B⁺_cris` is the localization of the map induced on `A_cris`. -/
theorem map_def (f : R →+* S) : map p f = Localization.awayNatCastMapₐ ℚ_[p] p (ACris.map p f) :=
  (rfl)

@[simp]
theorem map_algebraMap (f : R →+* S) (x : ACris p R) :
    map p f (algebraMap (ACris p R) (BCrisPlus p R) x) =
      algebraMap (ACris p S) (BCrisPlus p S) (ACris.map p f x) := by
  simp [map]

@[simp]
theorem map_algebraMap_wittVector (f : R →+* S) (w : WittVector p (PreTilt R p)) :
    map p f (algebraMap (WittVector p (PreTilt R p)) (BCrisPlus p R) w) =
      algebraMap (WittVector p (PreTilt S p)) (BCrisPlus p S)
        (WittVector.map (PreTilt.map p f) w) := by
  rw [IsScalarTower.algebraMap_apply _ (ACris p R), map_algebraMap, ACris.map_algebraMap,
    ← IsScalarTower.algebraMap_apply]

/-- The map induced by the identity of `R` is the identity. -/
@[simp]
theorem map_id : map p (RingHom.id R) = AlgHom.id ℚ_[p] (BCrisPlus p R) :=
  DFunLike.ext _ _ fun x ↦ by simp [map]

/-- The map induced by a composite is the composite of the induced maps. -/
theorem map_comp (g : S →+* T) (f : R →+* S) : map p (g.comp f) = (map p g).comp (map p f) :=
  DFunLike.ext _ _ fun x ↦ by
    simp [map, ACris.map_comp, AlgHom.comp_toRingHom, Localization.awayNatCastMap_comp]

end Map

section Frobenius

variable (R) in
/-- The Frobenius endomorphism of `B⁺_cris`, the localization of the Frobenius of `A_cris`. -/
def frobenius : BCrisPlus p R →ₐ[ℚ_[p]] BCrisPlus p R :=
  Localization.awayNatCastMapₐ ℚ_[p] p (ACris.frobenius p R)

/-- The Frobenius of `B⁺_cris` is the localization of the Frobenius of `A_cris`. -/
theorem frobenius_def :
    frobenius p R = Localization.awayNatCastMapₐ ℚ_[p] p (ACris.frobenius p R) :=
  (rfl)

@[simp]
theorem frobenius_algebraMap (x : ACris p R) :
    frobenius p R (algebraMap (ACris p R) (BCrisPlus p R) x) =
      algebraMap (ACris p R) (BCrisPlus p R) (ACris.frobenius p R x) := by
  simp [frobenius]

@[simp]
theorem frobenius_algebraMap_wittVector (w : WittVector p (PreTilt R p)) :
    frobenius p R (algebraMap (WittVector p (PreTilt R p)) (BCrisPlus p R) w) =
      algebraMap (WittVector p (PreTilt R p)) (BCrisPlus p R) (WittVector.frobenius w) := by
  rw [IsScalarTower.algebraMap_apply _ (ACris p R), frobenius_algebraMap,
    ACris.frobenius_algebraMap, ← IsScalarTower.algebraMap_apply]

/-- The iterates of the Frobenius of `B⁺_cris` extend those of the Witt vector Frobenius. -/
@[simp]
theorem iterate_frobenius_algebraMap_wittVector (k : ℕ) (w : WittVector p (PreTilt R p)) :
    (frobenius p R)^[k] (algebraMap (WittVector p (PreTilt R p)) (BCrisPlus p R) w) =
      algebraMap (WittVector p (PreTilt R p)) (BCrisPlus p R) (WittVector.frobenius^[k] w) :=
  (Function.Semiconj.iterate_right (fun x ↦ (frobenius_algebraMap_wittVector p x).symm) k w).symm

/-- The Frobenius of `B⁺_cris` fixes `1 / p`. -/
@[simp]
theorem frobenius_invSelf :
    frobenius p R (IsLocalization.Away.invSelf (S := BCrisPlus p R) (p : ACris p R)) =
      IsLocalization.Away.invSelf (p : ACris p R) := by
  simp [frobenius]

/-- The Frobenius of `B⁺_cris` is natural in the ring. -/
theorem frobenius_map (f : R →+* S) (x : BCrisPlus p R) :
    frobenius p S (map p f x) = map p f (frobenius p R x) := by
  simp only [frobenius, map, Localization.coe_awayNatCastMapₐ]
  exact Localization.awayNatCastMap_apply_eq_of_comp_eq p
    (RingHom.ext fun y ↦ ACris.frobenius_map p f y) x

end Frobenius

section Theta

variable (hp : IsSMulRegular R (p : R))

/-- The map `B⁺_cris → R[1/p]` induced by Fontaine's map, for `R` without `p`-torsion. -/
def theta : BCrisPlus p R →+* Localization.Away (p : R) :=
  Localization.awayNatCastMap p (ACris.theta p hp)

/-- The map `θ` on `B⁺_cris` is the localization of the map `θ` on `A_cris`. -/
theorem theta_def : theta p hp = Localization.awayNatCastMap p (ACris.theta p hp) :=
  (rfl)

@[simp]
theorem theta_algebraMap (x : ACris p R) :
    theta p hp (algebraMap (ACris p R) (BCrisPlus p R) x) =
      algebraMap R (Localization.Away (p : R)) (ACris.theta p hp x) :=
  Localization.awayNatCastMap_algebraMap ..

@[simp]
theorem theta_algebraMap_wittVector (w : WittVector p (PreTilt R p)) :
    theta p hp (algebraMap (WittVector p (PreTilt R p)) (BCrisPlus p R) w) =
      algebraMap R (Localization.Away (p : R)) (fontaineTheta R p w) := by
  rw [IsScalarTower.algebraMap_apply _ (ACris p R), theta_algebraMap, ACris.theta_algebraMap]

/-- The map `θ` on `B⁺_cris` is natural in the ring. -/
theorem theta_map (hpS : IsSMulRegular S (p : S)) (f : R →+* S) (x : BCrisPlus p R) :
    theta p hpS (map p f x) = Localization.awayNatCastMap p f (theta p hp x) := by
  simp only [theta, map, Localization.coe_awayNatCastMapₐ]
  exact Localization.awayNatCastMap_apply_eq_of_comp_eq p
    (RingHom.ext fun y ↦ ACris.theta_map p hp hpS f y) x

end Theta

section Action

variable {G H : Type*} [Monoid G] [MulSemiringAction G R] [Monoid H] [MulSemiringAction H S]

/-- An element `g` of a monoid acting on `R` acts on `B⁺_cris(R)` by the map induced by `r ↦ g • r`.
This is a separate instance because otherwise the search for `SMul G (BCrisPlus p R)` first tries
the algebra structures of the completion. -/
instance instSMul : SMul G (BCrisPlus p R) where
  smul g := map p (MulSemiringAction.toRingHom G R g)

variable {p}

theorem smul_def (g : G) (x : BCrisPlus p R) :
    g • x = map p (MulSemiringAction.toRingHom G R g) x :=
  (rfl)

/-- A monoid acting on `R` by ring endomorphisms acts on `B⁺_cris(R)` by functoriality. -/
instance instMulSemiringAction : MulSemiringAction G (BCrisPlus p R) :=
  TauCeti.MulSemiringAction.ofMonoidHom
    (TauCeti.MulSemiringAction.mapRingEnd G (fun e : R →+* R ↦ (map p e : _ →+* BCrisPlus p R))
      (by rw [map_id, AlgHom.id_toRingHom]) fun g h ↦ by rw [map_comp, AlgHom.comp_toRingHom])
    fun g x ↦ by rw [TauCeti.MulSemiringAction.mapRingEnd_apply, smul_def, RingHom.coe_coe]

theorem smul_algebraMap (g : G) (x : ACris p R) :
    g • algebraMap (ACris p R) (BCrisPlus p R) x =
      algebraMap (ACris p R) (BCrisPlus p R) (g • x) :=
  map_algebraMap ..

instance : SMulDistribClass G (ACris p R) (BCrisPlus p R) :=
  ⟨fun g a x ↦ by simp only [Algebra.smul_def, smul_mul', smul_algebraMap]⟩

instance : SMulCommClass G ℚ_[p] (BCrisPlus p R) :=
  ⟨fun g c x ↦ by simp only [smul_def, map_smul]⟩

instance : SMulCommClass G ℤ_[p] (BCrisPlus p R) :=
  ⟨fun g c x ↦ by rw [← algebraMap_smul ℚ_[p] c x, smul_comm, algebraMap_smul]⟩

/-- A ring homomorphism which intertwines actions on `R` and `S` induces a map which intertwines the
actions on `B⁺_cris(R)` and `B⁺_cris(S)`. -/
theorem map_smul_of_map_smul {f : R →+* S} {g : G} {h : H} (hf : ∀ r, f (g • r) = h • f r)
    (x : BCrisPlus p R) : map p f (g • x) = h • map p f x :=
  TauCeti.MulSemiringAction.map_transport_of_map_smul (F'' := fun f ↦ map p f)
    (fun f e x ↦ by rw [map_comp, AlgHom.comp_apply])
    (fun e f x ↦ by rw [map_comp, AlgHom.comp_apply]) hf x

/-- The Frobenius of `B⁺_cris` commutes with the action. -/
@[simp]
theorem frobenius_smul (g : G) (x : BCrisPlus p R) :
    frobenius p R (g • x) = g • frobenius p R x :=
  frobenius_map p _ x

/-- The map `θ` on `B⁺_cris` is equivariant. Here `g` acts on `R[1/p]` by the localization of its
action on `R`. -/
theorem theta_smul (hp : IsSMulRegular R (p : R)) (g : G) (x : BCrisPlus p R) :
    theta p hp (g • x) =
      Localization.awayNatCastMap p (MulSemiringAction.toRingHom G R g) (theta p hp x) :=
  theta_map p hp hp _ x

end Action

end TauCeti.Perfectoid.BCrisPlus
