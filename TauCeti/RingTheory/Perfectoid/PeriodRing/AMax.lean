/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.Action.End
public import TauCeti.RingTheory.Perfectoid.AMax.IdealEnvelope.Functoriality
public import TauCeti.RingTheory.Perfectoid.PeriodRing.Basic
public import TauCeti.RingTheory.Perfectoid.PreTilt.Action
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.AdicCompletion.Localization.Subalgebra

/-!
# Structures on the period ring `A_max`

Let `R` be a `p`-adically complete ring in which `p` is not a unit, `A_inf = W(R♭)` and
`θ : A_inf → R` Fontaine's map. The ring `A_max` of `R` is the `p`-adic completion of
`A_inf[ker θ / p]`. This file constructs its functoriality in `R`, its Frobenius, the extension of
`θ`, and the action of a monoid acting on `R`. Each of these is determined by its values on `A_inf`,
because `A_max` has no `p`-torsion.

No generator of `ker θ` occurs. The extension of `θ` requires that `R` has no `p`-torsion; it kills
the fractions `x / p` with `x ∈ ker θ`.

## Main definitions

* `AMax.map p f`: the map `A_max(R) → A_max(S)` induced by a ring homomorphism `f : R →+* S`.
* `AMax.frobenius p R`: the Frobenius endomorphism.
* `AMax.theta p hp`: the extension `A_max(R) → R` of Fontaine's map.
* `AMax.instMulSemiringAction`: the action on `A_max(R)` of a monoid acting on `R`.

## Main results

* `AMax.map_id`, `AMax.map_comp`: functoriality.
* `AMax.eq_frobenius`, `AMax.eq_theta`: uniqueness of the Frobenius and of the extension of `θ`.
* `AMax.frobenius_map`, `AMax.theta_map`: naturality of both.
* `AMax.frobenius_smul`, `AMax.theta_smul`: equivariance of both.

## Provenance

The extension of `θ` and the action correspond to `New.Period.thetaAmax` and `New.Period.actAmax` of
`grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean`, stated here for any
`p`-adically complete ring without `p`-torsion, respectively for any monoid acting on `R`.

## References

* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), §III.2.
* P. Colmez, *Espaces de Banach de dimension finie*, J. Inst. Math. Jussieu **1** (2002), 331–439,
  §8.5.
-/

public noncomputable section

open _root_.WittVector

open scoped TauCeti.Perfectoid.ACris

namespace TauCeti.Perfectoid.AMax

open periodMaxEnvelopeOfIdeal (Completion)

variable (p : ℕ) [Fact p.Prime] {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]
  [Fact ¬IsUnit (p : S)] [IsAdicComplete (Ideal.span {(p : S)}) S]
  [Fact ¬IsUnit (p : T)] [IsAdicComplete (Ideal.span {(p : T)}) T]

section Map

/-- The map `A_max(R) → A_max(S)` induced by a ring homomorphism `f : R →+* S`. -/
def map (f : R →+* S) : AMax p R →ₐ[ℤ_[p]] AMax p S where
  __ := Completion.map p (WittVector.map (PreTilt.map p f))
    ((Ideal.map_le_iff_le_comap.mpr (ker_fontaineTheta_le_comap f)).trans le_sup_left)
  commutes' := RingHom.congr_fun (PadicInt.ringHom_eq_of_isHausdorff
    (RingHom.comp _ (algebraMap ℤ_[p] (AMax p R))) (algebraMap ℤ_[p] (AMax p S)))

/-- The map induced by `f` is the extension to the completed envelopes of the map induced by `f` on
Witt vectors of the tilts. -/
theorem map_def (f : R →+* S) :
    (map p f : AMax p R →+* AMax p S) = Completion.map p (WittVector.map (PreTilt.map p f))
      ((Ideal.map_le_iff_le_comap.mpr (ker_fontaineTheta_le_comap f)).trans le_sup_left) :=
  (rfl)

@[simp]
theorem map_algebraMap (f : R →+* S) (w : WittVector p (PreTilt R p)) :
    map p f (algebraMap (WittVector p (PreTilt R p)) (AMax p R) w) =
      algebraMap (WittVector p (PreTilt S p)) (AMax p S) (WittVector.map (PreTilt.map p f) w) :=
  Completion.map_algebraMap ..

/-- The map induced by `f` sends `x / p` to the fraction with numerator the image of `x`. -/
@[simp]
theorem map_divP (f : R →+* S) (x : RingHom.ker (fontaineTheta R p)) :
    map p f (Completion.divP p (RingHom.ker (fontaineTheta R p)) x) =
      Completion.divP p (RingHom.ker (fontaineTheta S p)) ⟨WittVector.map (PreTilt.map p f) x,
        ker_fontaineTheta_le_comap f x.property⟩ :=
  Completion.map_divP ..

/-- The map induced by the identity of `R` is the identity. -/
@[simp]
theorem map_id : map p (RingHom.id R) = AlgHom.id ℤ_[p] (AMax p R) :=
  AlgHom.toRingHom_injective (Completion.eq_map p _ _ fun w ↦ by simp).symm

/-- The map induced by a composite is the composite of the induced maps. -/
theorem map_comp (g : S →+* T) (f : R →+* S) : map p (g.comp f) = (map p g).comp (map p f) :=
  AlgHom.toRingHom_injective
    (Completion.eq_map p _ _ fun w ↦ by simp [PreTilt.map_comp, WittVector.map_comp]).symm

end Map

section Frobenius

variable (R) in
/-- The Frobenius endomorphism of `A_max`, which extends the Witt vector Frobenius of `A_inf`. -/
def frobenius : AMax p R →ₐ[ℤ_[p]] AMax p R where
  __ := Completion.frobeniusLift p (RingHom.ker (fontaineTheta R p)) WittVector.frobenius
    (WittVector.isFrobeniusLift_frobenius p _)
  commutes' := RingHom.congr_fun (PadicInt.ringHom_eq_of_isHausdorff
    (RingHom.comp _ (algebraMap ℤ_[p] (AMax p R))) (algebraMap ℤ_[p] (AMax p R)))

/-- The Frobenius of `A_max` is the extension of the Witt vector Frobenius to the completed
envelope. -/
theorem frobenius_def :
    (frobenius p R : AMax p R →+* AMax p R) =
      Completion.frobeniusLift p (RingHom.ker (fontaineTheta R p)) WittVector.frobenius
        (WittVector.isFrobeniusLift_frobenius p _) :=
  (rfl)

@[simp]
theorem frobenius_algebraMap (w : WittVector p (PreTilt R p)) :
    frobenius p R (algebraMap (WittVector p (PreTilt R p)) (AMax p R) w) =
      algebraMap (WittVector p (PreTilt R p)) (AMax p R) (WittVector.frobenius w) :=
  Completion.frobeniusLift_algebraMap ..

/-- The Frobenius of `A_max` is the only ring endomorphism which extends the Witt vector
Frobenius. -/
theorem eq_frobenius {g : AMax p R →+* AMax p R}
    (hg : ∀ w, g (algebraMap (WittVector p (PreTilt R p)) (AMax p R) w) =
      algebraMap (WittVector p (PreTilt R p)) (AMax p R) (WittVector.frobenius w)) :
    g = frobenius p R :=
  (Completion.eq_frobeniusLift p _ _ _ hg).trans (frobenius_def p).symm

/-- The Frobenius of `A_max` is natural in the ring. -/
theorem frobenius_map (f : R →+* S) (x : AMax p R) :
    frobenius p S (map p f x) = map p f (frobenius p R x) :=
  Completion.frobeniusLift_map p _ _ _ _ _ _
    (RingHom.ext fun w ↦ (WittVector.map_frobenius (PreTilt.map p f) w).symm) x

end Frobenius

section Theta

/-- The extension `A_max → R` of Fontaine's map `θ : A_inf → R`, for `R` without `p`-torsion. -/
def theta (hp : IsSMulRegular R (p : R)) : AMax p R →+* R :=
  Completion.lift hp (fontaineTheta R p)
    (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ by simp [RingHom.mem_ker.mp hx])

variable (hp : IsSMulRegular R (p : R))

/-- The map `θ` on `A_max` is the lift of Fontaine's map to the completed envelope. -/
theorem theta_def : theta p hp = Completion.lift hp (fontaineTheta R p)
    (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ by simp [RingHom.mem_ker.mp hx]) :=
  (rfl)

@[simp]
theorem theta_algebraMap (w : WittVector p (PreTilt R p)) :
    theta p hp (algebraMap (WittVector p (PreTilt R p)) (AMax p R) w) = fontaineTheta R p w :=
  Completion.lift_algebraMap ..

/-- The extension of `θ` kills the fractions `x / p` with `x ∈ ker θ`. -/
@[simp]
theorem theta_divP (x : RingHom.ker (fontaineTheta R p)) :
    theta p hp (Completion.divP p (RingHom.ker (fontaineTheta R p)) x) = 0 := by
  rw [theta_def, Completion.lift_divP_eq_iff, RingHom.mem_ker.mp x.property, mul_zero]

/-- The extension of `θ` to `A_max` is unique. -/
theorem eq_theta {g : AMax p R →+* R}
    (hg : ∀ w, g (algebraMap (WittVector p (PreTilt R p)) (AMax p R) w) = fontaineTheta R p w) :
    g = theta p hp :=
  Completion.eq_lift _ _ _ hg

/-- The extension of `θ` is natural in the ring. -/
theorem theta_map (hpS : IsSMulRegular S (p : S)) (f : R →+* S) (x : AMax p R) :
    theta p hpS (map p f x) = f (theta p hp x) := by
  refine RingHom.congr_fun (f := (theta p hpS).comp (map p f : AMax p R →+* AMax p S))
    (g := f.comp (theta p hp)) ?_ x
  exact Subalgebra.ringHom_ext_adicCompletion_of_isLocalizationAway _ p hpS (by simp)

end Theta

section Action

variable {G H : Type*} [Monoid G] [MulSemiringAction G R] [Monoid H] [MulSemiringAction H S]

/-- An element `g` of a monoid acting on `R` acts on `A_max(R)` by the map induced by `r ↦ g • r`.
This is a separate instance because otherwise the search for `SMul G (AMax p R)` first tries the
algebra structures of the completion. -/
instance instSMul : SMul G (AMax p R) where
  smul g := map p (MulSemiringAction.toRingHom G R g)

variable {p}

/-- An element `g` acts by the map induced by `r ↦ g • r`. -/
theorem smul_def (g : G) (x : AMax p R) :
    g • x = map p (MulSemiringAction.toRingHom G R g) x :=
  (rfl)

/-- A monoid acting on `R` by ring endomorphisms acts on `A_max(R)` by functoriality. -/
instance instMulSemiringAction : MulSemiringAction G (AMax p R) :=
  TauCeti.MulSemiringAction.ofMonoidHom
    (TauCeti.MulSemiringAction.mapRingEnd G (fun e : R →+* R ↦ (map p e : _ →+* AMax p R))
      (by rw [map_id, AlgHom.id_toRingHom]) fun g h ↦ by rw [map_comp, AlgHom.comp_toRingHom])
    fun g x ↦ by rw [TauCeti.MulSemiringAction.mapRingEnd_apply, smul_def, RingHom.coe_coe]

/-- The structure map `W(R♭) → A_max(R)` is equivariant.

Not a simp lemma: on the left-hand side `simp` tries Mathlib's `smul_algebraMap`, and the search for
its instance `SMulCommClass G (WittVector p (PreTilt R p)) (AMax p R)` times out. -/
theorem smul_algebraMap (g : G) (w : WittVector p (PreTilt R p)) :
    g • algebraMap (WittVector p (PreTilt R p)) (AMax p R) w =
      algebraMap (WittVector p (PreTilt R p)) (AMax p R) (g • w) := by
  rw [smul_def, map_algebraMap, ← PreTilt.toRingHom_wittVector_eq_map,
    MulSemiringAction.toRingHom_apply]

instance : SMulDistribClass G (WittVector p (PreTilt R p)) (AMax p R) :=
  ⟨fun g w x ↦ by simp only [Algebra.smul_def, smul_mul', smul_algebraMap]⟩

instance : SMulCommClass G ℤ_[p] (AMax p R) :=
  ⟨fun g c x ↦ by simp only [smul_def, map_smul]⟩

/-- A ring homomorphism which intertwines actions on `R` and `S` induces a map which intertwines the
actions on `A_max(R)` and `A_max(S)`. The acting monoids may differ, as for the restriction of an
action to a subgroup. -/
theorem map_smul_of_map_smul {f : R →+* S} {g : G} {h : H} (hf : ∀ r, f (g • r) = h • f r)
    (x : AMax p R) : map p f (g • x) = h • map p f x :=
  TauCeti.MulSemiringAction.map_transport_of_map_smul (F'' := fun f ↦ map p f)
    (fun f e x ↦ by rw [map_comp, AlgHom.comp_apply])
    (fun e f x ↦ by rw [map_comp, AlgHom.comp_apply]) hf x

/-- The Frobenius of `A_max` commutes with the action. -/
@[simp]
theorem frobenius_smul (g : G) (x : AMax p R) : frobenius p R (g • x) = g • frobenius p R x :=
  frobenius_map p _ x

/-- The extension of `θ` to `A_max` is equivariant. -/
theorem theta_smul (hp : IsSMulRegular R (p : R)) (g : G) (x : AMax p R) :
    theta p hp (g • x) = g • theta p hp x :=
  theta_map p hp hp _ x

end Action

end TauCeti.Perfectoid.AMax
