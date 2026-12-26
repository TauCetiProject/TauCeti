/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import TauCeti.RingTheory.Jacobson.MulOpposite
public import TauCeti.RingTheory.LocalRing.Residue
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient
import TauCeti.RingTheory.Ideal.GoingUp
import TauCeti.RingTheory.Ideal.Quotient.Semilocal
import TauCeti.RingTheory.Jacobson.Quotient

/-!
# Semilocal rings

A possibly noncommutative ring `R` is **semilocal** when its quotient `R ⧸ Ring.jacobson R` by the
Jacobson radical is a semisimple ring. For commutative rings this agrees with having finitely many
maximal ideals (`TauCeti.isSemilocalRing_iff_finite_maximalSpectrum`), but in general a semilocal
ring, such as a matrix ring over an infinite field, may have infinitely many maximal left ideals.

Semilocality is the ring-theoretic half of left perfectness: a left perfect ring is a semilocal ring
whose Jacobson radical is left T-nilpotent. It is also the condition imposed on every endomorphism
ring in a semilocal preadditive category, `TauCeti.IsSemilocalCategory`.

## Main definitions

* `TauCeti.IsSemilocalRing R`: the radical quotient `R ⧸ Ring.jacobson R` is semisimple.

## Main results

* `RingHom.map_jacobson_of_surjective`: the radical of a surjective image of a semilocal ring is
  the image of the radical.
* `RingHom.isSemilocalRing_of_surjective`: the image of a semilocal ring under a surjective ring
  homomorphism is semilocal.
* `TauCeti.IsSemilocalRing.of_surjective_of_ker_le_jacobson`: conversely, a ring is semilocal when
  it maps onto a semilocal ring with kernel inside its Jacobson radical.
* `TauCeti.isSemilocalRing_mulOpposite_iff`: semilocality is left-right symmetric.
* `TauCeti.jacobson_le_iff_isMaximal_of_isIntegral`: in an integral algebra over a semilocal
  commutative ring, the primes containing the Jacobson radical are the maximal ideals.
* `TauCeti.isSemilocalRing_iff_finite_maximalSpectrum`: a commutative ring is semilocal iff it has
  finitely many maximal ideals.
* `TauCeti.IsSemilocalRing.of_isSemiprimaryRing` and `TauCeti.IsSemilocalRing.of_isLocalRing`:
  semiprimary rings, in particular Artinian and semisimple rings, and local rings are semilocal.
  Semiperfect rings are semilocal because `TauCeti.IsSemiperfectRing` extends
  `TauCeti.IsSemilocalRing`.

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Definition (20.1), Propositions
  (20.2) and (20.7), and Examples (20.3).
-/

public section

namespace TauCeti

universe u v

/-- A ring is **semilocal** if its quotient by the Jacobson radical is a semisimple ring. -/
@[mk_iff]
class IsSemilocalRing (R : Type u) [Ring R] : Prop where
  /-- The radical quotient of a semilocal ring is a semisimple ring. -/
  isSemisimpleRing : IsSemisimpleRing (R ⧸ Ring.jacobson R)

attribute [instance] IsSemilocalRing.isSemisimpleRing

variable {R : Type u} {S : Type v} [Ring R] [Ring S]

/-- **A surjective image of a semilocal ring is semilocal** (Lam, Proposition (20.7)). -/
theorem _root_.RingHom.isSemilocalRing_of_surjective [IsSemilocalRing R] (f : R →+* S)
    (hf : Function.Surjective f) : IsSemilocalRing S := by
  have : RingHomSurjective f := ⟨hf⟩
  -- The radical of `R` maps into the radical of `S`, so `S ⧸ Ring.jacobson S` is a quotient of
  -- the semisimple ring `R ⧸ Ring.jacobson R`.
  exact ⟨(Ideal.quotientMap (Ring.jacobson S) f
    (Ring.le_comap_jacobson f)).isSemisimpleRing_of_surjective (Ideal.quotientMap_surjective hf)⟩

open TwoSidedIdeal in
/-- Every further quotient of a semilocal quotient is semilocal. -/
theorem _root_.TwoSidedIdeal.Quotient.isSemilocalRing_of_le {I U : TwoSidedIdeal R} (h : I ≤ U)
    [IsSemilocalRing (R ⧸ I)] : IsSemilocalRing (R ⧸ U) := by
  -- Use the unital factor map on the definitionally equal left-ideal quotients.
  -- `TwoSidedIdeal.Quotient.factor` is only a nonunital homomorphism.
  have : IsSemilocalRing (R ⧸ I.asIdeal) := ‹IsSemilocalRing (R ⧸ I)›
  have hle := asIdeal_le_asIdeal.mpr h
  exact (Ideal.Quotient.factor hle).isSemilocalRing_of_surjective
    (Ideal.Quotient.factor_surjective hle)

/-- **The Jacobson radical of a surjective image of a semilocal ring is the image of its
Jacobson radical.** -/
theorem _root_.RingHom.map_jacobson_of_surjective [IsSemilocalRing R] (f : R →+* S)
    (hf : Function.Surjective f) : (Ring.jacobson R).map f = Ring.jacobson S := by
  have : RingHomSurjective f := ⟨hf⟩
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr (Ring.le_comap_jacobson f)) ?_
  -- The quotient by the image of the radical is a quotient of the semisimple radical quotient of
  -- `R`, so it has zero radical.
  let I := (Ring.jacobson R).map f
  have : IsSemisimpleRing (S ⧸ I) :=
    (Ideal.quotientMap I f Ideal.le_comap_map).isSemisimpleRing_of_surjective
      (Ideal.quotientMap_surjective hf)
  exact Ring.jacobson_le_of_eq_bot (IsSemisimpleRing.jacobson_eq_bot _)

/-- **Semilocality lifts along a surjection with radical kernel.** If `f : R →+* S` is surjective,
its kernel lies in the Jacobson radical of `R` and `S` is semilocal, then `R` is semilocal: its
radical quotient is that of `S` (`RingHom.quotientJacobsonEquivOfSurjective`). -/
theorem IsSemilocalRing.of_surjective_of_ker_le_jacobson [IsSemilocalRing S] (f : R →+* S)
    (hf : Function.Surjective f) (h : RingHom.ker f ≤ Ring.jacobson R) : IsSemilocalRing R :=
  ⟨(f.quotientJacobsonEquivOfSurjective hf h).symm.isSemisimpleRing⟩

/-- Semilocality transfers along a ring isomorphism. -/
theorem _root_.RingEquiv.isSemilocalRing [IsSemilocalRing R] (e : R ≃+* S) : IsSemilocalRing S :=
  e.toRingHom.isSemilocalRing_of_surjective e.surjective

/-- Semilocality is invariant under ring isomorphism. -/
theorem _root_.RingEquiv.isSemilocalRing_iff (e : R ≃+* S) :
    IsSemilocalRing R ↔ IsSemilocalRing S :=
  ⟨fun _ ↦ e.isSemilocalRing, fun _ ↦ e.symm.isSemilocalRing⟩

variable (R) in
/-- **Semilocality is left-right symmetric**: `Rᵐᵒᵖ` is semilocal iff `R` is. -/
@[simp]
theorem isSemilocalRing_mulOpposite_iff : IsSemilocalRing Rᵐᵒᵖ ↔ IsSemilocalRing R := by
  rw [isSemilocalRing_iff, isSemilocalRing_iff,
    Ring.isSemisimpleRing_quotient_jacobson_mulOpposite_iff]

/-- The opposite of a semilocal ring is semilocal. -/
instance IsSemilocalRing.mulOpposite [IsSemilocalRing R] : IsSemilocalRing Rᵐᵒᵖ :=
  (isSemilocalRing_mulOpposite_iff R).mpr ‹_›

/-- **A semiprimary ring is semilocal**; in particular Artinian and semisimple rings are semilocal
(Lam, Examples (20.3)). -/
instance IsSemilocalRing.of_isSemiprimaryRing [IsSemiprimaryRing R] : IsSemilocalRing R :=
  ⟨inferInstance⟩

/-- **A local ring is semilocal** (Lam, Examples (20.3)): its radical quotient is a division
ring. -/
instance IsSemilocalRing.of_isLocalRing [IsLocalRing R] : IsSemilocalRing R :=
  ⟨inferInstance⟩

/-- A prime ideal of a semilocal commutative ring contains the Jacobson radical exactly
when it is maximal. -/
theorem jacobson_le_iff_isMaximal_of_isPrime (R : Type u) [CommRing R] [IsSemilocalRing R]
    (P : Ideal R) [P.IsPrime] :
    Ring.jacobson R ≤ P ↔ P.IsMaximal := by
  refine ⟨?_, fun h ↦ haveI := h; Ring.jacobson_le_of_isMaximal P⟩
  intro h
  let q := Ideal.Quotient.mk (Ring.jacobson R)
  have : (P.map q).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime h
  -- The radical quotient is semisimple by `IsSemilocalRing.isSemisimpleRing`, hence Artinian.
  have hmaximal : (P.map q).IsMaximal := IsArtinianRing.isMaximal_of_isPrime _
  rw [← Ideal.comap_map_mk h]
  exact Ideal.comap_isMaximal_of_surjective q Ideal.Quotient.mk_surjective (H := hmaximal)

/-- In an integral algebra `S` over a semilocal commutative ring `R`, a prime ideal contains the
Jacobson radical exactly when it is maximal. For `S = R` this is
`TauCeti.jacobson_le_iff_isMaximal_of_isPrime`; `S` itself need not be semilocal. -/
theorem jacobson_le_iff_isMaximal_of_isIntegral (R : Type u) {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] [IsSemilocalRing R] [Algebra.IsIntegral R S] (Q : Ideal S) [Q.IsPrime] :
    Ring.jacobson S ≤ Q ↔ Q.IsMaximal := by
  refine ⟨fun h ↦ ?_, fun h ↦ haveI := h; Ring.jacobson_le_of_isMaximal Q⟩
  exact Ideal.isMaximal_of_isIntegral_of_isMaximal_under Q
    ((jacobson_le_iff_isMaximal_of_isPrime R _).mp fun r hr ↦
      h (Ideal.map_le_ringJacobson_of_isIntegral le_rfl (Ideal.mem_map_of_mem _ hr)))

/-- **A commutative ring is semilocal exactly when it has finitely many maximal ideals** (Lam,
Proposition (20.2)), matching the convention `Finite (MaximalSpectrum R)` of commutative algebra
used by Mathlib. -/
theorem isSemilocalRing_iff_finite_maximalSpectrum (R : Type u) [CommRing R] :
    IsSemilocalRing R ↔ Finite (MaximalSpectrum R) := by
  have hJ : Ring.jacobson R = ⨅ I : MaximalSpectrum R, I.asIdeal := by
    rw [Ring.jacobson_eq_sInf_isMaximal, ← MaximalSpectrum.range_asIdeal, sInf_range]
  have hmk : Function.Surjective (Ideal.Quotient.mk (Ring.jacobson R)) :=
    Ideal.Quotient.mk_surjective
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · -- Every maximal ideal of `R` is pulled back from a maximal ideal of `R ⧸ Ring.jacobson R`.
    refine Finite.of_surjective (fun I : MaximalSpectrum (R ⧸ Ring.jacobson R) ↦
      ⟨I.asIdeal.comap _, Ideal.comap_isMaximal_of_surjective _ hmk⟩) fun ⟨I, hI⟩ ↦ ?_
    obtain ⟨q, hq⟩ := exists_maximalSpectrum_comap_mk_eq (m := ⟨I, hI⟩)
      (Ring.jacobson_le_of_isMaximal I)
    exact ⟨q, MaximalSpectrum.ext hq⟩
  · -- By the Chinese remainder theorem `R ⧸ Ring.jacobson R` is a finite product of fields.
    have := Fintype.ofFinite (MaximalSpectrum R)
    have (I : MaximalSpectrum R) : IsSemisimpleRing (R ⧸ I.asIdeal) :=
      letI := Ideal.Quotient.field I.asIdeal
      inferInstance
    exact ⟨((Ideal.quotEquivOfEq hJ).trans (Ideal.quotientInfRingEquivPiQuotient _
      fun I J hIJ ↦ Ideal.isCoprime_of_isMaximal (MaximalSpectrum.ext_iff.not.1 hIJ))).symm
      |>.isSemisimpleRing⟩

end TauCeti
