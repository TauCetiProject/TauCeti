/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Basic
public import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.FieldTheory.GaloisCohomology.Inertia
import TauCeti.FieldTheory.GaloisCohomology.Kummer.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ContinuousMulEquiv
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Torsion
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
import TauCeti.RingTheory.LaurentSeries.PowerClass
import TauCeti.RingTheory.LaurentSeries.Puiseux.AbsoluteGalois
import TauCeti.RingTheory.LaurentSeries.Valuation.Ring
import TauCeti.RingTheory.PowerSeries.Hensel
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.CohomologicalDimension

/-!
# The cohomological dimension of `K⸨X⸩`

Let `K` be a separably closed field. The ring `K⟦X⟧` is a strictly henselian discrete valuation
ring, so the absolute Galois group of `K⸨X⸩` has `p`-cohomological dimension at most one for every
`p` nonzero in `K`. For such a prime `p` the dimension is one, as `H¹(K⸨X⸩, μ_p)` is isomorphic to
`ℤ/p`.

If `K` is algebraically closed of characteristic zero, for instance `ℂ`, the absolute Galois group
of `K⸨X⸩` is isomorphic to `ℤ̂`, so its cohomological dimension is one.

The results are stated for `TauCeti.AbsoluteGaloisGroup K⸨X⸩`, the automorphism group of a separable
closure. They transfer to Mathlib's `Field.absoluteGaloisGroup K⸨X⸩` by
`TauCeti.absoluteGaloisGroupRestrictEquiv` and `ContinuousMulEquiv.cohomologicalDimension_congr`.

## Main results

* `TauCeti.LaurentSeries.cohomologicalDimension_absoluteGaloisGroup`: **`cd Gal(K⸨X⸩ˢ/K⸨X⸩) = 1`**
  for `K` algebraically closed of characteristic zero.
* `TauCeti.LaurentSeries.cohomologicalDimensionAt_absoluteGaloisGroup`: `cd_p = 1` for `K` separably
  closed and every prime `p` nonzero in `K`.
* `TauCeti.LaurentSeries.cohomologicalDimensionAt_absoluteGaloisGroup_le_one`: `cd_p ≤ 1` for `K`
  separably closed and every `p` nonzero in `K`, prime or not.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, II.3.3 and II.4.3.
-/

public section

open scoped LaurentSeries PowerSeries

namespace TauCeti.LaurentSeries

universe u

section SepClosed

variable {K : Type u} [Field K] [IsSepClosed K]

/-- **The `p`-cohomological dimension of `K⸨X⸩` is at most one**, for `K` separably closed and `p`
nonzero in `K`. The number `p` need not be prime. -/
theorem cohomologicalDimensionAt_absoluteGaloisGroup_le_one {p : ℕ} (hp : (p : K) ≠ 0) :
    cohomologicalDimensionAt.{u} p (AbsoluteGaloisGroup K⸨X⸩) ≤ 1 := by
  -- The valuation ring `A` of `K⸨X⸩` is isomorphic to `K⟦X⟧`.
  let A := ((PowerSeries.idealX K).valuation K⸨X⸩).valuationSubring
  let e : K⟦X⟧ ≃+* A := (_root_.LaurentSeries.powerSeriesEquivSubring K).trans
    (RingEquiv.subringCongr (toSubring_valuationSubring_idealX K).symm)
  have : IsSepClosed (IsLocalRing.ResidueField K⟦X⟧) :=
    .of_ringEquiv PowerSeries.residueFieldOfPowerSeries.symm
  have : IsStrictlyHenselianLocalRing A := e.isStrictlyHenselianLocalRing
  have : IsDiscreteValuationRing A :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e
  obtain ⟨ϖ, hϖ⟩ := Valuation.IsRankOneDiscrete.exists_forall_eq_zpow A.valuation
  refine mod_cast (cohomologicalDimensionAt_le_iff p _ 1).2 <|
    cohomologicalDimensionLE_iff.2 fun M _ _ _ _ _ hM i hi ↦
    subsingleton_continuousCohomology_of_forall_addOrderOf_eq.{u, u}
      (hM.isAddTorsion (by rintro rfl; simp at hp)) (fun q hq ⟨x, hx⟩ ↦ ?_) hi
  have : Fact q.Prime := ⟨hq⟩
  -- A prime `q` which is the order of an element of `M` divides `p`, so it is invertible in `A`.
  obtain ⟨m, hm⟩ := hM x
  have hqp : q ∣ p := hq.dvd_of_dvd_pow (hx ▸ addOrderOf_dvd_of_nsmul_eq_zero hm)
  have hqK : IsUnit (q : K) := (ne_zero_of_dvd_ne_zero hp (Nat.cast_dvd_cast hqp)).isUnit
  have hqA : IsUnit (q : A) := by
    simpa using hqK.map ((e : K⟦X⟧ →+* A).comp PowerSeries.C)
  exact A.cohomologicalDimensionAt_absoluteGaloisGroup_le_one_of_isStrictlyHenselianLocalRing hqA ϖ
    fun x hx ↦ ⟨1, one_ne_zero, by simpa using hϖ x hx⟩

/-- **The `p`-cohomological dimension of `K⸨X⸩` is one**, for `K` separably closed and every prime
`p` nonzero in `K`. -/
@[simp]
theorem cohomologicalDimensionAt_absoluteGaloisGroup {p : ℕ} [Fact p.Prime] (hp : (p : K) ≠ 0) :
    cohomologicalDimensionAt.{u} p (AbsoluteGaloisGroup K⸨X⸩) = 1 := by
  refine (cohomologicalDimensionAt_absoluteGaloisGroup_le_one hp).antisymm
    (Order.one_le_iff_ne_zero.2 fun h ↦ ?_)
  -- Otherwise `H¹(K⸨X⸩, μ_p)` is trivial, but it is isomorphic to `ℤ/p`.
  have hpX : IsUnit (p : K⸨X⸩) := by
    simpa using (algebraMap K K⸨X⸩).injective.ne hp
  have hM : IsAddPGroup p (KummerCoeff K⸨X⸩ p) :=
    .of_card (n := 1) (by rw [pow_one, natCard_kummerCoeff hpX])
  have := (cohomologicalDimensionAt_eq_zero_iff p _).1 h (KummerCoeff K⸨X⸩ p) hM 1 one_pos
  have := (ContCohomology.explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup K⸨X⸩)
    (KummerCoeff K⸨X⸩ p)).toEquiv.subsingleton
  have := (kummerIso K⸨X⸩ p hpX).toEquiv.subsingleton
  have : NeZero (p : K) := ⟨hp⟩
  have := (powerClassEquivZMod (fun a ↦ IsSepClosed.exists_pow_nat_eq a p) hp).symm.toEquiv
    |>.subsingleton
  exact not_subsingleton (Multiplicative (ZMod p)) this

end SepClosed

variable (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]

/-- **The cohomological dimension of `K⸨X⸩` is one**, for `K` algebraically closed of characteristic
zero. -/
@[simp]
theorem cohomologicalDimension_absoluteGaloisGroup :
    cohomologicalDimension.{u} (AbsoluteGaloisGroup K⸨X⸩) = 1 := by
  obtain ⟨e⟩ := nonempty_absoluteGaloisGroup_continuousMulEquiv_zHat K
  rw [e.cohomologicalDimension_congr, zHat.cohomologicalDimension_eq_one]

end TauCeti.LaurentSeries
