/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Twist
public import TauCeti.RingTheory.QCalculus.Framing.Modified

/-!
# The Koszul complex of a modified `q`-framing

The modified `q`-derivatives `D_s = (γ_s - 1) / x_s` of a modified `q`-framing
(`TauCeti.ModifiedQFraming`) commute, so they have a Koszul complex. If the coordinates are units,
it is isomorphic to the Koszul complex of the operators `γ_s - 1`, through multiplication of the
coefficient of `J` by `∏_{s ∈ J} x_s`.

## Main definitions

* `TauCeti.ModifiedQFraming.koszulComplex`: the Koszul complex of the `D_s`.
* `TauCeti.ModifiedQFraming.koszulComplexIsoOfIsUnit`: the comparison with the Koszul complex of
  the `γ_s - 1` for invertible coordinates.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Example 3.12, pp. 25–26.
-/

public section

noncomputable section

namespace TauCeti.ModifiedQFraming

variable {ι D E : Type*} [CommRing D] [CommRing E] [Algebra D E] {q : D}
  (F : ModifiedQFraming ι E q)

/-- Multiplication by an invertible coordinate, as an automorphism of the `D`-module `E`. -/
private def coordUnit (hu : ∀ s, IsUnit (F.coord s)) (s : ι) : (Module.End D E)ˣ :=
  Units.map (Algebra.lmul D E : E →* Module.End D E) (hu s).unit

private theorem val_coordUnit (hu : ∀ s, IsUnit (F.coord s)) (s : ι) :
    (F.coordUnit hu s : Module.End D E) = Algebra.lmul D E (F.coord s) :=
  rfl

private theorem pairwise_commute_coordUnit (hu : ∀ s, IsUnit (F.coord s)) :
    Pairwise (Function.onFun Commute (F.coordUnit hu)) :=
  fun _ _ _ ↦ (Commute.all _ _).map (Units.map (Algebra.lmul D E : E →* Module.End D E))

private theorem pairwise_commute_coordUnit_qDeriv (hu : ∀ s, IsUnit (F.coord s)) :
    Pairwise fun s t ↦ Commute (F.coordUnit hu s : Module.End D E) (F.qDeriv t) :=
  fun s t h ↦ LinearMap.ext fun f ↦ by
    simp [val_coordUnit, qDeriv_mul, F.qDeriv_coord_of_ne h, F.gamma_coord_of_ne h]

private theorem gamma_sub_one_eq_coordUnit_mul (hu : ∀ s, IsUnit (F.coord s)) (s : ι) :
    ((F.gamma s).toLinearMap - 1 : Module.End D E) = F.coordUnit hu s * F.qDeriv s :=
  LinearMap.ext fun f ↦ by simp [val_coordUnit, coord_mul_qDeriv]

variable [LinearOrder ι]

/-- The **Koszul complex of the modified `q`-derivatives** `D_s` on `E`. -/
abbrev koszulComplex : CochainComplex (ModuleCat D) ℤ :=
  koszulCochainComplex F.qDeriv F.pairwise_commute_qDeriv

/-- **Invertible coordinates.** If the coordinates are units, for instance on a Laurent torus, the
Koszul complex of the operators `D_s` is isomorphic to that of the operators `γ_s - 1`. The
isomorphism multiplies the coefficient of `J` by `∏_{s ∈ J} x_s`
(`TauCeti.ModifiedQFraming.koszulComplexIsoOfIsUnit_hom_f_val`). -/
def koszulComplexIsoOfIsUnit (hu : ∀ s, IsUnit (F.coord s)) :
    F.koszulComplex ≅ koszulCochainComplex
      (fun s ↦ ((F.gamma s).toLinearMap - 1 : Module.End D E)) F.pairwise_commute_gamma_sub_one :=
  koszulCochainComplexTwistIso (F.coordUnit hu) (F.pairwise_commute_coordUnit hu) _ _
    (F.pairwise_commute_coordUnit_qDeriv hu) (F.gamma_sub_one_eq_coordUnit_mul hu)

/-- The comparison `TauCeti.ModifiedQFraming.koszulComplexIsoOfIsUnit` multiplies the coefficient of
`J` by the product of the coordinates in `J`. -/
@[simp]
theorem koszulComplexIsoOfIsUnit_hom_f_val (hu : ∀ s, IsUnit (F.coord s)) (n : ℤ)
    (ω : F.koszulComplex.X n) (J : Finset ι) :
    Subtype.val ((F.koszulComplexIsoOfIsUnit hu).hom.f n ω) J =
      (∏ s ∈ J, F.coord s) * Subtype.val ω J := by
  refine (congrFun (koszulCochainComplexTwistIso_hom_f_val _ (F.pairwise_commute_coordUnit hu) _ _
    _ _ n ω) J).trans ?_
  have h := Finset.map_noncommProd J F.coord (fun _ _ _ _ _ ↦ .all _ _) (Algebra.lmul D E)
  rw [Finset.noncommProd_eq_prod] at h
  rw [coe_koszulCochainTwistEquiv, koszulCochainTwist_apply]
  exact (LinearMap.congr_fun h _).symm

end TauCeti.ModifiedQFraming
