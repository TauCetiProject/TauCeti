/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.DeRham.CochainComplex
public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative.Basic

/-!
# The Lie derivative as a map of de Rham complexes

Let `k → R → S` be maps of commutative rings and let `δ` be a `k`-derivation of `S` such that
`d (δ r) = 0` in `Ω[S⁄R]` for all `r : R`, for instance a lift of a `k`-derivation of `R`. The Lie
derivative along `δ` on the de Rham complex of `S` over `R` is `k`-linear, but not `R`-linear in
general. This file constructs the map of complexes of `k`-modules given by the Lie derivative, and
shows that two lifts of the same derivation give homotopic maps. The homotopy is the contraction
with the difference of the two lifts. Successive change-of-lift homotopies on the same relative
de Rham complex compose to the direct homotopy (`Derivation.deRhamLieDerivHomotopy_trans`).
Their components add by `Derivation.deRhamLieDerivHomotopy_hom_add`. In particular, the middle
lift cancels on triple overlaps.

## Main definitions

* `Derivation.deRhamLieDerivHom`: the Lie derivative as a map of complexes.
* `Derivation.deRhamLieDerivHomotopy`: the homotopy given by the contraction.
-/

public section

noncomputable section

open CategoryTheory CliffordAlgebra TauCeti TauCeti.KaehlerDeRham

universe uk uR u

variable {k : Type uk} {R : Type uR} {S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]

namespace Derivation

/-- **The Lie derivative as a map of complexes.** The Lie derivative along `δ` on the de Rham
complex of `S` over `R`, as a map of complexes of `k`-modules. -/
def deRhamLieDerivHom (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) :
    cochainComplexRestrictScalars k R S ⟶ cochainComplexRestrictScalars k R S :=
  gradedCochainComplexHom (δ.deRhamLieDeriv hδ)
    (LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
      rw [add_zero]
      exact δ.deRhamLieDeriv_mem_grading hδ hx)
    fun _ x ↦ δ.extDeriv_deRhamLieDeriv hδ x

/-- On elements, `deRhamLieDerivHom` is the Lie derivative `deRhamLieDeriv`. -/
@[simp]
theorem gradedCochainComplexXEquiv_deRhamLieDerivHom_f_apply (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) (p : ℤ)
    (x : (cochainComplexRestrictScalars k R S).X p) :
    (gradedCochainComplexXEquiv p (((δ.deRhamLieDerivHom hδ).f p).hom x) :
      ExteriorAlgebra S Ω[S⁄R]) = δ.deRhamLieDeriv hδ (gradedCochainComplexXEquiv p x) :=
  gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply _ _ _ p x

/-- The zero derivation induces the zero map on the restricted de Rham cochain complex. -/
@[simp]
theorem deRhamLieDerivHom_zero
    (h₀ : ∀ r : R, KaehlerDifferential.D R S ((0 : Derivation k S S) (algebraMap R S r)) = 0) :
    (0 : Derivation k S S).deRhamLieDerivHom h₀ = 0 := by
  ext p x : 3
  apply (gradedCochainComplexXEquiv p).injective
  apply Subtype.ext
  simp [deRhamLieDeriv_zero]

/-- `deRhamLieDerivHom` is additive in the derivation. -/
theorem deRhamLieDerivHom_add {δ₁ δ₂ : Derivation k S S}
    (h₁ : ∀ r : R, KaehlerDifferential.D R S (δ₁ (algebraMap R S r)) = 0)
    (h₂ : ∀ r : R, KaehlerDifferential.D R S (δ₂ (algebraMap R S r)) = 0) :
    (δ₁ + δ₂).deRhamLieDerivHom (D_add_algebraMap_eq_zero h₁ h₂) =
      δ₁.deRhamLieDerivHom h₁ + δ₂.deRhamLieDerivHom h₂ := by
  ext p x : 3
  apply (gradedCochainComplexXEquiv p).injective
  apply Subtype.ext
  simp [deRhamLieDeriv_add h₁ h₂]

/-- `deRhamLieDerivHom` respects negation of derivations. -/
theorem deRhamLieDerivHom_neg {δ : Derivation k S S}
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) :
    (-δ).deRhamLieDerivHom (D_neg_algebraMap_eq_zero hδ) = -δ.deRhamLieDerivHom hδ := by
  ext p x : 3
  apply (gradedCochainComplexXEquiv p).injective
  apply Subtype.ext
  simp [deRhamLieDeriv_neg hδ]

/-- **Two lifts give homotopic maps of complexes.** Let `P` and `Q` be `k`-derivations of `S` whose
difference is an `R`-derivation `ε`. The contraction with `ε` is a homotopy between the maps of
complexes given by the Lie derivatives along `P` and `Q`. -/
def deRhamLieDerivHomotopy (P : Derivation k S S) {Q : Derivation k S S} {ε : Derivation R S S}
    (hP : ∀ r : R, KaehlerDifferential.D R S (P (algebraMap R S r)) = 0)
    (hε : ∀ s, P s - Q s = ε s) :
    Homotopy (P.deRhamLieDerivHom hP)
      (Q.deRhamLieDerivHom (D_algebraMap_eq_zero_of_sub_eq hP hε)) :=
  gradedCochainComplexHomotopy _ _ _ _
    ((contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R]))
      ε.liftKaehlerDifferential).restrictScalars k)
    (LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦
      ExteriorAlgebra.mem_restrictScalarsIntegerGrading_iff.mpr <|
        ExteriorAlgebra.contractLeft_mem_integerGrading _
          (ExteriorAlgebra.mem_restrictScalarsIntegerGrading_iff.mp hx))
    fun _ x ↦ sub_eq_iff_eq_add.mp
      (deRhamLieDeriv_sub_deRhamLieDeriv_eq_extDeriv_contractLeft_add_of_sub_eq hP hε x.val)

/-- On elements, `deRhamLieDerivHomotopy` is the contraction with `ε`. -/
theorem gradedCochainComplexXEquiv_deRhamLieDerivHomotopy_hom_apply
    (P : Derivation k S S) {Q : Derivation k S S} {ε : Derivation R S S}
    (hP : ∀ r : R, KaehlerDifferential.D R S (P (algebraMap R S r)) = 0)
    (hε : ∀ s, P s - Q s = ε s) {p q : ℤ} (hpq : p + -1 = q)
    (x : (cochainComplexRestrictScalars k R S).X p) :
    (gradedCochainComplexXEquiv q (((P.deRhamLieDerivHomotopy hP hε).hom p q).hom x) :
      ExteriorAlgebra S Ω[S⁄R]) =
      contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) ε.liftKaehlerDifferential
        (gradedCochainComplexXEquiv p x : ExteriorAlgebra S Ω[S⁄R]) :=
  gradedCochainComplexXEquiv_gradedCochainComplexHomotopy_hom_apply _ _ _ _ _ _ _ p q hpq x

/-- For three lifts on `S`, composing the homotopies for successive differences `ε` and `η`
gives the homotopy for `ε + η`. On triple overlaps this expresses the cocycle identity for
the differences of lifts in Katz, *Nilpotent connections and the monodromy theorem* (1970),
§3.4, pp. 185–186, (3.4.5)–(3.4.12). -/
@[simp]
theorem deRhamLieDerivHomotopy_trans (P : Derivation k S S) {Q T : Derivation k S S}
    {ε η : Derivation R S S}
    (hP : ∀ r : R, KaehlerDifferential.D R S (P (algebraMap R S r)) = 0)
    (hε : ∀ s, P s - Q s = ε s) (hη : ∀ s, Q s - T s = η s) :
    (P.deRhamLieDerivHomotopy hP hε).trans
      (Q.deRhamLieDerivHomotopy (D_algebraMap_eq_zero_of_sub_eq hP hε) hη) =
    (P.deRhamLieDerivHomotopy (Q := T) (ε := ε + η) hP fun s ↦ by
      rw [_root_.add_apply, ← hε, ← hη, sub_add_sub_cancel]) := by
  apply Homotopy.ext
  funext p q
  rw [Homotopy.trans_hom]
  by_cases h : (ComplexShape.up ℤ).Rel q p
  · have hpq : p + -1 = q := by
      rw [← (ComplexShape.up_Rel ℤ q p).mp h, add_neg_cancel_right]
    ext x
    apply (gradedCochainComplexXEquiv q).injective
    apply Subtype.ext
    simp only [ModuleCat.hom_add, LinearMap.add_apply, map_add, Submodule.coe_add,
      gradedCochainComplexXEquiv_deRhamLieDerivHomotopy_hom_apply _ _ _ hpq]
    have hadd : (ε + η).liftKaehlerDifferential =
        ε.liftKaehlerDifferential + η.liftKaehlerDifferential := by
      simpa only [KaehlerDifferential.linearMapEquivDerivation_symm_apply] using
        map_add (KaehlerDifferential.linearMapEquivDerivation R S).symm ε η
    rw [hadd, map_add, LinearMap.add_apply]
  · simp only [Homotopy.zero _ p q h, zero_add]

/-- For `P`, `Q` and `T` on `S`, the components for successive `R`-linear differences `ε` and
`η` sum to the component for the direct difference `ε + η`. For the application to the cocycle
of lift differences, see Katz (1970), §3.4, pp. 185–186, (3.4.5)–(3.4.12). -/
@[simp]
theorem deRhamLieDerivHomotopy_hom_add (P : Derivation k S S) {Q T : Derivation k S S}
    {ε η : Derivation R S S}
    (hP : ∀ r : R, KaehlerDifferential.D R S (P (algebraMap R S r)) = 0)
    (hε : ∀ s, P s - Q s = ε s) (hη : ∀ s, Q s - T s = η s) (p q : ℤ) :
    (P.deRhamLieDerivHomotopy hP hε).hom p q +
      (Q.deRhamLieDerivHomotopy (D_algebraMap_eq_zero_of_sub_eq hP hε) hη).hom p q =
    (P.deRhamLieDerivHomotopy (Q := T) (ε := ε + η) hP fun s ↦ by
      rw [_root_.add_apply, ← hε, ← hη, sub_add_sub_cancel]).hom p q := by
  simpa only [Homotopy.trans_hom] using
    congrArg (fun H ↦ H.hom p q) (P.deRhamLieDerivHomotopy_trans hP hε hη)

/-- The change-of-lift homotopy from a lift to itself (with zero difference) is `Homotopy.refl`. -/
@[simp]
theorem deRhamLieDerivHomotopy_refl (P : Derivation k S S)
    (hP : ∀ r : R, KaehlerDifferential.D R S (P (algebraMap R S r)) = 0) :
    P.deRhamLieDerivHomotopy (Q := P) (ε := 0) hP (fun s ↦ by simp) =
      Homotopy.refl (P.deRhamLieDerivHom hP) := by
  apply Homotopy.ext
  funext p q
  rw [Homotopy.refl_hom]
  by_cases h : (ComplexShape.up ℤ).Rel q p
  · have hpq : p + -1 = q := by
      rw [← (ComplexShape.up_Rel ℤ q p).mp h, add_neg_cancel_right]
    ext x
    apply (gradedCochainComplexXEquiv q).injective
    apply Subtype.ext
    rw [gradedCochainComplexXEquiv_deRhamLieDerivHomotopy_hom_apply _ _ _ hpq]
    simp
  · exact Homotopy.zero _ p q h

end Derivation
