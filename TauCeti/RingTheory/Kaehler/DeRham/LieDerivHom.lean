/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.GradedCochainComplex
public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative
import TauCeti.LinearAlgebra.ExteriorAlgebra.Derivation.Basic

/-!
# The Lie derivative as a map of de Rham complexes

Let `k → R → S` be maps of commutative rings and let `δ` be a `k`-derivation of `S` such that
`d (δ r) = 0` in `Ω[S⁄R]` for all `r : R`, for instance a lift of a `k`-derivation of `R`. The Lie
derivative along `δ` on the de Rham complex of `S` over `R` is `k`-linear, but not `R`-linear in
general. This file regards the de Rham complex as a complex of `k`-modules, constructs the map of
complexes given by the Lie derivative, and shows that two lifts of the same derivation give
homotopic maps. The homotopy is the contraction with the difference of the two lifts.

## Main definitions

* `TauCeti.KaehlerDeRham.cochainComplexRestrictScalars`: the de Rham complex of `S` over `R` as a
  complex of `k`-modules.
* `Derivation.deRhamLieDerivHom`: the Lie derivative as a map of complexes.
* `Derivation.deRhamLieDerivHomotopy`: the homotopy given by the contraction.
-/

public section

noncomputable section

open CategoryTheory CliffordAlgebra TauCeti TauCeti.KaehlerDeRham

universe uk uR u

variable {k : Type uk} {R : Type uR} {S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]

variable (k R S) in
/-- The algebraic de Rham complex of `S` over `R`, as a complex of `k`-modules. The elements of its
terms are described by `TauCeti.gradedCochainComplexXEquiv`. -/
abbrev TauCeti.KaehlerDeRham.cochainComplexRestrictScalars : CochainComplex (ModuleCat.{u} k) ℤ :=
  gradedCochainComplex
    (fun p ↦ (ExteriorAlgebra.restrictScalarsIntegerGrading R S Ω[S⁄R] p).restrictScalars k)
    ((extDeriv R S).restrictScalars k)
    (LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ (isDGAlgebra R S).map_mem hx)
    fun _ x ↦ extDeriv_extDeriv x.val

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

/-- **Two lifts give homotopic maps of complexes.** Let `P` and `Q` be `k`-derivations of `S` whose
difference is an `R`-derivation `ε`. The contraction with `ε` is a homotopy between the maps of
complexes given by the Lie derivatives along `P` and `Q`. -/
def deRhamLieDerivHomotopy {P Q : Derivation k S S} {ε : Derivation R S S}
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
    {P Q : Derivation k S S} {ε : Derivation R S S}
    (hP : ∀ r : R, KaehlerDifferential.D R S (P (algebraMap R S r)) = 0)
    (hε : ∀ s, P s - Q s = ε s) {p q : ℤ} (hpq : p + -1 = q)
    (x : (cochainComplexRestrictScalars k R S).X p) :
    (gradedCochainComplexXEquiv q (((deRhamLieDerivHomotopy hP hε).hom p q).hom x) :
      ExteriorAlgebra S Ω[S⁄R]) =
      contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) ε.liftKaehlerDifferential
        (gradedCochainComplexXEquiv p x : ExteriorAlgebra S Ω[S⁄R]) :=
  gradedCochainComplexXEquiv_gradedCochainComplexHomotopy_hom_apply _ _ _ _ _ _ _ p q hpq x

end Derivation
