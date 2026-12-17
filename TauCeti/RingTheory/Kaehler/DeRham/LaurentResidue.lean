/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.Algebra.Homology.DG.Algebra.Cohomology
public import TauCeti.RingTheory.Kaehler.DeRham.Basic
public import TauCeti.RingTheory.LaurentSeries.KaehlerDifferential.Residue
import TauCeti.RingTheory.Derivation.Basic

/-!
# Degree-one exactness and Laurent residue obstruction in algebraic de Rham cohomology

In the relative algebraic de Rham complex `(TauCeti.KaehlerDeRham.isDGAlgebra R S)` of a
commutative `R`-algebra `S`, a closed one-form `ω : Ω[S⁄R]` vanishes in cohomology if and only if
`ω = KaehlerDifferential.D R S s` for some `s : S`
(`TauCeti.KaehlerDeRham.quotientMk_ι_eq_zero_iff`).

Given a field `K` and a ring homomorphism `φ : S →+* K⸨X⸩` whose composition with
`algebraMap R S` is killed by `TauCeti.ContinuousKaehlerDifferential.D K`, the universal property
of Kähler differentials induces a map `Ω[S⁄R] →+ ContinuousKaehlerDifferential K` and hence a
residue functional `laurentResidue φ hR : Ω[S⁄R] →+ K` vanishing on exact one-forms. Any closed
one-form with nonzero residue therefore represents a nonzero class in
`(TauCeti.KaehlerDeRham.isDGAlgebra R S).Cohomology`.

Specializing to `S = LaurentPolynomial R` via any ring homomorphism `ε : R →+* K` (for instance
`R = K[t]` with `Polynomial.evalRingHom 0`), the logarithmic differential `T (-1) • d(T 1)` has
residue `1` and hence is nonzero in
`(TauCeti.KaehlerDeRham.isDGAlgebra R (LaurentPolynomial R)).Cohomology` in every characteristic.

## Main definitions

* `TauCeti.KaehlerDeRham.toContinuousKaehlerDifferential`: map
  `Ω[S⁄R] →+ ContinuousKaehlerDifferential K` induced by `φ : S →+* K⸨X⸩` killing `R` under
  `ContinuousKaehlerDifferential.D K`.
* `TauCeti.KaehlerDeRham.laurentResidue`: residue functional `Ω[S⁄R] →+ K` obtained by composing
  with `ContinuousKaehlerDifferential.residue K`.

## Main results

* `TauCeti.KaehlerDeRham.exists_D_eq_of_extDeriv_eq_ι`: degree-one exactness in the exterior
  de Rham complex.
* `TauCeti.KaehlerDeRham.quotientMk_ι_eq_zero_iff`: a closed one-form vanishes in cohomology iff
  it is `KaehlerDifferential.D R S s` for some `s : S`.
* `TauCeti.KaehlerDeRham.laurentResidue_D`: `laurentResidue` vanishes on exact one-forms.
* `TauCeti.KaehlerDeRham.quotientMk_ι_ne_zero_of_laurentResidue_ne_zero`: nonvanishing of
  `laurentResidue` implies nonvanishing in de Rham cohomology.
* `TauCeti.KaehlerDeRham.laurentPolynomial_dlog_ne_zero`: `[T (-1) • d(T 1)] ≠ 0` in
  `(isDGAlgebra R (LaurentPolynomial R)).Cohomology` whenever `R` admits a homomorphism to a
  field `K`.
-/

public section

open HahnSeries LaurentPolynomial
open scoped KaehlerDifferential LaurentSeries

namespace TauCeti.KaehlerDeRham

section DegreeOneExactness

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- A one-form `ExteriorAlgebra.ι S ω` is in the range of `extDeriv R S` if and only if
`ω = KaehlerDifferential.D R S s` for some `s : S`. -/
theorem exists_D_eq_of_extDeriv_eq_ι {α : ExteriorAlgebra S Ω[S⁄R]} {ω : Ω[S⁄R]}
    (hα : extDeriv R S α = ExteriorAlgebra.ι S ω) :
    ∃ s : S, KaehlerDifferential.D R S s = ω := by
  let 𝒜 := TauCeti.ExteriorAlgebra.restrictScalarsIntegerGrading R S Ω[S⁄R]
  let α₀ := DirectSum.decompose 𝒜 α 0
  have hmem : (α₀ : ExteriorAlgebra S Ω[S⁄R]) ∈ ⋀[S]^0 Ω[S⁄R] := by
    have h : (α₀ : ExteriorAlgebra S Ω[S⁄R]) ∈
        TauCeti.ExteriorAlgebra.integerGrading S Ω[S⁄R] ((0 : ℕ) : ℤ) :=
      TauCeti.ExteriorAlgebra.mem_restrictScalarsIntegerGrading_iff.mp α₀.property
    rwa [TauCeti.ExteriorAlgebra.integerGrading_natCast] at h
  rw [_root_.ExteriorAlgebra.exteriorPower, pow_zero, Submodule.mem_one] at hmem
  obtain ⟨s, hs⟩ := hmem
  have hproj : extDeriv R S (α₀ : ExteriorAlgebra S Ω[S⁄R]) =
      (DirectSum.decompose 𝒜 (extDeriv R S α) (0 + 1) : ExteriorAlgebra S Ω[S⁄R]) :=
    (isDGAlgebra R S).isDGLeftModule.map_decompose 0 α
  have hι_mem : ExteriorAlgebra.ι S ω ∈ 𝒜 (0 + 1) := by
    rw [zero_add]
    exact TauCeti.ExteriorAlgebra.mem_restrictScalarsIntegerGrading_iff.mpr
      (TauCeti.ExteriorAlgebra.ι_mem_integerGrading_one ω)
  have hι : ExteriorAlgebra.ι S (KaehlerDifferential.D R S s) = ExteriorAlgebra.ι S ω := by
    rw [← extDeriv_algebraMap, hs, hproj, hα, DirectSum.decompose_of_mem_same 𝒜 hι_mem]
  exact ⟨s, ExteriorAlgebra.ι_leftInverse.injective hι⟩

/-- A closed one-form `ω : Ω[S⁄R]` represents zero in `(isDGAlgebra R S).Cohomology` if and only
if `ω = KaehlerDifferential.D R S s` for some `s : S`. -/
theorem quotientMk_ι_eq_zero_iff {ω : Ω[S⁄R]}
    (hω : extDeriv R S (ExteriorAlgebra.ι S ω) = 0) :
    Ideal.Quotient.mk (isDGAlgebra R S).boundaries.asIdeal
        ⟨ExteriorAlgebra.ι S ω, (isDGAlgebra R S).mem_cycles.mpr hω⟩ = 0 ↔
      ∃ s : S, KaehlerDifferential.D R S s = ω := by
  rw [(isDGAlgebra R S).quotientMk_eq_zero_iff, (isDGAlgebra R S).mem_boundaries]
  constructor
  · rintro ⟨α, hα⟩
    exact exists_D_eq_of_extDeriv_eq_ι hα
  · rintro ⟨s, rfl⟩
    exact ⟨algebraMap S _ s, extDeriv_algebraMap s⟩

end DegreeOneExactness

section Residue

variable {R S K : Type*} [CommRing R] [CommRing S] [Algebra R S] [Field K]

/-- Map `Ω[S⁄R]` to continuous one-forms on `K⸨X⸩` along any ring homomorphism `φ : S →+* K⸨X⸩`
such that `ContinuousKaehlerDifferential.D K` vanishes on `φ (algebraMap R S r)`. -/
noncomputable def toContinuousKaehlerDifferential (φ : S →+* K⸨X⸩)
    (hR : ∀ r : R, ContinuousKaehlerDifferential.D K (φ (algebraMap R S r)) = 0) :
    Ω[S⁄R] →+ ContinuousKaehlerDifferential K :=
  letI : Algebra S K⸨X⸩ := φ.toAlgebra
  letI : Module S (ContinuousKaehlerDifferential K) :=
    Module.compHom (ContinuousKaehlerDifferential K) φ
  haveI : IsScalarTower S K⸨X⸩ (ContinuousKaehlerDifferential K) :=
    ⟨fun s f ω ↦ mul_smul (φ s) f ω⟩
  letI : Algebra R K⸨X⸩ := (φ.comp (algebraMap R S)).toAlgebra
  haveI : IsScalarTower R S K⸨X⸩ := IsScalarTower.of_algebraMap_eq' rfl
  letI : Module R (ContinuousKaehlerDifferential K) :=
    Module.compHom (ContinuousKaehlerDifferential K) (φ.comp (algebraMap R S))
  haveI : IsScalarTower R S (ContinuousKaehlerDifferential K) :=
    ⟨fun r s ω ↦ by
      rw [Algebra.smul_def]
      exact (congrArg (· • ω) (map_mul φ (algebraMap R S r) s)).trans
        (mul_smul (φ (algebraMap R S r)) (φ s) ω)⟩
  haveI : IsScalarTower R K⸨X⸩ (ContinuousKaehlerDifferential K) :=
    ⟨fun r f ω ↦ mul_smul (φ (algebraMap R S r)) f ω⟩
  let dK : Derivation R K⸨X⸩ (ContinuousKaehlerDifferential K) :=
    (ContinuousKaehlerDifferential.D K).ofMapAlgebraMap (R := R) fun r ↦ hR r
  (dK.compAlgebraMap S).liftKaehlerDifferential.toAddMonoidHom

/-- `toContinuousKaehlerDifferential` sends `KaehlerDifferential.D R S s` to
`ContinuousKaehlerDifferential.D K (φ s)`. -/
@[simp]
theorem toContinuousKaehlerDifferential_D (φ : S →+* K⸨X⸩)
    (hR : ∀ r : R, ContinuousKaehlerDifferential.D K (φ (algebraMap R S r)) = 0) (s : S) :
    toContinuousKaehlerDifferential φ hR (KaehlerDifferential.D R S s) =
      ContinuousKaehlerDifferential.D K (φ s) := by
  simp [toContinuousKaehlerDifferential, RingHom.algebraMap_toAlgebra]

/-- `toContinuousKaehlerDifferential` is semilinear over `φ`. -/
@[simp]
theorem toContinuousKaehlerDifferential_smul (φ : S →+* K⸨X⸩)
    (hR : ∀ r : R, ContinuousKaehlerDifferential.D K (φ (algebraMap R S r)) = 0)
    (s : S) (ω : Ω[S⁄R]) :
    toContinuousKaehlerDifferential φ hR (s • ω) =
      φ s • toContinuousKaehlerDifferential φ hR ω := by
  let _ : Algebra S K⸨X⸩ := φ.toAlgebra
  let _ : Module S (ContinuousKaehlerDifferential K) :=
    Module.compHom (ContinuousKaehlerDifferential K) φ
  have _ : IsScalarTower S K⸨X⸩ (ContinuousKaehlerDifferential K) :=
    ⟨fun s f ω ↦ mul_smul (φ s) f ω⟩
  let _ : Algebra R K⸨X⸩ := (φ.comp (algebraMap R S)).toAlgebra
  have _ : IsScalarTower R S K⸨X⸩ := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Module R (ContinuousKaehlerDifferential K) :=
    Module.compHom (ContinuousKaehlerDifferential K) (φ.comp (algebraMap R S))
  have _ : IsScalarTower R S (ContinuousKaehlerDifferential K) :=
    ⟨fun r s ω ↦ by
      rw [Algebra.smul_def]
      exact (congrArg (· • ω) (map_mul φ (algebraMap R S r) s)).trans
        (mul_smul (φ (algebraMap R S r)) (φ s) ω)⟩
  have _ : IsScalarTower R K⸨X⸩ (ContinuousKaehlerDifferential K) :=
    ⟨fun r f ω ↦ mul_smul (φ (algebraMap R S r)) f ω⟩
  let dK : Derivation R K⸨X⸩ (ContinuousKaehlerDifferential K) :=
    (ContinuousKaehlerDifferential.D K).ofMapAlgebraMap (R := R) fun r ↦ hR r
  exact (dK.compAlgebraMap S).liftKaehlerDifferential.map_smul s ω

/-- The residue functional `Ω[S⁄R] →+ K` induced by `φ : S →+* K⸨X⸩` killing `R` under
`ContinuousKaehlerDifferential.D K`. -/
noncomputable def laurentResidue (φ : S →+* K⸨X⸩)
    (hR : ∀ r : R, ContinuousKaehlerDifferential.D K (φ (algebraMap R S r)) = 0) :
    Ω[S⁄R] →+ K :=
  (ContinuousKaehlerDifferential.residue K).toAddMonoidHom.comp
    (toContinuousKaehlerDifferential φ hR)

/-- `laurentResidue` vanishes on exact one-forms `KaehlerDifferential.D R S s`. -/
@[simp]
theorem laurentResidue_D (φ : S →+* K⸨X⸩)
    (hR : ∀ r : R, ContinuousKaehlerDifferential.D K (φ (algebraMap R S r)) = 0) (s : S) :
    laurentResidue φ hR (KaehlerDifferential.D R S s) = 0 := by
  simp [laurentResidue]

/-- `laurentResidue` on `s • D R S t` is `residue K (φ s • D K (φ t))`. -/
@[simp]
theorem laurentResidue_smul_D (φ : S →+* K⸨X⸩)
    (hR : ∀ r : R, ContinuousKaehlerDifferential.D K (φ (algebraMap R S r)) = 0) (s t : S) :
    laurentResidue φ hR (s • KaehlerDifferential.D R S t) =
      ContinuousKaehlerDifferential.residue K (φ s • ContinuousKaehlerDifferential.D K (φ t)) := by
  simp [laurentResidue]

/-- If a closed one-form `ω : Ω[S⁄R]` has nonzero `laurentResidue`, then its class in
`(isDGAlgebra R S).Cohomology` is nonzero. -/
theorem quotientMk_ι_ne_zero_of_laurentResidue_ne_zero (φ : S →+* K⸨X⸩)
    (hR : ∀ r : R, ContinuousKaehlerDifferential.D K (φ (algebraMap R S r)) = 0)
    {ω : Ω[S⁄R]} (hω : extDeriv R S (ExteriorAlgebra.ι S ω) = 0)
    (hres : laurentResidue φ hR ω ≠ 0) :
    Ideal.Quotient.mk (isDGAlgebra R S).boundaries.asIdeal
      ⟨ExteriorAlgebra.ι S ω, (isDGAlgebra R S).mem_cycles.mpr hω⟩ ≠ 0 := by
  intro hzero
  obtain ⟨s, rfl⟩ := (quotientMk_ι_eq_zero_iff hω).mp hzero
  exact hres (laurentResidue_D φ hR s)

/-- **Nonvanishing of `[dX / X]` in relative algebraic de Rham cohomology**: whenever `R` admits
a ring homomorphism `ε : R →+* K` to a field `K` (for instance `R = K[t]` with evaluation at `0`),
the logarithmic one-form `T (-1) • d(T 1)` defines a nonzero class in
`(isDGAlgebra R (LaurentPolynomial R)).Cohomology`, in every characteristic. -/
theorem laurentPolynomial_dlog_ne_zero (ε : R →+* K) :
    Ideal.Quotient.mk (isDGAlgebra R (LaurentPolynomial R)).boundaries.asIdeal
      ⟨ExteriorAlgebra.ι (LaurentPolynomial R)
          ((T (-1) : R[T;T⁻¹]) • KaehlerDifferential.D R R[T;T⁻¹] (T 1)),
        (isDGAlgebra R R[T;T⁻¹]).mem_cycles.mpr (by
          let uT : R[T;T⁻¹]ˣ := Units.mkOfMulEqOne (T 1) (T (-1)) (by
            rw [← T_add, add_neg_cancel, T_zero])
          have hinv : (↑uT⁻¹ : R[T;T⁻¹]) = T (-1) := rfl
          rw [LinearMap.map_smul, ← hinv]
          exact extDeriv_units_inv_smul_ι_D (R := R) (S := R[T;T⁻¹]) uT)⟩ ≠ 0 := by
  let u : (K⸨X⸩)ˣ := Units.mkOfMulEqOne (single 1 1) (single (-1) 1) (by
    rw [single_mul_single, add_neg_cancel, mul_one]; rfl)
  let φ : R[T;T⁻¹] →+* K⸨X⸩ :=
    AddMonoidAlgebra.liftNCRingHom ((algebraMap K K⸨X⸩).comp ε)
      ((Units.coeHom K⸨X⸩).comp (zpowersHom (K⸨X⸩)ˣ u))
      (fun _ _ ↦ Commute.all _ _)
  have hR : ∀ r : R, ContinuousKaehlerDifferential.D K (φ (algebraMap R R[T;T⁻¹] r)) = 0 := by
    intro r
    have hφ : φ (algebraMap R R[T;T⁻¹] r) = algebraMap K K⸨X⸩ (ε r) := by
      have hC : algebraMap R R[T;T⁻¹] r = AddMonoidAlgebra.single (0 : ℤ) r := rfl
      rw [hC, AddMonoidAlgebra.liftNCRingHom_single]
      simp only [RingHom.comp_apply, ofAdd_zero, map_one, mul_one]
    rw [hφ, Derivation.map_algebraMap]
  refine quotientMk_ι_ne_zero_of_laurentResidue_ne_zero φ hR (by
    let uT : R[T;T⁻¹]ˣ := Units.mkOfMulEqOne (T 1) (T (-1)) (by
      rw [← T_add, add_neg_cancel, T_zero])
    have hinv : (↑uT⁻¹ : R[T;T⁻¹]) = T (-1) := rfl
    rw [LinearMap.map_smul, ← hinv]
    exact extDeriv_units_inv_smul_ι_D (R := R) (S := R[T;T⁻¹]) uT) ?_
  rw [laurentResidue_smul_D]
  have h1 : φ (T 1) = single 1 (1 : K) := by
    rw [LaurentPolynomial.T, AddMonoidAlgebra.liftNCRingHom_single]
    simp [u]
  have hm1 : φ (T (-1)) = single (-1) (1 : K) := by
    rw [LaurentPolynomial.T, AddMonoidAlgebra.liftNCRingHom_single]
    simp [u]
  rw [h1, hm1, ContinuousKaehlerDifferential.residue_smul_D_single_one, coeff_single_same]
  exact one_ne_zero

end Residue

end TauCeti.KaehlerDeRham
