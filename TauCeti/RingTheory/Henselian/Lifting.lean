/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.RingTheory.Henselian

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Smooth.StandardSmooth
import TauCeti.RingTheory.Henselian.Etale

/-!
# Transporting simple-root lifts and multivariate Hensel lifting

A monic polynomial over a larger ring has a root congruent to a given approximate root
when its coefficients, the approximate root and an inverse of the derivative there come from a
subring that is henselian along the preimage of the ideal. This transports simple-root lifts
from individual subrings to their directed unions.

Over a Henselian local ring `A`, a finite system `x i = p i x` of multivariate polynomial equations
whose coefficients all lie in `IsLocalRing.maximalIdeal A` admits a solution `x : ι → A`
(`TauCeti.HenselianLocalRing.exists_aeval_eq`), obtained by applying étale section lifting
(`TauCeti.HenselianLocalRing.comp_bijective`) to the Jacobian localization of the quotient
`MvPolynomial ι A ⧸ (X i - p i)`.

## Provenance

`TauCeti.HenselianLocalRing.exists_aeval_eq` is adapted from the multivariate Hensel lifting lemma
used in `src/Lib/Cohomology/ProperBaseChange/LineCharts.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), proved here via
TauCeti's étale section lifting `TauCeti.HenselianLocalRing.comp_bijective`.
-/

public section

open Polynomial

namespace TauCeti.HenselianRing

/-- Transport a simple-root lift along a ring map `ι : R →+* S`, for an ideal `I` of `S` such
that `R` is henselian along `I.comap ι`. The polynomial coefficients, the approximate root and an
inverse of the derivative modulo `I` must lie in the image; no henselianity of `S` and no
injectivity of `ι` is assumed. -/
theorem exists_isRoot_of_lifts {R S : Type*} [CommRing R] [CommRing S] {ι : R →+* S}
    {I : Ideal S} [HenselianRing R (I.comap ι)] {f : S[X]} (hf : f.Monic)
    (hlift : f ∈ Polynomial.lifts ι) {a b : S} (hfa : f.eval a ∈ I)
    (hu : f.derivative.eval a * b - 1 ∈ I) (ha : a ∈ Set.range ι) (hb : b ∈ Set.range ι) :
    ∃ x : S, f.IsRoot x ∧ x - a ∈ I := by
  obtain ⟨a₀, rfl⟩ := ha
  obtain ⟨b₀, rfl⟩ := hb
  obtain ⟨g, hg, -, hgmonic⟩ := lifts_and_natDegree_eq_and_monic hlift hf
  have heval (q : R[X]) : ι (q.eval a₀) = (q.map ι).eval (ι a₀) := by
    rw [eval_map_apply]
  have hga : g.eval a₀ ∈ I.comap ι := by
    rwa [Ideal.mem_comap, heval, hg]
  have hunit : IsUnit (Ideal.Quotient.mk (I.comap ι) (g.derivative.eval a₀)) := by
    refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk _ b₀, ?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (I.comap ι)), Ideal.Quotient.eq, Ideal.mem_comap,
      map_sub, map_mul, map_one, heval, ← derivative_map, hg]
    exact hu
  obtain ⟨x, hx, hxa⟩ := HenselianRing.is_henselian g hgmonic a₀ hga hunit
  refine ⟨ι x, ?_, ?_⟩
  · simpa only [hg] using hx.map ι
  · rw [← map_sub]
    exact hxa

end TauCeti.HenselianRing

namespace TauCeti.HenselianLocalRing

open Algebra _root_.IsLocalRing MvPolynomial

private theorem exists_aeval_eq_univ.{u} {A : Type u} [CommRing A] [HenselianLocalRing A]
    {ι : Type u} [Finite ι] {p : ι → MvPolynomial ι A}
    (hp : ∀ (i : ι) (m : ι →₀ ℕ), (p i).coeff m ∈ maximalIdeal A) :
    ∃ x : ι → A, ∀ i : ι, x i = MvPolynomial.aeval x (p i) := by
  classical
  let := Fintype.ofFinite ι
  let Q := MvPolynomial ι A ⧸ Ideal.span (Set.range (MvPolynomial.X - p))
  let Z : PreSubmersivePresentation A Q ι ι :=
    PreSubmersivePresentation.naive (v := MvPolynomial.X - p) _ Function.injective_id
  let L : PreSubmersivePresentation Q (Localization.Away Z.jacobian) PUnit PUnit :=
    PreSubmersivePresentation.localizationAway _ Z.jacobian
  have hL : IsUnit (L.comp Z).jacobian := by
    simp [L, Algebra.smul_def, IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away Z.jacobian) Z.jacobian]
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 A (Localization.Away Z.jacobian) :=
    SubmersivePresentation.isStandardSmoothOfRelativeDimension ⟨L.comp Z, hL⟩ (tsub_self _)
  -- The origin `0` is a residue-field point where the Jacobian matrix is the identity.
  let origin : MvPolynomial ι A →ₐ[A] ResidueField A := MvPolynomial.aeval 0
  have origin_eq_zero {q : MvPolynomial ι A} (hq : q.coeff 0 ∈ maximalIdeal A) : origin q = 0 := by
    simpa [origin, MvPolynomial.constantCoeff_eq, residue_eq_zero_iff] using hq
  have hker : Ideal.span (Set.range (MvPolynomial.X - p)) ≤ RingHom.ker origin :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun i ↦ origin_eq_zero (by simpa using hp i 0))
  have hjac : origin.mapMatrix Z.jacobiMatrix = 1 := by
    ext i j
    have h_deriv : origin (MvPolynomial.pderiv i (p j)) = 0 :=
      origin_eq_zero (by simpa [MvPolynomial.coeff_pderiv] using hp j _)
    have h_entry : Z.jacobiMatrix i j = MvPolynomial.pderiv i (MvPolynomial.X j - p j) :=
      Z.jacobiMatrix_apply i j
    simp [h_entry, h_deriv, Matrix.one_apply, Pi.single_apply, eq_comm]
  have hunit : IsUnit (Ideal.Quotient.liftₐ _ origin hker Z.jacobian) := by
    rw [Z.jacobian_eq_jacobiMatrix_det]
    -- `algebraMap Z.Ring Q` for `Algebra.Presentation.ofSurjective` is `Ideal.Quotient.mk`.
    have hdet : Ideal.Quotient.liftₐ _ origin hker (algebraMap Z.Ring Q Z.jacobiMatrix.det) =
        origin Z.jacobiMatrix.det :=
      Ideal.Quotient.liftₐ_apply _ origin hker Z.jacobiMatrix.det
    rw [hdet, origin.map_det, hjac, Matrix.det_one]
    exact isUnit_one
  -- Lift the residue-field section across the étale localization via `comp_bijective`.
  let π : Localization.Away Z.jacobian →ₐ[A] ResidueField A :=
    IsLocalization.Away.liftAlgHom Z.jacobian hunit
  obtain ⟨σ, -⟩ := (TauCeti.HenselianLocalRing.comp_bijective
    (R := A) (S := Localization.Away Z.jacobian)).2 π
  let σQ : Q →ₐ[A] A := σ.comp (IsScalarTower.toAlgHom A Q (Localization.Away Z.jacobian))
  refine ⟨fun i ↦ σQ (Z.val i), fun i ↦ ?_⟩
  have h_val : Z.val i = MvPolynomial.aeval Z.val (p i) := by
    have h_rel : MvPolynomial.aeval Z.val (MvPolynomial.X i - p i) = 0 := Z.aeval_val_relation i
    rwa [map_sub, MvPolynomial.aeval_X, sub_eq_zero] at h_rel
  rw [← MvPolynomial.comp_aeval_apply, ← h_val]

/-- **Multivariate Hensel's lemma for a Henselian local ring.** If every coefficient of
`p i : MvPolynomial ι A` lies in `IsLocalRing.maximalIdeal A`, then the system
`x i = MvPolynomial.aeval x (p i)` has a solution `x : ι → A`. -/
theorem exists_aeval_eq.{u, v} {A : Type u} [CommRing A] [HenselianLocalRing A]
    {ι : Type v} [Finite ι] {p : ι → MvPolynomial ι A}
    (hp : ∀ (i : ι) (m : ι →₀ ℕ), (p i).coeff m ∈ maximalIdeal A) :
    ∃ x : ι → A, ∀ i : ι, x i = MvPolynomial.aeval x (p i) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let e' : ULift.{u} (Fin n) ≃ ι := Equiv.ulift.trans e.symm
  obtain ⟨x, hx⟩ := exists_aeval_eq_univ (p := fun i ↦ MvPolynomial.rename e'.symm (p (e' i)))
    fun i m ↦ by
      have hm : Finsupp.mapDomain e'.symm (Finsupp.mapDomain e' m) = m := by
        rw [← Finsupp.mapDomain_comp, e'.symm_comp_self, Finsupp.mapDomain_id]
      rw [← hm, MvPolynomial.coeff_rename_mapDomain _ e'.symm.injective]
      exact hp (e' i) (Finsupp.mapDomain e' m)
  refine ⟨fun i ↦ x (e'.symm i), fun i ↦ ?_⟩
  have hi := hx (e'.symm i)
  rw [e'.apply_symm_apply, MvPolynomial.aeval_rename] at hi
  exact hi

end TauCeti.HenselianLocalRing
