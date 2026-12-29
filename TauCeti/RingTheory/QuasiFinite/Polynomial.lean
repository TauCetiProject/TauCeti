/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Polynomial
public import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.AdjoinRoot

/-!
# Quasi-finite quotients of polynomial rings in one variable

Let `I` be an ideal of `R[X]` which contains a polynomial with nonzero image over every residue
field of `R`, for instance a polynomial whose coefficients generate the unit ideal. Then
`R[X] ⧸ I` is quasi-finite over `R`
(`Algebra.QuasiFinite.quotient_of_forall_map_residueField_ne_zero`).
The converse direction, in terms of quasi-finiteness at a prime of the quotient, is in
`Mathlib/RingTheory/QuasiFinite/Polynomial.lean`.
-/

public section

open Polynomial

/-- If an ideal `I` of `R[X]` contains a polynomial which is nonzero over every residue field of
`R`, then `R[X] ⧸ I` is quasi-finite over `R`. -/
theorem Algebra.QuasiFinite.quotient_of_forall_map_residueField_ne_zero {R : Type*} [CommRing R]
    {I : Ideal R[X]} {f : R[X]} (hf : f ∈ I)
    (h : ∀ (p : Ideal R) [p.IsPrime], f.map (algebraMap R p.ResidueField) ≠ 0) :
    Algebra.QuasiFinite R (R[X] ⧸ I) := by
  refine ⟨fun p _ ↦ ?_⟩
  -- the fibre over `p` is a quotient of `κ(p)[X] ⧸ (f)`
  have : Module.Finite p.ResidueField (p.ResidueField[X] ⧸
      Ideal.span {f.map (algebraMap R p.ResidueField)}) := (AdjoinRoot.powerBasis (h p)).finite
  have hle : Ideal.span {f.map (algebraMap R p.ResidueField)} ≤
      (RingHom.ker (Ideal.Quotient.mkₐ R I : R[X] →+* R[X] ⧸ I)).map
        (mapRingHom (algebraMap R p.ResidueField)) := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_map_of_mem (mapRingHom _) (Ideal.Quotient.eq_zero_iff_mem.mpr hf)
  have := Module.Finite.of_surjective (Ideal.Quotient.factorₐ p.ResidueField hle).toLinearMap
    (Ideal.Quotient.factor_surjective hle)
  let e := (fiberEquivQuotient (Ideal.Quotient.mkₐ R I) (Ideal.Quotient.mkₐ_surjective R I) p).symm
  exact .equiv (AlgEquiv.toLinearEquiv (A₂ := p.Fiber (R[X] ⧸ I)) e)
