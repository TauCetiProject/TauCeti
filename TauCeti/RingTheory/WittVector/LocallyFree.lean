/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.WittVector.Basic
import Mathlib.Algebra.Module.FinitePresentation
import TauCeti.Algebra.Module.Projective.Reduction.Basic
import TauCeti.RingTheory.Spectrum.Prime.FreeLocus
import TauCeti.RingTheory.WittVector.Defs
import TauCeti.RingTheory.WittVector.Units

/-!
# Finite projective modules over Witt vectors are locally free

Let `R` be a commutative ring in which the prime `p` vanishes, and `P` a finite projective module
over `W(R)`. Then `P` is free locally on `Spec R`: there are `f₁, …, f_r` generating the unit ideal
of `R` such that each base change `W(R_{f_i}) ⊗[W(R)] P` is free
(`WittVector.exists_finset_span_eq_top_free_tensorProduct`). The ring `R` need not be perfect or
reduced.

The reduction `R ⊗[W(R)] P` along the zeroth Witt coordinate is a finite projective `R`-module,
hence free after inverting suitable `f_i`. Since the Witt vectors with vanishing zeroth coordinate
lie in the Jacobson radical of `W(R_{f_i})`, a basis of the reduction lifts.

This is the Witt vector analogue of `PowerSeries.exists_finset_span_eq_top_free_tensorProduct`. For
`R` reduced, it shows that lattices in `W(R)[1/p]ⁿ` are locally on `Spec R` translates of the
standard lattice (`TauCeti.AffineGrassmannian.exists_finset_span_eq_top_GL_smul_standard_eq`).

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §1.
-/

public section

open scoped TensorProduct

namespace WittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

/-- **Finite projective modules over `W(R)` are free locally on `Spec R`**, for `R` a ring in which
`p = 0`. For a finite projective `W(R)`-module `P` there are finitely many `f_i ∈ R` generating the
unit ideal such that each base change `W(R_{f_i}) ⊗[W(R)] P` is free over `W(R_{f_i})`. -/
theorem exists_finset_span_eq_top_free_tensorProduct (hR : (p : R) = 0) (P : Type*)
    [AddCommGroup P] [Module (WittVector p R) P] [Module.Finite (WittVector p R) P]
    [Module.Projective (WittVector p R) P] :
    ∃ s : Finset R, Ideal.span (s : Set R) = ⊤ ∧ ∀ f ∈ s,
      letI := (map (p := p) (algebraMap R (Localization.Away f))).toAlgebra
      Module.Free (WittVector p (Localization.Away f))
        (WittVector p (Localization.Away f) ⊗[WittVector p R] P) := by
  let : Algebra (WittVector p R) R := constantCoeff.toAlgebra
  have := Module.finitePresentation_of_projective R (R ⊗[WittVector p R] P)
  obtain ⟨s, hs, hfree⟩ :=
    Module.exists_finset_span_eq_top_free_tensor_away (R := R) (R ⊗[WittVector p R] P)
  refine ⟨s, hs, fun f hf ↦ ?_⟩
  let R' := Localization.Away f
  have := hfree f hf
  let := (map (p := p) (algebraMap R R')).toAlgebra
  let : Algebra (WittVector p R') R' := constantCoeff.toAlgebra
  have := IsScalarTower.of_algebraMap_eq' (R := WittVector p R) (S := WittVector p R') (A := R') <|
    RingHom.ext fun x ↦ by
      simp [RingHom.algebraMap_toAlgebra, IsScalarTower.algebraMap_apply (WittVector p R) R R',
        constantCoeff_apply]
  -- The base change of `P` along `W(R) → W(R') → R'` is the localization of its reduction.
  have : Module.Free R' (R' ⊗[WittVector p R] P) :=
    .of_equiv (TensorProduct.AlgebraTensorModule.cancelBaseChange (WittVector p R) R R' R' P)
  have hR' : (p : R') = 0 := by rw [← map_natCast (algebraMap R R'), hR, map_zero]
  rcases subsingleton_or_nontrivial R' with hsub | hnt
  · exact Module.Free.of_subsingleton' _ _
  have : CharP R' p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hR'
  exact Module.free_tensorProduct_of_ker_le_jacobson (S := R') (constantCoeff_surjective p)
    ker_constantCoeff_le_jacobson

end WittVector
