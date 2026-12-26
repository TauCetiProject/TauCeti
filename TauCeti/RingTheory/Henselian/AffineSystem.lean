/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Polynomial
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Henselian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.RingTheory.Henselian.Etale
import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-!
# Polynomial systems with invertible affine reduction

Over a Henselian local ring, a polynomial system that becomes an invertible affine system
over the residue field has a unique solution in the ring. This form of multivariate Hensel
lifting is useful for correction equations in which scaling makes all nonlinear terms vanish
on reduction.
-/

public section

open IsLocalRing MvPolynomial Matrix

namespace TauCeti.HenselianLocalRing

/-- If the reduction of a polynomial system is `B *ᵥ X - b` with `B` invertible, the system
has a unique root. No residue class needs to be prescribed. -/
theorem existsUnique_eval_eq_zero_of_map_eq_affine
    {R ι : Type*} [CommRing R] [HenselianLocalRing R] [Fintype ι] [DecidableEq ι]
    {f : ι → MvPolynomial ι R} {B : Matrix ι ι (ResidueField R)} {b : ι → ResidueField R}
    (hB : IsUnit B)
    (hf : ∀ i, MvPolynomial.map (residue R) (f i) = B.toMvPolynomial i - C (b i)) :
    ∃! x : ι → R, ∀ i, eval x (f i) = 0 := by
  obtain ⟨a, ha⟩ := mulVec_surjective_iff_isUnit.mpr hB b
  have heval (y : ι → ResidueField R) (i : ι) :
      eval₂ (residue R) y (f i) = (B *ᵥ y) i - b i := by
    rw [eval₂_eq_eval_map, hf, map_sub, toMvPolynomial_eval_eq_apply, eval_C]
  have hroot (i : ι) : aeval a (f i) = 0 := by
    rw [aeval_def, ResidueField.algebraMap_eq, heval, ha, sub_self]
  have hjac : (Matrix.of fun i j ↦ aeval a (pderiv j (f i))) = B := by
    ext i j
    rw [of_apply, aeval_def, ResidueField.algebraMap_eq, eval₂_eq_eval_map, ← pderiv_map, hf]
    simp
  obtain ⟨x, ⟨-, hx⟩, hu⟩ := existsUnique_aeval_eq_zero hroot
    (by rw [hjac]; exact B.isUnit_iff_isUnit_det.mp hB)
  refine ⟨x, hx, fun y hy ↦ hu y ⟨?_, hy⟩⟩
  suffices residue R ∘ y = a from congrFun this
  apply mulVec_injective_of_isUnit hB
  rw [ha]
  funext i
  rw [← sub_eq_zero, ← heval, ← eval₂_comp, hy, map_zero]

end TauCeti.HenselianLocalRing
