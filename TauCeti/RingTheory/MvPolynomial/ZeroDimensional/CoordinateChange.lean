/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Algebra.Module.Submodule.Union

/-!
# Linear coordinates separating the points of a polynomial ideal

An invertible matrix sends the points of an ideal onto those of the ideal obtained by pulling
back along the associated polynomial substitution. Over an infinite field, if the original
point set is finite, the matrix can be chosen so that any designated coordinate separates the
transformed points. For the lexicographic shape lemma one designates the last variable.

See B. Sturmfels, *Solving Systems of Polynomial Equations*, p. 15, before Proposition 2.3.
-/

public section

open Matrix MvPolynomial

namespace Ideal

variable {σ k K : Type*} [Fintype σ] [Field k] [Field K] [Algebra k K]

/-- The zero locus after a linear change of variables is the image of the original zero locus
under multiplication by the change-of-coordinates matrix. -/
theorem zeroLocus_comap_linearSubst [DecidableEq σ] (I : Ideal (MvPolynomial σ k))
    (M : GL σ k) :
    zeroLocus K (I.comap (linearSubst M.val).toRingHom) =
      (M.val.map (algebraMap k K)).mulVec '' zeroLocus K I := by
  let e := linearSubstAlgEquiv M
  have hsubst : Function.Surjective (linearSubst M.val) := by
    rw [← linearSubstAlgEquiv_toAlgHom]
    exact e.surjective
  have hmul : Function.Surjective (M.val.map (algebraMap k K)).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr (M.isUnit.map (RingHom.mapMatrix (algebraMap k K)))
  ext y
  constructor
  · intro hy
    obtain ⟨x, rfl⟩ := hmul y
    refine ⟨x, mem_zeroLocus_iff.mpr fun p hp ↦ ?_, rfl⟩
    obtain ⟨q, rfl⟩ := hsubst p
    rw [aeval_linearSubst]
    exact mem_zeroLocus_iff.mp hy q (Ideal.mem_comap.mpr hp)
  · rintro ⟨z, hz, rfl⟩
    exact mem_zeroLocus_iff.mpr fun p hp ↦
      (aeval_linearSubst M.val z p).symm.trans (mem_zeroLocus_iff.mp hz _ (Ideal.mem_comap.mp hp))

/-- Over an infinite base field, an ideal with finitely many points admits an invertible linear
change of variables after which the designated coordinate separates those points. -/
theorem exists_injOn_zeroLocus_comap_linearSubst [DecidableEq σ] [Infinite k]
    (I : Ideal (MvPolynomial σ k)) (j : σ) (hI : (zeroLocus K I).Finite) :
    ∃ M : GL σ k, (zeroLocus K (I.comap (linearSubst M.val).toRingHom)).InjOn (fun a ↦ a j) := by
  -- Including these two points forces the separating row to have a nonzero entry at `j`.
  let S := insert (0 : σ → K) (insert (Pi.single j 1) (zeroLocus K I))
  have hS : S.Finite := (hI.insert _).insert _
  obtain ⟨c, hc⟩ := hS.exists_injOn_sum_smul (k := k)
  have hcj : c j ≠ 0 := by
    intro hz
    have hzero : (∑ i, c i • Pi.single j (1 : K) i) = ∑ i, c i • (0 : σ → K) i := by
      simp [Pi.single_apply, smul_ite, hz]
    have heq := hc (by simp [S]) (by simp [S]) hzero
    simpa using congrFun heq j
  let A := (1 : Matrix σ σ k).updateRow j c
  have hc_eq : c = ∑ i, c i • (1 : Matrix σ σ k) i := by
    funext l
    simp [Matrix.one_apply, Pi.smul_apply]
  have hdet : A.det = c j := by
    simpa only [A, Matrix.det_one, smul_eq_mul, mul_one] using
      (congrArg (fun v ↦ ((1 : Matrix σ σ k).updateRow j v).det) hc_eq).trans
        (Matrix.det_updateRow_sum _ _ _)
  have hA : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (hdet ▸ isUnit_iff_ne_zero.mpr hcj)
  let M := hA.unit
  have hrow : M.val j = c := by
    rw [hA.unit_spec]
    exact Matrix.updateRow_self
  have hcoord (a : σ → K) : (M.val.map (algebraMap k K) *ᵥ a) j = ∑ i, c i • a i := by
    simp [Matrix.mulVec, dotProduct, hrow, Algebra.smul_def]
  refine ⟨M, ?_⟩
  rw [zeroLocus_comap_linearSubst]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  simp only [hcoord] at hab
  rw [hc (by simp [S, ha]) (by simp [S, hb]) hab]

end Ideal
