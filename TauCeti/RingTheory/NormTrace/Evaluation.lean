/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Norm.Defs
import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# Specialization of algebra norms

`Module.Basis.map_norm_eq_norm` transports the norm along compatible ring maps that
carry one basis to another. For a finite basis this follows by mapping the multiplication
matrix entrywise. For an infinite basis both norms are one.
-/

public section

namespace Module.Basis

variable {R A S ι : Type*}
variable [CommRing R] [CommRing S]

/-- A map of algebras over a change of scalars preserves the norm when it carries
one basis to the other. -/
theorem map_norm_eq_norm {B : Type*} [Ring A] [Algebra R A] [Ring B] [Algebra S B]
    (b : Basis ι R A) (c : Basis ι S B) (σ : R →+* S) (ψ : A →+* B)
    (hψ : ∀ r, ψ (algebraMap R A r) = algebraMap S B (σ r))
    (hb : ∀ i, c i = ψ (b i)) (x : A) :
    σ (Algebra.norm R x) = Algebra.norm S (ψ x) := by
  classical
  cases fintypeOrInfinite ι
  · rw [Algebra.norm_eq_matrix_det b, RingHom.map_det, RingHom.mapMatrix_apply,
      Algebra.norm_eq_matrix_det c, Algebra.leftMulMatrix_map b c σ ψ hψ hb]
  · nontriviality S
    have := σ.domain_nontrivial
    rw [Algebra.norm_eq_one_of_not_module_finite (Module.not_finite_of_infinite_basis b),
      Algebra.norm_eq_one_of_not_module_finite (Module.not_finite_of_infinite_basis c), map_one]

end Module.Basis
