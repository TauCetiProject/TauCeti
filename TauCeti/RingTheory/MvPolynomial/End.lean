/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import TauCeti.Algebra.Algebra.Bilinear
public import TauCeti.LinearAlgebra.End.Centralizer

/-!
# Endomorphisms commuting with polynomial multiplication

An endomorphism of a multivariate polynomial module that commutes with multiplication by
each variable is multiplication by its value at one. This characterizes the centralizer of
the variable multiplication operators without any finiteness assumption on the variables.
-/

public section

namespace LinearMap

open MvPolynomial

variable {R σ : Type*} [CommSemiring R]

/-- An endomorphism commutes with all variable multiplications precisely when it is
multiplication by its value at one. -/
theorem commute_mulLeft_X_iff (f : Module.End R (MvPolynomial σ R)) :
    (∀ i, Commute f (mulLeft R (X i))) ↔ f = mulLeft R (f 1) := by
  constructor
  · intro h
    apply LinearMap.ext
    intro p
    have hf : f ∈ Subalgebra.centralizer R
        (Algebra.lsmul R R (MvPolynomial σ R) '' Set.range (X : σ → MvPolynomial σ R)) := by
      rw [Subalgebra.mem_centralizer_iff]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [TauCeti.Algebra.lsmul_eq_mulLeft]
      exact (h i).symm.eq
    have hg := (TauCeti.centralizerLsmulAlgEquivEnd _ MvPolynomial.adjoin_range_X
      ⟨f, hf⟩).map_smul p (1 : MvPolynomial σ R)
    simpa only [TauCeti.centralizerLsmulAlgEquivEnd_apply, smul_eq_mul, mul_one,
      mulLeft_apply, mul_comm] using hg
  · intro hf i
    rw [hf]
    apply LinearMap.ext
    intro p
    simp [mul_left_comm]

end LinearMap
