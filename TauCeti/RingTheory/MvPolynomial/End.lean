/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Algebra.Pi
public import TauCeti.Algebra.Algebra.Bilinear
public import TauCeti.LinearAlgebra.End.Centralizer.Basic
public import Mathlib.LinearAlgebra.Pi

/-!
# Endomorphisms commuting with polynomial multiplication

An endomorphism of a multivariate polynomial module that commutes with multiplication by
each variable is multiplication by its value at one. This characterizes the centralizer of
the variable multiplication operators without any finiteness assumption on the variables.

For a product of polynomial modules, commuting also with the coordinate idempotents gives
the same characterization, without a finiteness assumption on the product.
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

variable {J : Type*} [DecidableEq J]

/-- An endomorphism of a product of polynomial modules commutes with the coordinate
idempotents and the uniform variable multiplications exactly when it is multiplication
by its value at one. No finiteness of the product or of the variable type is needed. -/
theorem commute_mulLeft_single_one_and_const_X_iff
    (f : Module.End R (J → MvPolynomial σ R)) :
    ((∀ j, Commute f (mulLeft R (Pi.single j (1 : MvPolynomial σ R)))) ∧
      ∀ a, Commute f (mulLeft R (fun _ : J => (X a : MvPolynomial σ R)))) ↔
    f = mulLeft R (f 1) := by
  constructor
  · rintro ⟨hE, hX⟩
    have hproj (q : J → MvPolynomial σ R) (j : J) :
        f (Pi.single j (q j)) j = f q j := by
      have h := congrArg (fun T : Module.End R (J → MvPolynomial σ R) => T q j) (hE j).eq
      simpa only [mul_apply_eq_comp, mulLeft_apply, ← Pi.single_mul_left,
        one_mul, Pi.mul_apply, Pi.single_eq_same] using h
    have hlocal (j : J) :
        (proj j ∘ₗ f ∘ₗ single R (fun _ : J => MvPolynomial σ R) j) =
          mulLeft R (f 1 j) := by
      let g := proj j ∘ₗ f ∘ₗ single R (fun _ : J => MvPolynomial σ R) j
      have hg : ∀ a, Commute g (mulLeft R (X a)) := by
        intro a
        rw [commute_iff_eq]
        apply LinearMap.ext
        intro p
        have h := congrArg (fun T : Module.End R (J → MvPolynomial σ R) =>
          T (Pi.single j p) j) (hX a).eq
        simpa only [g, comp_apply, proj_apply, single_apply, mul_apply_eq_comp,
          mulLeft_apply, ← Pi.single_mul_right, Pi.mul_apply] using h
      have he := (commute_mulLeft_X_iff g).mp hg
      have h1 := hproj 1 j
      simpa only [g, comp_apply, single_apply, proj_apply, Pi.one_apply] using
        he.trans (congrArg (mulLeft R) h1)
    apply LinearMap.ext
    intro q
    funext j
    have h := congrArg (fun T : Module.End R (MvPolynomial σ R) => T (q j)) (hlocal j)
    simpa only [comp_apply, proj_apply, single_apply, hproj q j, mulLeft_apply,
      Pi.mul_apply] using h
  · intro hf
    rw [hf]
    constructor <;> intro a <;>
      simpa only [TauCeti.Algebra.lsmul_eq_mulLeft] using
        (Commute.all (f 1) _).map (Algebra.lsmul R R (J → MvPolynomial σ R))

end LinearMap
