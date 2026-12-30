/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.RingTheory.DividedPowers.DPMorphism

/-!
# Lemmas on divided power morphisms

This file supplements `Mathlib.RingTheory.DividedPowers.DPMorphism` with list-product
compatibility for divided power morphisms, the image of a divided power under a ring map to a ring
in which the relevant factorial is a unit, and a criterion for divided power morphisms to rings in
which every factorial is a regular element.

## Main results

* `DividedPowers.IsDPMorphism.map_list_prod_dpow`: a divided power morphism maps a finite product
  of divided powers of elements of `I` to the corresponding product of divided powers of their
  images.
* `DividedPowers.map_dpow_eq_inverse_mul_pow`: if `n!` is a unit of `R`, a ring map `f : A →+* R`
  sends the divided power `dpow n x` to `f x ^ n / n!`.
* `DividedPowers.algHom_ext_of_adjoin_dpow_eq_top`: algebra maps agree when divided powers of
  scalars generate the source and factorials act injectively in the target.
* `DividedPowers.isDPMorphism_of_isSMulRegular_factorial`: a ring map which sends `I` into `J` is a
  divided power morphism as soon as every factorial is a regular element of the target.
-/

public section

namespace DividedPowers

variable {R S : Type*} [CommSemiring R] [CommSemiring S] {I : Ideal R} {J : Ideal S}
  {hI : DividedPowers I} {hJ : DividedPowers J}

/-- A ring homomorphism that kills the source divided power ideal preserves divided powers. -/
theorem IsDPMorphism.of_le_ker {f : R →+* S} (hf : I ≤ RingHom.ker f) :
    IsDPMorphism hI hJ f := by
  refine (isDPMorphism_iff hI hJ f).mpr ⟨?_, fun n hn x hx ↦ ?_⟩
  · rw [(Ideal.map_eq_bot_iff_le_ker f).mpr hf]
    exact bot_le
  · rw [RingHom.mem_ker.mp (hf hx), hJ.dpow_eval_zero hn,
      RingHom.mem_ker.mp (hf (hI.dpow_mem hn hx))]

/-- A divided power morphism maps a finite product of divided powers of elements of `I` to the
corresponding product of divided powers of their images. -/
theorem IsDPMorphism.map_list_prod_dpow {f : R →+* S} (hf : IsDPMorphism hI hJ f)
    {l : List (ℕ × R)} (hl : ∀ p ∈ l, p.2 ∈ I) :
    f (l.map fun p ↦ hI.dpow p.1 p.2).prod =
      ((l.map fun p ↦ (p.1, f p.2)).map fun q ↦ hJ.dpow q.1 q.2).prod := by
  rw [map_list_prod]
  simp only [List.map_map]
  congr 1
  exact List.map_congr_left fun p hp ↦ hf.map_dpow (hl p hp)

/-- If `n!` is a unit of `R`, a ring map `f : A →+* R` sends the divided power `hI.dpow n x` of an
element `x ∈ I` to `f x ^ n / n!`, since `n! * hI.dpow n x = x ^ n`. -/
theorem map_dpow_eq_inverse_mul_pow {A R : Type*} [CommSemiring A] [Semiring R] {I : Ideal A}
    (hI : DividedPowers I) (f : A →+* R) {n : ℕ} (hn : IsUnit (n.factorial : R)) {x : A}
    (hx : x ∈ I) : f (hI.dpow n x) = Ring.inverse (n.factorial : R) * f x ^ n := by
  have h := congrArg f (hI.factorial_mul_dpow_eq_pow (n := n) hx)
  rw [map_mul, map_natCast, map_pow] at h
  rw [eq_comm, Ring.inverse_mul_eq_iff_eq_mul _ _ _ hn, h]

/-- If divided powers of scalars generate `A` over `T` and every factorial acts injectively
on `B`, any two `T`-algebra maps from `A` to `B` are equal. -/
theorem algHom_ext_of_adjoin_dpow_eq_top {T A B : Type*} [CommSemiring T] [CommSemiring A]
    [Semiring B] [Algebra T A] [Algebra T B] {I : Ideal A} (γ : DividedPowers I) {U : Set T}
    (hgen : Algebra.adjoin T
      {a : A | ∃ x ∈ U, ∃ n : ℕ, a = γ.dpow n (algebraMap T A x)} = ⊤)
    (hreg : ∀ n : ℕ, IsLeftRegular (n.factorial : B)) (f g : A →ₐ[T] B) : f = g := by
  refine AlgHom.ext_of_adjoin_eq_top hgen ?_
  rintro _ ⟨x, _, n, rfl⟩
  by_cases hx : algebraMap T A x ∈ I
  · apply hreg n
    have hf := congrArg f (γ.factorial_mul_dpow_eq_pow (n := n) hx)
    have hg := congrArg g (γ.factorial_mul_dpow_eq_pow (n := n) hx)
    simp only [map_mul, map_natCast, map_pow, AlgHom.commutes] at hf hg
    exact hf.trans hg.symm
  · simp only [γ.dpow_null hx, map_zero]

/-- A ring map `f` which sends `I` into `J` is a divided power morphism as soon as every factorial
is a regular element of the target: `n!` times either side of `f (hI.dpow n x) = hJ.dpow n (f x)`
is `f x ^ n`. -/
theorem isDPMorphism_of_isSMulRegular_factorial {A B : Type*} [CommSemiring A] [CommSemiring B]
    {I : Ideal A} {J : Ideal B} (hI : DividedPowers I) (hJ : DividedPowers J) {f : A →+* B}
    (hIJ : I.map f ≤ J) (h : ∀ n : ℕ, IsSMulRegular B (n.factorial : B)) :
    IsDPMorphism hI hJ f :=
  ⟨hIJ, fun {n} x hx ↦ h n <| by
    dsimp only
    rw [smul_eq_mul, smul_eq_mul, hJ.factorial_mul_dpow_eq_pow (hIJ (Ideal.mem_map_of_mem f hx)),
      ← map_natCast f, ← map_mul, hI.factorial_mul_dpow_eq_pow hx, map_pow]⟩

end DividedPowers
