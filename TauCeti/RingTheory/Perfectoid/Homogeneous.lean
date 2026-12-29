/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.AdicCompletion.Algebra

/-!
# Homogeneous parts of completed monoid algebras

The homogeneous approximation problem on a perfectoid polydisc uses the integral completed
monoid algebra with exponents in the nonnegative part of ℤ[1/p]. For any commutative
coefficient ring and additive commutative monoid of exponents, `Perfectoid.homogeneousPart`
is the closed span of monomials of a fixed total degree in the principal adic completion.
`Perfectoid.single_mem_homogeneousPart_iff` detects the degree of a monomial whose coefficient
is not divisible by the parameter.

## References

* Peter Scholze, *Perfectoid spaces*, Lemma 6.5 and Remark 6.6.
-/

public section

namespace Perfectoid

open AddMonoidAlgebra AdicCompletion

variable {R S N : Type*} [CommRing R] [AddCommMonoid N]

local notation "A" σ:max ν:max => AddMonoidAlgebra R (σ →₀ ν)
local notation "J" σ:max ν:max t:max => Ideal.span {(single 0 t : A σ ν)}

/-- The closed span of the monomials of degree `d` in the `w`-adic completion.
At each finite level the reduction must belong to the image of the polynomial span. -/
noncomputable def homogeneousPart (w : R) (S : Type*) (d : N) :
    Submodule R (AdicCompletion (J S N w) (A S N)) :=
  ⨅ n : ℕ, Submodule.comap ((evalₐ (J S N w) n).restrictScalars R).toLinearMap
    (Submodule.map ((Ideal.Quotient.mkₐ R ((J S N w) ^ n)).toLinearMap)
      (Submodule.span R {f : A S N | ∃ (m : S →₀ N) (r : R),
        m.sum (fun _ a ↦ a) = d ∧ f = single m r}))

variable (w : R) (m : S →₀ N) (r : R)

/-- Each monomial belongs to the component indexed by the sum of its exponents. -/
@[simp]
theorem single_mem_homogeneousPart :
    AdicCompletion.of (J S N w) _ (single m r) ∈ homogeneousPart w S (m.sum fun _ a ↦ a) := by
  refine (Submodule.mem_iInf _).mpr fun n ↦ ?_
  exact Submodule.mem_map.mpr ⟨single m r, Submodule.subset_span ⟨m, r, rfl, rfl⟩,
    (evalₐ_of _ _ _).symm⟩

/-- A coefficient not divisible by `w` makes the degree of its monomial unique. -/
theorem single_mem_homogeneousPart_iff (hr : ¬ w ∣ r) (d : N) :
    AdicCompletion.of (J S N w) _ (single m r) ∈ homogeneousPart w S d ↔
      m.sum (fun _ a ↦ a) = d := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact single_mem_homogeneousPart _ _ _⟩
  by_contra hd
  obtain ⟨f, hf, he⟩ := Submodule.mem_map.mp ((Submodule.mem_iInf _).mp h 1)
  have hz : f.coeff m = 0 := by
    clear he
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, a, hu, rfl⟩ := hx
      have hne : u ≠ m := fun e ↦ hd (e ▸ hu)
      simp [Ne.symm hne]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => simp [hx]
  have he' : Ideal.Quotient.mk ((J S N w) ^ 1) (single m r) =
      Ideal.Quotient.mk ((J S N w) ^ 1) f := (evalₐ_of _ _ _).symm.trans he.symm
  have hm := Ideal.Quotient.eq.mp he'
  rw [pow_one] at hm
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hm
  apply hr
  use g.coeff m
  simpa [coeff_single_zero_mul, hz] using congrArg (fun x : A S N ↦ x.coeff m) hg

/-- Every scalar has degree zero. -/
@[simp]
theorem homogeneous_degree_zero_constant (S N : Type*) [AddCommMonoid N] :
    algebraMap R (AdicCompletion (J S N w) (A S N)) r ∈ homogeneousPart w S (0 : N) := by
  -- The scalar map is definitionally the completion of the constant monomial.
  simpa using! single_mem_homogeneousPart w (0 : S →₀ N) r

/-- The linear form with terms `Tᵢ` and `r Tⱼ` has degree one. -/
theorem homogeneous_two_variables (N : Type*) [AddCommMonoid N] [One N] (i j : S) :
    AdicCompletion.of (J S N w) _ (single (Finsupp.single i (1 : N)) 1) +
      AdicCompletion.of (J S N w) _ (single (Finsupp.single j (1 : N)) r) ∈
        homogeneousPart w S (1 : N) := by
  apply Submodule.add_mem
  · simpa using single_mem_homogeneousPart w (Finsupp.single i (1 : N)) 1
  · simpa using single_mem_homogeneousPart w (Finsupp.single j (1 : N)) r

/-- If `w` is a nonunit and the exponent one is nonzero, a variable has nonzero degree. -/
@[simp]
theorem homogeneous_wrong_degree (N : Type*) [AddCommMonoid N] [One N] [NeZero (1 : N)]
    (hw : ¬ IsUnit w) (i : S) :
    AdicCompletion.of (J S N w) _ (single (Finsupp.single i (1 : N)) 1) ∉
      homogeneousPart w S (0 : N) := by
  rw [single_mem_homogeneousPart_iff _ _ _ (mt isUnit_of_dvd_one hw)]
  simp

/-- Zero belongs to every homogeneous part. -/
theorem homogeneous_zero (S : Type*) (d : N) :
    (0 : AdicCompletion (J S N w) (A S N)) ∈ homogeneousPart w S d :=
  Submodule.zero_mem _

end Perfectoid
