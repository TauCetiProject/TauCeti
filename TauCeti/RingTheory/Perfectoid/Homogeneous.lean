/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.RingTheory.AdicCompletion.Algebra
import TauCeti.Algebra.MonoidAlgebra.Basic

/-!
# Homogeneous parts of completed monoid algebras

The homogeneous approximation problem on a perfectoid polydisc uses the integral completed
monoid algebra with exponents in the nonnegative part of ℤ[1/p]. For any commutative
coefficient ring and additive commutative monoid of exponents,
`TauCeti.Perfectoid.homogeneousPart` is the closed span of monomials of a fixed total degree
in the principal adic completion. `TauCeti.Perfectoid.single_mem_homogeneousPart_iff`
detects the degree of a monomial whose coefficient survives at some finite level.

## References

* Peter Scholze, *Perfectoid spaces*, Lemma 6.5 and Remark 6.6.
-/

public section

open AddMonoidAlgebra AdicCompletion

namespace TauCeti.Perfectoid

variable {R S N : Type*} [CommRing R] [AddCommMonoid N]

local notation "A" σ:max ν:max => AddMonoidAlgebra R (σ →₀ ν)
local notation "J" σ:max ν:max t:max => Ideal.span {(single 0 t : A σ ν)}

/-- The closed span of the monomials of degree `d` in the `w`-adic completion.
At each finite level the reduction must belong to the image of the polynomial span. -/
noncomputable def homogeneousPart (w : R) (S : Type*) (d : N) :
    Submodule R (AdicCompletion (J S N w) (A S N)) :=
  ⨅ n : ℕ, Submodule.comap ((evalₐ (J S N w) n).restrictScalars R).toLinearMap
    (Submodule.map (Ideal.Quotient.mkₐ R ((J S N w) ^ n)).toLinearMap
      (gradeBy R Finsupp.degree d))

/-- The homogeneous part is the intersection of the finite-level conditions. -/
theorem homogeneousPart_def (w : R) (S : Type*) (d : N) :
    homogeneousPart w S d =
      ⨅ n : ℕ, Submodule.comap ((evalₐ (J S N w) n).restrictScalars R).toLinearMap
        (Submodule.map (Ideal.Quotient.mkₐ R ((J S N w) ^ n)).toLinearMap
          (gradeBy R Finsupp.degree d)) := (rfl)

/-- A series is homogeneous exactly when it has a homogeneous representative at every level. -/
theorem mem_homogeneousPart_iff {w : R} {d : N} {x : AdicCompletion (J S N w) (A S N)} :
    x ∈ homogeneousPart w S d ↔ ∀ n : ℕ, ∃ f ∈ gradeBy R Finsupp.degree d,
      Ideal.Quotient.mk ((J S N w) ^ n) f = evalₐ (J S N w) n x := by
  rw [homogeneousPart_def, Submodule.mem_iInf]
  exact forall_congr' fun _ ↦ Submodule.mem_map

variable (w : R) (m : S →₀ N) (r : R)

/-- Each monomial belongs to the component indexed by the sum of its exponents. -/
@[simp]
theorem single_mem_homogeneousPart :
    AdicCompletion.of (J S N w) _ (single m r) ∈ homogeneousPart w S m.degree :=
  mem_homogeneousPart_iff.mpr fun _ ↦
    ⟨single m r, single_mem_gradeBy Finsupp.degree m r, (evalₐ_of _ _ _).symm⟩

/-- A monomial whose coefficient survives at some finite level has a unique degree. -/
theorem single_mem_homogeneousPart_iff (hr : ∃ n : ℕ, ¬ w ^ n ∣ r) (d : N) :
    AdicCompletion.of (J S N w) _ (single m r) ∈ homogeneousPart w S d ↔ m.degree = d := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact single_mem_homogeneousPart _ _ _⟩
  obtain ⟨n, hn⟩ := hr
  obtain ⟨f, hf, he⟩ := mem_homogeneousPart_iff.mp h n
  by_contra hd
  have hz : f.coeff m = 0 := by
    by_contra hne
    exact hd ((mem_gradeBy_iff _ _ _ _).mp hf (Finsupp.mem_support_iff.mpr hne))
  have hm := Ideal.Quotient.eq.mp ((evalₐ_of (J S N w) n (single m r)).symm.trans he.symm)
  have hw : algebraMap R (A S N) w = single 0 w := by simp
  rw [Ideal.span_singleton_pow, ← hw, ← map_pow] at hm
  apply hn
  simpa [hz] using algebraMap_dvd_iff.mp (Ideal.mem_span_singleton.mp hm) m

/-- Every scalar has degree zero. -/
@[simp]
theorem homogeneous_degree_zero_constant (S N : Type*) [AddCommMonoid N] :
    algebraMap R (AdicCompletion (J S N w) (A S N)) r ∈ homogeneousPart w S (0 : N) := by
  rw [AdicCompletion.algebraMap_apply]
  simpa using single_mem_homogeneousPart w (0 : S →₀ N) r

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
  rw [single_mem_homogeneousPart_iff _ _ _ ⟨1, by simpa using mt isUnit_of_dvd_one hw⟩]
  simp

/-- Zero belongs to every homogeneous part. -/
theorem homogeneous_zero (S : Type*) (d : N) :
    (0 : AdicCompletion (J S N w) (A S N)) ∈ homogeneousPart w S d :=
  Submodule.zero_mem _

end TauCeti.Perfectoid
