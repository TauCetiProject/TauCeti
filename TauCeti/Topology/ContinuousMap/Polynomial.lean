/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Module.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.Algebra.Algebra
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Polynomial

/-!
# Polynomial functions with values in an algebra

A polynomial `P` over a topological commutative semiring `A` defines the continuous function
`P.toContinuousMap : C(A, A)`. For a topological `A`-algebra `R`, pushing its values into `R`
gives the continuous function `x ↦ P.eval x • 1 : C(A, R)`. This is the same as evaluating `P` in
the `A`-algebra `C(A, R)` at the coordinate function `x_R = ContinuousMap.id A • 1`.

On a finite subset of a topological field every continuous function is a polynomial function, by
Lagrange interpolation.

For a topological `R`-module `E`, the `E`-valued polynomial functions on `R` form the submodule
`TauCeti.ContinuousMap.polynomialFunctions R E` of `C(R, E)`, spanned by the monomials
`x ↦ xᵏ • a`. Over a ring its elements are the functions `x ↦ ∑ₖ xᵏ • aₖ` of the polynomials with
coefficients in `E`, stated with Mathlib's `PolynomialModule`. For a topological `R`-algebra `A`,
for instance `A = R`, the `A`-valued ones are exactly the functions of polynomials in `A[X]`. The
submodule is stable under scalars acting continuously and commuting with `R`.

## Main results

* `Polynomial.toContinuousMap_smul_one_eq_aeval`: `P.toContinuousMap • 1 = aeval x_R P`.
* `polynomialFunctions.eq_top_of_finite`: `polynomialFunctions s = ⊤` for finite `s`.
* `TauCeti.ContinuousMap.polynomialFunctions`: the submodule of `E`-valued polynomial functions.
* `TauCeti.ContinuousMap.polynomialFunctions.induction_on`: its induction principle.
* `TauCeti.ContinuousMap.mem_polynomialFunctions`: its elements are the functions of the
  polynomials with coefficients in `E`.
* `TauCeti.ContinuousMap.mem_polynomialFunctions_iff_exists_polynomial`: for an `R`-algebra `A`,
  its elements are the functions of the polynomials in `A[X]`.
* `TauCeti.ContinuousMap.smul_mem_polynomialFunctions`: stability under commuting scalars.
-/

public section

namespace Polynomial

/-- A polynomial function on a topological commutative semiring `A`, pushed into a topological
`A`-algebra `R`, is the same polynomial evaluated at the coordinate function
`x_R = ContinuousMap.id A • 1 : C(A, R)`. -/
theorem toContinuousMap_smul_one_eq_aeval {A R : Type*} [CommSemiring A] [TopologicalSpace A]
    [IsTopologicalSemiring A] [Semiring R] [TopologicalSpace R] [IsTopologicalSemiring R]
    [Algebra A R] [ContinuousSMul A R] (P : A[X]) :
    P.toContinuousMap • (1 : C(A, R)) = aeval (ContinuousMap.id A • 1 : C(A, R)) P := by
  ext x
  have h := aeval_algHom_apply ((Pi.evalAlgHom A (fun _ : A => R) x).comp
    (ContinuousMap.coeFnAlgHom A)) (ContinuousMap.id A • 1) P
  simp only [AlgHom.comp_apply, ContinuousMap.coeFnAlgHom_apply, Pi.evalAlgHom_apply] at h
  rw [← h]
  simp [← Algebra.algebraMap_eq_smul_one, aeval_algebraMap_apply_eq_algebraMap_eval]

end Polynomial

/-- On a finite subset `s` of a topological field, including the empty set, every continuous
function is a polynomial function. -/
theorem polynomialFunctions.eq_top_of_finite {F : Type*} [Field F] [TopologicalSpace F]
    [IsTopologicalSemiring F] {s : Set F} (hs : s.Finite) : polynomialFunctions s = ⊤ := by
  classical
  have := hs.fintype
  refine eq_top_iff.mpr fun φ _ ↦ ?_
  rw [← SetLike.mem_coe, polynomialFunctions_coe]
  refine ⟨Lagrange.interpolate Finset.univ Subtype.val φ, ?_⟩
  ext x
  simpa [-Lagrange.interpolate_apply] using
    Lagrange.eval_interpolate_at_node φ Subtype.val_injective.injOn (Finset.mem_univ x)

/-! ### Polynomial functions with values in a module -/

namespace TauCeti.ContinuousMap

open scoped Polynomial

section Semiring

variable (R E : Type*) [CommSemiring R] [TopologicalSpace R] [IsTopologicalSemiring R]
  [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E] [Module R E] [ContinuousSMul R E]

/-- The `E`-valued polynomial functions on a topological commutative semiring `R`: the `R`-span
of the monomials `x ↦ xᵏ • a` in `C(R, E)`. Over a ring they are the functions `x ↦ ∑ₖ xᵏ • aₖ` of
the polynomials with coefficients in `E` (`TauCeti.ContinuousMap.mem_polynomialFunctions`); for
`E = R`, the functions of the polynomials in `R[X]`
(`TauCeti.ContinuousMap.mem_polynomialFunctions_self_iff`). -/
noncomputable def polynomialFunctions : Submodule R C(R, E) :=
  Submodule.span R <| Set.range fun ka : ℕ × E ↦
    (ContinuousMap.id R) ^ ka.1 • ContinuousMap.const R ka.2

variable {R E}

/-- The monomial `x ↦ xᵏ • a` is a polynomial function. -/
theorem pow_smul_const_mem_polynomialFunctions (k : ℕ) (a : E) :
    (ContinuousMap.id R) ^ k • ContinuousMap.const R a ∈ polynomialFunctions R E :=
  Submodule.subset_span ⟨(k, a), rfl⟩

/-- Induction principle for polynomial functions: a property of the members of
`polynomialFunctions R E` holds for all of them if it holds for the monomials `x ↦ xᵏ • a` and is
preserved by `0`, addition and scalar multiplication by `R`. -/
@[elab_as_elim]
theorem polynomialFunctions.induction_on
    {motive : (f : C(R, E)) → f ∈ polynomialFunctions R E → Prop} {f : C(R, E)}
    (hf : f ∈ polynomialFunctions R E)
    (monomial : ∀ (k : ℕ) (a : E), motive ((ContinuousMap.id R) ^ k • ContinuousMap.const R a)
      (pow_smul_const_mem_polynomialFunctions k a))
    (zero : motive 0 (zero_mem _))
    (add : ∀ f g hf hg, motive f hf → motive g hg → motive (f + g) (add_mem hf hg))
    (smul : ∀ (c : R) f hf, motive f hf → motive (c • f) (Submodule.smul_mem _ c hf)) :
    motive f hf := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨k, a⟩, rfl⟩ := hf
    exact monomial k a
  | zero => exact zero
  | add f g _ _ hf hg => exact add _ _ _ _ hf hg
  | smul c f _ hf => exact smul c _ _ hf

/-- The polynomial functions lie in a submodule exactly when all the monomials `x ↦ xᵏ • a` do. -/
theorem polynomialFunctions_le_iff {N : Submodule R C(R, E)} :
    polynomialFunctions R E ≤ N ↔
      ∀ (k : ℕ) (a : E), (ContinuousMap.id R) ^ k • ContinuousMap.const R a ∈ N := by
  rw [polynomialFunctions, Submodule.span_le, Set.range_subset_iff]
  exact ⟨fun h k a ↦ h (k, a), fun h ka ↦ h ka.1 ka.2⟩

/-- The function `x ↦ P(x) • a` of a polynomial `P ∈ R[X]` and a vector `a` is a polynomial
function. -/
theorem polynomialFunctions.toContinuousMap_smul_const_mem (P : R[X]) (a : E) :
    P.toContinuousMap • ContinuousMap.const R a ∈ polynomialFunctions R E := by
  have hP : P.toContinuousMap = ∑ k ∈ P.support, P.coeff k • (ContinuousMap.id R) ^ k := by
    refine ContinuousMap.ext fun x ↦ ?_
    simpa [Polynomial.sum, ContinuousMap.smul_apply] using P.eval_eq_sum (x := x)
  rw [hP, Finset.sum_smul]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  have hk : (P.coeff k • (ContinuousMap.id R) ^ k) • ContinuousMap.const R a =
      P.coeff k • ((ContinuousMap.id R) ^ k • ContinuousMap.const R a) :=
    ContinuousMap.ext fun x ↦ by simp [mul_smul]
  rw [hk]
  exact Submodule.smul_mem _ _ (pow_smul_const_mem_polynomialFunctions k a)

/-- The function of a polynomial in `R[X]` is a polynomial function. -/
theorem polynomialFunctions.toContinuousMap_mem (P : R[X]) :
    P.toContinuousMap ∈ polynomialFunctions R R := by
  simpa using polynomialFunctions.toContinuousMap_smul_const_mem P (1 : R)

/-- The polynomial functions are stable under scalars acting continuously on `E` and commuting
with `R`, for instance under `ℚ_p` when `R = ℤ_p` and `E` is a `ℚ_p`-Banach space. -/
theorem smul_mem_polynomialFunctions {S : Type*} [DistribSMul S E] [ContinuousConstSMul S E]
    [SMulCommClass R S E] (s : S) {f : C(R, E)} (hf : f ∈ polynomialFunctions R E) :
    s • f ∈ polynomialFunctions R E := by
  induction hf using polynomialFunctions.induction_on with
  | monomial k a =>
    convert pow_smul_const_mem_polynomialFunctions k (s • a) using 1
    exact ContinuousMap.ext fun x ↦ by simpa using (smul_comm (x ^ k) s a).symm
  | zero =>
    convert zero_mem (polynomialFunctions R E) using 1
    exact ContinuousMap.ext fun x ↦ by simp
  | add f g _ _ hf hg =>
    convert add_mem hf hg using 1
    exact ContinuousMap.ext fun x ↦ by simp
  | smul c f _ hf =>
    convert Submodule.smul_mem _ c hf using 1
    exact ContinuousMap.ext fun x ↦ by simpa using (smul_comm c s (f x)).symm

variable {A : Type*} [Semiring A] [TopologicalSpace A] [IsTopologicalSemiring A] [Algebra R A]
  [ContinuousSMul R A]

/-- For a topological `R`-algebra `A`, the function `x ↦ P(x)` on `R` of a polynomial `P ∈ A[X]`
is a polynomial function. -/
theorem polynomialFunctions.toContinuousMap_comp_algebraMap_mem (P : A[X]) :
    P.toContinuousMap.comp ⟨algebraMap R A, continuous_algebraMap R A⟩ ∈
      polynomialFunctions R A := by
  have hP : P.toContinuousMap.comp ⟨algebraMap R A, continuous_algebraMap R A⟩ =
      ∑ k ∈ P.support, (ContinuousMap.id R) ^ k • ContinuousMap.const R (P.coeff k) := by
    refine ContinuousMap.ext fun x ↦ ?_
    simp only [ContinuousMap.comp_apply, Polynomial.toContinuousMap_apply, ContinuousMap.coe_mk,
      ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply', ContinuousMap.pow_apply,
      ContinuousMap.id_apply, ContinuousMap.const_apply, P.eval_eq_sum, Polynomial.sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Algebra.smul_def, Algebra.commutes, map_pow]
  rw [hP]
  exact Submodule.sum_mem _ fun k _ ↦ pow_smul_const_mem_polynomialFunctions k _

/-- For a topological `R`-algebra `A`, the `A`-valued polynomial functions on `R` are exactly the
functions `x ↦ P(x)` of the polynomials `P ∈ A[X]`. -/
theorem mem_polynomialFunctions_iff_exists_polynomial {f : C(R, A)} :
    f ∈ polynomialFunctions R A ↔
      ∃ P : A[X], f = P.toContinuousMap.comp ⟨algebraMap R A, continuous_algebraMap R A⟩ := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · induction hf using polynomialFunctions.induction_on with
    | monomial k a =>
      refine ⟨Polynomial.monomial k a, ContinuousMap.ext fun x ↦ ?_⟩
      simpa [Algebra.smul_def] using Algebra.commutes (x ^ k) a
    | zero => exact ⟨0, ContinuousMap.ext fun x ↦ by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨P, rfl⟩ := hf
      obtain ⟨Q, rfl⟩ := hg
      exact ⟨P + Q, ContinuousMap.ext fun x ↦ by simp⟩
    | smul c f _ hf =>
      obtain ⟨P, rfl⟩ := hf
      exact ⟨c • P, ContinuousMap.ext fun x ↦ by simp⟩
  · rintro ⟨P, rfl⟩
    exact polynomialFunctions.toContinuousMap_comp_algebraMap_mem P

/-- The `R`-valued polynomial functions on `R` are exactly the functions of the polynomials
in `R[X]`. -/
theorem mem_polynomialFunctions_self_iff {f : C(R, R)} :
    f ∈ polynomialFunctions R R ↔ ∃ P : R[X], f = P.toContinuousMap := by
  rw [mem_polynomialFunctions_iff_exists_polynomial]
  exact exists_congr fun P ↦ by
    rw [show (⟨algebraMap R R, continuous_algebraMap R R⟩ : C(R, R)) =
      ContinuousMap.id R from ContinuousMap.ext fun x ↦ by simp, ContinuousMap.comp_id]

end Semiring

section Ring

variable {R E : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [AddCommGroup E] [TopologicalSpace E] [ContinuousAdd E] [Module R E] [ContinuousSMul R E]

/-- A continuous function `f : R → E` is a polynomial function exactly when it is
`x ↦ ∑ₖ xᵏ • aₖ` for a polynomial `∑ₖ aₖ Xᵏ` with coefficients in `E`. -/
theorem mem_polynomialFunctions {f : C(R, E)} :
    f ∈ polynomialFunctions R E ↔
      ∃ P : PolynomialModule R E, ∀ x, f x = PolynomialModule.eval x P := by
  constructor
  · intro hf
    induction hf using polynomialFunctions.induction_on with
    | monomial k a =>
      exact ⟨PolynomialModule.single R k a, fun x ↦ by simp⟩
    | zero => exact ⟨0, fun x ↦ by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨P, hP⟩ := hf
      obtain ⟨Q, hQ⟩ := hg
      exact ⟨P + Q, fun x ↦ by simp [hP, hQ]⟩
    | smul c f _ hf =>
      obtain ⟨P, hP⟩ := hf
      exact ⟨c • P, fun x ↦ by simp [hP]⟩
  · rintro ⟨P, hfP⟩
    have key (Q : PolynomialModule R E) :
        ∃ g ∈ polynomialFunctions R E, ∀ x, g x = PolynomialModule.eval x Q := by
      induction Q using PolynomialModule.induction_linear with
      | zero => exact ⟨0, zero_mem _, fun x ↦ by simp⟩
      | add P Q ihP ihQ =>
        obtain ⟨g, hg, hgP⟩ := ihP
        obtain ⟨g', hg', hgQ⟩ := ihQ
        exact ⟨g + g', add_mem hg hg', fun x ↦ by simp [hgP, hgQ]⟩
      | single k a =>
        exact ⟨_, pow_smul_const_mem_polynomialFunctions k a, fun x ↦ by simp⟩
    obtain ⟨g, hg, hgP⟩ := key P
    convert hg
    exact ContinuousMap.ext fun x ↦ (hfP x).trans (hgP x).symm

end Ring

end TauCeti.ContinuousMap
