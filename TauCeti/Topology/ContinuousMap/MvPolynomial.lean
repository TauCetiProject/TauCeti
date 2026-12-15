/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.Polynomial

/-!
# Polynomial functions in several variables with values in a module

For a topological commutative semiring `R`, a set of variables `ι` and a topological `R`-module
`E`, the `E`-valued polynomial functions on `R^ι` form the submodule
`TauCeti.ContinuousMap.mvPolynomialFunctions R ι E` of `C(ι → R, E)`, spanned by the monomials
`z ↦ zⁿ • a`, where `zⁿ = ∏ᵢ zᵢ ^ nᵢ` for an exponent `n : ι →₀ ℕ` and `a ∈ E`. It is the
several-variable counterpart of `TauCeti.ContinuousMap.polynomialFunctions`.

The submodule is stable under the scalars acting on `E` compatibly with `R`, and under
multiplication by a polynomial function of one coordinate: if `g : C(R, A)` is a polynomial
function with values in an `R`-algebra `A` acting on `E`, and `f` is a polynomial function on
`R^ι`, then so is `z ↦ g(zᵢ) • f(z)`. In particular a product of polynomial functions of the
separate coordinates, `z ↦ (∏ᵢ gᵢ(zᵢ)) • a`, is a polynomial function on `R^ι`. This is how
polynomial approximations in one variable combine into polynomial approximations in several.

## Main definitions

* `TauCeti.ContinuousMap.mvPolynomialFunctions R ι E`: the submodule of `E`-valued polynomial
  functions on `R^ι`.

## Main results

* `TauCeti.ContinuousMap.monomial_smul_const_mem_mvPolynomialFunctions`: the monomials.
* `TauCeti.ContinuousMap.mvPolynomialFunctions_le_iff`: a submodule contains the polynomial
  functions exactly when it contains the monomials.
* `TauCeti.ContinuousMap.smul_mem_mvPolynomialFunctions`: stability under commuting scalars.
* `TauCeti.ContinuousMap.comp_eval_smul_mem_mvPolynomialFunctions`: stability under
  multiplication by a polynomial function of one coordinate.
* `TauCeti.ContinuousMap.prod_comp_eval_smul_const_mem_mvPolynomialFunctions`: products of
  polynomial functions of the separate coordinates.
-/

public section

namespace TauCeti.ContinuousMap

variable (R ι E : Type*) [CommSemiring R] [TopologicalSpace R] [IsTopologicalSemiring R]
  [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E] [Module R E] [ContinuousSMul R E]

/-- The `E`-valued polynomial functions on `R^ι`: the `R`-span of the monomials `z ↦ zⁿ • a` in
`C(ι → R, E)`, where `zⁿ = ∏ᵢ zᵢ ^ nᵢ` for an exponent `n : ι →₀ ℕ`. -/
noncomputable def mvPolynomialFunctions : Submodule R C(ι → R, E) :=
  Submodule.span R <| Set.range fun na : (ι →₀ ℕ) × E ↦
    (na.1.prod fun i k ↦ (ContinuousMap.eval i : C(ι → R, R)) ^ k) •
      ContinuousMap.const (ι → R) na.2

variable {R ι E}

/-- The monomial `z ↦ zⁿ • a` is a polynomial function. -/
theorem monomial_smul_const_mem_mvPolynomialFunctions (n : ι →₀ ℕ) (a : E) :
    (n.prod fun i k ↦ (ContinuousMap.eval i : C(ι → R, R)) ^ k) •
      ContinuousMap.const (ι → R) a ∈ mvPolynomialFunctions R ι E :=
  Submodule.subset_span ⟨(n, a), rfl⟩

/-- A constant function is a polynomial function. -/
theorem const_mem_mvPolynomialFunctions (a : E) :
    ContinuousMap.const (ι → R) a ∈ mvPolynomialFunctions R ι E := by
  simpa using monomial_smul_const_mem_mvPolynomialFunctions (R := R) 0 a

/-- The polynomial functions lie in a submodule exactly when all the monomials `z ↦ zⁿ • a`
do. -/
theorem mvPolynomialFunctions_le_iff {N : Submodule R C(ι → R, E)} :
    mvPolynomialFunctions R ι E ≤ N ↔
      ∀ (n : ι →₀ ℕ) (a : E),
        (n.prod fun i k ↦ (ContinuousMap.eval i : C(ι → R, R)) ^ k) •
          ContinuousMap.const (ι → R) a ∈ N := by
  rw [mvPolynomialFunctions, Submodule.span_le, Set.range_subset_iff]
  exact ⟨fun h n a ↦ h (n, a), fun h na ↦ h na.1 na.2⟩

/-- The polynomial functions on `R^ι` are stable under scalars acting continuously on `E` and
commuting with `R`. -/
theorem smul_mem_mvPolynomialFunctions {S : Type*} [DistribSMul S E] [ContinuousConstSMul S E]
    [SMulCommClass R S E] (s : S) {f : C(ι → R, E)} (hf : f ∈ mvPolynomialFunctions R ι E) :
    s • f ∈ mvPolynomialFunctions R ι E := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨n, a⟩, rfl⟩ := hf
    convert monomial_smul_const_mem_mvPolynomialFunctions n (s • a) using 1
    exact ContinuousMap.ext fun z ↦ by simpa using (smul_comm _ s a).symm
  | zero =>
    convert zero_mem (mvPolynomialFunctions R ι E) using 1
    exact ContinuousMap.ext fun z ↦ by simp
  | add f g _ _ hf hg =>
    convert add_mem hf hg using 1
    exact ContinuousMap.ext fun z ↦ by simp
  | smul r f _ hf =>
    convert Submodule.smul_mem _ r hf using 1
    exact ContinuousMap.ext fun z ↦ by simpa using (smul_comm r s (f z)).symm

/-- The polynomial functions on `R^ι` are stable under multiplication by a power `zᵢᵏ` of a
coordinate. -/
theorem eval_pow_smul_mem_mvPolynomialFunctions (i : ι) (k : ℕ) {f : C(ι → R, E)}
    (hf : f ∈ mvPolynomialFunctions R ι E) :
    (ContinuousMap.eval i : C(ι → R, R)) ^ k • f ∈ mvPolynomialFunctions R ι E := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨n, a⟩, rfl⟩ := hf
    convert monomial_smul_const_mem_mvPolynomialFunctions (Finsupp.single i k + n) a using 1
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.prod_single_index (by simp), mul_smul]
  | zero => simp
  | add f g _ _ hf hg => simpa [smul_add] using add_mem hf hg
  | smul r f _ hf =>
    convert Submodule.smul_mem _ r hf using 1
    exact ContinuousMap.ext fun z ↦ by simpa using smul_comm _ r (f z)

section Algebra

variable {A : Type*} [Semiring A] [TopologicalSpace A] [ContinuousAdd A] [Algebra R A]
  [ContinuousSMul R A] [Module A E] [ContinuousSMul A E] [IsScalarTower R A E]

/-- The polynomial functions on `R^ι` are stable under multiplication by a polynomial function
`g` of the coordinate `zᵢ`, with values in an `R`-algebra `A` acting on `E`: then
`z ↦ g(zᵢ) • f(z)` is a polynomial function whenever `f` is. -/
theorem comp_eval_smul_mem_mvPolynomialFunctions {g : C(R, A)}
    (hg : g ∈ polynomialFunctions R A) (i : ι) {f : C(ι → R, E)}
    (hf : f ∈ mvPolynomialFunctions R ι E) :
    g.comp (ContinuousMap.eval i : C(ι → R, R)) • f ∈ mvPolynomialFunctions R ι E := by
  induction hg using polynomialFunctions.induction_on with
  | monomial k a =>
    convert eval_pow_smul_mem_mvPolynomialFunctions i k (smul_mem_mvPolynomialFunctions a hf)
      using 1
    exact ContinuousMap.ext fun z ↦ by simp [smul_assoc]
  | zero =>
    convert zero_mem (mvPolynomialFunctions R ι E) using 1
    exact ContinuousMap.ext fun z ↦ by simp
  | add g₁ g₂ _ _ h₁ h₂ =>
    convert add_mem h₁ h₂ using 1
    exact ContinuousMap.ext fun z ↦ by simp [add_smul]
  | smul r g _ hg =>
    convert Submodule.smul_mem _ r hg using 1
    exact ContinuousMap.ext fun z ↦ by simp [smul_assoc]

end Algebra

variable {A : Type*} [CommSemiring A] [TopologicalSpace A] [IsTopologicalSemiring A]
  [Algebra R A] [ContinuousSMul R A] [Module A E] [ContinuousSMul A E] [IsScalarTower R A E]

/-- A product of polynomial functions of the separate coordinates is a polynomial function:
if each `g i : C(R, A)` is a polynomial function, then so is `z ↦ (∏ᵢ gᵢ(zᵢ)) • a` on `R^ι`. -/
theorem prod_comp_eval_smul_const_mem_mvPolynomialFunctions [Fintype ι] {g : ι → C(R, A)}
    (hg : ∀ i, g i ∈ polynomialFunctions R A) (a : E) :
    (∏ i, (g i).comp (ContinuousMap.eval i : C(ι → R, R))) • ContinuousMap.const (ι → R) a ∈
      mvPolynomialFunctions R ι E := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa using const_mem_mvPolynomialFunctions a
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, mul_smul]
    exact comp_eval_smul_mem_mvPolynomialFunctions (hg j) j ih

end TauCeti.ContinuousMap
