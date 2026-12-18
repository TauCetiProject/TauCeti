/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.WeightFiltration
import Mathlib.Data.Finsupp.Interval

/-!
# Polynomials of bounded multidegree

Fix a family of weights `w : κ → σ → ℕ` on the variables of `MvPolynomial σ R`. A polynomial has
*multidegree at most* `D : κ → ℕ` if every monomial `X^u` of its support has weight
`Finsupp.weight (w k) u ≤ D k` for every `k`; these polynomials form the submodule
`TauCeti.MvPolynomial.multiWeightFiltration R w D`, the intersection of the steps `D k` of the
weight filtrations `TauCeti.MvPolynomial.weightFiltration R (w k)`. The case of interest in zero
estimates partitions the variables into blocks `X⁽¹⁾, …, X⁽ᵏ⁾` and takes for `w k` the indicator of
the `k`-th block: then multidegree at most `D` means total degree at most `D k` in each block
`X⁽ᵏ⁾`. Multidegrees add under multiplication, and if every variable has a positive weight for some
`k`, each step is a finite module, spanned by finitely many monomials.

## Main definitions

* `TauCeti.MvPolynomial.multiWeightFiltration`: the polynomials of multidegree at most `D`.

## Main results

* `TauCeti.MvPolynomial.multiWeightFiltration_eq_restrictSupport`: they are the polynomials
  supported on the monomials of multidegree at most `D`.
* `TauCeti.MvPolynomial.multiWeightFiltration.instGradedMonoid`: multidegrees add under products.
* `TauCeti.MvPolynomial.finite_multiWeightFiltration`: each step is a finite module when every
  variable has a positive weight for some `k` and there are finitely many variables.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Springer (2000),
  §8.2.2 (chapter by D. Roy).
-/

public section

namespace TauCeti.MvPolynomial

open _root_.MvPolynomial

variable {σ κ : Type*}

variable (R : Type*) [CommSemiring R] (w : κ → σ → ℕ)

/-- The polynomials of *multidegree at most* `D` for the family of weights `w`: those all of whose
monomials `X^u` have weight `Finsupp.weight (w k) u ≤ D k` for every `k`. When `w k` is the
indicator of the `k`-th block of a partition of the variables, these are the polynomials of total
degree at most `D k` in the variables of the `k`-th block, for every `k`. -/
noncomputable def multiWeightFiltration (D : κ → ℕ) : Submodule R (MvPolynomial σ R) :=
  ⨅ k, weightFiltration R (w k) (D k)

/-- The polynomials of multidegree at most `D` are the intersection of the steps `D k` of the
weight filtrations for the weights `w k`. -/
theorem multiWeightFiltration_def (D : κ → ℕ) :
    multiWeightFiltration R w D = ⨅ k, weightFiltration R (w k) (D k) := (rfl)

variable {R w}

theorem multiWeightFiltration_le_weightFiltration (D : κ → ℕ) (k : κ) :
    multiWeightFiltration R w D ≤ weightFiltration R (w k) (D k) :=
  iInf_le _ k

theorem mem_multiWeightFiltration_iff {D : κ → ℕ} {p : MvPolynomial σ R} :
    p ∈ multiWeightFiltration R w D ↔ ∀ u ∈ p.support, ∀ k, Finsupp.weight (w k) u ≤ D k := by
  simp only [multiWeightFiltration, Submodule.mem_iInf, mem_weightFiltration_iff]
  exact ⟨fun h u hu k ↦ h k u hu, fun h k u hu ↦ h u hu k⟩

/-- The polynomials of multidegree at most `D` are those supported on the monomials of
multidegree at most `D`. -/
theorem multiWeightFiltration_eq_restrictSupport (D : κ → ℕ) :
    multiWeightFiltration R w D = restrictSupport R {u | ∀ k, Finsupp.weight (w k) u ≤ D k} :=
  Submodule.ext fun _ ↦ by
    simp only [mem_multiWeightFiltration_iff, mem_restrictSupport_iff, Set.subset_def,
      Finset.mem_coe, Set.mem_ofPred_eq]

@[simp]
theorem monomial_mem_multiWeightFiltration_iff {D : κ → ℕ} {u : σ →₀ ℕ} {r : R} :
    monomial u r ∈ multiWeightFiltration R w D ↔ (∀ k, Finsupp.weight (w k) u ≤ D k) ∨ r = 0 := by
  rw [multiWeightFiltration_eq_restrictSupport]
  exact monomial_mem_restrictSupport R

theorem C_mem_multiWeightFiltration (r : R) (D : κ → ℕ) :
    C r ∈ multiWeightFiltration R w D := by
  rw [C_apply, monomial_mem_multiWeightFiltration_iff]
  exact Or.inl fun k ↦ by simp

theorem X_mem_multiWeightFiltration (i : σ) :
    (X i : MvPolynomial σ R) ∈ multiWeightFiltration R w (fun k ↦ w k i) := by
  simp [X, Finsupp.weight_single]

theorem multiWeightFiltration_mono : Monotone (multiWeightFiltration R w) :=
  fun _ _ h ↦ iInf_mono fun k ↦ weightFiltration_mono (h k)

namespace multiWeightFiltration

/-- Multidegrees add under multiplication. -/
instance instGradedMonoid : SetLike.GradedMonoid (multiWeightFiltration R w) where
  one_mem := by simpa using C_mem_multiWeightFiltration (w := w) (1 : R) 0
  mul_mem D T p q hp hq := Submodule.mem_iInf _ |>.mpr fun k ↦
    SetLike.GradedMul.mul_mem ((Submodule.mem_iInf _).mp hp k) ((Submodule.mem_iInf _).mp hq k)

end multiWeightFiltration

/-- If every variable has a positive weight for some `k`, the polynomials of multidegree at most
`D` in finitely many variables form a finite module: only finitely many monomials have
multidegree at most `D`. -/
theorem finite_multiWeightFiltration [Finite σ] (hw : ∀ i, ∃ k, w k i ≠ 0) (D : κ → ℕ) :
    Module.Finite R (multiWeightFiltration R w D) := by
  classical
  choose k hk using hw
  let S : Set (σ →₀ ℕ) := {u | ∀ k, Finsupp.weight (w k) u ≤ D k}
  have hS : S.Finite := (Set.finite_Icc 0 (Finsupp.equivFunOnFinite.symm fun i ↦ D (k i))).subset
    fun u hu ↦ ⟨zero_le, Finsupp.le_def.mpr fun i ↦ by
      simpa using (Finsupp.le_weight (w (k i)) (hk i) u).trans (hu (k i))⟩
  have : Fintype S := hS.fintype
  rw [multiWeightFiltration_eq_restrictSupport]
  exact .of_basis (basisRestrictSupport R S)

end TauCeti.MvPolynomial
