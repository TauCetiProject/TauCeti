/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import TauCeti.LinearAlgebra.Matrix.PrimitiveFrame
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries

/-!
# Integral left inverses for saturated adelic frames

A matrix over the integral finite adeles whose pullback of integral vectors is integral
has an integral left inverse. Testing vectors supported at one place gives the corresponding
criterion over the local discrete valuation ring; the local left inverses assemble in the
product of the local integer rings.
-/

public section

open IsDedekindDomain Matrix

namespace IsDedekindDomain.FiniteAdeleRing

/-- An integral adelic matrix has an integral left inverse if it reflects integrality of
vectors over the finite adele ring. -/
theorem _root_.Matrix.exists_integral_mul_eq_one_of_reflects_integrality {R K m n : Type*}
    [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n (FiniteAdeleRing R K))
    (hA : ∀ i j, A i j ∈ integralAdeles R K)
    (hreflect : ∀ v : n → FiniteAdeleRing R K, (∀ i, (A *ᵥ v) i ∈ integralAdeles R K) →
      ∀ j, v j ∈ integralAdeles R K) :
    ∃ B : Matrix n m (FiniteAdeleRing R K), (∀ i j, B i j ∈ integralAdeles R K) ∧ B * A = 1 := by
  obtain ⟨A₀, rfl⟩ := Subalgebra.exists_map_algebraMap_eq hA
  let a := algebraMap (integralAdeles R K) (FiniteAdeleRing R K)
  have hlocal (w : HeightOneSpectrum R) :
      ∃ B : Matrix n m (w.adicCompletionIntegers K), B * A₀.map (integralProj K w) = 1 := by
    apply Matrix.exists_mul_eq_one_of_reflects_integrality (K := w.adicCompletion K)
    intro u hu
    have heq (i : m) : (A₀.map a *ᵥ (single K w ∘ u)) i =
        single K w (((A₀.map a).map (proj K w) *ᵥ u) i) := by
      simp only [mulVec, dotProduct, Function.comp_apply, map_sum, map_apply,
        proj_apply, mul_single]
    have hmap : (A₀.map (integralProj K w)).map
        (algebraMap (w.adicCompletionIntegers K) (w.adicCompletion K)) =
        (A₀.map a).map (proj K w) :=
      Matrix.ext fun i j ↦ by
        simp only [map_apply, ValuationSubring.algebraMap_apply, coe_integralProj_apply,
          proj_apply, a, Subalgebra.algebraMap_apply]
    rw [hmap] at hu
    have hint := hreflect (single K w ∘ u) fun i ↦ by
      obtain ⟨x, hx⟩ := hu i
      rw [heq, ← hx]
      exact mem_integralAdeles.2 ((single_mem_integralAdeles_iff w).2 x.property)
    exact fun j ↦ ⟨⟨u j, (single_mem_integralAdeles_iff w).1 (mem_integralAdeles.1 (hint j))⟩, rfl⟩
  choose C hC using hlocal
  let B : Matrix n m (integralAdeles R K) :=
    of fun i j ↦ (integralAdelesEquivPi K).symm fun w ↦ C w i j
  have hB (w : HeightOneSpectrum R) : B.map (integralProj K w) = C w :=
    Matrix.ext fun i j ↦ integralProj_integralAdelesEquivPi_symm _ w
  have hBA : B * A₀ = 1 := by
    refine Matrix.ext fun i j ↦ integralAdeles_ext fun w ↦ ?_
    have heq : (B * A₀).map (integralProj K w) = (1 : Matrix n n _).map (integralProj K w) := by
      rw [Matrix.map_mul, hB, hC, Matrix.map_one _ (map_zero _) (map_one _)]
    exact congrArg (fun M ↦ M i j) heq
  exact ⟨B.map a, fun i j ↦ (B i j).property, by
    rw [← Matrix.map_mul, hBA, Matrix.map_one _ (map_zero a) (map_one a)]⟩

end IsDedekindDomain.FiniteAdeleRing
