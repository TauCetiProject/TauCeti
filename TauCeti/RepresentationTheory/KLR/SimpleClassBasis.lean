/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.BaseFinite
public import TauCeti.RepresentationTheory.KLR.Content.GradedFinite
public import TauCeti.RepresentationTheory.KLR.GradedSimple

/-!
# The simple-class basis of `G₀` of a fixed-content quiver Hecke algebra

For homogeneous parameters over a field `k`, let `R(ν)` be the fixed-content quiver Hecke algebra
with its grading. Its finite-dimensional graded modules form the category `fdmod R(ν)`
(`TauCeti.gradedBaseFiniteModules`), whose graded Grothendieck group `G₀(R(ν))` is a module over
`ℤ[q,q⁻¹]` with `[M{d}] = qᵈ [M]`. This file shows that `G₀(R(ν))` is free over `ℤ[q,q⁻¹]` with
basis the classes of finitely many graded simple modules, one in each shift class.

The graded simple modules are finite-dimensional
(`TauCeti.KLR.QuiverHeckeAlgebra.finite_of_simple_content`) and finitely many up to shift
(`TauCeti.KLR.QuiverHeckeAlgebra.exists_isExhaustiveGradedSimpleFamily_content`). The
degree-zero part of `R(ν)` is finite-dimensional, so its primitive idempotents separate the
graded simples
(`TauCeti.GradedModuleCat.exists_isPrimitiveIdempotent_smul_ne_zero_and_pairwise_smul_eq_zero`).

## Main results

* `TauCeti.KLR.QuiverHeckeAlgebra.exists_basis_laurentK0_content`: `G₀(R(ν))` has a basis over
  `ℤ[q,q⁻¹]` given by the classes of finitely many graded simple modules which exhaust all graded
  simples up to shift.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Represent. Theory 13 (2009), §2.5, for the Grothendieck group of finite-dimensional graded
  `R(ν)`-modules and its basis of simple classes.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open CategoryTheory

universe uI uk

variable {I : Type uI} {k : Type uk} [Fintype I] [DecidableEq I] [Field k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ} [Fact P.IsHomogeneous]

/-- **`G₀(R(ν))` is free on the classes of the graded simple modules.** For homogeneous parameters
over a field, there are finitely many graded simple `R(ν)`-modules `L₀, …, L_(r-1)`, every graded
simple module being isomorphic to a shift of one of them, whose classes form a basis over
`ℤ[q,q⁻¹]` of the graded Grothendieck group of finite-dimensional graded `R(ν)`-modules. -/
theorem exists_basis_laurentK0_content (ν : I →₀ ℕ) :
    ∃ (r : ℕ) (L : Fin r →
        (gradedBaseFiniteModules (contentGradedPiece P (n := n) ν)).FullSubcategory)
      (b : Module.Basis (Fin r) (LaurentPolynomial ℤ)
        (LaurentK0.{max uI uk}
          (gradedBaseFiniteModulesExactStructure (contentGradedPiece P (n := n) ν)))),
      (∀ i, Simple (L i).obj) ∧
        (∀ i, b i = LaurentK0.of.{max uI uk}
          (gradedBaseFiniteModulesExactStructure (contentGradedPiece P (n := n) ν)) (L i)) ∧
        ∀ M : (gradedBaseFiniteModules (contentGradedPiece P (n := n) ν)).FullSubcategory,
          Simple M.obj → ∃ i d, Nonempty (M.obj ≅ (L i).obj.shiftObj d) := by
  obtain ⟨r, S, hsimple, hS⟩ := exists_isExhaustiveGradedSimpleFamily_content (P := P) (n := n) ν
  -- The degree-zero part of `R(ν)` is finite-dimensional, hence an Artinian ring.
  have := SetLike.GradeZero.isArtinianRing_of_finite (contentGradedPiece P (n := n) ν)
  -- The graded simples are finite-dimensional.
  have hfin (i : Fin r) : gradedBaseFiniteModules _ (S i).obj :=
    have := hsimple i
    gradedBaseFiniteModules_iff.2 (finite_of_simple_content ν (S i).obj)
  exact exists_basis_laurentK0_baseFinite (fun i => ⟨(S i).obj, hfin i⟩) hsimple fun M hM =>
    (isExhaustiveGradedSimpleFamily_iff S).1 hS
      ⟨M.obj, gradedBaseFiniteModules_le_finiteModules _ M.property⟩ hM

end TauCeti.KLR.QuiverHeckeAlgebra
