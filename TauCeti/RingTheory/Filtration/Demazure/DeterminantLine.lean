/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.ProjectiveDeterminant.BaseChange
public import TauCeti.LinearAlgebra.PiTensorProduct.BaseChange
public import TauCeti.RingTheory.Filtration.Demazure.BaseChange
public import TauCeti.RingTheory.Filtration.DeterminantLine
import TauCeti.RingTheory.Filtration.BaseChange

/-!
# The determinant line of a Demazure filtration

Let `A` be a commutative ring with an ideal `I`, and let `M = N 0 ⊇ N 1 ⊇ ⋯` be a Demazure
filtration of type `μ` on an `A`-module `M` (`Ideal.DemazureFiltration`). Its graded pieces
`N i ⧸ N (i + 1)` are finite projective over `A ⧸ I`, so they have determinants, and the
*determinant line* of the filtration is the invertible `A ⧸ I`-module

`⨂ i, det (N i ⧸ N (i + 1))`

(`Ideal.DemazureFiltration.detLine`), a case of `Ideal.Filtration.detLine`. The determinant of the
`i`-th piece is its top exterior power, of degree `#{j | i < μ j}`
(`Ideal.DemazureFiltration.projectiveDeterminant_gr`).

For the Witt vectors `A = W(R)` of a perfect ring `R` of characteristic `p`, the ideal `I = (p)` and
the cokernel `M = Q` of an isogeny, this is the line over `R` that a point of the Demazure
resolution of the Witt vector affine Grassmannian carries. The determinants are those of quotients
of the lattice `W(R)ⁿ`, not of sublattices, which would give the inverse line. This file proves
two facts about how the line varies.

* The line commutes with every base change `A → A'` along which Demazure filtrations base change
  (`Ideal.DemazureFiltration.detLineBaseChangeEquiv`).
* Over a point where `I` kills `M`, the line does not depend on the filtration, nor on its type
  (`Ideal.DemazureFiltration.detLineEquivOfSmulTopEqBot`). For general `M`, the line of a
  filtration can be compared with that of a refinement by `Ideal.Filtration.detLineRefine`.

## Main definitions

* `Ideal.DemazureFiltration.detLine`: the determinant line. It is an invertible module by
  instance search.
* `Ideal.DemazureFiltration.detLineEquivOfForallLe`: it can be computed with any bound on the parts
  of the type.
* `Ideal.DemazureFiltration.detLineEquivOfForallEqZero`: the line of the zero type is trivial.
* `Ideal.DemazureFiltration.detLineEquivOfForallLeOne`: if the parts are at most `1`, the line is
  the determinant of the only graded piece.
* `Ideal.DemazureFiltration.detLineEquivOfSmulTopEqBot`: independence of the filtration when
  `I • M = 0`.
* `Ideal.DemazureFiltration.reducedSubquotientBaseChangeEquiv`,
  `Ideal.DemazureFiltration.detLineBaseChangeEquiv`: base change of the graded pieces and of the
  determinant line.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), 6.11, 7.10–7.13 and 8.8.
-/

public section

open Finset Function Module TauCeti TensorProduct

namespace Ideal.DemazureFiltration

variable {A : Type*} [CommRing A] {I : Ideal A} {ι κ : Type*} [Fintype ι] [Fintype κ]
  {μ : ι → ℕ} {ν : κ → ℕ} {M : Type*} [AddCommGroup M] [Module A M]
  (F : I.DemazureFiltration μ M) (G : I.DemazureFiltration ν M)

/-- The graded pieces of a Demazure filtration are finite projective over `A ⧸ I`. -/
instance hasProjectiveGradedPieces : F.toFiltration.HasProjectiveGradedPieces where
  finite_reducedSubquotient_succ := F.finite_gr
  projective_reducedSubquotient_succ := F.projective_gr

/-- The determinant of the `i`-th graded piece of a Demazure filtration of type `μ` is its top
exterior power `⋀^r`, where `r = #{j | i < μ j}`. -/
theorem projectiveDeterminant_gr (i : ℕ) :
    projectiveDeterminant (A ⧸ I) (F.toFiltration.ReducedSubquotient i (i + 1)) =
      ⋀[A ⧸ I]^(#{j | i < μ j}) (F.toFiltration.ReducedSubquotient i (i + 1)) :=
  projectiveDeterminant_constantRank (F.rankAtStalk_gr i)

/-- **The determinant line of a Demazure filtration** `N` of type `μ`: the invertible
`A ⧸ I`-module `⨂ i, det (N i ⧸ N (i + 1))`, over the steps `i` below the largest part of `μ`. -/
noncomputable abbrev detLine : Type _ :=
  F.toFiltration.detLine (univ.sup μ)

theorem N_sup_eq_bot : F.N (univ.sup μ) = ⊥ :=
  F.N_eq_bot_of_forall_le _ fun j ↦ le_sup (mem_univ j)

/-- The determinant line can be computed with any bound `h` on the parts of `μ`, as the steps past
the largest part contribute the determinant of zero. -/
noncomputable def detLineEquivOfForallLe {h : ℕ} (hμ : ∀ j, μ j ≤ h) :
    F.detLine ≃ₗ[A ⧸ I] F.toFiltration.detLine h :=
  Filtration.detLineEquivOfEqBot (Finset.sup_le fun j _ ↦ hμ j) F.N_sup_eq_bot

/-- If all parts of `μ` are zero, then `M = 0` and the determinant line is trivial. -/
noncomputable def detLineEquivOfForallEqZero (hμ : ∀ j, μ j = 0) : F.detLine ≃ₗ[A ⧸ I] A ⧸ I :=
  F.detLineEquivOfForallLe (fun j ↦ (hμ j).le) ≪≫ₗ PiTensorProduct.isEmptyEquiv (Fin 0)

/-- If all parts of `μ` are at most `1`, so that `I` kills `M` and the only graded piece is
`N 0 ⧸ N 1`, the determinant line is the determinant of this piece. -/
noncomputable def detLineEquivOfForallLeOne (hμ : ∀ j, μ j ≤ 1) :
    F.detLine ≃ₗ[A ⧸ I]
      projectiveDeterminant (A ⧸ I) (F.toFiltration.ReducedSubquotient 0 (0 + 1)) :=
  F.detLineEquivOfForallLe hμ ≪≫ₗ Filtration.detLineEquivDetSubquotient (F.smul_le 0)

/-- **The determinant line does not depend on the filtration where `I` kills `M`.** If `I • M = 0`,
any two Demazure filtrations of `M`, possibly of different types, have isomorphic determinant
lines. -/
noncomputable def detLineEquivOfSmulTopEqBot (hI : I • (⊤ : Submodule A M) = ⊥) :
    F.detLine ≃ₗ[A ⧸ I] G.detLine :=
  Filtration.detLineEquivOfSmulLe (F.N_zero.trans G.N_zero.symm)
    (F.N_sup_eq_bot.trans G.N_sup_eq_bot.symm) (by rw [F.N_zero, hI]; exact bot_le)

/-! ### Base change -/

section BaseChange

variable {A' : Type*} [CommRing A'] [Algebra A A'] (hI : Injective (I.subtype.lTensor A'))

/-- The `i`-th graded piece of the base change of a Demazure filtration, over `A' ⧸ I A'`, is the
base change along `A ⧸ I → A' ⧸ I A'` of the `i`-th graded piece. -/
noncomputable def reducedSubquotientBaseChangeEquiv (i : ℕ) :
    (A' ⧸ I.map (algebraMap A A')) ⊗[A ⧸ I] F.toFiltration.ReducedSubquotient i (i + 1)
      ≃ₗ[A' ⧸ I.map (algebraMap A A')]
        (F.baseChange A' hI).toFiltration.ReducedSubquotient i (i + 1) :=
  AlgebraTensorModule.cancelBaseChange A (A ⧸ I) (A' ⧸ I.map (algebraMap A A'))
      (A' ⧸ I.map (algebraMap A A')) ((F.N i).Subquotient (F.N (i + 1))) ≪≫ₗ
    (AlgebraTensorModule.cancelBaseChange A A' (A' ⧸ I.map (algebraMap A A'))
      (A' ⧸ I.map (algebraMap A A')) ((F.N i).Subquotient (F.N (i + 1)))).symm ≪≫ₗ
    LinearEquiv.baseChange A' (A' ⧸ I.map (algebraMap A A'))
      (A' ⊗[A] (F.N i).Subquotient (F.N (i + 1)))
      (((F.baseChange A' hI).N i).Subquotient ((F.baseChange A' hI).N (i + 1)))
      (F.toFiltration.baseChangeGrEquiv (F.lTensor_subtype_N_injective hI i) ≪≫ₗ
        Submodule.subquotientEquivOfEq ((F.N (i + 1)).baseChange A') ((F.N i).baseChange A')
          ((F.baseChange A' hI).N (i + 1)) ((F.baseChange A' hI).N i)
          (F.baseChange_N hI (i + 1)).symm (F.baseChange_N hI i).symm)

/-- The comparison of graded pieces sends `a ⊗ (1 ⊗ [x])` to `a ⊗ [1 ⊗ x]`. -/
@[simp]
theorem reducedSubquotientBaseChangeEquiv_tmul (i : ℕ) (a : A' ⧸ I.map (algebraMap A A'))
    (x : F.N i) :
    F.reducedSubquotientBaseChangeEquiv hI i (a ⊗ₜ (1 ⊗ₜ Submodule.Quotient.mk x)) =
      a ⊗ₜ Submodule.Quotient.mk ⟨(1 : A') ⊗ₜ[A] (x : M), by
        rw [baseChange_N]; exact Submodule.tmul_mem_baseChange_of_mem 1 x.property⟩ := by
  simp [reducedSubquotientBaseChangeEquiv]

variable (A') in
/-- **The determinant line commutes with base change**: the determinant line of the base change of
`F` to `A'` is the base change along `A ⧸ I → A' ⧸ I A'` of the determinant line of `F`. -/
noncomputable def detLineBaseChangeEquiv :
    (A' ⧸ I.map (algebraMap A A')) ⊗[A ⧸ I] F.detLine ≃ₗ[A' ⧸ I.map (algebraMap A A')]
      (F.baseChange A' hI).detLine :=
  PiTensorProduct.baseChangeEquiv (A ⧸ I) (A' ⧸ I.map (algebraMap A A')) _ ≪≫ₗ
    PiTensorProduct.congr fun i : Fin (univ.sup μ) ↦
      projectiveDeterminantBaseChangeEquiv (A ⧸ I) (F.toFiltration.ReducedSubquotient i (i + 1))
          (A' ⧸ I.map (algebraMap A A')) ≪≫ₗ
        (F.reducedSubquotientBaseChangeEquiv hI i).projectiveDeterminantCongr

/-- The base change isomorphism of determinant lines on pure tensors: factorwise, it is the base
change of determinants followed by the comparison of graded pieces. -/
@[simp]
theorem detLineBaseChangeEquiv_tmul_tprod (a : A' ⧸ I.map (algebraMap A A'))
    (x : ∀ i : Fin (univ.sup μ),
      projectiveDeterminant (A ⧸ I) (F.toFiltration.ReducedSubquotient i (i + 1))) :
    F.detLineBaseChangeEquiv A' hI (a ⊗ₜ PiTensorProduct.tprod (A ⧸ I) x) =
      a • PiTensorProduct.tprod (A' ⧸ I.map (algebraMap A A')) fun i : Fin (univ.sup μ) ↦
        (F.reducedSubquotientBaseChangeEquiv hI i).projectiveDeterminantCongr
          (projectiveDeterminantBaseChangeEquiv (A ⧸ I)
            (F.toFiltration.ReducedSubquotient i (i + 1)) (A' ⧸ I.map (algebraMap A A'))
            (1 ⊗ₜ x i)) := by
  simp [detLineBaseChangeEquiv]

end BaseChange

end Ideal.DemazureFiltration
