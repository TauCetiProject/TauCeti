/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Filtration.Demazure.BaseChange
public import TauCeti.RingTheory.Filtration.DeterminantLine.BaseChange
public import TauCeti.RingTheory.Ideal.TensorProduct

/-!
# The determinant line of a Demazure filtration

Let `A` be a commutative ring with an ideal `I`, and let `M = N 0 ⊇ N 1 ⊇ ⋯` be a Demazure
filtration of type `μ` on an `A`-module `M` (`Ideal.DemazureFiltration`). Its graded pieces
`N i ⧸ N (i + 1)` are finite projective over `A ⧸ I`, so they have determinants, and the
*determinant line* of the filtration is the invertible `A ⧸ I`-module

`⨂ i, det (N i ⧸ N (i + 1))`

(`Ideal.DemazureFiltration.detLine`), a case of `Ideal.Filtration.detLine`. The `i`-th piece has
constant rank `#{j | i < μ j}` (`Ideal.DemazureFiltration.rankAtStalk_gr`), so its determinant is
its top exterior power, of this degree (`TauCeti.projectiveDeterminant_constantRank`).

For the Witt vectors `A = W(R)` of a perfect ring `R` of characteristic `p`, the ideal `I = (p)` and
the quotient `M = W(R)ⁿ ⧸ Λ` by the image `Λ` of an isogeny, this is the line over `R` that a point
of the Demazure resolution of the Witt vector affine Grassmannian carries. It is built from the
graded pieces of the quotient `W(R)ⁿ ⧸ Λ`; the opposite convention, which measures `Λ` against
`W(R)ⁿ`, gives the inverse line. This file proves two facts about how the line varies.

* The line commutes with every base change `A → A'` along which Demazure filtrations base change
  (`Ideal.DemazureFiltration.detLineBaseChangeEquiv`), and with the base change of filtrations of
  `A' ⊗[A] M` along algebra maps `A' → B` (`Ideal.DemazureFiltration.detLineMapEquiv`).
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
* `Ideal.DemazureFiltration.detLineCongr`: transport along an isomorphism of modules.
* `Ideal.DemazureFiltration.detLineBaseChangeEquiv`: base change of the determinant line.
* `Ideal.DemazureFiltration.detLineMapEquiv`: base change of the determinant line of a filtration of
  `A' ⊗[A] M` along an algebra map `A' → B`.

## Main results

* `Ideal.DemazureFiltration.detLineEquivOfSmulTopEqBot_refl`,
  `Ideal.DemazureFiltration.detLineEquivOfSmulTopEqBot_symm`,
  `Ideal.DemazureFiltration.detLineEquivOfSmulTopEqBot_trans`: the comparisons of determinant lines
  where `I • M = 0` satisfy the cocycle condition.
* `Ideal.DemazureFiltration.detLineMapEquiv_self`, `Ideal.DemazureFiltration.detLineMapEquiv_trans`,
  `Ideal.DemazureFiltration.detLineMapEquiv_detLineBaseChangeEquiv`: functoriality of base change of
  the determinant line, over `Ideal.DemazureFiltration.map_id`,
  `Ideal.DemazureFiltration.map_comp` and `Ideal.DemazureFiltration.map_baseChange`.
* `Ideal.DemazureFiltration.detLineEquivOfForallLe_baseChange`,
  `Ideal.DemazureFiltration.detLineEquivOfSmulTopEqBot_baseChange`,
  `Ideal.DemazureFiltration.detLineEquivOfSmulTopEqBot_detLineMapEquiv`: the isomorphisms
  `detLineEquivOfForallLe` and `detLineEquivOfSmulTopEqBot` commute with base change.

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

/-- **The determinant line of a Demazure filtration** `N` of type `μ`: the invertible
`A ⧸ I`-module `⨂ i, det (N i ⧸ N (i + 1))`, over the steps `i` below the largest part of `μ`. -/
noncomputable abbrev detLine : Type _ :=
  F.toFiltration.detLine (univ.sup μ)

/-- The determinant line can be computed with any bound `h` on the parts of `μ`, as the steps past
the largest part contribute the determinant of zero. -/
noncomputable def detLineEquivOfForallLe {h : ℕ} (hμ : ∀ j, μ j ≤ h) :
    F.detLine ≃ₗ[A ⧸ I] F.toFiltration.detLine h :=
  Filtration.detLineEquivOfLe (Finset.sup_le fun j _ ↦ hμ j) (F.N_sup_eq_bot.trans_le bot_le)

/-- `Ideal.DemazureFiltration.detLineEquivOfForallLe` is `Ideal.Filtration.detLineEquivOfLe` for
the steps past the largest part of `μ`. -/
@[simp]
theorem detLineEquivOfForallLe_apply {h : ℕ} (hμ : ∀ j, μ j ≤ h) (x : F.detLine) :
    F.detLineEquivOfForallLe hμ x =
      Filtration.detLineEquivOfLe (Finset.sup_le fun j _ ↦ hμ j)
        (F.N_sup_eq_bot.trans_le bot_le) x :=
  (rfl)

/-- If all parts of `μ` are zero, then `M = 0` and the determinant line is trivial. -/
noncomputable def detLineEquivOfForallEqZero (hμ : ∀ j, μ j = 0) : F.detLine ≃ₗ[A ⧸ I] A ⧸ I :=
  F.detLineEquivOfForallLe (fun j ↦ (hμ j).le) ≪≫ₗ PiTensorProduct.isEmptyEquiv (Fin 0)

/-- The trivialisation of the line of the zero type reads it as the line of no steps, the empty
tensor product. -/
@[simp]
theorem detLineEquivOfForallEqZero_apply (hμ : ∀ j, μ j = 0) (x : F.detLine) :
    F.detLineEquivOfForallEqZero hμ x =
      PiTensorProduct.isEmptyEquiv (Fin 0) (F.detLineEquivOfForallLe (fun j ↦ (hμ j).le) x) :=
  (rfl)

/-- If all parts of `μ` are at most `1`, so that `I` kills `M` and the only graded piece is
`N 0 ⧸ N 1`, the determinant line is the determinant of this piece. -/
noncomputable def detLineEquivOfForallLeOne (hμ : ∀ j, μ j ≤ 1) :
    F.detLine ≃ₗ[A ⧸ I]
      projectiveDeterminant (A ⧸ I) (F.toFiltration.ReducedSubquotient 0 (0 + 1)) :=
  F.detLineEquivOfForallLe hμ ≪≫ₗ Filtration.detLineEquivDetSubquotient (F.smul_le 0)

/-- If all parts of `μ` are at most `1`, the determinant line is read as the line of one step, and
this as the determinant of `N 0 ⧸ N 1`. -/
theorem detLineEquivOfForallLeOne_apply (hμ : ∀ j, μ j ≤ 1) (x : F.detLine) :
    F.detLineEquivOfForallLeOne hμ x =
      Filtration.detLineEquivDetSubquotient (F.smul_le 0) (F.detLineEquivOfForallLe hμ x) :=
  (rfl)

/-- If all parts of `μ` are at most `1`, `Ideal.DemazureFiltration.detLineEquivOfForallLeOne`
returns the only factor of an element of the line of one step. -/
@[simp]
theorem detLineEquivOfForallLeOne_detLineEquivOfForallLe_symm_tprod (hμ : ∀ j, μ j ≤ 1)
    (x : ∀ i : Fin 1, projectiveDeterminant (A ⧸ I) (F.toFiltration.ReducedSubquotient i (i + 1))) :
    F.detLineEquivOfForallLeOne hμ
      ((F.detLineEquivOfForallLe hμ).symm (PiTensorProduct.tprod (A ⧸ I) x)) = x 0 := by
  rw [detLineEquivOfForallLeOne_apply, LinearEquiv.apply_symm_apply,
    Filtration.detLineEquivDetSubquotient_one_tprod]

/-- **The determinant line does not depend on the filtration where `I` kills `M`.** If `I • M = 0`,
any two Demazure filtrations of `M`, possibly of different types, have isomorphic determinant
lines. -/
noncomputable def detLineEquivOfSmulTopEqBot (hI : I • (⊤ : Submodule A M) = ⊥) :
    F.detLine ≃ₗ[A ⧸ I] G.detLine :=
  Filtration.detLineEquivOfSmulLe (F.N_zero.trans G.N_zero.symm)
    (F.N_sup_eq_bot.trans G.N_sup_eq_bot.symm) (by rw [F.N_zero, hI]; exact bot_le)

/-- `Ideal.DemazureFiltration.detLineEquivOfSmulTopEqBot` is `Ideal.Filtration.detLineEquivOfSmulLe`
for the full filtrations, from `M` to `0`. -/
@[simp]
theorem detLineEquivOfSmulTopEqBot_apply (hI : I • (⊤ : Submodule A M) = ⊥) (x : F.detLine) :
    F.detLineEquivOfSmulTopEqBot G hI x =
      Filtration.detLineEquivOfSmulLe (F.N_zero.trans G.N_zero.symm)
        (F.N_sup_eq_bot.trans G.N_sup_eq_bot.symm) (by rw [F.N_zero, hI]; exact bot_le) x :=
  (rfl)

/-- The comparison of the determinant line of a Demazure filtration with itself is the identity. -/
@[simp]
theorem detLineEquivOfSmulTopEqBot_refl (hI : I • (⊤ : Submodule A M) = ⊥) :
    F.detLineEquivOfSmulTopEqBot F hI = .refl (A ⧸ I) F.detLine := by
  ext x
  rw [detLineEquivOfSmulTopEqBot_apply, Filtration.detLineEquivOfSmulLe_refl]

/-- The inverse of the comparison of the determinant lines of `F` and `G` is the comparison of those
of `G` and `F`. -/
@[simp]
theorem detLineEquivOfSmulTopEqBot_symm (hI : I • (⊤ : Submodule A M) = ⊥) :
    (F.detLineEquivOfSmulTopEqBot G hI).symm = G.detLineEquivOfSmulTopEqBot F hI := by
  rw [detLineEquivOfSmulTopEqBot, Filtration.detLineEquivOfSmulLe_symm, detLineEquivOfSmulTopEqBot]

/-- **The cocycle condition**: the comparisons of the determinant lines of three Demazure
filtrations of a module killed by `I` compose. -/
@[simp]
theorem detLineEquivOfSmulTopEqBot_trans {ξ : Type*} [Fintype ξ] {ρ : ξ → ℕ}
    (H : I.DemazureFiltration ρ M) (hI : I • (⊤ : Submodule A M) = ⊥) :
    F.detLineEquivOfSmulTopEqBot G hI ≪≫ₗ G.detLineEquivOfSmulTopEqBot H hI =
      F.detLineEquivOfSmulTopEqBot H hI := by
  rw [detLineEquivOfSmulTopEqBot, detLineEquivOfSmulTopEqBot,
    Filtration.detLineEquivOfSmulLe_trans, detLineEquivOfSmulTopEqBot]

/-- An isomorphism `e : M ≃ M'` identifies the determinant line of `F` with that of its transport
`Ideal.DemazureFiltration.congr rfl e F` to `M'`. -/
noncomputable def detLineCongr {M' : Type*} [AddCommGroup M'] [Module A M'] (e : M ≃ₗ[A] M') :
    F.detLine ≃ₗ[A ⧸ I] (congr rfl e F).detLine :=
  Filtration.detLineCongr e fun i _ ↦ (congr_N rfl e F i).symm

/-- `Ideal.DemazureFiltration.detLineCongr` is `Ideal.Filtration.detLineCongr` for the steps below
the largest part of `μ`. -/
@[simp]
theorem detLineCongr_apply {M' : Type*} [AddCommGroup M'] [Module A M'] (e : M ≃ₗ[A] M')
    (x : F.detLine) :
    F.detLineCongr e x = Filtration.detLineCongr e (fun i _ ↦ (congr_N rfl e F i).symm) x :=
  (rfl)

/-! ### Base change -/

section BaseChange

variable {A' : Type*} [CommRing A'] [Algebra A A'] (hI : Injective (I.subtype.lTensor A'))

variable (A') in
/-- **The determinant line commutes with base change**: the determinant line of the base change of
`F` to `A'` is the base change along `A ⧸ I → A' ⧸ I A'` of the determinant line of `F`. -/
noncomputable def detLineBaseChangeEquiv :
    (A' ⧸ I.map (algebraMap A A')) ⊗[A ⧸ I] F.detLine ≃ₗ[A' ⧸ I.map (algebraMap A A')]
      (F.baseChange A' hI).detLine :=
  Filtration.detLineBaseChangeEquiv (.refl A' (A' ⊗[A] M))
    (fun i _ ↦ by simp)
    fun i _ ↦ F.lTensor_subtype_N_injective hI i

/-- `Ideal.DemazureFiltration.detLineBaseChangeEquiv` is `Ideal.Filtration.detLineBaseChangeEquiv`
for the steps below the largest part of `μ`. -/
@[simp]
theorem detLineBaseChangeEquiv_apply (x : (A' ⧸ I.map (algebraMap A A')) ⊗[A ⧸ I] F.detLine) :
    F.detLineBaseChangeEquiv A' hI x =
      Filtration.detLineBaseChangeEquiv (.refl A' (A' ⊗[A] M))
        (fun i _ ↦ by simp)
        (fun i _ ↦ F.lTensor_subtype_N_injective hI i) x :=
  (rfl)

/-- Computing the determinant line with a bound on the parts of `μ` commutes with base change. -/
theorem detLineEquivOfForallLe_baseChange {h : ℕ} (hμ : ∀ j, μ j ≤ h) (x : F.detLine) :
    (F.baseChange A' hI).detLineEquivOfForallLe hμ (F.detLineBaseChangeEquiv A' hI (1 ⊗ₜ x)) =
      Filtration.detLineBaseChangeEquiv (.refl A' (A' ⊗[A] M)) (fun i _ ↦ by simp)
        (fun i _ ↦ F.lTensor_subtype_N_injective hI i) (1 ⊗ₜ F.detLineEquivOfForallLe hμ x) := by
  rw [detLineEquivOfForallLe_apply, detLineEquivOfForallLe_apply, detLineBaseChangeEquiv_apply]
  exact Filtration.detLineEquivOfLe_baseChange _ _ _ _
    (fun i _ ↦ F.lTensor_subtype_N_injective hI i) (fun i _ ↦ by simp) x

/-- If `I • M = 0`, the comparison of the determinant lines of two Demazure filtrations of `M`
commutes with base change. -/
theorem detLineEquivOfSmulTopEqBot_baseChange (h : I • (⊤ : Submodule A M) = ⊥) (x : F.detLine) :
    (F.baseChange A' hI).detLineEquivOfSmulTopEqBot (G.baseChange A' hI)
        (by rw [← Submodule.baseChange_top, ← Submodule.baseChange_smul, h,
          Submodule.baseChange_bot]) (F.detLineBaseChangeEquiv A' hI (1 ⊗ₜ x)) =
      G.detLineBaseChangeEquiv A' hI (1 ⊗ₜ F.detLineEquivOfSmulTopEqBot G h x) := by
  rw [detLineEquivOfSmulTopEqBot_apply, detLineEquivOfSmulTopEqBot_apply,
    detLineBaseChangeEquiv_apply, detLineBaseChangeEquiv_apply]
  exact Filtration.detLineEquivOfSmulLe_baseChange _ _ _ _ _ _ _
    (fun i _ ↦ F.lTensor_subtype_N_injective hI i)
    (fun i _ ↦ by simp)
    (fun i _ ↦ G.lTensor_subtype_N_injective hI i) (fun i _ ↦ by simp) x

end BaseChange

section Map

variable {A' B : Type*} [CommRing A'] [Algebra A A'] [CommRing B] [Algebra A B] [Algebra A' B]
  [IsScalarTower A A' B] [Algebra (A' ⧸ I.map (algebraMap A A')) (B ⧸ I.map (algebraMap A B))]
  [IsScalarTower A' (A' ⧸ I.map (algebraMap A A')) (B ⧸ I.map (algebraMap A B))]
  {G : (I.map (algebraMap A A')).DemazureFiltration μ (A' ⊗[A] M)}
  {H : (I.map (algebraMap A B)).DemazureFiltration μ (B ⊗[A] M)}
  (hB : Injective (I.subtype.lTensor B)) (hH : G.map (IsScalarTower.toAlgHom A A' B) hB = H)

/-- **The determinant line commutes with base change between algebras.** For a Demazure filtration
`G` of `A' ⊗[A] M` and an algebra `B` over `A'`, the determinant line of the base change `H` of `G`
to `B ⊗[A] M` is the base change along `A' ⧸ I A' → B ⧸ I B` of the determinant line of `G`. For an
algebra map `φ : A' →ₐ[A] B`, this applies to `H = G.map φ hB` with the algebra structures given by
`φ` and by the map it induces on the quotients. -/
noncomputable def detLineMapEquiv :
    (B ⧸ I.map (algebraMap A B)) ⊗[A' ⧸ I.map (algebraMap A A')] G.detLine
      ≃ₗ[B ⧸ I.map (algebraMap A B)] H.detLine :=
  Filtration.detLineBaseChangeEquiv (AlgebraTensorModule.cancelBaseChange A A' B B M)
    (fun i _ ↦ by rw [map_cancelBaseChange_baseChange_N hB G i, hH]) fun i _ ↦
      G.lTensor_subtype_N_injective
        (Ideal.map_subtype_lTensor_injective_of_subtype_lTensor_injective hB) i

/-- `Ideal.DemazureFiltration.detLineMapEquiv` is `Ideal.Filtration.detLineBaseChangeEquiv` for the
isomorphism `B ⊗[A'] (A' ⊗[A] M) ≃ B ⊗[A] M` and the steps below the largest part of `μ`. -/
@[simp]
theorem detLineMapEquiv_apply
    (x : (B ⧸ I.map (algebraMap A B)) ⊗[A' ⧸ I.map (algebraMap A A')] G.detLine) :
    detLineMapEquiv hB hH x =
      Filtration.detLineBaseChangeEquiv (AlgebraTensorModule.cancelBaseChange A A' B B M)
        (fun i _ ↦ by rw [map_cancelBaseChange_baseChange_N hB G i, hH])
        (fun i _ ↦ G.lTensor_subtype_N_injective
          (Ideal.map_subtype_lTensor_injective_of_subtype_lTensor_injective hB) i) x :=
  (rfl)

/-- Base change of the determinant line of `G` along the identity of `A'` is the identity, by
`Ideal.DemazureFiltration.map_id`. -/
theorem detLineMapEquiv_self (hA' : Injective (I.subtype.lTensor A'))
    (r : A' ⧸ I.map (algebraMap A A')) (x : G.detLine) :
    detLineMapEquiv hA' ((congrArg (G.map · hA') (AlgHom.ext fun x ↦ by simp)).trans (G.map_id hA'))
      (r ⊗ₜ x) = r • x := by
  have he (x : A' ⊗[A] M) : AlgebraTensorModule.cancelBaseChange A A' A' A' M (1 ⊗ₜ x) =
      LinearEquiv.refl A' _ x := by
    rw [AlgebraTensorModule.cancelBaseChange_self_eq_lid, TensorProduct.lid_tmul, one_smul,
      LinearEquiv.refl_apply]
  rw [detLineMapEquiv_apply, Filtration.detLineBaseChangeEquiv_self _ (.refl A' _) he
    (fun i _ ↦ by simp), Filtration.detLineCongr_refl, LinearEquiv.refl_apply]

/-- **Base change of the determinant line along a composite** `A' → B → C` is the iterated base
change, by `Ideal.DemazureFiltration.map_comp`. -/
theorem detLineMapEquiv_trans {C : Type*} [CommRing C] [Algebra A C] [Algebra A' C] [Algebra B C]
    [IsScalarTower A A' C] [IsScalarTower A B C] [IsScalarTower A' B C]
    [Algebra (A' ⧸ I.map (algebraMap A A')) (C ⧸ I.map (algebraMap A C))]
    [IsScalarTower A' (A' ⧸ I.map (algebraMap A A')) (C ⧸ I.map (algebraMap A C))]
    [Algebra (B ⧸ I.map (algebraMap A B)) (C ⧸ I.map (algebraMap A C))]
    [IsScalarTower B (B ⧸ I.map (algebraMap A B)) (C ⧸ I.map (algebraMap A C))]
    {L : (I.map (algebraMap A C)).DemazureFiltration μ (C ⊗[A] M)}
    (hC : Injective (I.subtype.lTensor C)) (hL : H.map (IsScalarTower.toAlgHom A B C) hC = L)
    (r : C ⧸ I.map (algebraMap A C)) (x : G.detLine) :
    detLineMapEquiv hC hL (r ⊗ₜ detLineMapEquiv hB hH (1 ⊗ₜ x)) =
      detLineMapEquiv (G := G) hC (by
        rw [← hL, ← hH, ← map_comp]
        exact congrArg (G.map · hC) (AlgHom.ext fun x ↦ by simp [← IsScalarTower.algebraMap_apply]))
        (r ⊗ₜ x) := by
  rw [detLineMapEquiv_apply, detLineMapEquiv_apply, detLineMapEquiv_apply]
  refine Filtration.detLineBaseChangeEquiv_trans _ _ _ (fun x ↦ ?_) _ _ _ _ r x
  induction x using TensorProduct.inductionOn with
  | tmul a m => simp [Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]

/-- Base changing the determinant line of `F` to `A'` and then to `B` is base changing it to `B`, by
`Ideal.DemazureFiltration.map_baseChange`. -/
theorem detLineMapEquiv_detLineBaseChangeEquiv (hA' : Injective (I.subtype.lTensor A'))
    (r : B ⧸ I.map (algebraMap A B)) (x : F.detLine) :
    detLineMapEquiv hB (F.map_baseChange _ hB hA')
        (r ⊗ₜ F.detLineBaseChangeEquiv A' hA' (1 ⊗ₜ x)) =
      F.detLineBaseChangeEquiv B hB (r ⊗ₜ x) := by
  rw [detLineMapEquiv_apply, detLineBaseChangeEquiv_apply, detLineBaseChangeEquiv_apply]
  exact Filtration.detLineBaseChangeEquiv_trans _ _ _ (fun x ↦ by simp) _ _ _ _ r x

/-- If `I A'` kills `A' ⊗[A] M`, the comparison of the determinant lines of two Demazure filtrations
of `A' ⊗[A] M` commutes with base change to `B`. -/
theorem detLineEquivOfSmulTopEqBot_detLineMapEquiv
    {G₁ : (I.map (algebraMap A A')).DemazureFiltration ν (A' ⊗[A] M)}
    {H₁ : (I.map (algebraMap A B)).DemazureFiltration ν (B ⊗[A] M)}
    (hH₁ : G₁.map (IsScalarTower.toAlgHom A A' B) hB = H₁)
    (hG : I.map (algebraMap A A') • (⊤ : Submodule A' (A' ⊗[A] M)) = ⊥)
    (h : I.map (algebraMap A B) • (⊤ : Submodule B (B ⊗[A] M)) = ⊥) (x : G.detLine) :
    H.detLineEquivOfSmulTopEqBot H₁ h (detLineMapEquiv hB hH (1 ⊗ₜ x)) =
      detLineMapEquiv hB hH₁ (1 ⊗ₜ G.detLineEquivOfSmulTopEqBot G₁ hG x) := by
  have hinj := Ideal.map_subtype_lTensor_injective_of_subtype_lTensor_injective (S := A') hB
  rw [detLineEquivOfSmulTopEqBot_apply, detLineEquivOfSmulTopEqBot_apply, detLineMapEquiv_apply,
    detLineMapEquiv_apply]
  exact Filtration.detLineEquivOfSmulLe_baseChange _ _ _ _ _ _ _
    (fun i _ ↦ G.lTensor_subtype_N_injective hinj i)
    (fun i _ ↦ by rw [map_cancelBaseChange_baseChange_N hB G i, hH])
    (fun i _ ↦ G₁.lTensor_subtype_N_injective hinj i)
    (fun i _ ↦ by rw [map_cancelBaseChange_baseChange_N hB G₁ i, hH₁]) x

end Map

end Ideal.DemazureFiltration
