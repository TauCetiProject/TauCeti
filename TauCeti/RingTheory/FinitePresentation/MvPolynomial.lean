/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Finitely presented maps out of polynomial rings

For a commutative ring `k`, a `k`-algebra `R` and `x : ι → R` such that the map
`MvPolynomial.aeval (R := k) x : k[X_i] →+* R` is finitely presented, this file gives a
presentation of `R` over `k[X_i]` as a map of `k`-algebras sending the constants `X i` to `x i`
(`RingHom.FinitePresentation.exists_presentation_aeval`). Consequently `R` is finitely presented
over `k` when `ι` is finite (`RingHom.FinitePresentation.finitePresentation_of_aeval`), and for a
second such family `y : κ → S` the `xᵢ ⊗ 1` followed by the `1 ⊗ yⱼ` give a finitely presented map
to `R ⊗[k] S` (`RingHom.FinitePresentation.aeval_sumElim_tmul`).
-/

public section

universe u v w v' w'

open MvPolynomial RingHom
open scoped TensorProduct

variable {k : Type u} [CommRing k] {R : Type v} [CommRing R] [Algebra k R]
  {ι : Type w} {x : ι → R}

/-- A presentation of `R` over `k[X_i]`, for `aeval x` finitely presented, as a map of
`k`-algebras sending the constant `X i` to `x i`. -/
theorem RingHom.FinitePresentation.exists_presentation_aeval
    (hx : (aeval (R := k) x).toRingHom.FinitePresentation) :
    ∃ (n : ℕ) (f : MvPolynomial (Fin n) (MvPolynomial ι k) →ₐ[k] R),
      Function.Surjective f ∧ (ker f.toRingHom).FG ∧ ∀ i, f (C (X i)) = x i := by
  algebraize [(aeval (R := k) x).toRingHom]
  obtain ⟨n, f, hf, hf'⟩ := Algebra.FinitePresentation.out (R := MvPolynomial ι k) (A := R)
  exact ⟨n, f.restrictScalars k, hf, hf', fun i ↦ (f.commutes (X i)).trans (aeval_X x i)⟩

/-- If `MvPolynomial.aeval x` is finitely presented for finitely many `x i`, then `R` is finitely
presented over `k`. -/
theorem RingHom.FinitePresentation.finitePresentation_of_aeval [_root_.Finite ι]
    (hx : (aeval (R := k) x).toRingHom.FinitePresentation) : Algebra.FinitePresentation k R := by
  algebraize [(aeval (R := k) x).toRingHom]
  have : Algebra.FinitePresentation (MvPolynomial ι k) R := hx
  exact Algebra.FinitePresentation.trans k (MvPolynomial ι k) R

variable {S : Type v'} [CommRing S] [Algebra k S] {κ : Type w'} {y : κ → S}

/-- If the maps from the polynomial rings given by `x : ι → R` and `y : κ → S` are finitely
presented, then so is the one given by the `xᵢ ⊗ 1` followed by the `1 ⊗ yⱼ` in `R ⊗[k] S`. -/
theorem RingHom.FinitePresentation.aeval_sumElim_tmul
    (hx : (aeval (R := k) x).toRingHom.FinitePresentation)
    (hy : (aeval (R := k) y).toRingHom.FinitePresentation) :
    (aeval (R := k) (Sum.elim (fun i ↦ x i ⊗ₜ[k] (1 : S)) fun j ↦ (1 : R) ⊗ₜ[k] y j)).toRingHom
      |>.FinitePresentation := by
  -- Tensor a presentation of `R` over `k[X_i]` with a presentation of `S` over `k[Y_j]`.
  obtain ⟨n, f, hf, hf', hfx⟩ := RingHom.FinitePresentation.exists_presentation_aeval hx
  obtain ⟨m, g, hg, hg', hgy⟩ := RingHom.FinitePresentation.exists_presentation_aeval hy
  let F := Algebra.TensorProduct.map f g
  have hF : RingHom.FinitePresentation (B := R ⊗[k] S)
      (A := MvPolynomial (Fin n) (MvPolynomial ι k) ⊗[k] MvPolynomial (Fin m) (MvPolynomial κ k))
      F.toRingHom := by
    refine .of_surjective _ (TensorProduct.map_surjective hf hg) ?_
    exact Algebra.TensorProduct.map_ker f g hf hg ▸
      Submodule.FG.sup (Ideal.FG.map hf' _) (Ideal.FG.map hg' _)
  let e : MvPolynomial (Fin n ⊕ Fin m) (MvPolynomial (ι ⊕ κ) k) ≃ₐ[k]
      MvPolynomial (Fin n) (MvPolynomial ι k) ⊗[k] MvPolynomial (Fin m) (MvPolynomial κ k) :=
    (sumAlgEquiv k _ _).symm.trans <| (renameEquiv k (Equiv.sumSumSumComm _ _ _ _)).trans <|
      (tensorEquivSum k _ _ k).symm.trans <|
        Algebra.TensorProduct.congr (sumAlgEquiv k _ _) (sumAlgEquiv k _ _)
  have hz : aeval (R := k) (Sum.elim (fun i ↦ x i ⊗ₜ[k] (1 : S)) fun j ↦ (1 : R) ⊗ₜ[k] y j) =
      (F.comp e.toAlgHom).comp (IsScalarTower.toAlgHom k (MvPolynomial (ι ⊕ κ) k) _) := by
    refine MvPolynomial.algHom_ext ?_
    rintro (i | j)
    · have h : (tensorEquivSum k (Fin n ⊕ ι) (Fin m ⊕ κ) k).symm (X (.inl (.inr i))) =
          X (.inr i) ⊗ₜ 1 := (AlgEquiv.symm_apply_eq _).2 (by simp)
      simp [F, e, algebraMap_eq, h, hfx]
    · have h : (tensorEquivSum k (Fin n ⊕ ι) (Fin m ⊕ κ) k).symm (X (.inr (.inr j))) =
          1 ⊗ₜ X (.inr j) := (AlgEquiv.symm_apply_eq _).2 (by simp)
      simp [F, e, algebraMap_eq, h, hgy]
  rw [hz]
  exact (hF.comp (.of_bijective e.bijective)).comp (finitePresentation_algebraMap.2 inferInstance)
