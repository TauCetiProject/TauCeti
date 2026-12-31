/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.Descent
public import TauCeti.RepresentationTheory.GaloisGerb.Basic
public import Mathlib.LinearAlgebra.Complex.Module
import TauCeti.GroupTheory.GroupExtension.Real
import TauCeti.RepresentationTheory.GaloisGerb.Parity
import TauCeti.RepresentationTheory.GaloisGerb.Pure

/-!
# Odd weights of nonsplit real gerbs

Purity at a nonzero integer weight forces the action on the character lattice to be
trivial unless the space is zero. Evaluation at the generator then identifies the
action of a lift of complex conjugation on the band with conjugation of complex units.
-/

public section

open Multiplicative
open scoped ComplexConjugate

namespace GroupExtension.GerbRep

/-- A representation of pure odd integer weight of a nonsplit real gerb has even
complex rank. The band action is the Galois action on points of the diagonalizable
group with the given character lattice. -/
theorem even_finrank_of_odd_weight_of_isEmpty_splitting
    {E : Type*} [Group E]
    {S : GroupExtension (Multiplicative ℤ →* ℂˣ) E (ℂ ≃ₐ[ℝ] ℂ)}
    {ρ : Representation ℤ (ℂ ≃ₐ[ℝ] ℂ) ℤ} (V : GerbRep S ρ)
    (hS : ∀ e d, S.conjAct e d = ρ.diagonalizablePointsAction (S.rightHom e) d)
    (hns : IsEmpty S.Splitting) {n : ℤ} (hn : Odd n) (hpure : V.grading.piece n = ⊤) :
    Even (Module.finrank ℂ V.toEquivariant) := by
  rcases subsingleton_or_nontrivial V.toEquivariant with h | h
  · rw [Module.finrank_zero_of_subsingleton]
    exact Even.zero
  have hn0 : n ≠ 0 := fun h ↦ Int.not_odd_zero (h ▸ hn)
  obtain ⟨e, he⟩ := S.rightHom_surjective Complex.conjAe
  have hχ : ∀ d, ((zpowersMulHom ℂˣ).symm (S.conjAct e d) : ℂ) =
      conj ((zpowersMulHom ℂˣ).symm d : ℂ) := by
    intro d
    rw [zpowersMulHom_symm_apply, zpowersMulHom_symm_apply, hS, he]
    simp only [Representation.coe_diagonalizablePointsAction_apply,
      V.rho_eq_one_of_piece_eq_top hn0 hpure,
      one_apply_eq_self, toAdd_ofAdd, Complex.conjAe_coe]
  obtain ⟨d, hd, r, hr, hval⟩ :=
    S.exists_neg_real_sq_of_isEmpty_splitting (zpowersMulHom ℂˣ).symm he hχ hns
  rw [zpowersMulHom_symm_apply] at hval
  exact V.even_finrank_of_odd_weight (x := 1) hn
    (by simpa only [smul_eq_mul, mul_one] using hpure)
    he hd hr hval

end GroupExtension.GerbRep
