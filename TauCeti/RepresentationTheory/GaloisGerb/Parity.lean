/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisGerb.Basic
public import Mathlib.LinearAlgebra.Complex.Module
import TauCeti.Algebra.Algebra.SMulDistribClass
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.LinearAlgebra.Determinant.Complex.ConjugateLinear
import Mathlib.Algebra.Order.Field.Power

/-!
# Parity for real gerb representations of odd weight

A lift of conjugation acts by a conjugate-linear map. If its square evaluates negatively
at a character, the same holds at every odd multiple of that character. For a representation
concentrated in such a weight, the determinant obstruction forces even complex dimension.
-/

public section

open Multiplicative

namespace GroupExtension.GerbRep

variable {X E : Type*} [AddCommGroup X] [DecidableEq X] [Group E]
    {S : GroupExtension (Multiplicative X →* ℂˣ) E (ℂ ≃ₐ[ℝ] ℂ)}
    {ρ : Representation ℤ (ℂ ≃ₐ[ℝ] ℂ) X}

/-- A representation of pure weight `n • x` has even rank if `n` is odd and the square
of a lift of complex conjugation evaluates at `x` to a negative real scalar. -/
theorem even_finrank_of_odd_weight (V : GerbRep S ρ) {x : X} {n : ℤ} (hn : Odd n)
    (hpure : V.grading.piece (n • x) = ⊤)
    {e : E} (he : S.rightHom e = Complex.conjAe)
    {d : Multiplicative X →* ℂˣ} (hd : S.inl d = e ^ 2)
    {a : ℝ} (ha : a < 0) (hx : (d (ofAdd x) : ℂ) = a) :
    Even (Module.finrank ℂ V.toEquivariant) := by
  let _ := MulSemiringAction.compHom ℂ S.rightHom
  let J : V.toEquivariant →ₛₗ[starRingEnd ℂ] V.toEquivariant :=
    LinearMap.changeRingHom (starRingEnd ℂ) (by
      intro z v
      -- The scalar action is defined by pulling back along the quotient map.
      change S.rightHom e z • v = _
      rw [he, Complex.conjAe_coe]) (TauCeti.DistribMulAction.toSemilinearMap ℂ V.toEquivariant e)
  apply J.even_finrank_of_conjLinear_sq_eq_neg_real (hn.zpow_neg_iff.mpr ha)
  intro v
  simp only [J, LinearMap.changeRingHom_apply, TauCeti.DistribMulAction.toSemilinearMap_apply]
  have hv : v ∈ V.grading.piece (n • x) := by rw [hpure]; exact Submodule.mem_top
  rw [← mul_smul, ← sq, ← hd, V.inl_smul _ _ v hv]
  simp only [ofAdd_zsmul, map_zpow, Units.val_zpow_eq_zpow_val, hx, Complex.ofReal_zpow]

end GroupExtension.GerbRep
