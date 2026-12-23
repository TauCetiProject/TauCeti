/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.Algebra.Polynomial.Monic
import TauCeti.RingTheory.Etale.AdjoinRoot

/-!
# Simultaneous Artin–Schreier equations

A finite family of equations `xᵢ ^ q - xᵢ = bᵢ` with `q > 1` zero in the base ring has
a solution over a single faithfully flat finite étale algebra. In particular one can solve
an additive Frobenius equation on all entries of a matrix on the same cover.

We use `Polynomial.isStandardEtale_adjoinRoot_X_pow_sub_X_sub_C` and the finite-family
induction of `TauCeti/RingTheory/Etale/QuadraticRoot.lean`.
-/

public section

open Polynomial

universe u

namespace TauCeti

/-- Simultaneously solve finitely many Artin–Schreier equations over a faithfully flat
finite étale algebra. The exponent can be any integer greater than one vanishing in `R`. -/
theorem exists_faithfullyFlat_finite_etale_forall_pow_sub_eq {R : Type u} [CommRing R]
    {ι : Type*} [Finite ι] {q : ℕ} (hq : 1 < q) (hc : (q : R) = 0) (b : ι → R) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (_ : Module.FaithfullyFlat R S)
      (_ : Module.Finite R S) (_ : Algebra.Etale R S), ∃ x : ι → S,
        ∀ i, x i ^ q - x i = algebraMap R S (b i) := by
  classical
  rcases subsingleton_or_nontrivial R with h | h
  · exact ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      b, fun _ ↦ Subsingleton.elim _ _⟩
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨S, _, _, _, _, _, x, hx⟩ := ih (b ∘ e)
    exact ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      x ∘ e.symm, fun i ↦ by simpa using hx (e.symm i)⟩
  | h_empty =>
    exact ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      PEmpty.elim, fun i ↦ i.elim⟩
  | h_option ih =>
    obtain ⟨S, _, _, _, _, _, x, hx⟩ := ih (fun i ↦ b (some i))
    have : Nontrivial S := (FaithfulSMul.algebraMap_injective R S).nontrivial
    let c := algebraMap R S (b none)
    let f : S[X] := X ^ q - X - C c
    have hf : f.Monic := monic_X_pow_sub_X_sub_C c hq
    have := isStandardEtale_adjoinRoot_X_pow_sub_X_sub_C hq
      (by rw [← map_natCast (algebraMap R S), hc, map_zero]) c
    have : Nonempty (Fin f.natDegree) :=
      ⟨⟨0, by rw [natDegree_sub_C, natDegree_X_pow_sub_X hq]; omega⟩⟩
    have : Module.FaithfullyFlat S (AdjoinRoot f) :=
      .of_linearEquiv _ _ (AdjoinRoot.powerBasisAux' hf).repr
    have := hf.finite_adjoinRoot
    refine ⟨AdjoinRoot f, inferInstance, inferInstance, .trans R S _, .trans S _,
      .comp R S _, fun i ↦ i.elim (AdjoinRoot.root f) fun j ↦ algebraMap S _ (x j),
      Option.forall.mpr ⟨?_, fun i ↦ ?_⟩⟩
    · rw [IsScalarTower.algebraMap_apply R S (AdjoinRoot f)]
      have hr := AdjoinRoot.eval₂_root f
      rwa [eval₂_sub, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C, sub_eq_zero] at hr
    · simpa [IsScalarTower.algebraMap_apply R S (AdjoinRoot f)] using
        congrArg (algebraMap S (AdjoinRoot f)) (hx i)

end TauCeti
