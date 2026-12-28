/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Unramified.Basic
public import TauCeti.RingTheory.Derivation.HasseSchmidt.Basic
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.RingTheory.AdicCompletion.Nilpotent
import TauCeti.RingTheory.Derivation.FormallyEtale
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.Smooth.AdicCompletion

/-!
# Hasse–Schmidt derivations along formally unramified and formally smooth extensions

Let `A → A'` be a map of `R`-algebras, and consider Hasse–Schmidt derivations of order
`n ∈ ℕ ∪ {∞}` from `A'` to an `R`-algebra `B`.

If `A'` is formally unramified over `A`, the components of a Hasse–Schmidt derivation `D` of `A'`
are controlled by its component `D 0` and by its restriction to `A`: a subring of `B` containing the
values of both contains all values of `D`. Indeed, modulo such a subring, and by induction
on `k`, the component `D k` is a derivation vanishing on `A`.

If `A'` is formally smooth over `A`, a Hasse–Schmidt derivation `D` of `A` extends to `A'` with any
prescribed component of index zero compatible with `D 0`: in terms of points, a jet or arc of
`Spec A` lifts to `Spec A'` through any given lift of its base point, by lifting along
`B[u]/(u^{m+1}) → B` or `B⟦u⟧ → B`.

## Main results

* `TauCeti.HasseSchmidtDerivation.apply_mem_of_formallyUnramified`: generation of the values of a
  Hasse–Schmidt derivation of a formally unramified extension.
* `TauCeti.HasseSchmidtDerivation.exists_compAlgHom_eq_of_formallySmooth`: extension of
  Hasse–Schmidt derivations to a formally smooth extension.

## References

* P. Vojta, *Jets via Hasse–Schmidt derivations*, in *Diophantine geometry*, CRM Series 4,
  Ed. Norm., Pisa (2007), 335–361, Lemmas 3.3 and 3.4 and Theorem 3.6.
-/

public section

open Polynomial

namespace TauCeti

namespace HasseSchmidtDerivation

variable {R A A' B : Type*} [CommRing A] [CommRing A'] [Algebra A A'] [CommRing B] {n : ℕ∞}

/-- Let `A'` be formally unramified over `A`. If a subring `S` of `B` contains the values of the
component of index zero of a Hasse–Schmidt derivation `D` from `A'` to `B`, and the values of all
components of `D` on the image of `A`, then it contains all values of `D`. -/
theorem apply_mem_of_formallyUnramified [CommSemiring R] [Algebra R A'] [Algebra R B]
    [Algebra.FormallyUnramified A A'] (D : HasseSchmidtDerivation R A' B n) (S : Subring B)
    (h₀ : ∀ a, D 0 a ∈ S) (h : ∀ k a, D k (algebraMap A A' a) ∈ S) (k : ℕ) (a : A') :
    D k a ∈ S := by
  induction k using Nat.strong_induction_on generalizing a with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact h₀ a
    rcases lt_or_ge n k with hnk | hkn
    · rw [D.apply_apply_eq_zero_of_lt hnk]
      exact S.zero_mem
    -- Consider the quotient `B ⧸ S` as an `A'`-module through `D 0 : A' → S`. By the induction
    -- hypothesis, `D k` is a derivation `A' → B ⧸ S`.
    let N := B ⧸ (1 : Submodule S B)
    let q : B →ₗ[S] N := Submodule.mkQ 1
    have hq {x : B} (hx : x ∈ S) : q x = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_one.2 ⟨⟨x, hx⟩, rfl⟩)
    let : Module A' N := Module.compHom N
      ((D.zerothAlgHom : A' →+* B).codRestrict S fun a ↦ by simpa using h₀ a)
    have smul_q (a : A') (x : B) : a • q x = q (D 0 a * x) := by
      -- `a` acts on `B ⧸ S` as `D.zerothAlgHom a : S`, by definition of the module structure.
      rw [← D.zerothAlgHom_apply]
      rfl
    let δ : Derivation ℤ A' N := Derivation.mk'
      (q.toAddMonoidHom.comp (D k).toAddMonoidHom).toIntLinearMap fun a b ↦ by
        have hne : ((0, k) : ℕ × ℕ) ≠ (k, 0) := by simp [hk.ne]
        have hsum : D k (a * b) - (D 0 a * D k b + D 0 b * D k a) ∈ S := by
          rw [D.leibniz hkn, ← Finset.add_sum_erase _ _ (show (0, k) ∈ _ by simp),
            ← Finset.add_sum_erase _ _ (show (k, 0) ∈ _ by simp [hne.symm]), ← add_assoc,
            mul_comm (D k a), add_sub_cancel_left]
          refine S.sum_mem fun p hp ↦ ?_
          simp only [Finset.mem_erase, Finset.mem_antidiagonal, ne_eq, Prod.ext_iff] at hp
          exact S.mul_mem (ih _ (by omega) _) (ih _ (by omega) _)
        have h := sub_eq_zero.1 ((map_sub q _ _).symm.trans (hq hsum))
        rw [map_add, ← smul_q, ← smul_q] at h
        exact h
    have hδ : δ = 0 := Derivation.eq_of_formallyUnramified (S := A) fun s ↦ hq (h k s)
    -- `Derivation.mk'` keeps the underlying function, so `δ` is `q ∘ D k` by definition.
    have δ_apply (b : A') : δ b = q (D k b) := rfl
    have hqD : q (D k a) = 0 := by rw [← δ_apply, hδ, zero_apply]
    obtain ⟨s, hs⟩ := Submodule.mem_one.1 <|
      (Submodule.Quotient.mk_eq_zero (1 : Submodule S B)).1 hqD
    exact hs ▸ s.property

section FormallySmooth

variable [CommSemiring R] [Algebra R A] [Algebra R A'] [IsScalarTower R A A'] [Algebra R B]

/-- **Extension of Hasse–Schmidt derivations to a formally smooth extension.** If `A'` is formally
smooth over `A`, a Hasse–Schmidt derivation `D` of `A` extends to `A'`, with component of index zero
any given `R`-algebra map `g : A' → B` extending `D 0`. On points, a jet or arc of `Spec A` lifts to
`Spec A'` through any given lift of its base point. -/
theorem exists_compAlgHom_eq_of_formallySmooth [Algebra.FormallySmooth A A']
    (D : HasseSchmidtDerivation R A B n) (g : A' →ₐ[R] B)
    (hg : g.comp (IsScalarTower.toAlgHom R A A') = D.zerothAlgHom) :
    ∃ E : HasseSchmidtDerivation R A' B n,
      E.compAlgHom (IsScalarTower.toAlgHom R A A') = D ∧ E.zerothAlgHom = g := by
  induction n using ENat.recTopCoe with
  | top =>
    let π := PowerSeries.constantCoeffAlgHom R (S := B)
    have : IsAdicComplete (RingHom.ker (π : PowerSeries B →+* B)) (PowerSeries B) := by
      rw [PowerSeries.ker_constantCoeffAlgHom]
      infer_instance
    obtain ⟨ψ, hψ, hπ⟩ := Algebra.FormallySmooth.exists_algHom_lift_of_isAdicComplete (π := π)
      (fun b ↦ ⟨PowerSeries.C b, by simp [π]⟩) (φ := equivAlgHomPowerSeries D) (hg.trans <| by
        ext a; simp [π, ← PowerSeries.coeff_zero_eq_constantCoeff_apply])
    refine ⟨equivAlgHomPowerSeries.symm ψ, equivAlgHomPowerSeries.injective ?_, ?_⟩
    · rw [equivAlgHomPowerSeries_compAlgHom, Equiv.apply_symm_apply, hψ]
    · rw [← hπ]
      ext a
      simp [π]
  | coe m =>
    let π : AdjoinRoot (X ^ (m + 1) : B[X]) →ₐ[R] B :=
      { PowerSeries.jetConstantCoeff B m with
        commutes' r := by
          simp [IsScalarTower.algebraMap_apply R B (AdjoinRoot _), AdjoinRoot.algebraMap_eq] }
    have : IsAdicComplete (RingHom.ker (π : AdjoinRoot (X ^ (m + 1) : B[X]) →+* B))
        (AdjoinRoot (X ^ (m + 1) : B[X])) := by
      obtain ⟨k, hk⟩ := PowerSeries.isNilpotent_ker_jetConstantCoeff (R := B) m
      exact isAdicComplete_of_pow_smul_eq_bot (k := k) (by
        -- As a ring homomorphism, `π` is `PowerSeries.jetConstantCoeff B m`.
        change RingHom.ker (PowerSeries.jetConstantCoeff B m) ^ k • _ = _
        simp [hk])
    obtain ⟨ψ, hψ, hπ⟩ := Algebra.FormallySmooth.exists_algHom_lift_of_isAdicComplete (π := π)
      (fun b ↦ ⟨AdjoinRoot.of _ b, PowerSeries.jetConstantCoeff_of m b⟩)
      (φ := equivAlgHomAdjoinRoot D)
      (hg.trans <| AlgHom.ext fun a ↦
        (D.zerothAlgHom_apply a).trans (jetConstantCoeff_equivAlgHomAdjoinRoot_apply D a).symm)
    refine ⟨equivAlgHomAdjoinRoot.symm ψ, equivAlgHomAdjoinRoot.injective ?_, ?_⟩
    · rw [equivAlgHomAdjoinRoot_compAlgHom, Equiv.apply_symm_apply, hψ]
    · ext a
      rw [zerothAlgHom_apply, ← jetConstantCoeff_equivAlgHomAdjoinRoot_apply,
        Equiv.apply_symm_apply]
      exact congr($hπ a)

end FormallySmooth

end HasseSchmidtDerivation

end TauCeti
