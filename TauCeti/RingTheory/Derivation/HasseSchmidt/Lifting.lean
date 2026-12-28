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
import Mathlib.RingTheory.Smooth.AdicCompletion
import TauCeti.RingTheory.AdicCompletion.Nilpotent
import TauCeti.RingTheory.Derivation.FormallyEtale
import TauCeti.RingTheory.PowerSeries.Ideal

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
    obtain ⟨s, hs⟩ := Submodule.mem_one.1 <|
      (Submodule.Quotient.mk_eq_zero (1 : Submodule S B)).1 (congr($hδ a) : q (D k a) = 0)
    exact hs ▸ s.property

section FormallySmooth

variable [CommRing R] [Algebra R A] [Algebra R A'] [IsScalarTower R A A'] [Algebra R B]

/-- The constant coefficient of the jet of a Hasse–Schmidt derivation is its component of index
zero. -/
private theorem jetConstantCoeff_equivAlgHomAdjoinRoot_apply {m : ℕ}
    (D : HasseSchmidtDerivation R A B m) (a : A) :
    PowerSeries.jetConstantCoeff B m (equivAlgHomAdjoinRoot D a) = D.zerothAlgHom a := by
  rw [equivAlgHomAdjoinRoot_apply, map_sum,
    Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [hk]) (by simp)]
  simp [AdjoinRoot.algebraMap_eq]

/-- Lifting along a surjection `π` with adically complete kernel, for a formally smooth algebra
`A'` over `A`, relative to a given map `φ` on `A`. -/
private theorem exists_algHom_of_isAdicComplete [Algebra.FormallySmooth A A'] {S : Type*}
    [CommRing S] [Algebra R S] (π : S →ₐ[R] B) (hπ : Function.Surjective π)
    [IsAdicComplete (RingHom.ker (π : S →+* B)) S] (φ : A →ₐ[R] S) (g : A' →ₐ[R] B)
    (hg : g.comp (IsScalarTower.toAlgHom R A A') = π.comp φ) :
    ∃ ψ : A' →ₐ[R] S, ψ.comp (IsScalarTower.toAlgHom R A A') = φ ∧ π.comp ψ = g := by
  -- Regard `S` and `B` as `A`-algebras through `φ`; then `π` and `g` are `A`-algebra maps.
  let : Algebra A S := φ.toRingHom.toAlgebra
  let : Algebra A B := (π.comp φ).toRingHom.toAlgebra
  have : IsScalarTower R A S := .of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  let πA : S →ₐ[A] B := { (π : S →+* B) with commutes' _ := rfl }
  let gA : A' →ₐ[A] B := { (g : A' →+* B) with commutes' a := congr($hg a) }
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := πA) hπ
  have : IsAdicComplete (RingHom.ker (πA : S →+* B)) S :=
    ‹IsAdicComplete (RingHom.ker (π : S →+* B)) S›
  obtain ⟨ψ, hψ⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (e.symm.toAlgHom.comp gA)
  refine ⟨ψ.restrictScalars R, AlgHom.ext ψ.commutes, AlgHom.ext fun a ↦ ?_⟩
  -- `e` sends the class of `s : S` to `π s`.
  exact congr(e ($hψ a)).trans (e.apply_symm_apply (gA a))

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
    obtain ⟨ψ, hψ, hπ⟩ := exists_algHom_of_isAdicComplete π
      (fun b ↦ ⟨PowerSeries.C b, by simp [π]⟩) (equivAlgHomPowerSeries D) g (hg.trans <| by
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
    obtain ⟨ψ, hψ, hπ⟩ := exists_algHom_of_isAdicComplete π
      (fun b ↦ ⟨AdjoinRoot.of _ b, PowerSeries.jetConstantCoeff_of m b⟩) (equivAlgHomAdjoinRoot D) g
      (hg.trans <| AlgHom.ext fun a ↦ (jetConstantCoeff_equivAlgHomAdjoinRoot_apply D a).symm)
    refine ⟨equivAlgHomAdjoinRoot.symm ψ, equivAlgHomAdjoinRoot.injective ?_, ?_⟩
    · rw [equivAlgHomAdjoinRoot_compAlgHom, Equiv.apply_symm_apply, hψ]
    · ext a
      rw [← jetConstantCoeff_equivAlgHomAdjoinRoot_apply, Equiv.apply_symm_apply]
      exact congr($hπ a)

end FormallySmooth

end HasseSchmidtDerivation

end TauCeti
