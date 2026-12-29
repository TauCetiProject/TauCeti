/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Derivation.HasseSchmidt.Basic
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.RingTheory.AdicCompletion.Nilpotent
import TauCeti.RingTheory.Derivation.FormallyEtale
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.Smooth.Adic.Completion

/-!
# Hasse–Schmidt derivations along formally unramified, smooth and étale extensions

Let `A → A'` be a map of `R`-algebras, and consider Hasse–Schmidt derivations of order
`n ∈ ℕ ∪ {∞}` from `A'` to an `R`-algebra `B`.

If `A'` is formally unramified over `A`, the components of a Hasse–Schmidt derivation `D` of `A'`
are controlled by its component `D 0` and by its restriction to `A`: a subring of `B` containing the
values of both contains all values of `D`. Indeed, modulo such a subring, and by induction
on `k`, the component `D k` is a derivation vanishing on `A`. In particular `D` is determined by
`D 0` and its restriction to `A`: a jet or arc of `Spec A'` is determined by its base point and its
image in `Spec A`.

If `A'` is formally smooth over `A`, a Hasse–Schmidt derivation `D` of `A` extends to `A'` with any
prescribed component of index zero compatible with `D 0`: in terms of points, a jet or arc of
`Spec A` lifts to `Spec A'` through any given lift of its base point, by lifting along
`B[u]/(u^{m+1}) → B` or `B⟦u⟧ → B`.

If `A'` is formally étale over `A`, the extension therefore exists and is unique. For a localization
`A' = M⁻¹A` the component of index zero extends exactly when it sends `M` to units, so a jet or arc
of `Spec A` lifts to `Spec A'` exactly when its base point does.

## Main results

* `TauCeti.HasseSchmidtDerivation.apply_mem_of_formallyUnramified`: generation of the values of a
  Hasse–Schmidt derivation of a formally unramified extension.
* `TauCeti.HasseSchmidtDerivation.ext_of_formallyUnramified`: uniqueness of extensions of
  Hasse–Schmidt derivations to a formally unramified extension.
* `TauCeti.HasseSchmidtDerivation.exists_compAlgHom_eq_of_formallySmooth`: extension of
  Hasse–Schmidt derivations to a formally smooth extension.
* `TauCeti.HasseSchmidtDerivation.existsUnique_compAlgHom_eq_of_formallyEtale`: unique extension of
  Hasse–Schmidt derivations to a formally étale extension.
* `TauCeti.HasseSchmidtDerivation.existsUnique_compAlgHom_eq_iff_of_isLocalization`,
  `TauCeti.HasseSchmidtDerivation.existsUnique_compAlgHom_eq_iff_of_isLocalizationAway`: a
  Hasse–Schmidt derivation `D` extends to a localization exactly when `D 0` inverts the elements
  that are localized.
* `TauCeti.HasseSchmidtDerivation.eq_toHasseSchmidtDerivation_of_formallyUnramified`: Hasse–Schmidt
  derivations of a formally unramified `R`-algebra are constant.

## References

* P. Vojta, *Jets via Hasse–Schmidt derivations*, in *Diophantine geometry*, CRM Series 4,
  Ed. Norm., Pisa (2007), 335–361, Lemmas 3.3, 3.4 and 4.2 and Theorem 3.6.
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

section Extension

variable [CommSemiring R] [Algebra R A] [Algebra R A'] [IsScalarTower R A A'] [Algebra R B]

/-- **Uniqueness of extensions to a formally unramified extension** (Vojta, Lemma 3.4). If `A'` is
formally unramified over `A`, a Hasse–Schmidt derivation of `A'` is determined by its component of
index zero and its restriction to `A`. On points, a jet or arc of `Spec A'` is determined by its
base point and its image in `Spec A`.

This is not tagged with `@[ext]` because `A` cannot be inferred. -/
theorem ext_of_formallyUnramified [Algebra.FormallyUnramified A A']
    {E E' : HasseSchmidtDerivation R A' B n} (h₀ : E.zerothAlgHom = E'.zerothAlgHom)
    (h : E.compAlgHom (IsScalarTower.toAlgHom R A A') =
      E'.compAlgHom (IsScalarTower.toAlgHom R A A')) : E = E' := by
  -- The pairs `(E k a, E' k a)` are the values of a Hasse–Schmidt derivation `D` from `A'` to
  -- `B × B`. Those of `D 0` and those on `A` lie in the diagonal, hence all of them do.
  let D : HasseSchmidtDerivation R A' (B × B) n :=
    { toFun k := (E k).prod (E' k)
      zeroth_map_one' := by simp
      leibniz' k hk a b := by
        ext <;> simp [E.leibniz hk, E'.leibniz hk, Prod.fst_sum, Prod.snd_sum]
      eq_zero_of_lt' k hk := by
        ext <;> simp [E.apply_eq_zero_of_lt hk, E'.apply_eq_zero_of_lt hk] }
  let S : Subring (B × B) := (RingHom.fst B B).eqLocus (RingHom.snd B B)
  have hS (k : ℕ) (a : A') : D k a ∈ S ↔ E k a = E' k a := .rfl
  ext k a
  refine (hS k a).1 (D.apply_mem_of_formallyUnramified (A := A) S (fun a ↦ ?_) (fun k a ↦ ?_) k a)
  · exact (hS 0 a).2 (by simpa using congr($h₀ a))
  · exact (hS k _).2 (by simpa using congr($h k a))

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
        ext a; simp [π])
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

/-- **Unique extension of Hasse–Schmidt derivations to a formally étale extension** (Vojta,
Theorem 3.6). If `A'` is formally étale over `A`, a Hasse–Schmidt derivation `D` of `A` extends
uniquely to `A'` with component of index zero any given `R`-algebra map `g : A' → B` extending
`D 0`. On points, a jet or arc of `Spec A` lifts uniquely to `Spec A'` through any given lift of its
base point. -/
theorem existsUnique_compAlgHom_eq_of_formallyEtale [Algebra.FormallyEtale A A']
    (D : HasseSchmidtDerivation R A B n) (g : A' →ₐ[R] B)
    (hg : g.comp (IsScalarTower.toAlgHom R A A') = D.zerothAlgHom) :
    ∃! E : HasseSchmidtDerivation R A' B n,
      E.compAlgHom (IsScalarTower.toAlgHom R A A') = D ∧ E.zerothAlgHom = g := by
  obtain ⟨E, hE, hE₀⟩ := D.exists_compAlgHom_eq_of_formallySmooth g hg
  exact ⟨E, ⟨hE, hE₀⟩, fun E' ⟨hE', hE₀'⟩ ↦
    ext_of_formallyUnramified (A := A) (hE₀'.trans hE₀.symm) (hE'.trans hE.symm)⟩

/-- **Extension of Hasse–Schmidt derivations to a localization** (Vojta, Lemma 4.2). If `A'` is the
localization of `A` at `M`, a Hasse–Schmidt derivation `D` of `A` extends to `A'`, and then
uniquely, exactly when `D 0` sends `M` to units. -/
theorem existsUnique_compAlgHom_eq_iff_of_isLocalization (M : Submonoid A) [IsLocalization M A']
    (D : HasseSchmidtDerivation R A B n) :
    (∃! E : HasseSchmidtDerivation R A' B n,
      E.compAlgHom (IsScalarTower.toAlgHom R A A') = D) ↔ ∀ a ∈ M, IsUnit (D 0 a) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨E, rfl, -⟩ a ha
    simpa using (IsLocalization.map_units A' ⟨a, ha⟩).map E.zerothAlgHom
  have : Algebra.FormallyEtale A A' := .of_isLocalization M
  let g : A' →ₐ[R] B := IsLocalization.liftAlgHom (M := M) (f := D.zerothAlgHom)
    fun a ↦ by simpa using h a a.property
  have hg : g.comp (IsScalarTower.toAlgHom R A A') = D.zerothAlgHom := by
    ext a
    simp [g]
  obtain ⟨E, ⟨hE, -⟩, hE_unique⟩ := D.existsUnique_compAlgHom_eq_of_formallyEtale g hg
  refine ⟨E, hE, fun E' hE' ↦ hE_unique E' ⟨hE', ?_⟩⟩
  have hE₀' : E'.zerothAlgHom.comp (IsScalarTower.toAlgHom R A A') = D.zerothAlgHom := by
    ext a
    simp [← hE']
  exact IsLocalization.algHom_ext M (hE₀'.trans hg.symm)

/-- **Extension of Hasse–Schmidt derivations to `A_f`** (Vojta, Lemma 4.2). If `A'` is the
localization of `A` away from `f`, a Hasse–Schmidt derivation `D` of `A` extends to `A'`, and then
uniquely, exactly when `D 0 f` is a unit. On points, a jet or arc of `Spec A` lies in the basic open
`D(f)` exactly when its constant term inverts `f`. -/
theorem existsUnique_compAlgHom_eq_iff_of_isLocalizationAway (f : A) [IsLocalization.Away f A']
    (D : HasseSchmidtDerivation R A B n) :
    (∃! E : HasseSchmidtDerivation R A' B n,
      E.compAlgHom (IsScalarTower.toAlgHom R A A') = D) ↔ IsUnit (D 0 f) := by
  rw [existsUnique_compAlgHom_eq_iff_of_isLocalization (.powers f)]
  refine ⟨fun h ↦ h f (Submonoid.mem_powers f), fun h a ha ↦ ?_⟩
  obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 ha
  rw [← D.zerothAlgHom_apply] at h ⊢
  rw [map_pow]
  exact h.pow k

end Extension

/-- **Jets and arcs of a formally unramified algebra are constant** (Vojta, Lemma 3.3), on points:
every Hasse–Schmidt derivation `D` of a formally unramified `R`-algebra `A` is the constant one at
`D 0`. -/
theorem eq_toHasseSchmidtDerivation_of_formallyUnramified [CommRing R] [Algebra R A] [Algebra R B]
    [Algebra.FormallyUnramified R A] (D : HasseSchmidtDerivation R A B n) :
    D = D.zerothAlgHom.toHasseSchmidtDerivation n := by
  refine ext_of_formallyUnramified (A := R) (by simp) ?_
  ext k r
  by_cases hk : k = 0 <;> simp [hk]

end HasseSchmidtDerivation

end TauCeti
