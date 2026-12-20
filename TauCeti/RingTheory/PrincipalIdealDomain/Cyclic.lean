/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.Isomorphisms
import TauCeti.RingTheory.Ideal.Quotient.Defs

/-!
# Cyclic presentations in short exact sequences over a principal ideal domain

Over a ring with right cancellation by nonzero elements and principal left ideals,
a short exact sequence whose middle term is a cyclic quotient by a nonzero generator
induces a factorization of that generator. The factors present the two outer modules.
-/

public section

/-- A short exact sequence of left `D`-modules whose middle term is presented by a nonzero
operator `P` induces a factorization `P = R * Q` presenting the submodule by `R` and the
quotient by `Q`. -/
theorem IsPrincipalIdealRing.exists_factor_presentations_of_exact
    {D : Type*} [Ring D] [IsRightCancelMulZero D] [IsPrincipalIdealRing D]
    {M' M M'' : Type*} [AddCommGroup M'] [Module D M']
    [AddCommGroup M] [Module D M] [AddCommGroup M''] [Module D M'']
    {i : M' →ₗ[D] M} {p : M →ₗ[D] M''}
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : LinearMap.range i = LinearMap.ker p)
    {P : D} (hP : P ≠ 0) (e : (D ⧸ Ideal.span {P}) ≃ₗ[D] M) :
    ∃ R Q : D, R ≠ 0 ∧ Q ≠ 0 ∧ P = R * Q ∧
      Nonempty ((D ⧸ Ideal.span {R}) ≃ₗ[D] M') ∧
      Nonempty ((D ⧸ Ideal.span {Q}) ≃ₗ[D] M'') := by
  let m : M := e (Submodule.Quotient.mk 1)
  have hm_smul (d : D) : d • m = e (Submodule.Quotient.mk d) :=
    (TauCeti.map_quotient_mk_eq_smul_map_mk_one e d).symm
  have hm_surj (x : M) : ∃ d : D, d • m = x := by
    obtain ⟨d, hd⟩ := Submodule.Quotient.mk_surjective _ (e.symm x)
    exact ⟨d, by rw [hm_smul, hd, LinearEquiv.apply_symm_apply]⟩
  have hm_zero (d : D) : d • m = 0 ↔ d ∈ Ideal.span {P} := by
    rw [hm_smul, ← map_zero e, e.injective.eq_iff, Submodule.Quotient.mk_eq_zero]
  let f'' : D →ₗ[D] M'' := LinearMap.toSpanSingleton D M'' (p m)
  have hsurj'' : Function.Surjective f'' := fun z ↦ by
    obtain ⟨x, rfl⟩ := hp z; obtain ⟨d, rfl⟩ := hm_surj x; exact ⟨d, by simp [f'']⟩
  obtain ⟨Q, hQspan⟩ := (IsPrincipalIdealRing.principal (LinearMap.ker f'')).principal
  have hker'' : LinearMap.ker f'' = Ideal.span {Q} := hQspan.trans Ideal.submodule_span_eq
  have hPm : P • m = 0 := (hm_zero P).mpr (Ideal.subset_span (Set.mem_singleton P))
  obtain ⟨R, hRQ⟩ := Ideal.mem_span_singleton'.mp (show P ∈ Ideal.span {Q} by
    rw [← hker'', LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, ← map_smul, hPm, map_zero])
  have hR0 : R ≠ 0 := by rintro rfl; simp [eq_comm, hP] at hRQ
  have hQ0 : Q ≠ 0 := by rintro rfl; simp [eq_comm, hP] at hRQ
  have hmem : Q • m ∈ LinearMap.range i := by
    rw [hex, LinearMap.mem_ker, map_smul]
    rw [← LinearMap.toSpanSingleton_apply, ← LinearMap.mem_ker, hker'']
    exact Ideal.mem_span_singleton_self Q
  obtain ⟨m', hm'⟩ := LinearMap.mem_range.mp hmem
  let f' : D →ₗ[D] M' := LinearMap.toSpanSingleton D M' m'
  have hsurj' : Function.Surjective f' := fun y ↦ by
    obtain ⟨d, hd⟩ := hm_surj (i y)
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (show d ∈ Ideal.span {Q} by
      rw [← hker'', LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, ← map_smul, hd]
      rw [← LinearMap.mem_ker, ← hex]
      exact LinearMap.mem_range_self i y)
    exact ⟨s, hi (by rw [LinearMap.toSpanSingleton_apply, map_smul, hm', smul_smul, hs, hd])⟩
  have hker' : LinearMap.ker f' = Ideal.span {R} := by
    ext s
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, ← hi.eq_iff, map_zero, map_smul,
      hm', smul_smul, hm_zero, Ideal.mem_span_singleton', Ideal.mem_span_singleton', ← hRQ]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, mul_right_cancel₀ hQ0 (by rwa [mul_assoc])⟩,
      fun ⟨t, ht⟩ ↦ ⟨t, by rw [← ht, mul_assoc]⟩⟩
  exact ⟨R, Q, hR0, hQ0, hRQ.symm,
    ⟨(Submodule.quotEquivOfEq _ _ hker'.symm).trans (f'.quotKerEquivOfSurjective hsurj')⟩,
    ⟨(Submodule.quotEquivOfEq _ _ hker''.symm).trans (f''.quotKerEquivOfSurjective hsurj'')⟩⟩
