/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Finiteness.Nakayama.Tangent

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Local equations for finitely many sections through a point

Let `S` be an `O`-algebra, `θ j : S →ₐ[O] O` a family of sections of `O → S`, and `o : S →ₐ[O] k`
a `k`-valued point. A section `θ j` passes through `o` when `(Algebra.ofId O k).comp (θ j) = o`.
Given an element `T` of `S`, the element `θ j T - T` vanishes along `θ j`. This file compares
functions vanishing along the sections with powers of an element `g` of a ring `B` receiving a map
`χ : S →+* B` that inverts the functions not vanishing at `o` (for instance the map to the local
ring at `o`, or to a further quotient of it).

## Main results

* `TauCeti.pow_card_dvd_of_sections`: if `O` is a domain, `S` is of finite type over `O`, all
  sections `θ j` pass through `o` and are pairwise distinct, `T` has nonzero derivative along
  every nonzero tangent vector at `o`, and `g` divides every `χ (θ j T - T)`, then `g ^ #s`
  divides `χ a` for every `a` vanishing along the sections `θ j`, `j ∈ s`.
* `TauCeti.exists_dvd_pow_card_of_sections`: if each `χ (θ j T - T)` with `θ j` through `o`
  divides `g`, then some function vanishing along all the sections has image dividing `g ^ N`,
  where `N` is the number of sections through `o`.

## Provenance

Ported from `leanprover-community/riemann-hypothesis`
(<https://github.com/leanprover-community/riemann-hypothesis>, Apache 2.0, descending from
<https://github.com/lsernau/grh-lean>), commit `bc0e48a9c6`,
`src/Lib/Shimura/CongruenceRelation/KernelReduction.lean`
(`New.Variety.pow_card_dvd_of_sections`, `New.Variety.exists_dvd_pow_card_of_sections`), restated
on Tau Ceti's `TauCeti.exists_mem_colon_and_apply_ne_zero_of_tangent_of_finiteType`.
-/

public section

open Finset

namespace TauCeti

/-- Let `O` be a domain, `S` a finite type `O`-algebra, `θ j` pairwise distinct sections
`S →ₐ[O] O` through a point `o : S →ₐ[O] k` with values in a domain, and `T ∈ S` with nonzero
derivative along every nonzero tangent vector at `o`. Let `χ : S →+* B` send the elements not
vanishing at `o` to units, and let `g` divide each `χ (θ j T - T)`. If `a` vanishes along the
`θ j`, `j ∈ s`, then `g ^ #s` divides `χ a`. -/
theorem pow_card_dvd_of_sections {O S k B J : Type*} [CommRing O] [IsDomain O] [CommRing S]
    [Algebra O S] [Algebra.FiniteType O S] [CommRing k] [IsDomain k] [Algebra O k]
    [CommSemiring B] {o : S →ₐ[O] k} {T : S}
    (hT : ∀ w : S →ₐ[O] DualNumber k, (∀ a : S, (w a).fst = o a) → (w T).snd = 0 →
      ∀ a : S, (w a).snd = 0)
    {θ : J → S →ₐ[O] O} (hθ : θ.Injective) (hθo : ∀ j : J, (Algebra.ofId O k).comp (θ j) = o)
    {χ : S →+* B} (hχ : ∀ a : S, o a ≠ 0 → IsUnit (χ a)) {g : B}
    (hg : ∀ j : J, g ∣ χ (algebraMap O S (θ j T) - T)) (s : Finset J) (a : S)
    (ha : ∀ j ∈ s, θ j a = 0) :
    g ^ #s ∣ χ a := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => simp
  | insert j s hj ih =>
    -- By Nakayama in tangent form, `ϖ` generates `ker (θ j)` near `o`: some `ρ` with `o ρ ≠ 0`
    -- multiplies `ker (θ j)` into `(ϖ)`.
    set ϖ : S := algebraMap O S (θ j T) - T with hϖ
    obtain ⟨ρ, hρ, hρo⟩ : ∃ ρ ∈ (Ideal.span {ϖ}).colon (RingHom.ker (θ j : S →+* O)), o ρ ≠ 0 := by
      refine exists_mem_colon_and_apply_ne_zero_of_tangent_of_finiteType (hθo j)
        (RingHom.ker_isPrime (o : S →+* k)) ?_ fun w hw h_ker ↦ hT w hw ?_
      · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
        simp [hϖ]
      · have hw_zero : w ϖ = 0 := h_ker (Ideal.mem_span_singleton_self ϖ)
        rw [hϖ, map_sub, AlgHom.commutes, sub_eq_zero] at hw_zero
        simp [← hw_zero, TrivSqZeroExt.algebraMap_eq_inl']
    replace hρ : ∀ c : S, θ j c = 0 → ϖ ∣ ρ * c := fun c hc ↦
      Ideal.mem_span_singleton.mp (Submodule.mem_colon.mp hρ c (RingHom.mem_ker.mpr hc))
    obtain ⟨b, hb⟩ : ϖ ∣ ρ * a := hρ a (ha j (mem_insert_self j s))
    have hθo' (i : J) (c : S) : algebraMap O k (θ i c) = o c := by
      rw [← hθo i, AlgHom.comp_apply, Algebra.ofId_apply]
    -- The other sections do not kill `ϖ`: otherwise they would kill `ker (θ j)` and equal `θ j`.
    have hρ_ne (i : J) : θ i ρ ≠ 0 := fun h_zero ↦ hρo (by rw [← hθo' i, h_zero, map_zero])
    have hϖ_ne (i : J) (hi : i ∈ s) : θ i ϖ ≠ 0 := by
      intro hϖ_zero
      suffices h_eq : θ j = θ i from hj (by rwa [hθ h_eq])
      ext c
      have h_dvd : θ i ϖ ∣ θ i (ρ * (algebraMap O S (θ j c) - c)) :=
        map_dvd (θ i) (hρ _ (by simp))
      simpa [hϖ_zero, hρ_ne, sub_eq_zero] using h_dvd
    have hb_zero (i : J) (hi : i ∈ s) : θ i b = 0 := by
      simpa [ha i (mem_insert_of_mem hi), hϖ_ne i hi] using congrArg (θ i) hb
    -- `χ ρ` is a unit, and `χ (ρ a) = χ ϖ * χ b` with `g ∣ χ ϖ` and `g ^ #s ∣ χ b`.
    have h_ρa : χ ρ * χ a = χ ϖ * χ b := by rw [← map_mul, hb, map_mul]
    rw [card_insert_of_notMem hj, pow_succ', ← (hχ ρ hρo).dvd_mul_left, h_ρa]
    exact mul_dvd_mul (hg j) (ih b hb_zero)

/-- Let `θ j` be finitely many sections `S →ₐ[O] O` of an `O`-algebra `S`, `o : S →ₐ[O] k` a point
and `T ∈ S`. Let `χ : S →+* B` send the elements not vanishing at `o` to units, and let
`χ (θ j T - T)` divide `g` for each `θ j` through `o`. Then some `F ∈ S` vanishes along every
`θ j`, and `χ F` divides `g ^ N`, where `N` is the number of sections through `o`. -/
theorem exists_dvd_pow_card_of_sections {O S k B J : Type*} [CommRing O] [CommRing S]
    [Algebra O S] [CommRing k] [Algebra O k] [CommSemiring B] [Finite J] {o : S →ₐ[O] k}
    {T : S} (θ : J → S →ₐ[O] O) {χ : S →+* B} (hχ : ∀ a : S, o a ≠ 0 → IsUnit (χ a)) {g : B}
    (hg : ∀ j : J, (Algebra.ofId O k).comp (θ j) = o → χ (algebraMap O S (θ j T) - T) ∣ g) :
    ∃ F : S, (∀ j : J, θ j F = 0) ∧
      χ F ∣ g ^ Nat.card {j : J // (Algebra.ofId O k).comp (θ j) = o} := by
  classical
  have := Fintype.ofFinite J
  -- `F` is a product of factors `f j` vanishing along `θ j`, whose image divides `g`, or `1` if
  -- `θ j` misses `o`.
  have h_factor (j : J) : ∃ f : S, θ j f = 0 ∧
      χ f ∣ if (Algebra.ofId O k).comp (θ j) = o then g else 1 := by
    split_ifs with hj
    · exact ⟨algebraMap O S (θ j T) - T, by simp, hg j hj⟩
    · obtain ⟨a, ha⟩ : ∃ a : S, algebraMap O k (θ j a) ≠ o a := by
        by_contra! h
        exact hj (AlgHom.ext fun a ↦ by rw [AlgHom.comp_apply, Algebra.ofId_apply, h a])
      refine ⟨algebraMap O S (θ j a) - a, by simp, (hχ _ ?_).dvd⟩
      rwa [map_sub, AlgHom.commutes, sub_ne_zero]
  choose f hf_zero hf_dvd using h_factor
  refine ⟨∏ j, f j, fun j ↦ ?_, ?_⟩
  · exact (map_prod (θ j) f univ).trans (prod_eq_zero (mem_univ j) (hf_zero j))
  · calc χ (∏ j, f j) = ∏ j, χ (f j) := map_prod χ f univ
      _ ∣ ∏ j, if (Algebra.ofId O k).comp (θ j) = o then g else 1 :=
        univ.prod_dvd_prod_of_dvd _ _ fun j _ ↦ hf_dvd j
      _ = _ := by simp [prod_ite, Fintype.card_subtype, Nat.card_eq_fintype_card]

end TauCeti
