/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RingTheory.Kaehler.Basic

/-!
# Kähler differentials of quotients of the dual numbers

Let `k` be a commutative ring and let `ψ : k[ε]/(ε²) → S` be a surjective `k`-algebra map. Every
`s = ψ(a + bε)` has `d s = b • d(ψ ε)`, so `Ω[S⁄k]` is spanned by `d(ψ ε)`. Taking `ψ` to be the
identity, `Ω[k[ε]⁄k]` is spanned by `dε`, so its exterior powers of degree at least `2` vanish.

Now let `k` be a field in which `2 ≠ 0` and let `ψ : k[ε]/(ε²) → S` be a surjective `k`-algebra map.
The Kähler differentials `Ω[S⁄k]` are spanned by `d(ψ ε)`, and `2 ψ(ε) d(ψ ε) = d(ψ(ε²)) = 0`,
so `ψ ε` kills `Ω[S⁄k]`. In particular, when `ψ ε ≠ 0`, `Ω[S⁄k]` has no free quotient of nonzero
rank. Taking `ψ` to be the identity, this applies to `k[ε]/(ε²)` itself.

In characteristic `2` this fails: `a + bε ↦ b` is a derivation of `k[ε]/(ε²)`.

## Main results

* `TauCeti.DualNumber.span_D_map_eps_eq_top_of_surjective`: `Ω[S⁄k]` is spanned by `d(ψ ε)`.
* `AlgHom.subsingleton_exteriorPower_kaehlerDifferential_of_surjective_dualNumber` and
  `TauCeti.DualNumber.subsingleton_exteriorPower_kaehlerDifferential`: `⋀ⁿ Ω[S⁄k] = 0` for `n ≥ 2`
  on any quotient `S` of `k[ε]/(ε²)`.
* `TauCeti.DualNumber.map_eps_smul_kaehlerDifferential_eq_zero_of_surjective`: `ψ ε` kills
  `Ω[S⁄k]`.
* `TauCeti.DualNumber.not_surjective_kaehlerDifferential_to_pi_of_surjective`: if `ψ ε ≠ 0`, no
  `S`-linear map `Ω[S⁄k] → S^d` with `d ≠ 0` is surjective.
-/

public section

open KaehlerDifferential

namespace TauCeti.DualNumber

section CommRing

variable {k S : Type*} [CommRing k] [CommRing S] [Algebra k S]

/-- If `ψ : k[ε]/(ε²) → S` is a surjective `k`-algebra map, then every `d s` is a multiple of
`d(ψ ε)`. -/
theorem D_mem_span_D_map_eps_of_surjective (ψ : DualNumber k →ₐ[k] S)
    (hψ : Function.Surjective ψ) (s : S) :
    D k S s ∈ Submodule.span S {D k S (ψ DualNumber.eps)} := by
  obtain ⟨a, rfl⟩ := hψ s
  rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq a, DualNumber.inr_eq_smul_eps,
    ← TrivSqZeroExt.algebraMap_eq_inl]
  simpa using Submodule.smul_of_tower_mem _ a.snd (Submodule.mem_span_singleton_self _)

/-- If `ψ : k[ε]/(ε²) → S` is a surjective `k`-algebra map, then `Ω[S⁄k]` is spanned by
`d(ψ ε)`. -/
theorem span_D_map_eps_eq_top_of_surjective (ψ : DualNumber k →ₐ[k] S)
    (hψ : Function.Surjective ψ) :
    Submodule.span S {D k S (ψ DualNumber.eps)} = ⊤ :=
  eq_top_iff.mpr <| (span_range_derivation k S).ge.trans <|
    Submodule.span_le.mpr <| Set.range_subset_iff.mpr <| D_mem_span_D_map_eps_of_surjective ψ hψ

variable (k) in
/-- `Ω[k[ε]⁄k]` is spanned by `dε`. -/
theorem span_D_eps_eq_top :
    Submodule.span (DualNumber k) {D k (DualNumber k) DualNumber.eps} = ⊤ :=
  span_D_map_eps_eq_top_of_surjective (AlgHom.id k _) Function.surjective_id

/-- If `ψ : k[ε]/(ε²) → S` is a surjective `k`-algebra map, then the exterior powers
`⋀ⁿ Ω[S⁄k]` of degree `n ≥ 2` vanish, since `Ω[S⁄k]` is spanned by `d(ψ ε)`. -/
theorem _root_.AlgHom.subsingleton_exteriorPower_kaehlerDifferential_of_surjective_dualNumber
    (ψ : DualNumber k →ₐ[k] S) (hψ : Function.Surjective ψ) {n : ℕ} (hn : 2 ≤ n) :
    Subsingleton (⋀[S]^n Ω[S⁄k]) :=
  exteriorPower.subsingleton_of_span_eq_top_of_card_lt (fun _ : Unit ↦ D k S (ψ DualNumber.eps))
    (by simpa using span_D_map_eps_eq_top_of_surjective ψ hψ) n (by rw [Nat.card_unique]; exact hn)

variable (k) in
/-- The exterior powers `⋀ⁿ Ω[k[ε]⁄k]` of degree `n ≥ 2` vanish, since `Ω[k[ε]⁄k]` is spanned
by the single element `dε`. -/
theorem subsingleton_exteriorPower_kaehlerDifferential {n : ℕ} (hn : 2 ≤ n) :
    Subsingleton (⋀[DualNumber k]^n Ω[DualNumber k⁄k]) :=
  (AlgHom.id k _).subsingleton_exteriorPower_kaehlerDifferential_of_surjective_dualNumber
    Function.surjective_id hn

end CommRing

variable {k S : Type*} [Field k] [CommRing S] [Algebra k S]

/-- If `ψ : k[ε]/(ε²) → S` is a surjective `k`-algebra map and `2 ≠ 0` in `k`, then `ψ ε` kills
the Kähler differentials `Ω[S⁄k]`: they are spanned by `d(ψ ε)`, and `2 ψ(ε) d(ψ ε) = d(ψ ε²)`
vanishes. -/
theorem map_eps_smul_kaehlerDifferential_eq_zero_of_surjective (h2 : (2 : k) ≠ 0)
    (ψ : DualNumber k →ₐ[k] S) (hψ : Function.Surjective ψ) (ω : Ω[S⁄k]) :
    ψ DualNumber.eps • ω = 0 := by
  set e := ψ DualNumber.eps
  -- `e • d e = 0`: twice it is `d (e²) = 0`, and `2` is invertible.
  have hee : e • D k S e = 0 := by
    have h : (2 : k) • (e • D k S e) = 0 := by
      rw [two_smul, ← Derivation.leibniz, ← map_mul, DualNumber.eps_mul_eps, map_zero,
        Derivation.map_zero]
    simpa [h2] using h
  have hω : ω ∈ Submodule.span S {D k S e} :=
    span_D_map_eps_eq_top_of_surjective ψ hψ ▸ Submodule.mem_top
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hω
  rw [smul_comm, hee, smul_zero]

/-- If `ψ : k[ε]/(ε²) → S` is a surjective `k`-algebra map with `ψ ε ≠ 0` and `2 ≠ 0` in `k`, then
there is no surjective `S`-linear map `Ω[S⁄k] → S^d` with `d ≠ 0`. -/
theorem not_surjective_kaehlerDifferential_to_pi_of_surjective (h2 : (2 : k) ≠ 0)
    (ψ : DualNumber k →ₐ[k] S) (hψ : Function.Surjective ψ) (hε : ψ DualNumber.eps ≠ 0)
    {d : ℕ} (hd : d ≠ 0) (g : Ω[S⁄k] →ₗ[S] (Fin d → S)) : ¬ Function.Surjective g := by
  intro hg
  obtain ⟨ω, hω⟩ := hg fun _ ↦ 1
  have := congrFun (congrArg g
    (map_eps_smul_kaehlerDifferential_eq_zero_of_surjective h2 ψ hψ ω))
    ⟨0, Nat.pos_of_ne_zero hd⟩
  rw [map_smul, hω, map_zero] at this
  exact hε (by simpa using this)

end TauCeti.DualNumber
