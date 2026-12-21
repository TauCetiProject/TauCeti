/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.Uniqueness

/-!
# Functoriality of `A_max` and `B⁺_max`

Let `S`, `S'`, `S''` be perfect rings of characteristic `p`, with `ε : S`, `ε' : S'`, `ε'' : S''`,
and write `ξ = xi p ε`, `ξ' = xi p ε'`, `ξ'' = xi p ε''`. A ring homomorphism
`σ : W(S) →+* W(S')` with `σ(ξ) ∈ (p, ξ')` extends to `W(S)[ξ/p]`, `A_max` and `B⁺_max`
(`TauCeti.Perfectoid.AMaxPre.map`, `TauCeti.Perfectoid.AMax.map`,
`TauCeti.Perfectoid.BMaxPlus.map`). Such `σ` include the Witt vector Frobenius, which carries `ξ`
into `(p, ξ)` (`TauCeti.Perfectoid.frobenius_xi_mem_span`), and every `σ` with `ξ' ∣ σ(ξ)`, for
instance the action of a Galois automorphism on `A_inf`, which preserves `ker θ = (ξ)`.

This file proves that the extensions are functorial. The condition `σ(ξ) ∈ (p, ξ')` is closed
under composition, the extension of the identity is the identity, and the extension of `τ ∘ σ` is
the composite of the extensions of `σ` and `τ`. Since the Frobenius endomorphisms are the
extensions of the Witt vector Frobenius (`TauCeti.Perfectoid.AMax.frobenius_eq_map` and its
analogues), the composition laws also apply to composites with Frobenius.

## Main results

* `TauCeti.Perfectoid.comp_xi_mem_span`: if `σ(ξ) ∈ (p, ξ')` and `τ(ξ') ∈ (p, ξ'')`, then
  `(τ ∘ σ)(ξ) ∈ (p, ξ'')`.
* `TauCeti.Perfectoid.AMaxPre.map_id`, `TauCeti.Perfectoid.AMax.map_id`,
  `TauCeti.Perfectoid.BMaxPlus.map_id`: the extension of the identity is the identity.
* `TauCeti.Perfectoid.AMaxPre.map_comp`, `TauCeti.Perfectoid.AMax.map_comp`,
  `TauCeti.Perfectoid.BMaxPlus.map_comp`: the extension of `τ ∘ σ` is the composite of the
  extensions.

## Provenance

These are the functoriality laws behind the actions `New.Period.actAmax` and
`New.Period.actBPlus` of `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean`, stated here for ring maps of Witt vectors
and generalized from `O_C♭` to arbitrary perfect rings; the proofs there were not consulted.

## References

* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  148 (1998), §III.
* X. Caruso, *An introduction to `p`-adic period rings*, arXiv:1908.08424 (2019).
-/

public section

open _root_.WittVector

namespace TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  {S' : Type*} [CommRing S'] [CharP S' p] [PerfectRing S' p]
  {S'' : Type*} [CommRing S''] [CharP S'' p] [PerfectRing S'' p]
  {ε : S} {ε' : S'} {ε'' : S''}

/-- If `σ(ξ) ∈ (p, ξ')` and `τ(ξ') ∈ (p, ξ'')`, then `(τ ∘ σ)(ξ) ∈ (p, ξ'')`: the condition under
which `AMaxPre.map`, `AMax.map` and `BMaxPlus.map` are defined is closed under composition. -/
theorem comp_xi_mem_span {σ : WittVector p S →+* WittVector p S'}
    {τ : WittVector p S' →+* WittVector p S''}
    (hσ : σ (xi p ε) ∈ Ideal.span {(p : WittVector p S'), xi p ε'})
    (hτ : τ (xi p ε') ∈ Ideal.span {(p : WittVector p S''), xi p ε''}) :
    τ.comp σ (xi p ε) ∈ Ideal.span {(p : WittVector p S''), xi p ε''} := by
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hσ
  rw [RingHom.comp_apply, ← hab, map_add, map_mul, map_mul, map_natCast]
  exact add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
    (Ideal.mul_mem_left _ _ hτ)

namespace AMaxPre

variable (σ : WittVector p S →+* WittVector p S')
  (hσ : σ (xi p ε) ∈ Ideal.span {(p : WittVector p S'), xi p ε'})

/-- The extension `AMaxPre.map` of the identity of `W(S)` is the identity of `W(S)[ξ/p]`, for every
witness `h` of `ξ ∈ (p, ξ)`. -/
@[simp]
theorem map_id (h : RingHom.id (WittVector p S) (xi p ε) ∈
      Ideal.span {(p : WittVector p S), xi p ε}) :
    map (RingHom.id (WittVector p S)) h = RingHom.id (AMaxPre p ε) := by
  ext
  simp

/-- `AMaxPre.map` commutes with composition: the extension of `τ ∘ σ` is the extension of `τ`
after that of `σ`. By proof irrelevance this rewrites `map (τ.comp σ) h` for every witness `h`. -/
theorem map_comp (τ : WittVector p S' →+* WittVector p S'')
    (hτ : τ (xi p ε') ∈ Ideal.span {(p : WittVector p S''), xi p ε''}) :
    map (τ.comp σ) (comp_xi_mem_span hσ hτ) = (map τ hτ).comp (map σ hσ) := by
  ext
  simp [Localization.awayNatCastMap_comp]

end AMaxPre

namespace AMax

variable (σ : WittVector p S →+* WittVector p S')
  (hσ : σ (xi p ε) ∈ Ideal.span {(p : WittVector p S'), xi p ε'})

/-- The extension `AMax.map` of the identity of `W(S)` is the identity of `A_max`, for every
witness `h` of `ξ ∈ (p, ξ)`. -/
@[simp]
theorem map_id (h : RingHom.id (WittVector p S) (xi p ε) ∈
      Ideal.span {(p : WittVector p S), xi p ε}) :
    map (RingHom.id (WittVector p S)) h = RingHom.id (AMax p ε) :=
  ringHom_ext_of_isSMulRegular p ε (isSMulRegular_natCast p ε) fun a ↦ by simp

/-- `AMax.map` commutes with composition: the extension of `τ ∘ σ` is the extension of `τ` after
that of `σ`. By proof irrelevance this rewrites `map (τ.comp σ) h` for every witness `h`. -/
theorem map_comp (τ : WittVector p S' →+* WittVector p S'')
    (hτ : τ (xi p ε') ∈ Ideal.span {(p : WittVector p S''), xi p ε''}) :
    map (τ.comp σ) (comp_xi_mem_span hσ hτ) = (map τ hτ).comp (map σ hσ) :=
  ringHom_ext_of_isSMulRegular p ε (isSMulRegular_natCast p ε'') fun a ↦ by simp

end AMax

namespace BMaxPlus

variable (σ : WittVector p S →+* WittVector p S')
  (hσ : σ (xi p ε) ∈ Ideal.span {(p : WittVector p S'), xi p ε'})

/-- The extension `BMaxPlus.map` of the identity of `W(S)` is the identity of `B⁺_max`, for every
witness `h` of `ξ ∈ (p, ξ)`. -/
@[simp]
theorem map_id (h : RingHom.id (WittVector p S) (xi p ε) ∈
      Ideal.span {(p : WittVector p S), xi p ε}) :
    map (RingHom.id (WittVector p S)) h = RingHom.id (BMaxPlus p ε) := by
  rw [map_def, AMax.map_id, Localization.awayNatCastMap_id]

/-- `BMaxPlus.map` commutes with composition: the extension of `τ ∘ σ` is the extension of `τ`
after that of `σ`. By proof irrelevance this rewrites `map (τ.comp σ) h` for every witness `h`. -/
theorem map_comp (τ : WittVector p S' →+* WittVector p S'')
    (hτ : τ (xi p ε') ∈ Ideal.span {(p : WittVector p S''), xi p ε''}) :
    map (τ.comp σ) (comp_xi_mem_span hσ hτ) = (map τ hτ).comp (map σ hσ) := by
  rw [map_def, map_def, map_def, AMax.map_comp σ hσ τ hτ, Localization.awayNatCastMap_comp]

end BMaxPlus

end TauCeti.Perfectoid
