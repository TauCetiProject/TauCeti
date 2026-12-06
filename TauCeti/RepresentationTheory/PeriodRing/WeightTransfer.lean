/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LinearMap.WeightTransfer
public import TauCeti.RepresentationTheory.PeriodRing.Admissible

/-!
# Transferring character weights through period maps

Specializes `LinearMap.apply_eq_smul_of_injective_intertwine` and
`LinearMap.existsUnique_apply_eq_smul_of_bijective_intertwine` to Fontaine's diagonal action
`Representation.periodAction K g` on `K ⊗[F] V`:

* `Representation.periodAction_eq_smul_of_injective`: if an injective `K`-linear period map
  `J : K ⊗[F] V →ₗ[K] T` and a `k`-linear comparison map `B : H →ₗ[k] T` intertwine
  `ρ.periodAction K g` and `τH` via `τ` at `v` and `ξ` with `J v = B ξ`, then `τH ξ = c • ξ`
  implies `ρ.periodAction K g v = algebraMap k K c • v`.
* `Representation.existsUnique_periodAction_eq_smul`: when `J` is bijective and intertwines
  `ρ.periodAction K g` with `τ g`, any `ξ : H` satisfying `B (τH g ξ) = τ g (B ξ)` and
  `τH g ξ = c g • ξ` lifts uniquely to `v : K ⊗[F] V` with `J v = B ξ` and
  `ρ.periodAction K g v = algebraMap k K (c g) • v`.

## References

* P. Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Forum Math. Pi 1 (2013),
  Corollary 1.8.
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicComparison/HodgeTate/PeriodMap.lean` (`New.Variety.exists_hasHodgeTateWeight`).
-/

public section

open scoped TensorProduct

namespace Representation

section WeightTransfer

variable {F G K k V T H : Type*}
  [CommSemiring F] [Monoid G] [CommSemiring K] [Algebra F K]
  [MulSemiringAction G K] [SMulCommClass G F K]
  [CommSemiring k] [Algebra k K]
  [AddCommMonoid V] [Module F V]
  [AddCommMonoid T] [Module K T] [Module k T] [IsScalarTower k K T]
  [AddCommMonoid H] [Module k H]

/-- If an injective `K`-linear period map `J : K ⊗[F] V →ₗ[K] T` satisfies
`J (ρ.periodAction K g v) = τ (J v)`, a `k`-linear map `B : H →ₗ[k] T` satisfies
`B (τH ξ) = τ (B ξ)`, `J v = B ξ`, and `τH ξ = c • ξ`, then
`ρ.periodAction K g v = algebraMap k K c • v`. -/
theorem periodAction_eq_smul_of_injective (ρ : Representation F G V)
    (J : K ⊗[F] V →ₗ[K] T) (hJ_inj : Function.Injective J)
    (B : H →ₗ[k] T) (g : G) (τ : T → T) (τH : H → H) (c : k) (v : K ⊗[F] V) (ξ : H)
    (hJ_eq : J (ρ.periodAction K g v) = τ (J v))
    (hB_eq : B (τH ξ) = τ (B ξ))
    (hv : J v = B ξ) (hξ : τH ξ = c • ξ) :
    ρ.periodAction K g v = algebraMap k K c • v :=
  J.apply_eq_smul_of_injective_intertwine hJ_inj B (ρ.periodAction K g) τ τH c v ξ
    hJ_eq hB_eq hv hξ

/-- For a bijective `K`-linear period map `J : K ⊗[F] V →ₗ[K] T` intertwining `ρ.periodAction K g`
with `τ g`, any `ξ : H` satisfying `B (τH g ξ) = τ g (B ξ)` and `τH g ξ = c g • ξ` lifts uniquely
to `v : K ⊗[F] V` with `J v = B ξ` and `ρ.periodAction K g v = algebraMap k K (c g) • v`. -/
theorem existsUnique_periodAction_eq_smul (ρ : Representation F G V)
    (J : K ⊗[F] V →ₗ[K] T) (hJ_bij : Function.Bijective J)
    (B : H →ₗ[k] T) (τ : G → T → T) (τH : G → H → H) (c : G → k) (ξ : H)
    (hJ_eq : ∀ (g : G) (t : K ⊗[F] V), J (ρ.periodAction K g t) = τ g (J t))
    (hB_eq : ∀ g : G, B (τH g ξ) = τ g (B ξ))
    (hξ : ∀ g : G, τH g ξ = c g • ξ) :
    ∃! v : K ⊗[F] V, J v = B ξ ∧ ∀ g : G, ρ.periodAction K g v = algebraMap k K (c g) • v :=
  J.existsUnique_apply_eq_smul_of_bijective_intertwine hJ_bij B (fun g ↦ ρ.periodAction K g)
    τ τH c ξ hJ_eq hB_eq hξ

end WeightTransfer

end Representation
