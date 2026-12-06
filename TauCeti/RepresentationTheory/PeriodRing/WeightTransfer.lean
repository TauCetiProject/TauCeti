/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.Admissible

/-!
# Transferring character weights and natural semilinear evaluations through period maps

Let `ρ : Representation F G V` be a representation over `F`, `K` a commutative `F`-algebra with a
`G`-action (`MulSemiringAction G K`, `SMulCommClass G F K`), and `J : K ⊗[F] V →ₗ[K] T` a
`K`-linear period map intertwining Fontaine's diagonal action `ρ.periodAction K g` with an operator
`τ g` on `T`.

If `T` receives a `k`-linear comparison map `B : H →ₗ[k] T` compatible with a twist `τH g` on `H`
and an injective `k`-linear restriction `r : H →ₗ[k] P` detects `τH g ξ = c g • ξ` for a class
`ξ ∈ H`, then any preimage `v ∈ K ⊗[F] V` with `J v = B ξ` satisfies
`ρ.periodAction K g v = algebraMap k K (c g) • v`
(`Representation.periodAction_eq_smul_of_injective`,
`Representation.existsUnique_periodAction_eq_smul`).

When a second target carries a `K`-linear period map `J_W : K ⊗[F] V_W →ₗ[K] T_W`, a `k`-linear
equivalence `B_W : H_W ≃ₗ[k] T_W`, a `k`-linear restriction `r_W : H_W →ₗ[k] P_W`, and a ring
homomorphism `ε : R₀ →+* k` compatible with `K`, the composite `Θ = r_W ∘ B_W⁻¹ ∘ J_W` is
`ε`-semilinear and naturally sends pullbacks `(1 ⊗ u_V)(v)` to `u_P (r_Y ξ)`
(`Representation.exists_periodAction_weight_and_semilinear_eval`).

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

variable {F G K k V T H P : Type*}
  [CommSemiring F] [Monoid G] [CommSemiring K] [Algebra F K]
  [MulSemiringAction G K] [SMulCommClass G F K]
  [CommSemiring k] [Algebra k K]
  [AddCommMonoid V] [Module F V]
  [AddCommMonoid T] [Module K T] [Module k T] [IsScalarTower k K T]
  [AddCommMonoid H] [Module k H]
  [AddCommMonoid P] [Module k P]

/-- If an injective `K`-linear period map `J : K ⊗[F] V →ₗ[K] T` intertwines `ρ.periodAction K g`
with `τ`, `B : H →ₗ[k] T` intertwines `τH` with `τ`, and an injective `k`-linear map `r : H →ₗ[k] P`
detects `τH ξ = c • ξ`, then any `v` with `J v = B ξ` satisfies
`ρ.periodAction K g v = algebraMap k K c • v`. -/
theorem periodAction_eq_smul_of_injective (ρ : Representation F G V)
    (J : K ⊗[F] V →ₗ[K] T) (hJ_inj : Function.Injective J)
    (B : H →ₗ[k] T) (r : H →ₗ[k] P) (hr_inj : Function.Injective r)
    (g : G) (τ : T → T) (τH : H → H) (c : k) (v : K ⊗[F] V) (ξ : H)
    (hJ_eq : ∀ t : K ⊗[F] V, J (ρ.periodAction K g t) = τ (J t))
    (hB_eq : ∀ y : H, B (τH y) = τ (B y))
    (hv : J v = B ξ) (hξ : r (τH ξ) = r (c • ξ)) :
    ρ.periodAction K g v = algebraMap k K c • v := by
  have hτH : τH ξ = c • ξ := hr_inj hξ
  apply hJ_inj
  rw [hJ_eq v, hv, ← hB_eq ξ, hτH, B.map_smul, ← hv, ← algebraMap_smul K c (J v), J.map_smul]

/-- For a bijective `K`-linear period map `J : K ⊗[F] V →ₗ[K] T`, a class `ξ : H` whose twist is
detected to act by `c g` under an injective restriction `r : H →ₗ[k] P` lifts uniquely to a vector
`v : K ⊗[F] V` with `J v = B ξ` and `ρ.periodAction K g v = algebraMap k K (c g) • v`. -/
theorem existsUnique_periodAction_eq_smul (ρ : Representation F G V)
    (J : K ⊗[F] V →ₗ[K] T) (hJ_bij : Function.Bijective J)
    (B : H →ₗ[k] T) (r : H →ₗ[k] P) (hr_inj : Function.Injective r)
    (τ : G → T → T) (τH : G → H → H) (c : G → k) (ξ : H)
    (hJ_eq : ∀ (g : G) (t : K ⊗[F] V), J (ρ.periodAction K g t) = τ g (J t))
    (hB_eq : ∀ (g : G) (y : H), B (τH g y) = τ g (B y))
    (hξ : ∀ g : G, r (τH g ξ) = r (c g • ξ)) :
    ∃! v : K ⊗[F] V, J v = B ξ ∧ ∀ g : G, ρ.periodAction K g v = algebraMap k K (c g) • v := by
  obtain ⟨v, hv⟩ := hJ_bij.surjective (B ξ)
  refine ⟨v, ⟨hv, fun g ↦ ρ.periodAction_eq_smul_of_injective J hJ_bij.injective B r hr_inj g
    (τ g) (τH g) (c g) v ξ (hJ_eq g) (hB_eq g) hv (hξ g)⟩, ?_⟩
  rintro w ⟨hw, -⟩
  exact hJ_bij.injective (hw.trans hv.symm)

/-- Combined weight transfer and natural semilinear evaluation: given a bijective period map `J_Y`
and a second target `(J_W, B_W, r_W)` with a compatible ring homomorphism `ε : R₀ →+* k`, a class
`y_P = r_Y ξ` with weight `c` lifts to a vector `v : K ⊗[F] V` of weight `c` under `ρ.periodAction`
together with an `ε`-semilinear map `Θ : K ⊗[F] V_W →ₛₗ[ε] P_W` sending every compatible pullback
`(1 ⊗ u_V)(v)` to `u_P y_P`. -/
theorem exists_periodAction_weight_and_semilinear_eval
    {R₀ V_W T_W H_W P_W : Type*}
    [CommSemiring R₀] [Algebra R₀ K]
    [AddCommMonoid V_W] [Module F V_W]
    [AddCommMonoid T_W] [Module K T_W] [Module k T_W] [IsScalarTower k K T_W]
    [AddCommMonoid H_W] [Module k H_W]
    [AddCommMonoid P_W] [Module k P_W]
    (ρ : Representation F G V)
    (J_Y : K ⊗[F] V →ₗ[K] T) (hJ_bij : Function.Bijective J_Y)
    (B_Y : H →ₗ[k] T) (r_Y : H →ₗ[k] P) (hr_inj : Function.Injective r_Y)
    (J_W : K ⊗[F] V_W →ₗ[K] T_W) (B_W : H_W ≃ₗ[k] T_W) (r_W : H_W →ₗ[k] P_W)
    (ε : R₀ →+* k) (hε : ∀ z : R₀, algebraMap k K (ε z) = algebraMap R₀ K z)
    (τ : G → T → T) (τH : G → H → H) (c : G → k) (ξ : H) (y_P : P)
    (hJ_eq : ∀ (g : G) (t : K ⊗[F] V), J_Y (ρ.periodAction K g t) = τ g (J_Y t))
    (hB_eq : ∀ (g : G) (y : H), B_Y (τH g y) = τ g (B_Y y))
    (hy : r_Y ξ = y_P) (hξ : ∀ g : G, r_Y (τH g ξ) = r_Y (c g • ξ)) :
    ∃ (v : K ⊗[F] V) (Θ : K ⊗[F] V_W →ₛₗ[ε] P_W),
      (∀ g : G, ρ.periodAction K g v = algebraMap k K (c g) • v) ∧
      ∀ (u_V : V →ₗ[F] V_W) (u_T : T → T_W) (u_H : H → H_W) (u_P : P → P_W),
        (∀ t : K ⊗[F] V, J_W (u_V.baseChange K t) = u_T (J_Y t)) →
        (∀ y : H, B_W (u_H y) = u_T (B_Y y)) →
        (∀ y : H, r_W (u_H y) = u_P (r_Y y)) →
        u_P y_P = Θ (u_V.baseChange K v) := by
  obtain ⟨v, ⟨hv, hweight⟩, -⟩ :=
    ρ.existsUnique_periodAction_eq_smul J_Y hJ_bij B_Y r_Y hr_inj τ τH c ξ hJ_eq hB_eq hξ
  let Θ : K ⊗[F] V_W →ₛₗ[ε] P_W :=
    { toFun := fun w ↦ r_W (B_W.symm (J_W w))
      map_add' := fun x y ↦ by rw [J_W.map_add, B_W.symm.map_add, r_W.map_add]
      map_smul' := fun z w ↦ by
        rw [← algebraMap_smul K z w, J_W.map_smul, ← hε z, algebraMap_smul,
          B_W.symm.map_smul, r_W.map_smul] }
  refine ⟨v, Θ, hweight, fun u_V u_T u_H u_P huJ huB hur ↦ ?_⟩
  have hΘ : Θ (u_V.baseChange K v) = r_W (B_W.symm (J_W (u_V.baseChange K v))) := rfl
  rw [hΘ, huJ v, hv, ← huB ξ, B_W.symm_apply_apply, hur ξ, hy]

end WeightTransfer

end Representation
