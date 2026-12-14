/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DiscreteValuationRing.Herbrand.IntegralClosure
public import TauCeti.RingTheory.LocalRing.Herbrand.TransitionFunction
import TauCeti.RingTheory.IntegralClosure.Action.Basic

/-!
# The transition function `ψ_{L/K}` does not depend on the Galois level

Let `L/K` be a finite separable extension of fields complete for a discrete valuation, with a
separable residue extension, and let `M/K` be a finite Galois extension containing `L`. Serre's
**transition function** of `L/K` is

`ψ_{L/K} = φ_{M/L} ∘ ψ_{M/K}`,

with inverse `φ_{L/K} = φ_{M/K} ∘ ψ_{M/L}`. In group-theoretic form, for `G = Gal(M/K)` acting
on the integer ring `B` of `M` and its subgroup `H = Gal(M/L)`, these are `φ_H ∘ ψ_G` and
`φ_G ∘ ψ_H` (`TauCeti.IsLocalRing.herbrandFun`, `TauCeti.IsLocalRing.inverseHerbrandFun`). They
reindex the upper filtration along `H ∩ G^u = H^{ψ_{L/K}(u)}`
(`TauCeti.IsLocalRing.subgroupOf_upperRamificationGroup`), and they are only well defined
invariants of `L/K` because they do not depend on the choice of `M`. This file proves that
independence, and that for `L/K` Galois the transition function is the inverse Herbrand function
of `Gal(L/K)`.

In group-theoretic form, passing from `M` to a smaller Galois level `M^N ⊇ L` replaces `G` by
`G ⧸ N` acting on the fixed ring `B^N` and `H` by its image `H N / N`, for a normal subgroup
`N ≤ H`. By Herbrand's theorem `(G/N)^t = G^t N / N`, so the integrands `[G : G^t H] / [G : G_0 H]`
of the integral formula `TauCeti.IsLocalRing.herbrandFun_inverseHerbrandFun_eq_integral` at the two
levels coincide. In field form, the same statement follows from tower transitivity of the Herbrand
functions (`TauCeti.IsLocalRing.herbrandFun_integralClosure_tower`,
`TauCeti.IsLocalRing.inverseHerbrandFun_integralClosure_tower`) for a tower `K ⊆ F ⊆ E ⊆ L` with
`L/K` finite Galois and `E/K` normal: `F` plays the role of the non-Galois extension and `E` and `L`
the two Galois levels.

Neither completeness nor finiteness of the residue field is assumed: the base is a local ring `A`
and the integer rings are discrete valuation rings with separable residue extension over `A`.

## Main results

* `TauCeti.IsLocalRing.herbrandFun_map_mk'_inverseHerbrandFun_quotient`,
  `TauCeti.IsLocalRing.herbrandFun_quotient_inverseHerbrandFun_map_mk'`: for `N` normal and
  `N ≤ H`, `φ_{HN/N} ∘ ψ_{G/N} = φ_H ∘ ψ_G` and `φ_{G/N} ∘ ψ_{HN/N} = φ_G ∘ ψ_H`.
* `TauCeti.IsLocalRing.herbrandFun_inverseHerbrandFun_eq_inverseHerbrandFun_quotient`: for `N`
  normal, `φ_N ∘ ψ_G = ψ_{G/N}`.
* `TauCeti.IsLocalRing.herbrandFun_inverseHerbrandFun_integralClosure_tower`,
  `TauCeti.IsLocalRing.herbrandFun_inverseHerbrandFun_integralClosure_tower'`: in a tower
  `K ⊆ F ⊆ E ⊆ L`, `φ_{L/F} ∘ ψ_{L/K} = φ_{E/F} ∘ ψ_{E/K}` and
  `φ_{L/K} ∘ ψ_{L/F} = φ_{E/K} ∘ ψ_{E/F}`.
* `TauCeti.IsLocalRing.herbrandFun_inverseHerbrandFun_integralClosure_eq_inverseHerbrandFun`: for
  `E/K` normal, `φ_{L/E} ∘ ψ_{L/K} = ψ_{E/K}`.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter IV, §1, Proposition 2, and §3,
  Propositions 14 and 15.
* J.-P. Serre, *Sur les corps locaux à corps résiduel algébriquement clos*, Bull. Soc. Math.
  France 89 (1961), n° 3.1, Proposition 4 and the remark after it.
-/

public section
noncomputable section
open IsLocalRing
namespace TauCeti.IsLocalRing

/-! ### Independence of the Galois level for a group action on a DVR -/

section Group

variable {A B : Type*} [CommRing A] [IsLocalRing A]
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B]
  [IsLocalHom (algebraMap A B)] [Algebra.IsSeparable (ResidueField A) (ResidueField B)]
  {G : Type*} [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
  [FaithfulSMul G B]
  (N : Subgroup G) [N.Normal]

variable (A) in
/-- **The transition function does not depend on the Galois level.** For a normal subgroup `N`
of `G` contained in the subgroup `H`, the transition function of `H N / N ≤ G ⧸ N`, acting on the
fixed ring `B^N`, is that of `H ≤ G` acting on `B`: `φ_{HN/N} ∘ ψ_{G/N} = φ_H ∘ ψ_G`. For
`G = Gal(M/K)`, `H = Gal(M/L)` and `N = Gal(M/M')` with `L ⊆ M' ⊆ M` and `M'/K` Galois, this says
that `ψ_{L/K} = φ_{M/L} ∘ ψ_{M/K}` can be computed at `M'` as well as at `M`. -/
theorem herbrandFun_map_mk'_inverseHerbrandFun_quotient {H : Subgroup G} (hNH : N ≤ H) (u : ℝ) :
    herbrandFun (H.map (QuotientGroup.mk' N)) (FixedPoints.subalgebra A B N)
        (inverseHerbrandFun (G ⧸ N) (FixedPoints.subalgebra A B N) u) =
      herbrandFun H B (inverseHerbrandFun G B u) := by
  rw [herbrandFun_inverseHerbrandFun_eq_integral, herbrandFun_inverseHerbrandFun_eq_integral]
  -- The integrands agree: `(G/N)^t = G^t N / N` and `(G/N)_0 = G_0 N / N` by Herbrand's theorem.
  have h₀ : ramificationGroup (G ⧸ N) (FixedPoints.subalgebra A B N) 0 =
      (ramificationGroup G B 0).map (QuotientGroup.mk' N) := by
    have h := map_mk'_upperRamificationGroup (B := B) A N 0
    rwa [upperRamificationGroup_of_le_zero _ _ le_rfl, upperRamificationGroup_of_le_zero _ _ le_rfl,
      ← Int.cast_zero, ramificationGroupReal_intCast, ramificationGroupReal_intCast, eq_comm] at h
  -- Passing to `G ⧸ N` keeps the index `[G : X H]`, since `N ≤ H`.
  have hidx (X : Subgroup G) :
      (X.map (QuotientGroup.mk' N) ⊔ H.map (QuotientGroup.mk' N)).index = (X ⊔ H).index := by
    rw [← Subgroup.map_sup]
    exact Subgroup.index_map_eq _ (QuotientGroup.mk'_surjective N)
      (by rw [QuotientGroup.ker_mk']; exact hNH.trans le_sup_right)
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [← map_mk'_upperRamificationGroup (B := B) A N t, h₀, hidx]

variable (A) in
/-- **The inverse transition function does not depend on the Galois level.** For a normal
subgroup `N` of `G` contained in the subgroup `H`, `φ_{G/N} ∘ ψ_{HN/N} = φ_G ∘ ψ_H`: the function
`φ_{L/K} = φ_{M/K} ∘ ψ_{M/L}` can be computed at any Galois level `M' ⊇ L`. -/
theorem herbrandFun_quotient_inverseHerbrandFun_map_mk' {H : Subgroup G} (hNH : N ≤ H) (v : ℝ) :
    herbrandFun (G ⧸ N) (FixedPoints.subalgebra A B N)
        (inverseHerbrandFun (H.map (QuotientGroup.mk' N)) (FixedPoints.subalgebra A B N) v) =
      herbrandFun G B (inverseHerbrandFun H B v) := by
  have h := herbrandFun_map_mk'_inverseHerbrandFun_quotient (B := B) A N hNH
    (herbrandFun G B (inverseHerbrandFun H B v))
  rw [inverseHerbrandFun_herbrandFun, herbrandFun_inverseHerbrandFun] at h
  conv_lhs => rw [← h]
  rw [inverseHerbrandFun_herbrandFun, herbrandFun_inverseHerbrandFun]

variable (A) in
/-- **The transition function of a normal subgroup.** For `N` normal in `G`, the transition
function of `N ≤ G` is the inverse Herbrand function of `G ⧸ N` acting on `B^N`:
`φ_N ∘ ψ_G = ψ_{G/N}`. For `G = Gal(M/K)` and `N = Gal(M/L)` with `L/K` Galois, this says that
`ψ_{L/K} = φ_{M/L} ∘ ψ_{M/K}` is the inverse Herbrand function of `Gal(L/K)`. -/
theorem herbrandFun_inverseHerbrandFun_eq_inverseHerbrandFun_quotient (u : ℝ) :
    herbrandFun N B (inverseHerbrandFun G B u) =
      inverseHerbrandFun (G ⧸ N) (FixedPoints.subalgebra A B N) u := by
  rw [← inverseHerbrandFun_tower A N, herbrandFun_inverseHerbrandFun]

end Group

/-! ### Independence of the Galois level in field towers -/

section Field

variable (A : Type*) {K L : Type*} [CommRing A] [Field K] [Field L] [Algebra A K] [Algebra K L]
  [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L] [IsGalois K L]
  [IsLocalRing A] [FaithfulSMul (L ≃ₐ[K] L) (integralClosure A L)]
  [IsDiscreteValuationRing (integralClosure A L)]
  [IsLocalHom (algebraMap A (integralClosure A L))]
  [Algebra.IsSeparable (ResidueField A) (ResidueField (integralClosure A L))]
  (E : Type*) [Field E] [Algebra K E] [Algebra E L] [Algebra A E] [IsScalarTower A K E]
  [IsScalarTower K E L] [IsScalarTower A E L] [IsLocalRing (integralClosure A E)] [Normal K E]

/-- **The transition function of a Galois subextension.** In a tower `K ⊆ E ⊆ L` with `L/K`
finite Galois and `E/K` normal, `ψ_{E/K}` computed at `L` is the inverse Herbrand function of
`Gal(E/K)`: `φ_{L/E} ∘ ψ_{L/K} = ψ_{E/K}`. -/
theorem herbrandFun_inverseHerbrandFun_integralClosure_eq_inverseHerbrandFun (u : ℝ) :
    herbrandFun (L ≃ₐ[E] L) (integralClosure A L)
        (inverseHerbrandFun (L ≃ₐ[K] L) (integralClosure A L) u) =
      inverseHerbrandFun (E ≃ₐ[K] E) (integralClosure A E) u := by
  have := Module.Finite.of_restrictScalars_finite K E L
  rw [inverseHerbrandFun_integralClosure_tower A E, herbrandFun_inverseHerbrandFun]

variable (F : Type*) [Field F] [Algebra K F] [Algebra F E] [Algebra F L] [Algebra A F]
  [IsScalarTower K F E] [IsScalarTower K F L] [IsScalarTower F E L] [IsScalarTower A F E]
  [IsScalarTower A F L]

/-- **The transition function does not depend on the Galois level, in a field tower.** Let
`K ⊆ F ⊆ E ⊆ L` with `L/K` finite Galois and `E/K` normal. Then `ψ_{F/K}` computed at `L` equals
`ψ_{F/K}` computed at `E`: `φ_{L/F} ∘ ψ_{L/K} = φ_{E/F} ∘ ψ_{E/K}`. -/
theorem herbrandFun_inverseHerbrandFun_integralClosure_tower (u : ℝ) :
    herbrandFun (L ≃ₐ[F] L) (integralClosure A L)
        (inverseHerbrandFun (L ≃ₐ[K] L) (integralClosure A L) u) =
      herbrandFun (E ≃ₐ[F] E) (integralClosure A E)
        (inverseHerbrandFun (E ≃ₐ[K] E) (integralClosure A E) u) := by
  have := Module.Finite.of_restrictScalars_finite K F L
  have := IsGalois.tower_top_of_isGalois K F L
  have := Normal.tower_top_of_normal K F E
  have := Module.Finite.of_restrictScalars_finite K E L
  have := TauCeti.faithfulSMul_algEquiv_integralClosure_of_isScalarTower A K (E := F) (L := L)
  rw [inverseHerbrandFun_integralClosure_tower A E, herbrandFun_integralClosure_tower A (K := F) E,
    herbrandFun_inverseHerbrandFun]

/-- **The inverse transition function does not depend on the Galois level, in a field tower.**
Let `K ⊆ F ⊆ E ⊆ L` with `L/K` finite Galois and `E/K` normal. Then `φ_{F/K}` computed at `L`
equals `φ_{F/K}` computed at `E`: `φ_{L/K} ∘ ψ_{L/F} = φ_{E/K} ∘ ψ_{E/F}`. -/
theorem herbrandFun_inverseHerbrandFun_integralClosure_tower' (v : ℝ) :
    herbrandFun (L ≃ₐ[K] L) (integralClosure A L)
        (inverseHerbrandFun (L ≃ₐ[F] L) (integralClosure A L) v) =
      herbrandFun (E ≃ₐ[K] E) (integralClosure A E)
        (inverseHerbrandFun (E ≃ₐ[F] E) (integralClosure A E) v) := by
  have := Module.Finite.of_restrictScalars_finite K F L
  have := IsGalois.tower_top_of_isGalois K F L
  have := Normal.tower_top_of_normal K F E
  have := Module.Finite.of_restrictScalars_finite K E L
  have := TauCeti.faithfulSMul_algEquiv_integralClosure_of_isScalarTower A K (E := F) (L := L)
  rw [inverseHerbrandFun_integralClosure_tower A (K := F) E, herbrandFun_integralClosure_tower A E,
    herbrandFun_inverseHerbrandFun]

end Field

end TauCeti.IsLocalRing
