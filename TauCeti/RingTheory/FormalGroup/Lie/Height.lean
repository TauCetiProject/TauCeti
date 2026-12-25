/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.Frobenius.Factorization
public import TauCeti.RingTheory.FormalGroup.Lie.PDivisible
public import TauCeti.RingTheory.FormalGroup.Lie.ZSMul
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.RingTheory.PowerSeries.Cartier

/-!
# `p`-divisibility and height of one-dimensional formal Lie groups

Let `F` be a commutative one-dimensional formal group law over a field `K` of characteristic `p`.
Its formal Lie group `F.toFormalLieGroup` has coordinate ring `K⟦X⟧`, and the pullback along
multiplication by `p` is substitution of the `p`-series, `[p]^*(φ) = φ([p]_F)`
(`FormalGroup.pullback_natCast_toFormalLieGroup_toMvPowerSeries`). This file shows that the two
notions of height agree: `F.toFormalLieGroup` is `p`-divisible exactly when the height
`FormalGroup.height` of `F` is finite (`FormalGroup.isPDivisible_toFormalLieGroup_iff`), and its
height as a `p`-divisible formal Lie group is then the height of `F`
(`FormalGroup.height_toFormalLieGroup_of_height_eq`).

If `F` has finite height `h`, then `[p]_F(X) = ψ(X ^ (p ^ h))` for a series `ψ` invertible under
substitution (`FormalGroup.subst_nsmulSeries_eq_subst_pow_heightFrobeniusIso`), so
`[p]^*(φ) = (φ ∘ ψ)(X ^ (p ^ h))`. Substitution of `ψ` is a bijection of `K⟦X⟧`, and `K⟦X⟧` is free
over its expansion `φ ↦ φ(X ^ q)` with basis `1, X, …, X ^ (q - 1)`
(`PowerSeries.bijective_sum_X_pow_mul_expand`). Hence `1, X, …, X ^ (p ^ h - 1)` is a basis of
`K⟦X⟧` over `[p]^*`, of rank `p ^ h`. If instead the height is infinite, then `[p]_F = 0`, so
`[p]^*` takes only constant values and `K⟦X⟧` would be finite-dimensional over `K` if it were
finite over `[p]^*`.

In particular the multiplicative formal group `𝔾ₘ` is `p`-divisible of height one, since
`[p](X) = X ^ p`, while the additive formal group `𝔾ₐ`, with `[p] = 0`, is not `p`-divisible.

## Main results

* `FormalGroup.isPDivisible_toFormalLieGroup_iff`: `F.toFormalLieGroup` is `p`-divisible exactly
  when `F` has finite height.
* `FormalGroup.height_toFormalLieGroup_of_height_eq`: the height of `F.toFormalLieGroup` is the
  height of `F`.
* `FormalGroup.isPDivisible_toFormalLieGroup_𝔾ₘ`, `FormalGroup.height_toFormalLieGroup_𝔾ₘ`:
  `𝔾ₘ` is `p`-divisible of height one.
* `FormalGroup.not_isPDivisible_toFormalLieGroup_𝔾ₐ`: `𝔾ₐ` is not `p`-divisible.

## References

* J. Tate, *p-divisible groups*, Proceedings of a Conference on Local Fields (Driebergen,
  1966), Springer, 1967, §2.2.
* J. Stix, *A course on finite flat group schemes and p-divisible groups* (2012), §10.3, p. 60.
* J. Silverman, *The Arithmetic of Elliptic Curves*, IV.7.
-/

public section

open TauCeti

namespace FormalGroup

section CommRing

variable {R : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm]

/-- The single coordinate of the formal Lie group of a one-dimensional formal group law. -/
private def coord : Fin F.toFormalLieGroup.dimension := ⟨0, by simp⟩

/-- **The pullback along `[n]` in one variable.** For the formal Lie group of a one-dimensional
commutative formal group law `F`, the pullback along multiplication by `n` sends a series `φ` in
its single coordinate `i` to `φ([n]_F)`. -/
theorem pullback_natCast_toFormalLieGroup_toMvPowerSeries (n : ℕ)
    (i : Fin F.toFormalLieGroup.dimension) (φ : PowerSeries R) :
    (n : F.toFormalLieGroup.End).pullback (φ.toMvPowerSeries i) =
      PowerSeries.toMvPowerSeries i (φ.subst (F.nsmulSeries n) : PowerSeries R) := by
  rw [FormalLieGroup.Hom.pullback_apply,
    PowerSeries.subst_toMvPowerSeries (FormalLieGroup.Hom.hasSubst _),
    toPowerSeries_natCast_toFormalLieGroup, PowerSeries.subst, PowerSeries.subst,
    PowerSeries.toMvPowerSeries_subst _ _
      (PowerSeries.HasSubst.of_constantCoeff_zero (F.constantCoeff_nsmulSeries n)).const]

/-- Viewing one-variable series in the single coordinate of `F.toFormalLieGroup` is bijective. -/
private theorem bijective_toMvPowerSeries_coord :
    Function.Bijective (PowerSeries.toMvPowerSeries (R := R) (coord F)) := by
  refine ⟨PowerSeries.toMvPowerSeries_injective _, fun φ ↦
    ⟨MvPowerSeries.rename (fun _ ↦ ()) φ, ?_⟩⟩
  have : Subsingleton (Fin F.toFormalLieGroup.dimension) :=
    Fin.subsingleton_iff_le_one.mpr (by simp)
  have hid : ((fun _ ↦ coord F) ∘ fun _ ↦ ()) = id := funext fun _ ↦ Subsingleton.elim _ _
  simp only [PowerSeries.toMvPowerSeries_apply, MvPowerSeries.rename_rename, hid,
    MvPowerSeries.rename_id, AlgHom.id_apply]

end CommRing

variable {K : Type*} [Field K] {p : ℕ} [CharP K p] (F : FormalGroup K) [F.IsComm]

omit [F.IsComm] in
/-- A field of characteristic `p` over which some formal group law has finite height at `p` has
prime characteristic, since the height at `0` is infinite. -/
private theorem fact_prime_of_height_eq {h : ℕ} (hh : F.height p = h) : Fact p.Prime :=
  ⟨(CharP.char_is_prime_or_zero K p).resolve_right fun hp ↦ by
    subst hp
    simp [height_zero] at hh⟩

section Prime

variable [Fact p.Prime]

/-- At finite height `h`, the pullback along `[p]` is substitution of the invertible height
factor `ψ` followed by expansion `X ↦ X ^ (p ^ h)`. -/
private theorem pullback_toMvPowerSeries_of_height_eq {h : ℕ} (hh : F.height p = h)
    (φ : PowerSeries K) :
    (p : F.toFormalLieGroup.End).pullback (φ.toMvPowerSeries (coord F)) =
      PowerSeries.toMvPowerSeries (coord F)
        (PowerSeries.expand (p ^ h) (pow_ne_zero h (Fact.out : p.Prime).ne_zero)
          (φ.subst (F.heightFrobeniusIso hh).toHom.toPowerSeries)) := by
  have hψ := (F.heightFrobeniusIso hh).toHom.hasSubst
  have hX := PowerSeries.HasSubst.X_pow (R := K) (pow_ne_zero h (Fact.out : p.Prime).ne_zero)
  -- `[p]_F = ψ(X ^ (p ^ h))`, so `φ([p]_F) = (φ ∘ ψ)(X ^ (p ^ h))`.
  have hp : F.nsmulSeries p =
      PowerSeries.expand (p ^ h) (pow_ne_zero h (Fact.out : p.Prime).ne_zero)
        (F.heightFrobeniusIso hh).toHom.toPowerSeries := by
    simpa [PowerSeries.X_subst, PowerSeries.expand_apply] using
      F.subst_nsmulSeries_eq_subst_pow_heightFrobeniusIso hh (f := PowerSeries.X) (by simp)
  rw [pullback_natCast_toFormalLieGroup_toMvPowerSeries, hp, PowerSeries.expand_apply,
    PowerSeries.expand_apply, PowerSeries.subst_comp_subst_apply hψ hX]

/-- At finite height `h`, every series is uniquely `∑ j < p ^ h, [p]^*(c j) X ^ j`. -/
private theorem bijective_sum_pullback_mul_X_pow_of_height_eq {h : ℕ} (hh : F.height p = h) :
    Function.Bijective fun c : Fin (p ^ h) → MvPowerSeries (Fin F.toFormalLieGroup.dimension) K ↦
      ∑ j, (p : F.toFormalLieGroup.End).pullback (c j) * MvPowerSeries.X (coord F) ^ (j : ℕ) := by
  have hq := pow_ne_zero h (Fact.out : p.Prime).ne_zero
  let e := PowerSeries.toMvPowerSeries (R := K) (coord F)
  have he : Function.Bijective e := bijective_toMvPowerSeries_coord F
  let ψ := (F.heightFrobeniusIso hh).toHom.toPowerSeries
  -- Substituting `ψ` is bijective, with inverse substituting the inverse series.
  have hψ : Function.Bijective fun φ : PowerSeries K ↦ φ.subst ψ :=
    Function.bijective_iff_has_inverse.mpr
      ⟨fun φ : PowerSeries K ↦ φ.subst (F.heightFrobeniusIso hh).invHom.toPowerSeries,
        congrFun (F.heightFrobeniusIso hh).left_inv, congrFun (F.heightFrobeniusIso hh).right_inv⟩
  -- Precomposed with `e`, the map is `e ∘ S ∘ (substitute ψ)`, `S` the expansion basis map.
  have hcomp : (fun c : Fin (p ^ h) → MvPowerSeries (Fin F.toFormalLieGroup.dimension) K ↦
      ∑ j, (p : F.toFormalLieGroup.End).pullback (c j) * MvPowerSeries.X (coord F) ^ (j : ℕ)) ∘
        (fun (c₀ : Fin (p ^ h) → PowerSeries K) j ↦ e (c₀ j)) =
      e ∘ (fun c : Fin (p ^ h) → PowerSeries K ↦
        ∑ j : Fin (p ^ h), PowerSeries.X ^ (j : ℕ) * PowerSeries.expand (p ^ h) hq (c j)) ∘
          fun (c₀ : Fin (p ^ h) → PowerSeries K) j ↦ (c₀ j).subst ψ := by
    funext c₀
    simp only [Function.comp_apply, map_sum, map_mul, map_pow, e,
      pullback_toMvPowerSeries_of_height_eq F hh, PowerSeries.toMvPowerSeries_X, ψ, mul_comm]
  refine (Function.Bijective.of_comp_iff _
    (Equiv.piCongrRight fun _ ↦ Equiv.ofBijective e he).bijective).mp ?_
  rw [show ⇑(Equiv.piCongrRight fun _ ↦ Equiv.ofBijective e he) =
    fun (c₀ : Fin (p ^ h) → PowerSeries K) j ↦ e (c₀ j) from rfl, hcomp]
  exact he.comp ((PowerSeries.bijective_sum_X_pow_mul_expand (p ^ h) hq).comp
    (Equiv.piCongrRight fun _ ↦ Equiv.ofBijective _ hψ).bijective)

end Prime

/-- **Finite height gives `p`-divisibility.** If `F` has finite height `h`, then
`F.toFormalLieGroup` is `p`-divisible, with basis `1, X, …, X ^ (p ^ h - 1)` over `[p]^*`. -/
theorem isPDivisible_toFormalLieGroup_of_height_eq {h : ℕ} (hh : F.height p = h) :
    F.toFormalLieGroup.IsPDivisible p :=
  have := F.fact_prime_of_height_eq hh
  (F.toFormalLieGroup.isPDivisible_iff_exists_bijective p).mpr
    ⟨_, _, bijective_sum_pullback_mul_X_pow_of_height_eq F hh⟩

/-- **The two heights agree.** If `F` has finite height `h`, then the height of the `p`-divisible
formal Lie group `F.toFormalLieGroup` is `h`: the rank of `[p]^*` is `p ^ h`. -/
theorem height_toFormalLieGroup_of_height_eq {h : ℕ} (hh : F.height p = h) :
    F.toFormalLieGroup.height p = h := by
  have := F.fact_prime_of_height_eq hh
  rw [F.toFormalLieGroup.height_eq_of_bijective p
    (bijective_sum_pullback_mul_X_pow_of_height_eq F hh), Nat.log_pow (Fact.out : p.Prime).one_lt]

omit [CharP K p] in
/-- **Infinite height obstructs `p`-divisibility.** If `[p]_F = 0`, then `[p]^*` takes only
constant values, so `K⟦X⟧` is not finite over it. -/
theorem not_isPDivisible_toFormalLieGroup_of_height_eq_top (hh : F.height p = ⊤) :
    ¬ F.toFormalLieGroup.IsPDivisible p := by
  intro hdiv
  obtain ⟨r, b, hb⟩ := (F.toFormalLieGroup.isPDivisible_iff_exists_bijective p).mp hdiv
  -- `[p]^*` is the constant coefficient, so the `bᵢ` span `K⟦X⟧` over `K`.
  have hpull (c : MvPowerSeries (Fin F.toFormalLieGroup.dimension) K) :
      (p : F.toFormalLieGroup.End).pullback c =
        algebraMap K _ (MvPowerSeries.constantCoeff c) := by
    have h0 : (p : F.toFormalLieGroup.End).toPowerSeries = 0 := by
      funext i
      rw [toPowerSeries_natCast_toFormalLieGroup, (F.height_eq_top_iff).mp hh, map_zero,
        Pi.zero_apply]
    rw [FormalLieGroup.Hom.pullback_apply, h0, MvPowerSeries.subst_zero_eq_C_constantCoeff,
      Algebra.algebraMap_self, MvPowerSeries.map_id, RingHom.id_apply,
      MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  have hspan : Submodule.span K (Set.range b) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun φ ↦ ?_
    obtain ⟨c, rfl⟩ := hb.2 φ
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [hpull, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have : Module.Finite K (MvPowerSeries (Fin F.toFormalLieGroup.dimension) K) :=
    ⟨Submodule.fg_def.mpr ⟨_, Set.finite_range b, hspan⟩⟩
  -- Polynomials embed into `K⟦X⟧`, which would make them finite-dimensional over `K`.
  exact Polynomial.not_finite (R := K) (FiniteDimensional.of_injective
    ((PowerSeries.toMvPowerSeries (coord F)).toLinearMap ∘ₗ
      (Polynomial.coeToPowerSeries.algHom K).toLinearMap)
    ((bijective_toMvPowerSeries_coord F).1.comp fun a b hab ↦
      Polynomial.coe_injective K (by simpa using hab)))

/-- **`p`-divisibility is finite height.** The formal Lie group of a commutative one-dimensional
formal group law `F` over a field of characteristic `p` is `p`-divisible exactly when `F` has
finite height. -/
theorem isPDivisible_toFormalLieGroup_iff :
    F.toFormalLieGroup.IsPDivisible p ↔ F.height p ≠ ⊤ := by
  refine ⟨fun hdiv hh ↦ F.not_isPDivisible_toFormalLieGroup_of_height_eq_top hh hdiv, fun hh ↦ ?_⟩
  obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.mp hh
  exact F.isPDivisible_toFormalLieGroup_of_height_eq hh.symm

/-- **`𝔾ₘ` is `p`-divisible** over a field of characteristic `p`. -/
theorem isPDivisible_toFormalLieGroup_𝔾ₘ [Fact p.Prime] :
    (𝔾ₘ : FormalGroup K).toFormalLieGroup.IsPDivisible p :=
  isPDivisible_toFormalLieGroup_of_height_eq _ height_𝔾ₘ

/-- **`𝔾ₘ` has height one** over a field of characteristic `p`: `[p]^*` makes `K⟦X⟧` free of
rank `p` over itself. -/
theorem height_toFormalLieGroup_𝔾ₘ [Fact p.Prime] :
    (𝔾ₘ : FormalGroup K).toFormalLieGroup.height p = 1 :=
  height_toFormalLieGroup_of_height_eq _ height_𝔾ₘ

/-- **`𝔾ₐ` is not `p`-divisible** over a field of characteristic `p`: there `[p] = 0`. -/
theorem not_isPDivisible_toFormalLieGroup_𝔾ₐ :
    ¬ (𝔾ₐ : FormalGroup K).toFormalLieGroup.IsPDivisible p :=
  not_isPDivisible_toFormalLieGroup_of_height_eq_top _ height_𝔾ₐ

end FormalGroup
