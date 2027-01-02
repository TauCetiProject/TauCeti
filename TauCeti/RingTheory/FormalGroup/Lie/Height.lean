/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.Frobenius.Factorization
public import TauCeti.RingTheory.FormalGroup.Lie.PDivisible
public import TauCeti.RingTheory.FormalGroup.Lie.ZSMul
import TauCeti.RingTheory.MvPowerSeries.Equiv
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
`K⟦X⟧` over `[p]^*`, of rank `p ^ h`. If instead the height is infinite, then `[p]_F = 0`, which
rules out `p`-divisibility over any nontrivial commutative ring
(`TauCeti.FormalLieGroup.not_isPDivisible_of_natCast_eq_zero`).

The same argument with `ψ = X` works over any commutative ring of prime characteristic `p`: there
the multiplicative formal group `𝔾ₘ` is `p`-divisible of height one, since `[p](X) = X ^ p`, while
the additive formal group `𝔾ₐ`, with `[p] = 0`, is not `p`-divisible.

## Main results

* `FormalGroup.isPDivisible_toFormalLieGroup_iff`: `F.toFormalLieGroup` is `p`-divisible exactly
  when `F` has finite height.
* `FormalGroup.height_toFormalLieGroup_of_height_eq`: if `F` has finite height `h`, then
  `F.toFormalLieGroup` has height `h`.
* `FormalGroup.isPDivisible_toFormalLieGroup_𝔾ₘ`, `FormalGroup.height_toFormalLieGroup_𝔾ₘ`:
  `𝔾ₘ` is `p`-divisible of height one over any commutative ring of prime characteristic `p`.
* `FormalGroup.not_isPDivisible_toFormalLieGroup_of_nsmulSeries_eq_zero`: over a nontrivial
  commutative ring, `F.toFormalLieGroup` is not `p`-divisible when `[p]_F = 0`.
* `FormalGroup.not_isPDivisible_toFormalLieGroup_𝔾ₐ`: `𝔾ₐ` is not `p`-divisible when `p = 0` in
  the nontrivial base ring.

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

/-- **Vanishing of `[p]_F` obstructs `p`-divisibility**, over any nontrivial commutative ring. -/
theorem not_isPDivisible_toFormalLieGroup_of_nsmulSeries_eq_zero [Nontrivial R] {p : ℕ}
    (h : F.nsmulSeries p = 0) : ¬ F.toFormalLieGroup.IsPDivisible p :=
  FormalLieGroup.not_isPDivisible_of_natCast_eq_zero p (by simp) <|
    FormalLieGroup.Hom.ext fun i ↦ by
      rw [toPowerSeries_natCast_toFormalLieGroup, h, map_zero,
        FormalLieGroup.Hom.toPowerSeries_zero]

/-- **`𝔾ₐ` is not `p`-divisible** over a nontrivial commutative ring in which `p = 0`: there
`[p] = 0`. -/
theorem not_isPDivisible_toFormalLieGroup_𝔾ₐ [Nontrivial R] {p : ℕ} (hp : (p : R) = 0) :
    ¬ (𝔾ₐ : FormalGroup R).toFormalLieGroup.IsPDivisible p :=
  not_isPDivisible_toFormalLieGroup_of_nsmulSeries_eq_zero _ (nsmulSeries_𝔾ₐ_eq_zero hp)

/-- If `[p]_F = ψ(X ^ q)`, then the pullback along `[p]` is substitution of `ψ` followed by the
expansion `X ↦ X ^ q`. -/
private theorem pullback_toMvPowerSeries_of_nsmulSeries_eq_expand {p q : ℕ} (hq : q ≠ 0)
    {ψ : PowerSeries R} (hψ : PowerSeries.HasSubst ψ)
    (hp : F.nsmulSeries p = PowerSeries.expand q hq ψ) (φ : PowerSeries R) :
    (p : F.toFormalLieGroup.End).pullback (φ.toMvPowerSeries (coord F)) =
      PowerSeries.toMvPowerSeries (coord F) (PowerSeries.expand q hq (φ.subst ψ)) := by
  rw [pullback_natCast_toFormalLieGroup_toMvPowerSeries, hp, PowerSeries.expand_apply,
    PowerSeries.expand_apply, PowerSeries.subst_comp_subst_apply hψ (.X_pow hq)]

/-- If `[p]_F = ψ(X ^ q)` and substitution of `ψ` is bijective, then every series is uniquely
`∑ j < q, [p]^*(c j) X ^ j`. -/
private theorem bijective_sum_pullback_mul_X_pow {p q : ℕ} (hq : q ≠ 0)
    {ψ : PowerSeries R} (hψ : PowerSeries.HasSubst ψ)
    (hψb : Function.Bijective fun φ : PowerSeries R ↦ φ.subst ψ)
    (hp : F.nsmulSeries p = PowerSeries.expand q hq ψ) :
    Function.Bijective fun c : Fin q → MvPowerSeries (Fin F.toFormalLieGroup.dimension) R ↦
      ∑ j, (p : F.toFormalLieGroup.End).pullback (c j) * MvPowerSeries.X (coord F) ^ (j : ℕ) := by
  have : Subsingleton (Fin F.toFormalLieGroup.dimension) :=
    Fin.subsingleton_iff_le_one.mpr (by simp)
  let e := PowerSeries.toMvPowerSeries (R := R) (coord F)
  have he : Function.Bijective e := PowerSeries.toMvPowerSeries_bijective _
  -- Precomposed with `e`, the map is `e ∘ S ∘ (substitute ψ)`, `S` the expansion basis map.
  have hcomp : (fun c : Fin q → MvPowerSeries (Fin F.toFormalLieGroup.dimension) R ↦
      ∑ j, (p : F.toFormalLieGroup.End).pullback (c j) * MvPowerSeries.X (coord F) ^ (j : ℕ)) ∘
        Pi.map (fun _ ↦ e) =
      e ∘ (fun c : Fin q → PowerSeries R ↦
        ∑ j : Fin q, PowerSeries.X ^ (j : ℕ) * PowerSeries.expand q hq (c j)) ∘
          Pi.map fun _ φ ↦ φ.subst ψ := by
    funext c₀
    simp only [Function.comp_apply, Pi.map_apply, map_sum, map_mul, map_pow, e,
      pullback_toMvPowerSeries_of_nsmulSeries_eq_expand F hq hψ hp,
      PowerSeries.toMvPowerSeries_X, mul_comm]
  refine (Function.Bijective.of_comp_iff _ (.piMap fun _ ↦ he)).mp ?_
  rw [hcomp]
  exact he.comp ((PowerSeries.bijective_sum_X_pow_mul_expand q hq).comp (.piMap fun _ ↦ hψb))

section Multiplicative

variable {p : ℕ} [Fact p.Prime] [CharP R p]

/-- In characteristic `p`, every series is uniquely `∑ j < p, [p]^*(c j) X ^ j` for `𝔾ₘ`, since
`[p](X) = X ^ p`. -/
private theorem bijective_sum_pullback_mul_X_pow_𝔾ₘ :
    Function.Bijective
      fun c : Fin p → MvPowerSeries (Fin (𝔾ₘ : FormalGroup R).toFormalLieGroup.dimension) R ↦
        ∑ j, (p : (𝔾ₘ : FormalGroup R).toFormalLieGroup.End).pullback (c j) *
          MvPowerSeries.X (coord 𝔾ₘ) ^ (j : ℕ) := by
  refine bijective_sum_pullback_mul_X_pow _ (Fact.out : p.Prime).ne_zero PowerSeries.HasSubst.X'
    ?_ ?_
  · rw [funext PowerSeries.X_subst]
    exact Function.bijective_id
  · simpa using nsmulSeries_𝔾ₘ_eq_X_pow_of_charP (R := R) p 1

/-- **`𝔾ₘ` is `p`-divisible** over a commutative ring of prime characteristic `p`. -/
theorem isPDivisible_toFormalLieGroup_𝔾ₘ :
    (𝔾ₘ : FormalGroup R).toFormalLieGroup.IsPDivisible p :=
  (FormalLieGroup.isPDivisible_iff_exists_bijective _ p).mpr
    ⟨_, _, bijective_sum_pullback_mul_X_pow_𝔾ₘ⟩

/-- **`𝔾ₘ` has height one** over a commutative ring of prime characteristic `p`. -/
@[simp]
theorem height_toFormalLieGroup_𝔾ₘ :
    (𝔾ₘ : FormalGroup R).toFormalLieGroup.height p = 1 := by
  have hp : p.Prime := Fact.out
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one hp.ne_one
  rw [FormalLieGroup.height_eq_of_bijective _ p bijective_sum_pullback_mul_X_pow_𝔾ₘ,
    Nat.log_eq_one_iff'.mpr ⟨le_rfl, by nlinarith [hp.one_lt]⟩]

end Multiplicative

end CommRing

variable {K : Type*} [Field K] {p : ℕ} [CharP K p] (F : FormalGroup K) [F.IsComm]

/-- At finite height `h`, every series is uniquely `∑ j < p ^ h, [p]^*(c j) X ^ j`. -/
private theorem bijective_sum_pullback_mul_X_pow_of_height_eq [Fact p.Prime] {h : ℕ}
    (hh : F.height p = h) :
    Function.Bijective fun c : Fin (p ^ h) → MvPowerSeries (Fin F.toFormalLieGroup.dimension) K ↦
      ∑ j, (p : F.toFormalLieGroup.End).pullback (c j) * MvPowerSeries.X (coord F) ^ (j : ℕ) := by
  replace hh := (hasExactHeight_iff_height_eq (Nat.Prime.ne_one Fact.out)).mpr hh
  have hq := pow_ne_zero h (Fact.out : p.Prime).ne_zero
  refine F.bijective_sum_pullback_mul_X_pow hq (F.heightFrobeniusIso hh).toHom.hasSubst ?_ ?_
  · -- Substituting `ψ` is bijective, with inverse substituting the inverse series.
    exact Function.bijective_iff_has_inverse.mpr
      ⟨fun φ : PowerSeries K ↦ φ.subst (F.heightFrobeniusIso hh).invHom.toPowerSeries,
        congrFun (F.heightFrobeniusIso hh).left_inv, congrFun (F.heightFrobeniusIso hh).right_inv⟩
  · simpa [PowerSeries.X_subst, PowerSeries.expand_apply] using
      F.subst_nsmulSeries_eq_subst_pow_heightFrobeniusIso hh (f := PowerSeries.X) (by simp)

/-- **Finite height gives `p`-divisibility.** If `F` has finite height `h`, then
`F.toFormalLieGroup` is `p`-divisible. -/
theorem isPDivisible_toFormalLieGroup_of_height_eq {h : ℕ} (hh : F.height p = h) :
    F.toFormalLieGroup.IsPDivisible p :=
  have : Fact p.Prime := ⟨F.prime_of_height_eq_natCast hh⟩
  (F.toFormalLieGroup.isPDivisible_iff_exists_bijective p).mpr
    ⟨_, _, bijective_sum_pullback_mul_X_pow_of_height_eq F hh⟩

/-- **The two heights agree.** If `F` has finite height `h`, then the `p`-divisible
formal Lie group `F.toFormalLieGroup` has height `h`. -/
theorem height_toFormalLieGroup_of_height_eq {h : ℕ} (hh : F.height p = h) :
    F.toFormalLieGroup.height p = h := by
  have : Fact p.Prime := ⟨F.prime_of_height_eq_natCast hh⟩
  rw [F.toFormalLieGroup.height_eq_of_bijective p
    (bijective_sum_pullback_mul_X_pow_of_height_eq F hh), Nat.log_pow (Fact.out : p.Prime).one_lt]

omit [CharP K p] in
/-- **Infinite height obstructs `p`-divisibility.** If `F` has infinite height, that is
`[p]_F = 0`, then `F.toFormalLieGroup` is not `p`-divisible. -/
theorem not_isPDivisible_toFormalLieGroup_of_height_eq_top (hh : F.height p = ⊤) :
    ¬ F.toFormalLieGroup.IsPDivisible p :=
  F.not_isPDivisible_toFormalLieGroup_of_nsmulSeries_eq_zero (F.height_eq_top_iff.mp hh)

/-- **`p`-divisibility is finite height.** The formal Lie group of a commutative one-dimensional
formal group law `F` over a field of characteristic `p` is `p`-divisible exactly when `F` has
finite height. -/
theorem isPDivisible_toFormalLieGroup_iff :
    F.toFormalLieGroup.IsPDivisible p ↔ F.height p ≠ ⊤ := by
  refine ⟨fun hdiv hh ↦ F.not_isPDivisible_toFormalLieGroup_of_height_eq_top hh hdiv, fun hh ↦ ?_⟩
  obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.mp hh
  exact F.isPDivisible_toFormalLieGroup_of_height_eq hh.symm

end FormalGroup
