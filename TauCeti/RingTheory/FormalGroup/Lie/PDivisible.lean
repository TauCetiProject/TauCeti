/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import TauCeti.RingTheory.FormalGroup.Lie.End
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.MvPowerSeries.Equiv

/-!
# `p`-divisible formal Lie groups and their height

Let `F` be a commutative formal Lie group of dimension `n` over a commutative ring `R`, with
coordinate ring `R⟦X⟧ = R⟦X₁, …, Xₙ⟧`, and let `p` be a natural number. Pulling back along the
multiplication-by-`p` endomorphism `[p]` of `F` is the algebra map `[p]^* : R⟦X⟧ → R⟦X⟧`,
`φ ↦ φ([p](X))` (`TauCeti.FormalLieGroup.Hom.pullback`), through which `R⟦X⟧` becomes a module
over itself. Following Tate, `F` is *`p`-divisible* when this module is free of finite rank
(`TauCeti.FormalLieGroup.IsPDivisible`). For the formal Lie group of a connected `p`-divisible
group this rank is a power `p ^ h`, and `h` is the height; in general the *height*
`TauCeti.FormalLieGroup.height` is the base-`p` logarithm `Nat.log p` of the rank, which is
the exponent `h` whenever the rank is `p ^ h` and `p > 1`.

Freeness is made concrete by `TauCeti.FormalLieGroup.isPDivisible_iff_exists_bijective`: `F` is
`p`-divisible exactly when, for some series `b₁, …, b_r`, every series is uniquely of the form
`∑ i, [p]^*(cᵢ) bᵢ`; the height is then `Nat.log p r` over a nontrivial ring
(`TauCeti.FormalLieGroup.height_eq_of_bijective`). A formal Lie group of dimension zero,
`Spf R`, is `p`-divisible of height zero, since its coordinate ring is `R` and `[p]^*` is the
identity.

## Main definitions

* `TauCeti.FormalLieGroup.IsPDivisible`: `[p]^*` makes the coordinate ring free of finite rank
  over itself.
* `TauCeti.FormalLieGroup.height`: the base-`p` logarithm of the rank of `[p]^*`.

## Main results

* `TauCeti.FormalLieGroup.isPDivisible_iff_exists_bijective`,
  `TauCeti.FormalLieGroup.height_eq_of_bijective`: `p`-divisibility and the height in terms of a
  finite basis of the coordinate ring over `[p]^*`.
* `TauCeti.FormalLieGroup.isPDivisible_of_dimension_eq_zero`,
  `TauCeti.FormalLieGroup.height_of_dimension_eq_zero`: a zero-dimensional formal Lie group is
  `p`-divisible of height zero.

## References

* J. Tate, *p-divisible groups*, Proceedings of a Conference on Local Fields (Driebergen,
  1966), Springer, 1967, §2.2.
* J. Stix, *A course on finite flat group schemes and p-divisible groups* (2012), §10.3, p. 60.
-/

public section

open MvPowerSeries

namespace TauCeti.FormalLieGroup

variable {R : Type*} [CommRing R] (F : FormalLieGroup R) (p : ℕ)

/-- A commutative formal Lie group `F` is *`p`-divisible* when its coordinate ring `R⟦X⟧`, viewed
as a module over itself through the pullback `[p]^* : φ ↦ φ([p](X))` along multiplication by
`p`, is free of finite rank. -/
def IsPDivisible : Prop :=
  letI : Module (MvPowerSeries (Fin F.dimension) R) (MvPowerSeries (Fin F.dimension) R) :=
    Module.compHom _ (p : F.End).pullback.toRingHom
  Module.Free (MvPowerSeries (Fin F.dimension) R) (MvPowerSeries (Fin F.dimension) R) ∧
    Module.Finite (MvPowerSeries (Fin F.dimension) R) (MvPowerSeries (Fin F.dimension) R)

/-- The *height* of a commutative formal Lie group `F` at `p`: the base-`p` logarithm of the rank
of its coordinate ring `R⟦X⟧` as a module over itself through `[p]^*`. When `F` is `p`-divisible
of rank `p ^ h` with `p > 1`, this is `h`; it is `0` when the rank is not finite. -/
noncomputable def height : ℕ :=
  letI : Module (MvPowerSeries (Fin F.dimension) R) (MvPowerSeries (Fin F.dimension) R) :=
    Module.compHom _ (p : F.End).pullback.toRingHom
  Nat.log p (Module.finrank (MvPowerSeries (Fin F.dimension) R)
    (MvPowerSeries (Fin F.dimension) R))

/-- **`p`-divisibility by a finite basis.** A formal Lie group `F` is `p`-divisible exactly when
there are series `b₁, …, b_r` such that every series is uniquely of the form
`∑ i, [p]^*(cᵢ) bᵢ`. -/
theorem isPDivisible_iff_exists_bijective :
    F.IsPDivisible p ↔ ∃ (r : ℕ) (b : Fin r → MvPowerSeries (Fin F.dimension) R),
      Function.Bijective fun c : Fin r → MvPowerSeries (Fin F.dimension) R ↦
        ∑ i, (p : F.End).pullback (c i) * b i := by
  let _ : Module (MvPowerSeries (Fin F.dimension) R) (MvPowerSeries (Fin F.dimension) R) :=
    Module.compHom _ (p : F.End).pullback.toRingHom
  refine ⟨fun ⟨_, _⟩ ↦ ?_, fun ⟨r, b, hb⟩ ↦ ?_⟩
  · -- Reindex a chosen basis by `Fin r`; its coordinate map is the displayed sum.
    let B := (Module.Free.chooseBasis _ _).reindex
      (Fintype.equivFin (Module.Free.ChooseBasisIndex (MvPowerSeries (Fin F.dimension) R)
        (MvPowerSeries (Fin F.dimension) R)))
    refine ⟨_, B, ?_⟩
    convert B.equivFun.symm.bijective using 1
    funext c
    -- Scalars act through `[p]^*` by `Module.compHom`.
    rw [Module.Basis.equivFun_symm_apply]
    rfl
  · -- The displayed sum is the linear combination map of `b`, so `b` is a basis.
    let B := Module.Basis.ofEquivFun (LinearEquiv.ofBijective
      (Fintype.linearCombination (MvPowerSeries (Fin F.dimension) R) b) hb).symm
    exact ⟨.of_basis B, .of_basis B⟩

/-- **The height from a finite basis.** Over a nontrivial ring, if every series is uniquely of the
form `∑ i, [p]^*(cᵢ) bᵢ` for `r` series `bᵢ`, then the height of `F` is `Nat.log p r`. -/
theorem height_eq_of_bijective [Nontrivial R] {r : ℕ}
    {b : Fin r → MvPowerSeries (Fin F.dimension) R}
    (hb : Function.Bijective fun c : Fin r → MvPowerSeries (Fin F.dimension) R ↦
      ∑ i, (p : F.End).pullback (c i) * b i) :
    F.height p = Nat.log p r := by
  let _ : Module (MvPowerSeries (Fin F.dimension) R) (MvPowerSeries (Fin F.dimension) R) :=
    Module.compHom _ (p : F.End).pullback.toRingHom
  let B := Module.Basis.ofEquivFun (LinearEquiv.ofBijective
    (Fintype.linearCombination (MvPowerSeries (Fin F.dimension) R) b) hb).symm
  rw [height, Module.finrank_eq_card_basis B, Fintype.card_fin]

variable {F}

/-- In dimension zero the coordinate ring is `R`, so `[p]^*` is the identity. -/
private theorem pullback_eq_id_of_dimension_eq_zero (h : F.dimension = 0) :
    (p : F.End).pullback = AlgHom.id R _ := by
  have : IsEmpty (Fin F.dimension) := by rw [h]; infer_instance
  -- Every series in no variables is a constant, fixed by every algebra map.
  refine AlgHom.ext fun φ ↦ ?_
  have hφ : φ = algebraMap R _ (isEmptyEquiv (Fin F.dimension) R φ) :=
    (isEmptyEquiv (Fin F.dimension) R).injective (by simp)
  rw [hφ, AlgHom.commutes, AlgHom.id_apply]

/-- **The zero-dimensional formal Lie group `Spf R` is `p`-divisible**: `[p]^*` is the identity,
so the coordinate ring is free of rank one over itself. -/
theorem isPDivisible_of_dimension_eq_zero (h : F.dimension = 0) : F.IsPDivisible p :=
  (F.isPDivisible_iff_exists_bijective p).mpr ⟨1, fun _ ↦ 1, by
    simpa [pullback_eq_id_of_dimension_eq_zero p h] using (Equiv.funUnique (Fin 1) _).bijective⟩

/-- **The zero-dimensional formal Lie group `Spf R` has height zero.** -/
theorem height_of_dimension_eq_zero (h : F.dimension = 0) : F.height p = 0 := by
  cases subsingleton_or_nontrivial R
  · -- Over the zero ring the coordinate ring is zero, of rank one by Mathlib's convention.
    let _ : Module (MvPowerSeries (Fin F.dimension) R) (MvPowerSeries (Fin F.dimension) R) :=
      Module.compHom _ (p : F.End).pullback.toRingHom
    have : Subsingleton (MvPowerSeries (Fin F.dimension) R) :=
      inferInstanceAs (Subsingleton ((Fin F.dimension →₀ ℕ) → R))
    rw [height, Module.finrank_subsingleton, Nat.log_one_right]
  · rw [F.height_eq_of_bijective p (r := 1) (b := fun _ ↦ 1) (by
      simpa [pullback_eq_id_of_dimension_eq_zero p h] using
        (Equiv.funUnique (Fin 1) _).bijective), Nat.log_one_right]

end TauCeti.FormalLieGroup
