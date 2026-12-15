/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Henselian
public import TauCeti.RingTheory.Valuation.PValuation.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.RingTheory.Valuation.PValuation.Henselian

/-!
# p-adically closed fields

A p-valued field `(K, V)` of p-rank `d` is *p-adically closed* when it has no proper algebraic
extension `(L, W)`, with `W` pulling back to `V`, that is again p-valued of p-rank `d`. This is the
p-adic analogue of a real closed field, with the p-valuation in place of the ordering. The
extensions `L` range over the universe of `K`.

The basic examples are the finite extensions of henselian discretely p-valued fields: if `V₀` is a
henselian p-valuation of p-rank `d` on `K₀` in which every ideal is principal, and `V` prolongs
`V₀` to a finite extension `K`, then `(K, V)` is p-adically closed of p-rank `d · [K : K₀]`.
Indeed, for `x` in an algebraic extension `(L, W)` of p-rank `d · [K : K₀]`, the valuation
subring of `K(x)` induced by `W` prolongs `V₀`, so it has p-rank `d · [K(x) : K₀]`; the p-rank
does not drop from `K(x)` to `L`, which forces `[K(x) : K] = 1`.

## Main definitions and results

* `TauCeti.IsPadicallyClosed p d V`: the valuation subring `V` is a p-valuation of p-rank `d`
  with no proper algebraic extension of the same p-rank.
* `TauCeti.IsPadicallyClosed.of_comap_eq`: a valuation subring prolonging a henselian p-valuation
  of p-rank `d` with every ideal principal to a finite extension `K / K₀` is p-adically closed of
  p-rank `d · [K : K₀]`.

## References

* A. Prestel and P. Roquette, *Formally p-adic Fields*, Lecture Notes in Mathematics 1050,
  Springer, 1984, §3 (p.33).
-/

public section

open IsLocalRing Module

namespace TauCeti

universe u

variable {K : Type u} [Field K] {p d : ℕ} {V : ValuationSubring K}

variable (p d V) in
/-- A valuation subring `V` of `K` is *p-adically closed of p-rank `d`* when it is a p-valuation of
p-rank `d` and every algebraic extension `L` of `K`, in the universe of `K`, carrying a
p-valuation `W` of p-rank `d` that pulls back to `V`, is `K` itself: `algebraMap K L` is
surjective. -/
structure IsPadicallyClosed : Prop where
  /-- A p-adically closed valuation subring is a p-valuation of the given p-rank. -/
  isPValuation : IsPValuation p d V
  /-- An algebraic extension carrying a p-valuation of the same p-rank prolonging `V` is
  trivial. -/
  algebraMap_surjective_of_comap_eq (L : Type u) [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (W : ValuationSubring L) :
    W.comap (algebraMap K L) = V → IsPValuation p d W → Function.Surjective (algebraMap K L)

/-- The defining conditions of a p-adically closed valuation subring. -/
theorem isPadicallyClosed_iff : IsPadicallyClosed p d V ↔ IsPValuation p d V ∧
    ∀ (L : Type u) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (W : ValuationSubring L),
      W.comap (algebraMap K L) = V → IsPValuation p d W → Function.Surjective (algebraMap K L) :=
  ⟨fun h ↦ ⟨h.isPValuation, h.algebraMap_surjective_of_comap_eq⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- **Finite extensions of henselian discretely p-valued fields are p-adically closed.** Let `V₀`
be a p-valuation of p-rank `d` on `K₀` whose ring is henselian with every ideal principal, and let
`V` prolong `V₀` to a finite extension `K / K₀`. Then `V` is p-adically closed of p-rank
`d · [K : K₀]`. -/
theorem IsPadicallyClosed.of_comap_eq {K₀ : Type*} [Field K₀] [Algebra K₀ K]
    [FiniteDimensional K₀ K] {V₀ : ValuationSubring K₀} (h : IsPValuation p d V₀)
    [HenselianRing V₀ (maximalIdeal V₀)] [IsPrincipalIdealRing V₀]
    (hV : V.comap (algebraMap K₀ K) = V₀) : IsPadicallyClosed p (d * finrank K₀ K) V := by
  refine ⟨h.of_comap_eq hV, fun L _ _ _ W hW hWp x ↦ ?_⟩
  let : Algebra K₀ L := ((algebraMap K L).comp (algebraMap K₀ K)).toAlgebra
  have : IsScalarTower K₀ K L := IsScalarTower.of_algebraMap_eq' rfl
  let M := IntermediateField.adjoin K {x}
  have : FiniteDimensional K M :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : FiniteDimensional K₀ M := Module.Finite.trans K M
  -- The valuation subring of `M = K(x)` induced by `W` prolongs `V`, hence `V₀`.
  have hMK : (W.comap (algebraMap M L)).comap (algebraMap K M) = V := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq, hW]
  have hM₀ : (W.comap (algebraMap M L)).comap (algebraMap K₀ M) = V₀ := by
    rw [IsScalarTower.algebraMap_eq K₀ K M, ← ValuationSubring.comap_comap, hMK, hV]
  -- Its p-rank `d · [M : K₀] = d · [K : K₀] · [M : K]` is at most that of `W`.
  have hle := (h.of_comap_eq hM₀).rank_le_of_comap_eq hWp rfl
  rw [← Module.finrank_mul_finrank K₀ K M, ← mul_assoc] at hle
  have hpos : 0 < d * finrank K₀ K := Nat.mul_pos h.rank_pos finrank_pos
  have hM : finrank K M = 1 :=
    le_antisymm ((mul_le_iff_le_one_right hpos).mp hle) finrank_pos
  rw [IntermediateField.finrank_eq_one_iff] at hM
  exact IntermediateField.mem_bot.mp (hM ▸ IntermediateField.mem_adjoin_simple_self K x)

end TauCeti
