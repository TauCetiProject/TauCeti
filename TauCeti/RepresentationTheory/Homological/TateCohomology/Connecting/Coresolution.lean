/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic
public import TauCeti.CategoryTheory.Abelian.Coresolution

/-!
# The connecting maps of a coresolution in Tate cohomology

A coresolution `0 → X → I⁰ → ⋯ → Iⁿ` of representations of a finite group is cut into the short
exact sequences `0 → Zⱼ → Iʲ → Zⱼ₊₁ → 0` of its terms and cosyzygies, with `Z₀ ≅ X`. This file
composes their connecting maps in Tate cohomology.

## Main definitions

* `TauCeti.TateCohomology.cosyzygyδ`: the composite of the first `i + 1` connecting maps, from the
  Tate cohomology of the `(i + 1)`-st cosyzygy to that of the resolved representation.

## Main results

* `TauCeti.TateCohomology.cosyzygyδ_zero` and `TauCeti.TateCohomology.cosyzygyδ_succ`: the
  recursion for `cosyzygyδ`.

## References

* K. S. Brown, *Cohomology of Groups*, Chapter VI.
-/

public noncomputable section

universe u

open CategoryTheory Limits

namespace TauCeti.TateCohomology

variable {k G : Type u} [CommRing k] [Group G] [Fintype G] {n : ℕ}

/-- **The iterated connecting map of a coresolution.** For a coresolution `S` of `X = S.obj' 1`, the
composite `Ĥ^q(G, Zᵢ₊₁) ⟶ Ĥ^(q+1)(G, Zᵢ) ⟶ ⋯ ⟶ Ĥ^(q+i+1)(G, X)` of the connecting maps of the
short exact sequences `0 → Zⱼ → Iʲ → Zⱼ₊₁ → 0` for `j = i, …, 0`, where `Zⱼ` is the `j`-th cosyzygy
and `Z₀ ≅ X`. -/
def cosyzygyδ {S : ComposableArrows (Rep k G) (n + 1)} (hS : S.IsCoresolution) :
    ∀ (i : ℕ) (hi : i < n) (q r : ℤ) (_ : q + ((i : ℤ) + 1) = r),
      tateCohomology (S.cosyzygy (i + 1)) q ⟶ tateCohomology (S.obj' 1) r
  | 0, hi, q, r, h =>
    (_root_.TateCohomology.map_tateComplexFunctor_shortExact
      (hS.shortExact_cosyzygy 0 hi)).δ q r (by simpa using h : q + 1 = r) ≫
        (tateCohomologyFunctor r).map hS.cosyzygyZeroIso.hom
  | i + 1, hi, q, r, h =>
    _root_.TateCohomology.δ (hS.shortExact_cosyzygy (i + 1) hi) q ≫
      cosyzygyδ hS i (by omega) (q + 1) r (by omega)

variable {S : ComposableArrows (Rep k G) (n + 1)} (hS : S.IsCoresolution)

/-- The iterated connecting map from the first cosyzygy is the connecting map of
`0 → Z₀ → I⁰ → Z₁ → 0`, followed by the identification of `Z₀` with the resolved representation. -/
theorem cosyzygyδ_zero (hi : 0 < n) (q : ℤ) (h : q + (((0 : ℕ) : ℤ) + 1) = q + 1) :
    cosyzygyδ hS 0 hi q (q + 1) h =
      _root_.TateCohomology.δ (hS.shortExact_cosyzygy 0 hi) q ≫
        (tateCohomologyFunctor (q + 1)).map hS.cosyzygyZeroIso.hom :=
  -- `TateCohomology.δ hS n` is by definition the connecting map
  -- `(map_tateComplexFunctor_shortExact hS).δ n (n + 1) rfl` used in the zero case of `cosyzygyδ`.
  (rfl)

/-- The iterated connecting map from the `(i + 2)`-nd cosyzygy is the connecting map to the
`(i + 1)`-st one, followed by the iterated connecting map from there. -/
theorem cosyzygyδ_succ (i : ℕ) (hi : i + 1 < n) (q r : ℤ) (h : q + (((i + 1 : ℕ) : ℤ) + 1) = r) :
    cosyzygyδ hS (i + 1) hi q r h =
      _root_.TateCohomology.δ (hS.shortExact_cosyzygy (i + 1) hi) q ≫
        cosyzygyδ hS i (by omega) (q + 1) r (by omega) :=
  (rfl)

end TauCeti.TateCohomology
