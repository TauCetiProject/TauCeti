/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SemidirectProduct.TwistedRoot
public import TauCeti.RepresentationTheory.Induction.ClassFunction
import TauCeti.RepresentationTheory.Induction.TwistedRoot

/-!
# Shintani descent commutes with induction

Let a group `Q` act on a finite group `N` through `φ : Q →* MulAut N`, let `σ : Q`, and let
`ρ` be a twisted root function for `σ` (`MonoidHom.IsTwistedRoot`), so that the roots
`inl (ρ γ) * inr σ` of the points `γ` fixed by `φ σ` parametrize the coset of `σ` in `N ⋊[φ] Q` up
to conjugation by `N`. A function on `N ⋊[φ] Q` descends to a function on the fixed points `N^σ`
when its value at every `g` over `σ` is the value at `γ` with `g ^ orderOf σ = inl γ`
(`MonoidHom.DescendsOnCoset`).

Let `B` be a subgroup of `N` stable under the action of `Q` that contains the root `ρ γ` of each of
its fixed points `γ`, and let `P = B ⋊ Q` be the finite-index subgroup of `N ⋊[φ] Q` consisting of
the elements `g` with `g.left ∈ B`. This file proves that descent commutes with induction: if a
class function `Ψ` on `P` descends over the coset of `σ` to `X` on the fixed points
`B^σ = B ∩ N^σ`, then the class function induced from `Ψ` on `N ⋊[φ] Q` descends to the class
function induced from `X` on `N^σ`.

In Shintani descent `N = GL_n(k')`, `Q = Gal(k'/k)` for finite fields `k ⊆ k'`, `N^σ = GL_n(k₀)`
for the fixed field `k₀` of `σ`, and `B` is a group of block upper triangular matrices, whose
roots are block upper triangular as they are polynomials in the matrix; the theorem says that
parabolic induction commutes with descent.

## Main results

* `MonoidHom.IsTwistedRoot.descendsOnCoset_indClassFun`: induction from `P` to `N ⋊[φ] Q` and
  from `B^σ` to `N^σ` commutes with descent over the coset of `σ`.

## Implementation notes

The theorem is `MonoidHom.IsTwistedRoot.indClassFun_eq` (in
`TauCeti.RepresentationTheory.Induction.TwistedRoot`), which compares the two coset sums directly
over any additive commutative monoid, applied at every element over `σ`; the hypothesis that `Ψ`
descends to `X` supplies its value at the chosen roots.

## References

* T. Shintani, *Two remarks on irreducible characters of finite general linear groups*,
  J. Math. Soc. Japan 28 (1976), 396–414.
* The statement follows `New.DescendsOnCoset.induce`,
  `New.IsRootChoice.descendsOnCoset_comp` and `New.DescendsTo.induceClassFn_parabolic`
  in `src/Lib/LocalGL/Shintani/CosetRootChoice.lean` and
  `src/Lib/LocalGL/Shintani/CosetDescent.lean` of https://github.com/lsernau/grh-lean at
  commit 72fead102f663d5c7a407964a13dc0cf9d977207 (Apache 2.0, Copyright 2026 Anthropic, PBC);
  the theorem it is proved from, `MonoidHom.IsTwistedRoot.indClassFun_eq`, is adapted from the
  first of them.
-/

public section

namespace MonoidHom.IsTwistedRoot

variable {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N} {σ : Q}
  {ρ : TauCeti.fixedSubgroup (φ σ).toMonoidHom → N} {k : Type*} [AddCommMonoid k]
  {B : Subgroup N} {P : Subgroup (N ⋊[φ] Q)} {Ψ : P → k}
  {X : B.subgroupOf (TauCeti.fixedSubgroup (φ σ).toMonoidHom) → k}

/-- **Shintani descent commutes with induction.** Let `N` be finite, `ρ` a twisted root function
for `σ`, `B` a subgroup of `N` that contains `ρ γ` for every fixed point `γ ∈ B`, and `P` a
finite-index subgroup of `N ⋊[φ] Q` whose elements are the `g` with `g.left ∈ B` (so `P = B ⋊ Q`).
Let `Ψ` be a class function on `P` that descends over the coset of `σ` to `X` on `B ∩ N^σ`:
`Ψ g = X γ` whenever `g` lies over `σ` and `g ^ orderOf σ = inl γ`. Then the class function induced
from `Ψ` on `N ⋊[φ] Q` descends over the coset of `σ` to the class function induced from `X` on
`N^σ`. -/
theorem descendsOnCoset_indClassFun [Finite N] [P.FiniteIndex]
    (h : φ.IsTwistedRoot σ ρ)
    (hρ : ∀ γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom, (γ : N) ∈ B → ρ γ ∈ B)
    (hP : ∀ g, g ∈ P ↔ g.left ∈ B) (hΨ : ∀ y c : P, Ψ (c * y * c⁻¹) = Ψ y)
    (hX : ∀ (g : P) (γ : B.subgroupOf (TauCeti.fixedSubgroup (φ σ).toMonoidHom)),
      (g : N ⋊[φ] Q).right = σ →
        (g : N ⋊[φ] Q) ^ orderOf σ =
          SemidirectProduct.inl ((γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom) : N) →
          Ψ g = X γ) :
    φ.DescendsOnCoset σ (P.indClassFun Ψ)
      ((B.subgroupOf (TauCeti.fixedSubgroup (φ σ).toMonoidHom)).indClassFun X) :=
  MonoidHom.descendsOnCoset_iff_forall.2 fun _ _ hs hpow ↦ h.indClassFun_eq hP hρ hΨ
    (fun δ ↦ hX _ δ (by simp) (h.inl_mul_inr_pow_orderOf _)) hs hpow

end MonoidHom.IsTwistedRoot
