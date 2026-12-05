/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Regular.Pi
public import TauCeti.RingTheory.Perfectoid.PadicTest

/-!
# The idempotent quotient of a `p`-adic test

Let `c` be a `p`-adic test over a commutative ring `R` (see
`TauCeti.RingTheory.Perfectoid.PadicTest`), with ring `S = ∏ i, Cell i`.

This file proves that `p` is a non-zero-divisor on the ring of a test and
constructs the quotient of a test by an idempotent:

* `p` is a non-zero-divisor on `S`
  (`TauCeti.PadicTest.isLeftRegular_p`): each cell is a domain and `p ≠ 0` in it.
  That `S` is a test ring is `TauCeti.PadicTest.isTestRing_prodRing`.
* For an idempotent `e ≠ 1` of `S` there is a map of
  `p`-adic tests `c ⟶ d` that is the quotient by the ideal `(e)` and is universal
  among maps of tests killing `e` (`TauCeti.PadicTest.exists_quotient`).
  The quotient test keeps exactly the cells at which `e` is not `1`; at such a
  cell the idempotent `e` is `0`, since a cell is a domain.

## References

* `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/PadicComparison/Descent/TestCovers.lean` (declarations
  `New.Variety.PadicTest.isLeftRegular_p`,
  `New.Variety.PadicTest.exists_isQuotientByElem`); Apache 2.0, Copyright 2026 Anthropic,
  PBC. The statements are adapted from there, with the base `O_C` generalized
  to a commutative ring `R`, following `TauCeti.PadicTest`.
-/

public section

universe u

open CategoryTheory Ideal

namespace TauCeti

namespace PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (c : PadicTest p R)

attribute [instance] nonempty commRing isCell

/-- Multiplication by `p` is injective on the ring of a `p`-adic test: each cell
is a domain in which `p ≠ 0`. -/
theorem isLeftRegular_p : IsLeftRegular (p : c.ProdRing) :=
  Pi.isLeftRegular_iff.mpr fun i ↦
    (IsRegular.of_ne_zero (IsCell.p_ne_zero (p := p) (V := c.Cell i))).left

/-! ### The quotient of a test by an idempotent -/

/-- The index type of the restriction of a `p`-adic test to the cells at which
an element `e` is not `1`: the indices at which `e` is not `1`. -/
abbrev QuotientIndex (e : c.ProdRing) : Type u := { i // e i ≠ 1 }

/-- The restriction of a `p`-adic test `c` to the cells at which an element
`e ≠ 1` of its ring is not `1`: the `p`-adic test whose cells are the cells of
`c` at which `e` is not `1`. When `e` is idempotent, its ring is the quotient
of the ring of `c` by the ideal `(e)`, by `TauCeti.PadicTest.exists_quotient`. -/
@[expose]
def restrictNeOne (e : c.ProdRing) (he_ne : e ≠ 1) :
    PadicTest p R where
  Index := c.QuotientIndex e
  Cell i := c.Cell i.val
  nonempty := by
    by_contra hcon
    exact he_ne (funext fun i ↦ by
      by_contra hi
      exact hcon ⟨⟨i, hi⟩⟩)
  structureMap :=
    (RingHom.pi fun i : c.QuotientIndex e ↦ Pi.evalRingHom c.Cell i.val).comp
      c.structureMap

/-- The restriction map from the ring of a `p`-adic test to the ring of its
restriction to the cells at which an element `e ≠ 1` is not `1`, as an
`R`-algebra map: the projection onto those cells. -/
@[expose]
def restrictNeOneHom (e : c.ProdRing) (he_ne : e ≠ 1) :
    c.ProdRing →ₐ[R] (c.restrictNeOne e he_ne).ProdRing where
  toRingHom := RingHom.pi fun i : c.QuotientIndex e ↦ Pi.evalRingHom c.Cell i.val
  commutes' _r := rfl

@[simp]
theorem restrictNeOneHom_apply (e : c.ProdRing)
    (he_ne : e ≠ 1) (x : c.ProdRing) (i : c.QuotientIndex e) :
    c.restrictNeOneHom e he_ne x i = x i.val :=
  rfl

/-- The restriction map kills an idempotent `e`: at every cell of the
restriction, the idempotent is `0`. -/
theorem restrictNeOneHom_self (e : c.ProdRing) (he : IsIdempotentElem e)
    (he_ne : e ≠ 1) : c.restrictNeOneHom e he_ne e = 0 :=
  funext fun i ↦
    eq_zero_of_mul_eq_self_left i.property (congrFun he.eq i.val)

/-- The restriction map is surjective: a family on the cells of the
restriction extends by `0` to the whole product. -/
theorem restrictNeOneHom_surjective (e : c.ProdRing)
    (he_ne : e ≠ 1) :
    Function.Surjective (c.restrictNeOneHom e he_ne) := by
  classical
  intro y
  refine ⟨fun i ↦ if hi : e i ≠ 1 then y (⟨i, hi⟩ : c.QuotientIndex e) else 0,
    funext fun j ↦ ?_⟩
  -- The `change` re-types the index `j` from `(c.restrictNeOne e he_ne).Index`
  -- to `c.QuotientIndex e`: without it, `rw [restrictNeOneHom_apply]` finds no
  -- occurrence of its pattern in the goal, since the two index types are only
  -- definitionally equal.
  change c.restrictNeOneHom e he_ne
      (fun i ↦ if hi : e i ≠ 1 then y (⟨i, hi⟩ : c.QuotientIndex e) else 0)
      (⟨j.val, j.property⟩ : c.QuotientIndex e) = y (⟨j.val, j.property⟩ : c.QuotientIndex e)
  rw [restrictNeOneHom_apply]
  exact dite_eq_left j.property

/-- The kernel of the restriction map by an element `e ≠ 1` is contained in the
ideal `(e)`: an element vanishing at every cell where `e` is not `1` is a
multiple of `e`. -/
theorem ker_restrictNeOneHom_le (e : c.ProdRing)
    (he_ne : e ≠ 1) :
    RingHom.ker (c.restrictNeOneHom e he_ne).toRingHom ≤ Ideal.span {e} := by
  intro x hx
  rw [RingHom.mem_ker] at hx
  refine mem_span_singleton'.mpr ⟨x, funext fun i ↦ ?_⟩
  by_cases hi : e i = 1
  · rw [Pi.mul_apply, hi, mul_one]
  · have hxi : x i = 0 := congrFun hx (⟨i, hi⟩ : c.QuotientIndex e)
    rw [Pi.mul_apply, hxi, zero_mul]

/-- For an idempotent `e`, the kernel of the restriction map is exactly the
ideal `(e)`: the restriction map is the quotient by `(e)`. -/
theorem ker_restrictNeOneHom (e : c.ProdRing) (he : IsIdempotentElem e)
    (he_ne : e ≠ 1) :
    RingHom.ker (c.restrictNeOneHom e he_ne).toRingHom = Ideal.span {e} :=
  le_antisymm (c.ker_restrictNeOneHom_le e he_ne)
    ((span_singleton_le_iff_mem _).mpr
      (RingHom.mem_ker.mpr (c.restrictNeOneHom_self e he he_ne)))

/-- The universal property of the restriction map: every `R`-algebra map out of
the ring of `c` that kills `e` factors through the restriction map uniquely. -/
theorem exists_unique_comp_restrictNeOneHom (e : c.ProdRing) (he_ne : e ≠ 1)
    {d' : PadicTest p R} (g : c.ProdRing →ₐ[R] d'.ProdRing) (hg : g e = 0) :
    ∃! g₀ : (c.restrictNeOne e he_ne).ProdRing →ₐ[R] d'.ProdRing,
      g₀.comp (c.restrictNeOneHom e he_ne) = g := by
  have hker : RingHom.ker (c.restrictNeOneHom e he_ne).toRingHom ≤
      RingHom.ker g.toRingHom :=
    (c.ker_restrictNeOneHom_le e he_ne).trans
      ((span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr hg))
  obtain ⟨g₀, h_fac⟩ :
      ∃ g₀ : (c.restrictNeOne e he_ne).ProdRing →ₐ[R] d'.ProdRing,
        g₀.comp (c.restrictNeOneHom e he_ne) = g :=
    ⟨_, AlgHom.liftOfSurjective_comp _ (c.restrictNeOneHom_surjective e he_ne) g hker⟩
  exact ⟨g₀, h_fac, fun g' hg' ↦
    (AlgHom.cancel_right (c.restrictNeOneHom_surjective e he_ne)).mp
      (hg'.trans h_fac.symm)⟩

/-- **The quotient of a `p`-adic test by an idempotent.** For
an idempotent `e ≠ 1` of the ring of a `p`-adic test `c`, there is a map of
`p`-adic tests `c ⟶ d` (a map of tests is an `R`-algebra map of the rings, by
the category instance of `TauCeti.PadicTest`) that kills `e`, is surjective with kernel
contained in the ideal `(e)` — so its ring is the quotient by `(e)` — and is
universal among maps of tests killing `e`: every such map factors through it
uniquely. This is the `exists_quotient` clause of
`CategoryTheory.HasPartitions` for the category of `p`-adic tests with its
ring functor `TauCeti.PadicTest.ringFunctor`. -/
theorem exists_quotient (e : c.ProdRing) (he : IsIdempotentElem e) (he_ne : e ≠ 1) :
    ∃ (d : PadicTest p R) (f : c.ProdRing →ₐ[R] d.ProdRing),
      f e = 0 ∧ Function.Surjective f ∧ RingHom.ker f.toRingHom ≤ Ideal.span {e} ∧
        ∀ (d' : PadicTest p R) (g : c.ProdRing →ₐ[R] d'.ProdRing), g e = 0 →
          ∃! g₀ : d.ProdRing →ₐ[R] d'.ProdRing, g₀.comp f = g :=
  ⟨c.restrictNeOne e he_ne, c.restrictNeOneHom e he_ne,
    c.restrictNeOneHom_self e he he_ne,
    c.restrictNeOneHom_surjective e he_ne,
    c.ker_restrictNeOneHom_le e he_ne,
    fun _d' g hg ↦ c.exists_unique_comp_restrictNeOneHom e he_ne g hg⟩

end PadicTest

end TauCeti
