/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PadicTest.Basic

/-!
# The idempotent quotient of a `p`-adic test

Let `c` be a `p`-adic test over a commutative ring `R` (see
`TauCeti.RingTheory.Perfectoid.PadicTest.Basic`), with ring `S = ∏ i, Cell i`.

This file constructs the quotient of a test by an idempotent. (That `p` is a
non-zero-divisor on `S` is `TauCeti.PadicTest.natCast_mem_nonZeroDivisors_prodRing`,
proved in `TauCeti.RingTheory.Perfectoid.PadicTest.Tilt`, and that `S` is a test
ring is `TauCeti.PadicTest.isTestRing_prodRing`.)
* For an idempotent `e ≠ 1` of `S` there is a map of
  `p`-adic tests `c ⟶ d` that is the quotient by the ideal `(e)` and is universal
  among maps of tests killing `e` (`TauCeti.PadicTest.exists_quotient`).
  The quotient test keeps exactly the cells at which `e` is not `1`; at such a
  cell the idempotent `e` is `0`, since a cell is a domain.

## References

* `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/PadicComparison/Descent/TestCovers.lean` (declaration
  `New.Variety.PadicTest.exists_isQuotientByElem`); Apache 2.0, Copyright 2026 Anthropic,
  PBC. The statement is adapted from there, with the base `O_C` generalized
  to a commutative ring `R`, following `TauCeti.PadicTest`.
-/

public section

universe u

open CategoryTheory Ideal

namespace TauCeti

namespace PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (c : PadicTest p R)

attribute [instance] nonempty commRing isCell

/-! ### The quotient of a test by an idempotent -/

/-- The index type of the restriction of a `p`-adic test to the cells at which
an element `e` is not `1`: the indices at which `e` is not `1`. -/
abbrev restrictNeOneIndex (e : c.ProdRing) : Type u := { i // e i ≠ 1 }

/-- The restriction of a `p`-adic test `c` to the cells at which an element
`e ≠ 1` of its ring is not `1`: the `p`-adic test whose cells are the cells of
`c` at which `e` is not `1`. When `e` is idempotent, its ring is the quotient
of the ring of `c` by the ideal `(e)`: the restriction map onto it is
surjective with kernel `(e)`, by `TauCeti.PadicTest.restrictNeOneHom_surjective`
and `TauCeti.PadicTest.ker_restrictNeOneHom`. -/
@[expose]
def restrictNeOne (e : c.ProdRing) (he_ne : e ≠ 1) :
    PadicTest p R where
  Index := c.restrictNeOneIndex e
  Cell i := c.Cell i.val
  nonempty := by
    by_contra hcon
    exact he_ne (funext fun i ↦ by
      by_contra hi
      exact hcon ⟨⟨i, hi⟩⟩)
  structureMap :=
    (RingHom.pi fun i : c.restrictNeOneIndex e ↦ Pi.evalRingHom c.Cell i.val).comp
      c.structureMap

/-- The restriction map from the ring of a `p`-adic test to the ring of its
restriction to the cells at which an element `e ≠ 1` is not `1`, as an
`R`-algebra map: the projection onto those cells. -/
def restrictNeOneHom (e : c.ProdRing) (he_ne : e ≠ 1) :
    c.ProdRing →ₐ[R] (c.restrictNeOne e he_ne).ProdRing where
  toRingHom := RingHom.pi fun i : c.restrictNeOneIndex e ↦ Pi.evalRingHom c.Cell i.val
  commutes' _r := rfl

@[simp]
theorem restrictNeOneHom_apply (e : c.ProdRing)
    (he_ne : e ≠ 1) (x : c.ProdRing) (i : (c.restrictNeOne e he_ne).Index) :
    c.restrictNeOneHom e he_ne x i = x i.val :=
  (rfl)

/-- The restriction map is, as a function, the restriction of a family of
cells to the cells at which `e` is not `1`. -/
theorem coe_restrictNeOneHom (e : c.ProdRing) (he_ne : e ≠ 1) :
    ⇑(c.restrictNeOneHom e he_ne) =
      Subtype.restrict (β := c.Cell) (fun i ↦ e i ≠ 1) := by
  funext x i
  rw [restrictNeOneHom_apply]
  exact (Subtype.restrict_apply x (fun i ↦ e i ≠ 1) i).symm

/-- The restriction map kills an idempotent `e`: at every cell of the
restriction, the idempotent is `0`. -/
theorem restrictNeOneHom_self (e : c.ProdRing) (he : IsIdempotentElem e)
    (he_ne : e ≠ 1) : c.restrictNeOneHom e he_ne e = 0 :=
  funext fun i ↦ by
    rw [restrictNeOneHom_apply, Pi.zero_apply]
    have h := congrFun he.eq i.val
    rw [Pi.mul_apply] at h
    exact eq_zero_of_mul_eq_self_left i.property h

/-- The restriction map is surjective: a family on the cells of the
restriction extends to the whole product. -/
theorem restrictNeOneHom_surjective (e : c.ProdRing)
    (he_ne : e ≠ 1) :
    Function.Surjective (c.restrictNeOneHom e he_ne) := by
  rw [coe_restrictNeOneHom]
  exact Subtype.surjective_restrict (β := c.Cell) (fun i ↦ e i ≠ 1)

/-- The kernel of the restriction map by an element `e ≠ 1` is contained in the
ideal `(e)`: an element vanishing at every cell where `e` is not `1` is a
multiple of `e`. -/
theorem ker_restrictNeOneHom_le (e : c.ProdRing)
    (he_ne : e ≠ 1) :
    RingHom.ker (c.restrictNeOneHom e he_ne).toRingHom ≤ Ideal.span {e} := by
  intro x hx
  rw [RingHom.mem_ker] at hx
  have hx2 : (c.restrictNeOneHom e he_ne) x = 0 := by simpa using hx
  refine mem_span_singleton'.mpr ⟨x, funext fun i ↦ ?_⟩
  by_cases hi : e i = 1
  · rw [Pi.mul_apply, hi, mul_one]
  · have hxi : x i = 0 := by
      have hxi := congrFun hx2 (⟨i, hi⟩ : (c.restrictNeOne e he_ne).Index)
      -- The application here is via the AlgHom coercion; `restrictNeOneHom_apply` computes it.
      rw [c.restrictNeOneHom_apply e he_ne x ⟨i, hi⟩] at hxi
      exact hxi
    rw [Pi.mul_apply, hxi, zero_mul]

/-- For an idempotent `e`, the kernel of the restriction map is exactly the
ideal `(e)`: the restriction map is the quotient by `(e)`. -/
theorem ker_restrictNeOneHom (e : c.ProdRing) (he : IsIdempotentElem e)
    (he_ne : e ≠ 1) :
    RingHom.ker (c.restrictNeOneHom e he_ne).toRingHom = Ideal.span {e} :=
  le_antisymm (c.ker_restrictNeOneHom_le e he_ne)
    ((span_singleton_le_iff_mem _).mpr
      (RingHom.mem_ker.mpr (c.restrictNeOneHom_self e he he_ne)))

/-- The universal property of the restriction map: every `R`-algebra map from
the ring of `c` to a commutative `R`-algebra that kills `e` factors
through the restriction map uniquely. -/
theorem exists_unique_comp_restrictNeOneHom (e : c.ProdRing) (he_ne : e ≠ 1)
    {A : Type*} [CommRing A] [Algebra R A] (g : c.ProdRing →ₐ[R] A) (hg : g e = 0) :
    ∃! g₀ : (c.restrictNeOne e he_ne).ProdRing →ₐ[R] A,
      g₀.comp (c.restrictNeOneHom e he_ne) = g := by
  have hker : RingHom.ker (c.restrictNeOneHom e he_ne).toRingHom ≤
      RingHom.ker g.toRingHom :=
    (c.ker_restrictNeOneHom_le e he_ne).trans
      ((span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr hg))
  obtain ⟨g₀, h_fac⟩ :
      ∃ g₀ : (c.restrictNeOne e he_ne).ProdRing →ₐ[R] A,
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
