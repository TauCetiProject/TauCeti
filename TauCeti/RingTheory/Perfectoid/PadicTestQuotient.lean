/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PadicTest

/-!
# Tilting `p`-adic tests: the idempotent quotient

Let `c` be a `p`-adic test over a commutative ring `R` (see
`TauCeti.RingTheory.Perfectoid.PadicTest`), with ring `S = ∏ i, Cell i`.

This file proves statements about `p`-adic tests that are specializations
of the general integral-perfectoid theory already in the library:

* `p` is a non-zero-divisor on `S`
  (`TauCeti.PadicTest.isLeftRegular_p`): each cell is a domain and `p ≠ 0` in it.
  That `S` is a test ring is `TauCeti.PadicTest.isTestRing_prodRing`.
* For an idempotent `e ≠ 1` of `S` there is a map of
  `p`-adic tests `c ⟶ d` that is the quotient by the ideal `(e)` and is universal
  among maps of tests killing `e` (`TauCeti.PadicTest.exists_isQuotientByElem`).
  The quotient test keeps exactly the cells at which `e` is not `1`; at such a
  cell the idempotent `e` is `0`, since a cell is a domain.
* The tilt of `S` is the product of the tilts of the
  cells (`TauCeti.PadicTest.tiltPiEquiv`), the specialization of
  `TauCeti.PreTilt.piEquiv`.

Related statements are already in the library in general form, for arbitrary
integral perfectoid rings: the analogous tensor-product isomorphism is
`TauCeti.PreTilt.tensorWittVectorEquiv` (over a general base `R`, with
`A_inf = W(R♭)`), the analogous bijection on algebra maps is
`TauCeti.PreTilt.wittVectorAlgHomEquiv` together with
`TauCeti.WittVector.adicLiftEquiv`, and full faithfulness of tilting for
integral perfectoid rings is in
`TauCeti.RingTheory.Perfectoid.Integral.FullyFaithful`.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, Publ. Math.
  IHÉS 128 (2018), Lemma 3.10.
* `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/PadicComparison/Descent/TestCovers.lean` (declarations
  `New.Variety.PadicTest.isLeftRegular_p`,
  `New.Variety.PadicTest.exists_isQuotientByElem`,
  `New.Variety.PadicTest.tiltPiEquiv`); Apache 2.0, Copyright 2026 Anthropic,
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
theorem isLeftRegular_p : IsLeftRegular (p : c.ProdRing) := by
  intro b c' h
  funext i
  have hi := congrFun h i
  simp only [Pi.mul_apply, Pi.natCast_apply] at hi
  exact mul_left_cancel₀ (IsCell.p_ne_zero (p := p) (V := c.Cell i)) hi

/-- The tilt of the ring of a `p`-adic test is the product of the tilts of its
cells, by the projections: the specialization of
`TauCeti.PreTilt.piEquiv`. -/
noncomputable def tiltPiEquiv : c.TiltRing ≃+* ∀ i : c.Index, PreTilt (c.Cell i) p :=
  PreTilt.piEquiv p

/-- The `i`-th cell of the tilt of a `p`-adic test, under `tiltPiEquiv`, is the
image of the tilt under the `i`-th projection. -/
@[simp]
theorem tiltPiEquiv_apply (x : c.TiltRing) (i : c.Index) :
    c.tiltPiEquiv x i = PreTilt.map p (Pi.evalRingHom (c.Cell) i) x :=
  PreTilt.piEquiv_apply x i

/-! ### The quotient of a test by an idempotent -/

/-- The index type of the quotient of a `p`-adic test by an idempotent `e`:
the indices at which `e` is not `1`. -/
abbrev QuotientIndex (e : c.ProdRing) : Type u := { i // e i ≠ 1 }

/-- The quotient of a `p`-adic test `c` by an idempotent `e ≠ 1` of its ring:
the `p`-adic test whose cells are the cells of `c` at which `e` is not `1`
(at such a cell, `e` is `0`). Its ring is the quotient of the ring of `c` by
the ideal `(e)`, by `TauCeti.PadicTest.exists_isQuotientByElem`. -/
@[expose]
def quotientByIdempotent (e : c.ProdRing) (_he : IsIdempotentElem e) (he_ne : e ≠ 1) :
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

/-- The quotient map from the ring of a `p`-adic test to the ring of its
quotient by an idempotent, as an `R`-algebra map: the projection onto the
cells at which the idempotent is not `1`. -/
@[expose]
def quotientByIdempotentHom (e : c.ProdRing) (he : IsIdempotentElem e) (he_ne : e ≠ 1) :
    c.ProdRing →ₐ[R] (c.quotientByIdempotent e he he_ne).ProdRing where
  toRingHom := RingHom.pi fun i : c.QuotientIndex e ↦ Pi.evalRingHom c.Cell i.val
  commutes' _r := rfl

@[simp]
theorem quotientByIdempotentHom_apply (e : c.ProdRing) (he : IsIdempotentElem e)
    (he_ne : e ≠ 1) (x : c.ProdRing) (i : c.QuotientIndex e) :
    c.quotientByIdempotentHom e he he_ne x i = x i.val :=
  rfl

/-- The quotient map by an idempotent kills the idempotent: at every cell of
the quotient test, the idempotent is `0`. -/
theorem quotientByIdempotentHom_apply_e (e : c.ProdRing) (he : IsIdempotentElem e)
    (he_ne : e ≠ 1) : c.quotientByIdempotentHom e he he_ne e = 0 :=
  funext fun i ↦
    eq_zero_of_mul_eq_self_left i.property (congrFun he.eq i.val)

/-- The quotient map by an idempotent is surjective: a family on the cells of
the quotient test extends by `0` to the whole product. -/
theorem quotientByIdempotentHom_surjective (e : c.ProdRing) (he : IsIdempotentElem e)
    (he_ne : e ≠ 1) :
    Function.Surjective (c.quotientByIdempotentHom e he he_ne) := by
  classical
  intro y
  refine ⟨fun i ↦ if hi : e i ≠ 1 then y (⟨i, hi⟩ : c.QuotientIndex e) else 0,
    funext fun j ↦ ?_⟩
  let j' : c.QuotientIndex e := j
  -- The goal is the value of the quotient map at the cell `j`; rewriting with
  -- `quotientByIdempotentHom_apply` reduces it to the extension-by-`0`
  -- definition, where the `if` resolves by `j'`s defining property. The final
  -- `rfl` closes the resulting definitional equality of the two `if` branches.
  change c.quotientByIdempotentHom e he he_ne
      (fun i ↦ if hi : e i ≠ 1 then y (⟨i, hi⟩ : c.QuotientIndex e) else 0) j' = y j'
  rw [quotientByIdempotentHom_apply]
  simp [j'.property]
  rfl

/-- The kernel of the quotient map by an idempotent `e` is contained in the
ideal `(e)`: an element vanishing at every cell where `e` is not `1` is a
multiple of `e`. -/
theorem ker_quotientByIdempotentHom_le (e : c.ProdRing) (he : IsIdempotentElem e)
    (he_ne : e ≠ 1) :
    RingHom.ker (c.quotientByIdempotentHom e he he_ne).toRingHom ≤ Ideal.span {e} := by
  intro x hx
  rw [RingHom.mem_ker] at hx
  refine mem_span_singleton'.mpr ⟨x, funext fun i ↦ ?_⟩
  by_cases hi : e i = 1
  · rw [Pi.mul_apply, hi, mul_one]
  · have hxi : x i = 0 := congrFun hx (⟨i, hi⟩ : c.QuotientIndex e)
    rw [Pi.mul_apply, hxi, zero_mul]

/-- **The quotient of a `p`-adic test by an idempotent.** For
an idempotent `e ≠ 1` of the ring of a `p`-adic test `c`, there is a map of
`p`-adic tests `c ⟶ d` (a map of tests is an `R`-algebra map of the rings, by
the category instance of `TauCeti.PadicTest`) that kills `e`, is surjective with kernel
contained in the ideal `(e)` — so its ring is the quotient by `(e)` — and is
universal among maps of tests killing `e`: every such map factors through it
uniquely. This is the `exists_quotient` clause of
`CategoryTheory.HasPartitions` for the category of `p`-adic tests with its
ring functor `TauCeti.PadicTest.ringFunctor`. -/
theorem exists_isQuotientByElem (e : c.ProdRing) (he : IsIdempotentElem e) (he_ne : e ≠ 1) :
    ∃ (d : PadicTest p R) (f : c.ProdRing →ₐ[R] d.ProdRing),
      f e = 0 ∧ Function.Surjective f ∧ RingHom.ker f.toRingHom ≤ Ideal.span {e} ∧
        ∀ (d' : PadicTest p R) (g : c.ProdRing →ₐ[R] d'.ProdRing), g e = 0 →
          ∃! g₀ : d.ProdRing →ₐ[R] d'.ProdRing, g₀.comp f = g := by
  refine ⟨c.quotientByIdempotent e he he_ne, c.quotientByIdempotentHom e he he_ne,
    c.quotientByIdempotentHom_apply_e e he he_ne,
    c.quotientByIdempotentHom_surjective e he he_ne,
    c.ker_quotientByIdempotentHom_le e he he_ne, fun d' g hg ↦ ?_⟩
  have hker : RingHom.ker (c.quotientByIdempotentHom e he he_ne).toRingHom ≤
      RingHom.ker g.toRingHom :=
    (c.ker_quotientByIdempotentHom_le e he he_ne).trans
      ((span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr hg))
  obtain ⟨g₀, h_fac⟩ :
      ∃ g₀ : (c.quotientByIdempotent e he he_ne).ProdRing →ₐ[R] d'.ProdRing,
        g₀.comp (c.quotientByIdempotentHom e he he_ne) = g :=
    ⟨_, AlgHom.liftOfSurjective_comp _ (c.quotientByIdempotentHom_surjective e he he_ne) g hker⟩
  exact ⟨g₀, h_fac, fun g' hg' ↦
    (AlgHom.cancel_right (c.quotientByIdempotentHom_surjective e he he_ne)).mp
      (hg'.trans h_fac.symm)⟩

end PadicTest

end TauCeti
