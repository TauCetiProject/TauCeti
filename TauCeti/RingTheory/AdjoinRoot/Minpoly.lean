/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.RingTheory.IsAdjoinRoot

/-!
# Minimal polynomials of classes in `AdjoinRoot`

For polynomials `f` and `g` over a field `K`, the class `AdjoinRoot.mk f g` is the value `g(α)` at
the root `α` of `f`. Its minimal polynomial over `K` is the polynomial whose roots are the images
under `g` of the roots of `f` when `f` is irreducible: it divides `p` exactly when
`f ∣ p.comp g`, which for squarefree `f` says that `g` maps the roots of `f` into the roots of
`p`. It is irreducible of degree at most `deg f`.

## Main results

* `AdjoinRoot.minpoly_mk_dvd_iff`: `minpoly K (mk f g) ∣ p ↔ f ∣ p.comp g`.
* `AdjoinRoot.natDegree_minpoly_le`: for `f ≠ 0`, the minimal polynomial of any element of
  `AdjoinRoot f` has degree at most `f.natDegree`.
* `AdjoinRoot.irreducible_minpoly`: for `f` irreducible, the minimal polynomial of any element of
  `AdjoinRoot f` is irreducible.
* `IsAdjoinRootMonic.minpoly_root`: over any commutative ring, the minimal polynomial of the root
  of a presentation `h : IsAdjoinRootMonic S f` is `f`; `AdjoinRoot.minpoly_root_of_monic` is the
  case `S = AdjoinRoot f`.
-/

public section

open Polynomial

/-- Over any commutative ring, the minimal polynomial of the root of a presentation of `S` as
`R[X] ⧸ (f)` with `f` monic is `f` itself: no nonzero polynomial of smaller degree vanishes at
`h.root`, because `1, h.root, …, h.root ^ (deg f - 1)` is a basis. Unlike
`IsAdjoinRootMonic.minpoly_eq`, this needs no domain, integral closedness or irreducibility
hypotheses. -/
theorem IsAdjoinRootMonic.minpoly_root {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    {f : R[X]} (h : IsAdjoinRootMonic S f) : minpoly R h.root = f := by
  refine (minpoly.unique' R h.root h.monic h.aeval_root_self fun q hq ↦
    or_iff_not_imp_left.2 fun hq0 hroot ↦ ?_).symm
  exact (hq.trans_le degree_le_natDegree).not_ge (h.powerBasis.dim_le_degree_of_root hq0 hroot)

namespace AdjoinRoot

variable {K : Type*} [Field K]

/-- The minimal polynomial of `g(α)`, for the root `α` of `f`, divides `p` exactly when
`f ∣ p.comp g`, that is, when `p(g(α)) = 0` in `AdjoinRoot f`. For squarefree `f` this says that
`g` maps the roots of `f` into the roots of `p`. -/
theorem minpoly_mk_dvd_iff {f g p : K[X]} : minpoly K (mk f g) ∣ p ↔ f ∣ p.comp g := by
  rw [minpoly.dvd_iff, ← aeval_eq, ← aeval_comp, aeval_eq, mk_eq_zero]

/-- `g` maps the roots of `f` into the roots of the minimal polynomial of `g(α)`. -/
theorem dvd_minpoly_mk_comp (f g : K[X]) : f ∣ (minpoly K (mk f g)).comp g :=
  minpoly_mk_dvd_iff.1 dvd_rfl

/-- The minimal polynomial of an element of `AdjoinRoot f` has degree at most that of `f`. -/
theorem natDegree_minpoly_le {f : K[X]} (x : AdjoinRoot f) (hf : f ≠ 0) :
    (minpoly K x).natDegree ≤ f.natDegree :=
  have := (powerBasis hf).finite
  (minpoly.natDegree_le x).trans_eq ((powerBasis hf).finrank.trans (powerBasis_dim hf))

/-- For `f` irreducible, the minimal polynomial of an element of `AdjoinRoot f` is irreducible. -/
theorem irreducible_minpoly {f : K[X]} (x : AdjoinRoot f) (hf : Irreducible f) :
    Irreducible (minpoly K x) := by
  have := Fact.mk hf
  have := (powerBasis hf.ne_zero).finite
  exact minpoly.irreducible (Algebra.IsIntegral.isIntegral x)

/-- Over any commutative ring, the minimal polynomial of the adjoined root of a monic polynomial
`f` is `f` itself. Over a field this is `AdjoinRoot.minpoly_powerBasis_gen_of_monic`. -/
theorem minpoly_root_of_monic {R : Type*} [CommRing R] {f : R[X]} (hf : f.Monic) :
    minpoly R (root f) = f := by
  simpa using (AdjoinRoot.isAdjoinRootMonic f hf).minpoly_root

end AdjoinRoot
