/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.RingTheory.IsAdjoinRoot
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.FieldTheory.IntermediateField.Adjoin.Finrank

/-!
# Minimal polynomials of classes in `AdjoinRoot`

For polynomials `f` and `g` over a field `K`, the class `AdjoinRoot.mk f g` is the value `g(α)` at
the root `α` of `f`. Its minimal polynomial over `K` is the polynomial whose roots are the images
under `g` of the roots of `f` when `f` is irreducible: it divides `p` exactly when
`f ∣ p.comp g`, which for squarefree `f` says that `g` maps the roots of `f` into the roots of
`p`. It is irreducible of degree at most `deg f`.

## Main results

* `IntermediateField.exists_algEquiv_quotient_minpoly`: if `x` generates `E / F` and has minimal
  polynomial `π`, then `F[X] ⧸ (π) ≃ₐ[F] E`, with the class of `X` going to `x`.
* `AdjoinRoot.minpoly_mk_dvd_iff`: `minpoly K (mk f g) ∣ p ↔ f ∣ p.comp g`.
* `AdjoinRoot.natDegree_minpoly_le`: for `f ≠ 0`, the minimal polynomial of any element of
  `AdjoinRoot f` has degree at most `f.natDegree`.
* `AdjoinRoot.irreducible_minpoly`: for `f` irreducible, the minimal polynomial of any element of
  `AdjoinRoot f` is irreducible.
* `IsAdjoinRootMonic.minpoly_root`: over any commutative ring, the minimal polynomial of the root
  of a presentation `h : IsAdjoinRootMonic S f` is `f`; `AdjoinRoot.minpoly_root_of_monic` is the
  case `S = AdjoinRoot f`.
* `Polynomial.isField_of_irreducible_of_aeval_eq_zero`: a nonzero finite `K`-algebra of dimension
  at most `deg f` in which the irreducible polynomial `f` has a root is a field, namely
  `K[X] ⧸ (f)`.
* `AdjoinRoot.norm_mk_minpoly_pow` computes the norm of a polynomial evaluated in any
  extension from its norm modulo the minimal polynomial.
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

namespace IntermediateField

/-- The canonical equivalence from the minimal-polynomial quotient to the simple extension
sends the class of a polynomial to its value at the generator. -/
@[simp] theorem adjoinRootEquivAdjoin_mk {F E : Type*} [Field F] [Field E] [Algebra F E] {x : E}
    (hx : IsIntegral F x) (f : F[X]) :
    adjoinRootEquivAdjoin F hx (AdjoinRoot.mk (minpoly F x) f) =
      aeval (AdjoinSimple.gen F x) f := by
  rw [← AdjoinRoot.aeval_eq, ← adjoinRootEquivAdjoin_apply_root F hx]
  exact (aeval_algHom_apply (adjoinRootEquivAdjoin F hx).toAlgHom _ f).symm

/-- If `x` generates `E / F` and has minimal polynomial `π`, then there is an isomorphism
`F[X] ⧸ (π) ≃ E` over `F` sending the class of `X` to `x`. This is Mathlib's
`IsAdjoinRoot.mkOfPrimitiveElement`, for the quotient itself rather than for `AdjoinRoot π`. -/
theorem exists_algEquiv_quotient_minpoly {F E : Type*} [Field F] [Field E] [Algebra F E] {x : E}
    (hx : IsIntegral F x) (h : F⟮x⟯ = ⊤) :
    ∃ e : (F[X] ⧸ Ideal.span {minpoly F x}) ≃ₐ[F] E, e (Ideal.Quotient.mk _ X) = x :=
  -- `AdjoinRoot.root f` is by definition the class of `X`.
  ⟨(IsAdjoinRoot.mkOfPrimitiveElement hx h).adjoinRootAlgEquiv,
    (IsAdjoinRoot.adjoinRootAlgEquiv_apply_root _).trans (IsAdjoinRoot.mkOfAdjoinEqTop_root _ _)⟩

end IntermediateField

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

/-- If an irreducible polynomial `f` over a field `K` has a root in a nonzero `K`-algebra `A` of
finite dimension at most `deg f`, then `A` is a field: the homomorphism from `K[X] ⧸ (f)` to `A`
given by the root is an isomorphism. -/
theorem _root_.Polynomial.isField_of_irreducible_of_aeval_eq_zero {A : Type*} [Ring A]
    [Algebra K A] [Nontrivial A] [Module.Finite K A] {f : K[X]} (hf : Irreducible f) {a : A}
    (ha : aeval a f = 0) (hA : Module.finrank K A ≤ f.natDegree) : IsField A := by
  have := Fact.mk hf
  -- `liftAlgHom` needs a commutative target; by definition `AdjoinRoot f` is this quotient.
  let φ : AdjoinRoot f →ₐ[K] A := Ideal.Quotient.liftₐ (Ideal.span {f}) (aeval a) fun p hp ↦ by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    rw [map_mul, ha, zero_mul]
  have := (powerBasis hf.ne_zero).finite
  have hdim : Module.finrank K (AdjoinRoot f) = f.natDegree :=
    (powerBasis hf.ne_zero).finrank.trans (powerBasis_dim hf.ne_zero)
  have hinj : Function.Injective φ.toLinearMap := φ.toRingHom.injective
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj) (hdim ▸ hA))).mp hinj
  exact (MulEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm.isField (Field.toIsField _)

open IntermediateField in
open scoped IntermediateField in
/-- The norm of `f(x)` over a field extension is the norm of `f` modulo the minimal
polynomial of `x`, raised to `Module.finrank F E / (minpoly F x).natDegree`. For a finite
extension this quotient is the relative degree `[E : F⟮x⟯]`. For an infinite extension the
finrank is zero, the exponent is zero and the norm from `E` is one. -/
theorem norm_mk_minpoly_pow {F E : Type*} [Field F] [Field E] [Algebra F E] (f : F[X]) (x : E) :
    Algebra.norm F (mk (minpoly F x) f) ^ (Module.finrank F E / (minpoly F x).natDegree) =
      Algebra.norm F (aeval x f) := by
  by_cases h : FiniteDimensional F E
  swap
  · simp [Module.finrank_of_not_finite h, Algebra.norm_eq_one_of_not_module_finite h]
  let e := IntermediateField.adjoinRootEquivAdjoin F (Algebra.IsIntegral.isIntegral x)
  let y := aeval (AdjoinSimple.gen F x) f
  have hey : e (AdjoinRoot.mk (minpoly F x) f) = y :=
    adjoinRootEquivAdjoin_mk (Algebra.IsIntegral.isIntegral x) f
  have hy : algebraMap F⟮x⟯ E y = aeval x f :=
    (aeval_algHom_apply F⟮x⟯.val (AdjoinSimple.gen F x) f).symm
  have he := Algebra.norm_eq_of_algEquiv e (AdjoinRoot.mk (minpoly F x) f)
  rw [finrank_div_natDegree_minpoly, ← hy,
    ← Algebra.norm_norm (R := F) (S := F⟮x⟯) (a := algebraMap F⟮x⟯ E y),
    Algebra.norm_algebraMap, map_pow (Algebra.norm F), ← hey, he]

end AdjoinRoot
