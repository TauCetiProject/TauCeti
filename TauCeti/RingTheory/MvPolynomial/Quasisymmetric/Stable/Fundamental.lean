/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Fundamental
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Basis
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Generators
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# The fundamental basis of the quasisymmetric functions

The fundamental quasisymmetric polynomials `F_α` are stable under setting the last variable to
zero, so each composition `α` of `n` gives a quasisymmetric function of degree `n`, the
**fundamental quasisymmetric function** `TauCeti.stableFundamentalQuasisymmetric R α`. It is the
sum of the monomial quasisymmetric functions `M_β` over the compositions `β` refining `α`, that is,
whose boundaries (partial sums) contain those of `α`.

Over a commutative ring the `F_α`, for all compositions `α` of `n`, form a basis of the
quasisymmetric functions of degree `n`, and over all `n` a basis of `QSym_R`. Subtraction is needed:
`M_(2) = F_(2) - F_(1,1)`, so over `ℕ` the `F_α` do not span. The coordinate of `f` at `F_β` is the
alternating sum `∑_α (-1)^(ℓ(β) - ℓ(α)) c_α` of its monomial coordinates `c_α` over the `α` that `β`
refines (`TauCeti.stableFundamentalQuasisymmetricBasis_repr_apply`).

## Main definitions

* `TauCeti.stableFundamentalQuasisymmetric R α`: the fundamental quasisymmetric function `F_α`.
* `TauCeti.stableFundamentalQuasisymmetricBasis R n`: over a commutative ring, the fundamental
  basis of the quasisymmetric functions of degree `n`, indexed by `Composition n`.
* `TauCeti.QuasisymmetricFunction.fundamentalBasis R`: over a commutative ring, the fundamental
  basis of `QSym_R`, indexed by `Σ n, Composition n`.

## Main results

* `TauCeti.stableFundamentalQuasisymmetric_eq_sum_stableMonomialQuasisymmetric`: `F_α = ∑ M_β`
  over the `β` refining `α`.
* `TauCeti.stableFundamentalQuasisymmetric_ones`: `F_(1, …, 1) = M_(1, …, 1)`.
* `TauCeti.stableMonomialQuasisymmetric_eq_sum_stableFundamentalQuasisymmetric`:
  `M_α = ∑ (-1)^(ℓ(β) - ℓ(α)) F_β` over the `β` refining `α`.
* `TauCeti.stableSymmetricToQuasisymmetric_stableHsymm`,
  `TauCeti.stableSymmetricToQuasisymmetric_stableEsymm`: as quasisymmetric functions, `h_n` is
  `F_(n)` and `e_n` is `F_(1, …, 1)`.
* `TauCeti.stableFundamentalQuasisymmetricBasis_repr_apply`: the fundamental coordinates in terms
  of the monomial ones.

## References

* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.19.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, Definition 5.2.4 and
  Proposition 5.2.8.
-/

public section

namespace TauCeti

open MvPolynomial

section CommSemiring

variable {R : Type*} [CommSemiring R] {n : ℕ}

variable (R) in
/-- **The fundamental quasisymmetric function** `F_α` of a composition `α` of `n`: the compatible
family of the fundamental quasisymmetric polynomials of `α` in all finite alphabets. -/
noncomputable def stableFundamentalQuasisymmetric (α : Composition n) :
    stableQuasisymmetricSubmodule R n :=
  ⟨fun d => fundamentalQuasisymmetric (Fin d) R α, mem_stableQuasisymmetricSubmodule.mpr fun d =>
    ⟨isQuasisymmetric_fundamentalQuasisymmetric α, isHomogeneous_fundamentalQuasisymmetric α,
      aeval_snoc_zero_fundamentalQuasisymmetric d α⟩⟩

/-- The projection of a fundamental quasisymmetric function to `d` variables is the fundamental
quasisymmetric polynomial in `d` variables. -/
@[simp]
theorem stableQuasisymmetricProj_stableFundamentalQuasisymmetric (d : ℕ) (α : Composition n) :
    stableQuasisymmetricProj R n d (stableFundamentalQuasisymmetric R α) =
      fundamentalQuasisymmetric (Fin d) R α := by
  rw [stableFundamentalQuasisymmetric, stableQuasisymmetricProj_mk]

/-- **`F_α` is the sum of the `M_β`** over the compositions `β` refining `α`, that is, whose
boundaries contain those of `α`. -/
theorem stableFundamentalQuasisymmetric_eq_sum_stableMonomialQuasisymmetric (α : Composition n) :
    stableFundamentalQuasisymmetric R α =
      ∑ β with α.boundaries ⊆ β.boundaries, stableMonomialQuasisymmetric R β :=
  stableQuasisymmetricSubmodule_ext fun d => by
    simp [fundamentalQuasisymmetric_eq_sum_monomialQuasisymmetric]

/-- **The monomial coordinates of a fundamental quasisymmetric function**: the coordinate of `F_α`
at `M_β` is `1` if `β` refines `α` and `0` otherwise. -/
@[simp]
theorem stableMonomialQuasisymmetricBasis_repr_stableFundamentalQuasisymmetric
    (α β : Composition n) :
    (stableMonomialQuasisymmetricBasis R n).repr (stableFundamentalQuasisymmetric R α) β =
      if α.boundaries ⊆ β.boundaries then 1 else 0 := by
  simp [stableFundamentalQuasisymmetric_eq_sum_stableMonomialQuasisymmetric, Finsupp.single_apply]

/-- **The complete homogeneous symmetric function `h_n` is `F_(n)`**, for `n` positive. -/
@[simp]
theorem stableSymmetricToQuasisymmetric_stableHsymm (h : 0 < n) :
    stableSymmetricToQuasisymmetric R n (stableHsymm R n) =
      stableFundamentalQuasisymmetric R (Composition.single n h) :=
  stableQuasisymmetricSubmodule_ext fun d => by simp

variable (R n) in
/-- **The elementary symmetric function `e_n` is `F_(1, …, 1)`.** -/
@[simp]
theorem stableSymmetricToQuasisymmetric_stableEsymm :
    stableSymmetricToQuasisymmetric R n (stableEsymm R n) =
      stableFundamentalQuasisymmetric R (Composition.ones n) :=
  stableQuasisymmetricSubmodule_ext fun d => by simp

variable (R n) in
/-- **`F_(1, …, 1)` is `M_(1, …, 1)`**: only `(1, …, 1)` refines `(1, …, 1)`. -/
@[simp]
theorem stableFundamentalQuasisymmetric_ones :
    stableFundamentalQuasisymmetric R (Composition.ones n) =
      stableMonomialQuasisymmetric R (Composition.ones n) := by
  simp [stableFundamentalQuasisymmetric_eq_sum_stableMonomialQuasisymmetric, Finset.filter_eq']

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R] {n : ℕ}

/-- **The monomial quasisymmetric functions in terms of the fundamental ones**:
`M_α = ∑_β (-1)^(ℓ(β) - ℓ(α)) F_β`, the sum over the compositions `β` refining `α`. -/
theorem stableMonomialQuasisymmetric_eq_sum_stableFundamentalQuasisymmetric (α : Composition n) :
    stableMonomialQuasisymmetric R α =
      ∑ β with α.boundaries ⊆ β.boundaries,
        (-1 : ℤ) ^ (β.length - α.length) • stableFundamentalQuasisymmetric R β :=
  stableQuasisymmetricSubmodule_ext fun d => by
    simp [monomialQuasisymmetric_eq_sum_fundamentalQuasisymmetric]

/-- The fundamental quasisymmetric functions of degree `n` span, since the `M_α` do. -/
private theorem top_le_span_range_stableFundamentalQuasisymmetric :
    ⊤ ≤ Submodule.span R (Set.range (stableFundamentalQuasisymmetric R (n := n))) := by
  rw [← (stableMonomialQuasisymmetricBasis R n).span_eq, Submodule.span_le]
  rintro _ ⟨α, rfl⟩
  rw [stableMonomialQuasisymmetricBasis_apply,
    stableMonomialQuasisymmetric_eq_sum_stableFundamentalQuasisymmetric]
  exact sum_mem fun β _ => zsmul_mem (Submodule.subset_span (Set.mem_range_self β)) _

/-- The fundamental quasisymmetric functions of degree `n` are linearly independent: they span, and
there are as many of them as of the `M_α`. -/
private theorem linearIndependent_stableFundamentalQuasisymmetric :
    LinearIndependent R (stableFundamentalQuasisymmetric R (n := n)) := by
  nontriviality R
  exact linearIndependent_of_top_le_span_of_card_eq_finrank
    top_le_span_range_stableFundamentalQuasisymmetric
    (Module.finrank_eq_card_basis (stableMonomialQuasisymmetricBasis R n)).symm

variable (R n) in
/-- **The fundamental basis of the quasisymmetric functions of degree `n`**: the fundamental
quasisymmetric functions `F_α`, for all compositions `α` of `n`, are an `R`-basis. The basis vectors
are read off by `TauCeti.stableFundamentalQuasisymmetricBasis_apply`, and the coordinates by
`TauCeti.stableFundamentalQuasisymmetricBasis_repr_apply`. -/
noncomputable def stableFundamentalQuasisymmetricBasis :
    Module.Basis (Composition n) R (stableQuasisymmetricSubmodule R n) :=
  .mk linearIndependent_stableFundamentalQuasisymmetric
    top_le_span_range_stableFundamentalQuasisymmetric

/-- **The vectors of the fundamental basis are the fundamental quasisymmetric functions.** -/
@[simp]
theorem stableFundamentalQuasisymmetricBasis_apply (α : Composition n) :
    stableFundamentalQuasisymmetricBasis R n α = stableFundamentalQuasisymmetric R α :=
  Module.Basis.mk_apply _ _ α

/-- **The fundamental coordinates of a fundamental quasisymmetric function**: `F_α` is the basis
vector of index `α`. -/
@[simp]
theorem stableFundamentalQuasisymmetricBasis_repr_stableFundamentalQuasisymmetric
    (α : Composition n) :
    (stableFundamentalQuasisymmetricBasis R n).repr (stableFundamentalQuasisymmetric R α) =
      Finsupp.single α 1 := by
  rw [← stableFundamentalQuasisymmetricBasis_apply, Module.Basis.repr_self]

/-- **The fundamental coordinates of a monomial quasisymmetric function**: the coordinate of `M_α`
at `F_β` is `(-1)^(ℓ(β) - ℓ(α))` if `β` refines `α` and `0` otherwise. -/
@[simp]
theorem stableFundamentalQuasisymmetricBasis_repr_stableMonomialQuasisymmetric
    (α β : Composition n) :
    (stableFundamentalQuasisymmetricBasis R n).repr (stableMonomialQuasisymmetric R α) β =
      if α.boundaries ⊆ β.boundaries then (-1) ^ (β.length - α.length) else 0 := by
  simp [stableMonomialQuasisymmetric_eq_sum_stableFundamentalQuasisymmetric, Finsupp.single_apply]

/-- **The fundamental coordinates in terms of the monomial ones**: the coordinate of `f` at `F_β`
is `∑_α (-1)^(ℓ(β) - ℓ(α)) c_α`, the sum over the compositions `α` that `β` refines, with `c_α` the
coordinate of `f` at `M_α`. -/
theorem stableFundamentalQuasisymmetricBasis_repr_apply (f : stableQuasisymmetricSubmodule R n)
    (β : Composition n) :
    (stableFundamentalQuasisymmetricBasis R n).repr f β =
      ∑ α with α.boundaries ⊆ β.boundaries,
        (-1) ^ (β.length - α.length) * (stableMonomialQuasisymmetricBasis R n).repr f α := by
  conv_lhs => rw [← (stableMonomialQuasisymmetricBasis R n).sum_repr f]
  simp [Finset.sum_filter, mul_comm]

namespace QuasisymmetricFunction

variable (R) in
/-- **The fundamental basis of the ring of quasisymmetric functions**: the fundamental
quasisymmetric functions `F_α`, over all compositions `α` of all degrees `n`, indexed by
`Σ n, Composition n`. It collects the fundamental bases
`TauCeti.stableFundamentalQuasisymmetricBasis R n` of the homogeneous components; its vectors are
read off by `TauCeti.QuasisymmetricFunction.fundamentalBasis_apply`. -/
noncomputable def fundamentalBasis :
    Module.Basis (Σ n : ℕ, Composition n) R (QuasisymmetricFunction R) :=
  DFinsupp.basis fun n => stableFundamentalQuasisymmetricBasis R n

/-- **The vectors of the fundamental basis of `QSym_R` are the fundamental quasisymmetric
functions.** -/
@[simp]
theorem fundamentalBasis_apply (α : Σ n : ℕ, Composition n) :
    fundamentalBasis R α = DirectSum.of _ α.1 (stableFundamentalQuasisymmetric R α.2) := by
  rw [fundamentalBasis, DFinsupp.basis_apply, stableFundamentalQuasisymmetricBasis_apply,
    DirectSum.single_eq_lof R, DirectSum.lof_eq_of]

/-- **The fundamental coordinates of a quasisymmetric function are the fundamental coordinates of
its homogeneous components.** -/
@[simp]
theorem fundamentalBasis_repr_apply (x : QuasisymmetricFunction R) (α : Σ n : ℕ, Composition n) :
    (fundamentalBasis R).repr x α =
      (stableFundamentalQuasisymmetricBasis R α.1).repr (x α.1) α.2 :=
  DFinsupp.basis_repr _ x α

end QuasisymmetricFunction

end CommRing

end TauCeti
