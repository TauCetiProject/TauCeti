/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Basis
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Algebra

/-!
# The monomial basis of the quasisymmetric functions

The monomial quasisymmetric functions `M_α`, for all compositions `α` of `n`, form a basis of the
quasisymmetric functions of degree `n` over any commutative semiring `R`, and over all `n` a basis
of the ring `QSym_R` of quasisymmetric functions.

Both follow from the monomial basis `TauCeti.monomialQuasisymmetricBasis` in a finite alphabet.
Every quasisymmetric polynomial of degree `n` in `d` variables is a combination of the `M_α`, so it
is the member in `d` variables of a compatible family
(`TauCeti.range_stableQuasisymmetricProj`); and a family is determined by its member in any alphabet
with at least `n` letters. So for `n ≤ d` the projection to `d` variables is a linear equivalence
(`TauCeti.stableQuasisymmetricProjEquiv`). In fewer than `n` letters it is not injective over a
nontrivial `R`, since `M_(1, …, 1)` vanishes there.

The coordinates are coefficients, as for the symmetric functions: the coefficient of `x^e` in any
specialization of `f` is the coordinate of `f` at the composition of the nonzero exponents of `e`,
read in the order of the variables (`TauCeti.coeff_stableQuasisymmetricProj`).

## Main definitions

* `TauCeti.stableQuasisymmetricProjEquiv R h`: the projection to `d` variables as a linear
  equivalence, for `h : n ≤ d`.
* `TauCeti.stableMonomialQuasisymmetricBasis R n`: the monomial basis of the quasisymmetric
  functions of degree `n`, indexed by `Composition n`.
* `TauCeti.QuasisymmetricFunction.monomialBasis R`: the monomial basis of `QSym_R`, indexed by
  `Σ n, Composition n`.

## Main results

* `TauCeti.range_stableQuasisymmetricProj`: the members in `d` variables of the quasisymmetric
  functions of degree `n` are all the quasisymmetric polynomials that are homogeneous of degree `n`.
* `TauCeti.coeff_stableQuasisymmetricProj`, `TauCeti.stableMonomialQuasisymmetricBasis_repr_apply`:
  the monomial coordinates are the coefficients of the specializations.
* `TauCeti.QuasisymmetricFunction.coeff_specialization`,
  `TauCeti.QuasisymmetricFunction.monomialBasis_repr_eq_coeff_specialization`: the same in `QSym_R`.
* `TauCeti.QuasisymmetricFunction.of_stableMonomialQuasisymmetric_congr`,
  `TauCeti.QuasisymmetricFunction.of_stableMonomialQuasisymmetric_of_blocks_eq_nil`: in `QSym_R`,
  `M_α` depends only on the blocks of `α`, and is `1` when `α` has none.
* `TauCeti.finrank_stableQuasisymmetricSubmodule`: the dimension in degree `n` is `2 ^ (n - 1)`.

## References

* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.19.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, §5.1.

The statements follow those for the monomial symmetric functions, `TauCeti.stableMsymmBasis` and
`TauCeti.SymmetricFunction.monomialBasis`.
-/

public section

namespace TauCeti

open MvPolynomial

variable {R : Type*} [CommSemiring R] {n : ℕ}

variable (R n) in
/-- **The members in `d` variables of the quasisymmetric functions of degree `n`** are exactly the
quasisymmetric polynomials in `d` variables that are homogeneous of degree `n`, for every `d`. -/
theorem range_stableQuasisymmetricProj (d : ℕ) :
    LinearMap.range (stableQuasisymmetricProj R n d) =
      quasisymmetricHomogeneousSubmodule (Fin d) R n := by
  refine le_antisymm ?_ fun p hp => ?_
  · rintro _ ⟨f, rfl⟩
    exact mem_quasisymmetricHomogeneousSubmodule.mpr
      ⟨isQuasisymmetric_stableQuasisymmetricProj d f, isHomogeneous_stableQuasisymmetricProj d f⟩
  · -- Lift each vector `M_α` of the monomial basis in `d` variables to its compatible family.
    let b := monomialQuasisymmetricBasis (Fin d) R n
    refine ⟨∑ α, b.repr ⟨p, hp⟩ α • stableMonomialQuasisymmetric R α.val, ?_⟩
    have h := congrArg Subtype.val (b.sum_repr ⟨p, hp⟩)
    simpa only [map_sum, map_smul, stableQuasisymmetricProj_stableMonomialQuasisymmetric,
      Submodule.coe_sum, Submodule.coe_smul, b, coe_monomialQuasisymmetricBasis] using h

variable (R) in
/-- **The quasisymmetric functions of degree `n` are the quasisymmetric polynomials of degree `n` in
any alphabet with at least `n` letters**: for `n ≤ d`, projection to `Fin d` is a linear
equivalence. -/
noncomputable def stableQuasisymmetricProjEquiv {d : ℕ} (hn : n ≤ d) :
    stableQuasisymmetricSubmodule R n ≃ₗ[R] quasisymmetricHomogeneousSubmodule (Fin d) R n :=
  (LinearEquiv.ofInjective _ (stableQuasisymmetricProj_injective hn)).trans
    (LinearEquiv.ofEq _ _ (range_stableQuasisymmetricProj R n d))

/-- The equivalence `TauCeti.stableQuasisymmetricProjEquiv` is the projection to `d` variables. -/
@[simp]
theorem coe_stableQuasisymmetricProjEquiv_apply {d : ℕ} (hn : n ≤ d)
    (f : stableQuasisymmetricSubmodule R n) :
    (stableQuasisymmetricProjEquiv R hn f : MvPolynomial (Fin d) R) =
      stableQuasisymmetricProj R n d f := by
  simp [stableQuasisymmetricProjEquiv]

/-- The inverse of `TauCeti.stableQuasisymmetricProjEquiv` extends a quasisymmetric polynomial of
degree `n` in `d ≥ n` variables to the compatible family of which it is the member in `d`
variables. -/
@[simp]
theorem stableQuasisymmetricProj_stableQuasisymmetricProjEquiv_symm_apply {d : ℕ} (hn : n ≤ d)
    (p : quasisymmetricHomogeneousSubmodule (Fin d) R n) :
    stableQuasisymmetricProj R n d ((stableQuasisymmetricProjEquiv R hn).symm p) = p := by
  rw [← coe_stableQuasisymmetricProjEquiv_apply hn, LinearEquiv.apply_symm_apply]

variable (R n) in
/-- **The monomial basis of the quasisymmetric functions of degree `n`**: the monomial
quasisymmetric functions `M_α`, for all compositions `α` of `n`, are an `R`-basis. The basis vectors
are read off by `TauCeti.stableMonomialQuasisymmetricBasis_apply`, and the coordinates by
`TauCeti.stableMonomialQuasisymmetricBasis_repr_apply`. -/
noncomputable def stableMonomialQuasisymmetricBasis :
    Module.Basis (Composition n) R (stableQuasisymmetricSubmodule R n) :=
  ((monomialQuasisymmetricBasis (Fin n) R n).reindex
      (Equiv.subtypeUnivEquiv fun α => α.length_le.trans_eq (Fintype.card_fin n).symm)).map
    (stableQuasisymmetricProjEquiv R le_rfl).symm

/-- **The vectors of the monomial basis are the monomial quasisymmetric functions.** -/
@[simp]
theorem stableMonomialQuasisymmetricBasis_apply (α : Composition n) :
    stableMonomialQuasisymmetricBasis R n α = stableMonomialQuasisymmetric R α := by
  refine (stableQuasisymmetricProjEquiv R le_rfl).injective (Subtype.ext ?_)
  simp [stableMonomialQuasisymmetricBasis]

/-- **The monomial coordinates of a monomial quasisymmetric function**: `M_α` is the basis vector of
index `α`. -/
@[simp]
theorem stableMonomialQuasisymmetricBasis_repr_stableMonomialQuasisymmetric (α : Composition n) :
    (stableMonomialQuasisymmetricBasis R n).repr (stableMonomialQuasisymmetric R α) =
      Finsupp.single α 1 := by
  rw [← stableMonomialQuasisymmetricBasis_apply, Module.Basis.repr_self]

/-- **The coefficients of a specialization are monomial coordinates**: in any alphabet `Fin d`, the
coefficient of `x^e` in the specialization of a quasisymmetric function of degree `n` is its
coordinate in the monomial basis at the composition of the nonzero exponents of `e`, read in the
order of the variables. -/
theorem coeff_stableQuasisymmetricProj {d : ℕ} (f : stableQuasisymmetricSubmodule R n)
    (e : Fin d →₀ ℕ) (he : e.degree = n) :
    (stableQuasisymmetricProj R n d f).coeff e =
      (stableMonomialQuasisymmetricBasis R n).repr f (Composition.ofFinsupp e he) := by
  classical
  conv_lhs => rw [← (stableMonomialQuasisymmetricBasis R n).sum_repr f]
  simp [coeff_monomialQuasisymmetric_eq_ite_ofFinsupp _ e he]

/-- **The monomial coordinates are coefficients**: the coordinate at `α = (a_0, …, a_(k-1))` of a
quasisymmetric function of degree `n` is the coefficient of `∏ᵢ x_(φ i)^(aᵢ)` in its specialization
to `d` variables, for any strictly increasing `φ : Fin k → Fin d`. -/
theorem stableMonomialQuasisymmetricBasis_repr_apply {d : ℕ}
    (f : stableQuasisymmetricSubmodule R n) (α : Composition n) {φ : Fin α.length → Fin d}
    (hφ : StrictMono φ) :
    (stableMonomialQuasisymmetricBasis R n).repr f α =
      (stableQuasisymmetricProj R n d f).coeff
        (∑ i, Finsupp.single (φ i) (α.blocksFun i)) := by
  rw [coeff_stableQuasisymmetricProj f _ (α.degree_sum_single_blocksFun φ),
    α.ofFinsupp_sum_single hφ]

/-- The quasisymmetric functions of degree `n` form a free module, with the monomial basis
`TauCeti.stableMonomialQuasisymmetricBasis`. -/
instance : Module.Free R (stableQuasisymmetricSubmodule R n) :=
  .of_basis (stableMonomialQuasisymmetricBasis R n)

/-- The quasisymmetric functions of degree `n` form a finite module, spanned by the monomial basis
`TauCeti.stableMonomialQuasisymmetricBasis`. -/
instance : Module.Finite R (stableQuasisymmetricSubmodule R n) :=
  .of_basis (stableMonomialQuasisymmetricBasis R n)

variable (R n) in
/-- **The dimension of the quasisymmetric functions of degree `n`** is the number `2 ^ (n - 1)` of
compositions of `n`. -/
theorem finrank_stableQuasisymmetricSubmodule [Nontrivial R] :
    Module.finrank R (stableQuasisymmetricSubmodule R n) = 2 ^ (n - 1) := by
  rw [(stableQuasisymmetricProjEquiv R le_rfl).finrank_eq,
    finrank_quasisymmetricHomogeneousSubmodule_of_le (Fintype.card_fin n).ge]

namespace QuasisymmetricFunction

variable (R) in
/-- **The monomial basis of the ring of quasisymmetric functions**: the monomial quasisymmetric
functions `M_α`, over all compositions `α` of all degrees `n`, indexed by `Σ n, Composition n`. It
collects the monomial bases `TauCeti.stableMonomialQuasisymmetricBasis R n` of the homogeneous
components; its vectors are read off by
`TauCeti.QuasisymmetricFunction.monomialBasis_apply`. -/
noncomputable def monomialBasis :
    Module.Basis (Σ n : ℕ, Composition n) R (QuasisymmetricFunction R) :=
  DFinsupp.basis fun n => stableMonomialQuasisymmetricBasis R n

/-- **The vectors of the monomial basis of `QSym_R` are the monomial quasisymmetric functions.** -/
@[simp]
theorem monomialBasis_apply (α : Σ n : ℕ, Composition n) :
    monomialBasis R α = DirectSum.of _ α.1 (stableMonomialQuasisymmetric R α.2) := by
  rw [monomialBasis, DFinsupp.basis_apply, stableMonomialQuasisymmetricBasis_apply,
    DirectSum.single_eq_lof R, DirectSum.lof_eq_of]

/-- **The monomial quasisymmetric function of the empty composition is `1`.** -/
@[simp]
theorem of_stableMonomialQuasisymmetric_zero (α : Composition 0) :
    (DirectSum.of _ 0 (stableMonomialQuasisymmetric R α) : QuasisymmetricFunction R) = 1 :=
  ext_specialization fun d => by simp

/-- `M_α`, as an element of `QSym_R`, depends only on the blocks of `α`. -/
theorem of_stableMonomialQuasisymmetric_congr {m : ℕ} {α : Composition m}
    {β : Composition n} (h : α.blocks = β.blocks) :
    (DirectSum.of _ m (stableMonomialQuasisymmetric R α) : QuasisymmetricFunction R) =
      DirectSum.of _ n (stableMonomialQuasisymmetric R β) := by
  have h' : (⟨m, α⟩ : Σ n, Composition n) = ⟨n, β⟩ := Composition.sigma_eq_iff_blocks_eq.mpr h
  rw [← monomialBasis_apply ⟨m, α⟩, h', monomialBasis_apply]

/-- `M_α` is `1` when `α` has no blocks, in whichever form its degree `0` is given. -/
theorem of_stableMonomialQuasisymmetric_of_blocks_eq_nil {α : Composition n}
    (h : α.blocks = []) :
    (DirectSum.of _ n (stableMonomialQuasisymmetric R α) : QuasisymmetricFunction R) = 1 :=
  (of_stableMonomialQuasisymmetric_congr (β := Composition.ones 0) (by simp [h])).trans
    (of_stableMonomialQuasisymmetric_zero _)

/-- **The monomial coordinates of a quasisymmetric function are the monomial coordinates of its
homogeneous components.** -/
@[simp]
theorem monomialBasis_repr_apply (x : QuasisymmetricFunction R) (α : Σ n : ℕ, Composition n) :
    (monomialBasis R).repr x α = (stableMonomialQuasisymmetricBasis R α.1).repr (x α.1) α.2 :=
  DFinsupp.basis_repr _ x α

/-- **The coefficients of a specialization of a quasisymmetric function are monomial coordinates**:
the coefficient of `x^e` in its specialization to `Fin d` is its coordinate at the composition of
the nonzero exponents of `e`, read in the order of the variables, in the degree of `e`. -/
theorem coeff_specialization {d : ℕ} (x : QuasisymmetricFunction R) (e : Fin d →₀ ℕ) :
    (specialization R d x).coeff e =
      (monomialBasis R).repr x ⟨e.degree, Composition.ofFinsupp e rfl⟩ := by
  have h := coeff_homogeneousComponent (n := e.degree) (φ := specialization R d x) e
  rw [ite_eq_left rfl] at h
  rw [← h, homogeneousComponent_specialization, coeff_stableQuasisymmetricProj _ e rfl,
    monomialBasis_repr_apply]

/-- **The monomial coordinates of a quasisymmetric function are coefficients**: the coordinate at
`α = (a_0, …, a_(k-1))` is the coefficient of `∏ᵢ x_(φ i)^(aᵢ)` in its specialization to `d`
variables, for any strictly increasing `φ : Fin k → Fin d`. -/
theorem monomialBasis_repr_eq_coeff_specialization {d : ℕ} (x : QuasisymmetricFunction R)
    (α : Σ n : ℕ, Composition n) {φ : Fin α.2.length → Fin d} (hφ : StrictMono φ) :
    (monomialBasis R).repr x α =
      (specialization R d x).coeff (∑ i, Finsupp.single (φ i) (α.2.blocksFun i)) := by
  rw [monomialBasis_repr_apply, stableMonomialQuasisymmetricBasis_repr_apply _ _ hφ,
    ← homogeneousComponent_specialization, coeff_homogeneousComponent,
    ite_eq_left (α.2.degree_sum_single_blocksFun φ)]

/-- **The monomial coordinates of a monomial quasisymmetric function**: `M_α` is the vector of
index `⟨n, α⟩` of the monomial basis of `QSym_R`. -/
@[simp]
theorem monomialBasis_repr_of_stableMonomialQuasisymmetric (α : Composition n) :
    (monomialBasis R).repr (DirectSum.of _ n (stableMonomialQuasisymmetric R α)) =
      Finsupp.single ⟨n, α⟩ 1 := by
  rw [← monomialBasis_apply ⟨n, α⟩, Module.Basis.repr_self]

end QuasisymmetricFunction

end TauCeti
