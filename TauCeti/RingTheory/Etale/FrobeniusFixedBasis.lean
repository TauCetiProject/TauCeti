/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.RingTheory.Etale.JacobianOpen
public import TauCeti.RingTheory.MvPolynomial.Quotient.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.FieldTheory.IsAlgClosed.FrobeniusFixedPoints

/-!
# Coordinate algebras of Frobenius-fixed vectors and bases

Let `R` be a commutative ring of characteristic `p`, let `q = p ^ a` with `a ≥ 1`, and let
`A : Matrix ι ι R` be the matrix of a `φ^a`-semilinear Frobenius `F` on `R ^ ι` in the standard
basis, `F (∑ j, x j • e j) = ∑ i, (∑ j, A i j * x j ^ q) • e i`. The linearization of `F` is
invertible exactly when `A` is, and a vector is fixed by `F` exactly when its coordinates satisfy
`x = A * x ^ q`. After base change to an `R`-algebra `S` the Frobenius of `S ^ ι` has the same
matrix, so the fixed vectors over `S` are the solutions in `S` of the polynomial system

`X i = ∑ j, A i j * X j ^ q`.

This file studies the algebras representing these solutions.

* `Matrix.FrobeniusFixedTupleAlgebra A q κ` is the quotient of the polynomial ring in the entries
  of a matrix `X : Matrix ι κ` by the equations `X = A * X ^ q`, taken entrywise. Its `R`-algebra
  maps to `S` are the `κ`-tuples of fixed vectors over `S`
  (`Matrix.FrobeniusFixedTupleAlgebra.homEquiv`).
* `Matrix.FrobeniusFixedBasisAlgebra A q` localizes the algebra of `ι`-tuples away from the
  determinant of the universal matrix. Its `R`-algebra maps to `S` are the bases of `S ^ ι`
  made of fixed vectors (`Matrix.FrobeniusFixedBasisAlgebra.homEquiv`).

When `q` vanishes in `R` the partial derivatives of the `q`-th powers vanish, so the Jacobian
determinant of the system is `1` and both algebras are étale over `R`
(`Matrix.FrobeniusFixedTupleAlgebra.etale`, `Matrix.FrobeniusFixedBasisAlgebra.etale`). When
`A` is invertible the equations say `X ^ q = A⁻¹ * X`, so every monomial reduces to one whose
exponents are all smaller than `q` and the algebra of tuples is a finite `R`-module
(`Matrix.FrobeniusFixedTupleAlgebra.finite`). In characteristic `p` with `q = p ^ a`, the
determinant `s` of the universal matrix then satisfies `s = det A * s ^ q`, so `det A * s ^ (q - 1)`
is an idempotent and inverting `s` cuts out a clopen piece: the algebra of fixed bases is a
quotient of the algebra of tuples (`Matrix.FrobeniusFixedBasisAlgebra.algebraMap_surjective`),
hence finite étale over `R` (`Matrix.FrobeniusFixedBasisAlgebra.finite`).

The algebra of fixed bases represents the fixed bases of the free Frobenius module with matrix `A`,
and over it the module acquires the tautological fixed basis, the columns of
`Matrix.FrobeniusFixedBasisAlgebra.universalMatrix`. In characteristic `p` with `q = p ^ a`, `a ≥ 1`
and `A` invertible, it is moreover faithfully flat over `R`
(`Matrix.FrobeniusFixedBasisAlgebra.faithfullyFlat`). Being étale, it is flat, and every geometric
fiber is nonempty: over an algebraically closed field the free Frobenius module with matrix `A` has
a basis of fixed vectors, by Lang's theorem for the general linear group
(`Matrix.exists_isUnit_mul_map_iterateFrobenius_eq`). So the free Frobenius module is trivialized
by a faithfully flat finite étale `R`-algebra. The algebra of fixed bases is expected to be the
coordinate algebra of the `GL_ι(𝔽_q)`-torsor of fixed bases; the torsor structure is not proved in
this file. Here the scalar ring is `R` itself, the case `n = 1` of modules over the truncated Witt
vectors `W_n(R)`.

## Main definitions

* `Matrix.frobeniusMul A q Y`: the Frobenius `Y ↦ A * Y ^ q` on the columns of a matrix over an
  `R`-algebra.
* `Matrix.frobeniusFixedRelation A q κ`: the polynomials `X x - ∑ j, A x.1 j * X (j, x.2) ^ q`.
* `Matrix.FrobeniusFixedTupleAlgebra A q κ`: the algebra of `κ`-tuples of fixed vectors.
* `Matrix.FrobeniusFixedBasisAlgebra A q`: the algebra of fixed bases.

## Main results

* `Matrix.FrobeniusFixedTupleAlgebra.homEquiv`, `Matrix.FrobeniusFixedBasisAlgebra.homEquiv`:
  the universal properties.
* `Matrix.jacobian_frobeniusFixedRelation`: the Jacobian determinant of the system is `1` when
  `q` vanishes in `R`.
* `Matrix.FrobeniusFixedTupleAlgebra.etale`, `Matrix.FrobeniusFixedBasisAlgebra.etale`: both
  algebras are étale when `q` vanishes in `R`.
* `Matrix.FrobeniusFixedTupleAlgebra.finite`: the algebra of tuples is finite when `A` is
  invertible and `2 ≤ q`.
* `Matrix.FrobeniusFixedBasisAlgebra.algebraMap_surjective`,
  `Matrix.FrobeniusFixedBasisAlgebra.finite`: in characteristic `p` with `q = p ^ a`, `a ≠ 0`, and
  `A` invertible, the algebra of fixed bases is a quotient of the algebra of tuples, hence finite.
* `Matrix.FrobeniusFixedBasisAlgebra.nonempty_algHom_of_isAlgClosed`: under the same hypotheses,
  the algebra of fixed bases has a point with values in every algebraically closed field over `R`.
* `Matrix.FrobeniusFixedBasisAlgebra.faithfullyFlat`: under the same hypotheses, the algebra of
  fixed bases is faithfully flat over `R`.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Lemma 3.2.6.
* N. M. Katz, *p-adic properties of modular schemes and modular forms*, Modular functions of one
  variable III, Lecture Notes in Math. 350 (1973), §4.1.
-/

public section

open MvPolynomial

namespace Matrix

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] (A : Matrix ι ι R) (q : ℕ)
  (κ : Type*)

/-- The Frobenius `Y ↦ A * Y ^ q` on `κ`-tuples of vectors over an `R`-algebra `S`, written as the
columns of a matrix: the power is taken entrywise and `A` acts through `algebraMap R S`. When `R`
has characteristic `p` and `q = p ^ a`, this is the `φ^a`-semilinear map of `S ^ ι` with matrix `A`,
applied to each column. -/
noncomputable def frobeniusMul {S : Type*} [CommRing S] [Algebra R S] {κ : Type*}
    (Y : Matrix ι κ S) : Matrix ι κ S :=
  A.map (algebraMap R S) * Y.map (· ^ q)

theorem frobeniusMul_def {S : Type*} [CommRing S] [Algebra R S] {κ : Type*} (Y : Matrix ι κ S) :
    A.frobeniusMul q Y = A.map (algebraMap R S) * Y.map (· ^ q) :=
  (rfl)

/-- The Frobenius `Y ↦ A * Y ^ q` commutes with base change along an `R`-algebra map. -/
@[simp]
theorem frobeniusMul_map {S T : Type*} [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]
    {κ : Type*} (f : S →ₐ[R] T) (Y : Matrix ι κ S) :
    A.frobeniusMul q (Y.map f) = (A.frobeniusMul q Y).map f := by
  ext i k
  simp [frobeniusMul_def, Matrix.mul_apply]

/-- The equations `X x = ∑ j, A x.1 j * X (j, x.2) ^ q` on the entries `X (i, k)` of a matrix
`X : Matrix ι κ`, written as polynomials that vanish. Their common zeros in an `R`-algebra `S` are
the matrices whose columns are fixed by the Frobenius `x ↦ A * x ^ q` of `S ^ ι`. -/
noncomputable def frobeniusFixedRelation (x : ι × κ) : MvPolynomial (ι × κ) R :=
  X x - ∑ j, C (A x.1 j) * X (j, x.2) ^ q

theorem frobeniusFixedRelation_def (x : ι × κ) :
    A.frobeniusFixedRelation q κ x = X x - ∑ j, C (A x.1 j) * X (j, x.2) ^ q :=
  (rfl)

/-- The algebra of `κ`-tuples of vectors fixed by the Frobenius `x ↦ A * x ^ q`: the polynomial
ring in the entries of a matrix `X : Matrix ι κ` modulo the equations `X = A * X ^ q`. Its
`R`-algebra maps to `S` are the matrices over `S` whose columns are fixed
(`Matrix.FrobeniusFixedTupleAlgebra.homEquiv`). -/
abbrev FrobeniusFixedTupleAlgebra : Type _ :=
  MvPolynomial (ι × κ) R ⧸ Ideal.span (Set.range (A.frobeniusFixedRelation q κ))

/-- When `q` vanishes in `R`, the matrix of partial derivatives of the fixed-vector equations is
the identity, so their Jacobian determinant is `1`. -/
theorem jacobian_frobeniusFixedRelation [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (hq : (q : R) = 0) : TauCeti.jacobian (A.frobeniusFixedRelation q κ) = 1 := by
  have hq' : (q : MvPolynomial (ι × κ) R) = 0 := by
    rw [← map_natCast (C : R →+* MvPolynomial (ι × κ) R), hq, map_zero]
  have h : (of fun x y ↦ pderiv y (A.frobeniusFixedRelation q κ x)) = 1 := by
    refine Matrix.ext fun x y ↦ ?_
    simp [frobeniusFixedRelation, pderiv_X, hq', Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [TauCeti.jacobian_eq_det, h, det_one]

namespace FrobeniusFixedTupleAlgebra

variable {A q κ}

/-- The universal matrix over the algebra of tuples of fixed vectors: the matrix of the classes of
the variables. Its columns are fixed by the Frobenius (`frobeniusMul_universalMatrix`). -/
noncomputable def universalMatrix : Matrix ι κ (A.FrobeniusFixedTupleAlgebra q κ) :=
  of fun i k ↦ Ideal.Quotient.mk _ (X (i, k))

theorem universalMatrix_apply (i : ι) (k : κ) :
    (universalMatrix : Matrix ι κ (A.FrobeniusFixedTupleAlgebra q κ)) i k =
      Ideal.Quotient.mk _ (X (i, k)) :=
  (rfl)

/-- The columns of the universal matrix are fixed by the Frobenius `x ↦ A * x ^ q`. -/
@[simp]
theorem frobeniusMul_universalMatrix :
    A.frobeniusMul q (universalMatrix : Matrix ι κ (A.FrobeniusFixedTupleAlgebra q κ)) =
      universalMatrix := by
  ext i k
  symm
  have h : Ideal.Quotient.mk (Ideal.span (Set.range (A.frobeniusFixedRelation q κ)))
      (A.frobeniusFixedRelation q κ (i, k)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨(i, k), rfl⟩)
  rw [frobeniusFixedRelation_def, map_sub, sub_eq_zero] at h
  rw [universalMatrix_apply, h]
  simp [frobeniusMul_def, Matrix.mul_apply, universalMatrix_apply,
    ← Ideal.Quotient.mk_algebraMap]

variable {S : Type*} [CommRing S] [Algebra R S]

/-- The image of the universal matrix under an algebra map has fixed columns. -/
theorem frobeniusMul_map_universalMatrix (f : A.FrobeniusFixedTupleAlgebra q κ →ₐ[R] S) :
    A.frobeniusMul q (universalMatrix.map f) = universalMatrix.map f := by
  rw [frobeniusMul_map, frobeniusMul_universalMatrix]

/-- Two algebra maps out of the algebra of tuples of fixed vectors agree when they agree on the
universal matrix. -/
@[ext]
theorem algHom_ext {f g : A.FrobeniusFixedTupleAlgebra q κ →ₐ[R] S}
    (h : universalMatrix.map f = universalMatrix.map g) : f = g :=
  Ideal.Quotient.algHom_ext R (MvPolynomial.algHom_ext fun x ↦ congrFun₂ h x.1 x.2)

/-- The algebra map out of the algebra of tuples of fixed vectors attached to a matrix `Y` over
`S` whose columns are fixed. It sends the class of a polynomial `f` to `f(Y)`. -/
noncomputable def lift (Y : Matrix ι κ S) (hY : A.frobeniusMul q Y = Y) :
    A.FrobeniusFixedTupleAlgebra q κ →ₐ[R] S :=
  Ideal.Quotient.liftₐ _ (aeval fun x ↦ Y x.1 x.2) fun f hf ↦ by
    refine RingHom.mem_ker.mp ((Ideal.span_le (I := RingHom.ker
      (aeval (R := R) fun x : ι × κ ↦ Y x.1 x.2))).mpr ?_ hf)
    rintro _ ⟨x, rfl⟩
    have h := congrFun₂ hY x.1 x.2
    rw [frobeniusMul_def, Matrix.mul_apply] at h
    simpa [frobeniusFixedRelation_def, sub_eq_zero] using h.symm

@[simp]
theorem lift_mk (Y : Matrix ι κ S) (hY : A.frobeniusMul q Y = Y)
    (f : MvPolynomial (ι × κ) R) :
    lift Y hY (Ideal.Quotient.mk _ f) = aeval (fun x ↦ Y x.1 x.2) f :=
  (rfl)

@[simp]
theorem lift_universalMatrix (Y : Matrix ι κ S) (hY : A.frobeniusMul q Y = Y) (i : ι) (k : κ) :
    lift Y hY (universalMatrix i k) = Y i k := by
  simp [universalMatrix_apply]

@[simp]
theorem map_universalMatrix_lift (Y : Matrix ι κ S)
    (hY : A.frobeniusMul q Y = Y) :
    universalMatrix.map (lift Y hY) = Y := by
  ext i k
  simp

variable (A q κ S) in
/-- The `R`-algebra maps from the algebra of `κ`-tuples of fixed vectors to `S` are the matrices
over `S` whose columns are fixed by the Frobenius `x ↦ A * x ^ q`. -/
noncomputable def homEquiv :
    (A.FrobeniusFixedTupleAlgebra q κ →ₐ[R] S) ≃
      {Y : Matrix ι κ S // A.frobeniusMul q Y = Y} where
  toFun f := ⟨universalMatrix.map f, frobeniusMul_map_universalMatrix f⟩
  invFun Y := lift Y.val Y.property
  left_inv _ := algHom_ext (map_universalMatrix_lift _ _)
  right_inv _ := Subtype.ext (map_universalMatrix_lift _ _)

@[simp]
theorem homEquiv_apply_coe (f : A.FrobeniusFixedTupleAlgebra q κ →ₐ[R] S) :
    (homEquiv A q κ S f : Matrix ι κ S) = universalMatrix.map f :=
  (rfl)

@[simp]
theorem homEquiv_symm_apply (Y : {Y : Matrix ι κ S // A.frobeniusMul q Y = Y}) :
    (homEquiv A q κ S).symm Y = lift Y.val Y.property :=
  (rfl)

/-- When `q` vanishes in `R`, the algebra of tuples of fixed vectors is étale over `R`: it is
isomorphic to the Jacobian-open algebra of its equations, whose Jacobian determinant is `1`. -/
theorem etale [Finite κ] (hq : (q : R) = 0) :
    Algebra.Etale R (A.FrobeniusFixedTupleAlgebra q κ) := by
  classical
  have := Fintype.ofFinite κ
  let r := Ideal.Quotient.mk (Ideal.span (Set.range (A.frobeniusFixedRelation q κ)))
    (TauCeti.jacobian (A.frobeniusFixedRelation q κ))
  have hr : IsUnit r := by
    simp [r, jacobian_frobeniusFixedRelation A q κ hq]
  have : IsLocalization.Away r (A.FrobeniusFixedTupleAlgebra q κ) :=
    IsLocalization.away_of_isUnit_of_bijective _ hr Function.bijective_id
  exact Algebra.Etale.of_equiv
    ((IsLocalization.algEquiv (Submonoid.powers r) (A.FrobeniusFixedTupleAlgebra q κ)
      (TauCeti.JacobianOpenAlgebra (A.frobeniusFixedRelation q κ))).restrictScalars R).symm

section Finite

variable [DecidableEq ι]

/-- When `A` is invertible, the equations `X = A * X ^ q` of the universal matrix say
`X ^ q = A⁻¹ * X`. -/
theorem map_pow_universalMatrix (hA : IsUnit A.det) :
    (universalMatrix : Matrix ι κ (A.FrobeniusFixedTupleAlgebra q κ)).map (· ^ q) =
      A⁻¹.map (algebraMap R _) * universalMatrix := by
  conv_rhs => rw [← frobeniusMul_universalMatrix, frobeniusMul_def]
  simp [← Matrix.mul_assoc, ← Matrix.map_mul, nonsing_inv_mul A hA]

/-- Every monomial in the entries of the universal matrix lies in the span of the monomials whose
exponents are all smaller than `q`: a factor `X (i, k) ^ q` is rewritten as
`∑ j, A⁻¹ i j * X (j, k)`, which lowers the total degree by `q - 1`. -/
private theorem prod_pow_mem_span [Fintype κ] (hA : IsUnit A.det) (hq : 2 ≤ q) (m : ι × κ → ℕ) :
    ∏ x, (universalMatrix : Matrix ι κ (A.FrobeniusFixedTupleAlgebra q κ)) x.1 x.2 ^ m x ∈
      Submodule.span R (Set.range fun e : ι × κ → Fin q ↦
        ∏ x, (universalMatrix : Matrix ι κ (A.FrobeniusFixedTupleAlgebra q κ)) x.1 x.2 ^
          (e x : ℕ)) := by
  classical
  set y : ι × κ → A.FrobeniusFixedTupleAlgebra q κ := fun x ↦ universalMatrix x.1 x.2
  -- Raising the exponent of one entry by `n` multiplies the monomial by that entry to the `n`.
  have hmul (m : ι × κ → ℕ) (z : ι × κ) (n : ℕ) :
      ∏ x, y x ^ (m + (Pi.single z n : ι × κ → ℕ)) x = (∏ x, y x ^ m x) * y z ^ n := by
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    congr 1
    rw [Fintype.prod_eq_single z fun x hx ↦ by simp [hx]]
    simp
  -- Strong induction on the total degree `∑ x, m x`.
  induction h : ∑ x, m x using Nat.strong_induction_on generalizing m with
  | _ n ih =>
  by_cases hm : ∀ x, m x < q
  · exact Submodule.subset_span ⟨fun x ↦ ⟨m x, hm x⟩, rfl⟩
  push Not at hm
  obtain ⟨z, hz⟩ := hm
  -- Split off `X z ^ q` and rewrite it as a combination of the entries of the column of `z`.
  set m' : ι × κ → ℕ := m - Pi.single z q
  have hm' : m = m' + Pi.single z q := by
    ext x
    by_cases hx : x = z
    · subst hx; simp [m']; omega
    · simp [m', hx]
  have hsum : ∑ x, m x = ∑ x, m' x + q := by
    conv_lhs => rw [hm']
    simp [Finset.sum_add_distrib]
  have hyz : y z ^ q = ∑ j, algebraMap R _ (A⁻¹ z.1 j) * y (j, z.2) := by
    simpa [Matrix.mul_apply, y] using congrFun₂ (map_pow_universalMatrix hA) z.1 z.2
  rw [hm', hmul, hyz, Finset.mul_sum]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [mul_left_comm, ← Algebra.smul_def, ← pow_one (y (j, z.2)), ← hmul]
  exact Submodule.smul_mem _ _
    (ih _ (by simp [← h, hsum, Finset.sum_add_distrib]; omega) _ rfl)

/-- When `A` is invertible and `2 ≤ q`, the algebra of tuples of fixed vectors is a finite
`R`-module, spanned by the monomials in the entries of the universal matrix whose exponents are
all smaller than `q`. -/
theorem finite [Finite κ] (hA : IsUnit A.det) (hq : 2 ≤ q) :
    Module.Finite R (A.FrobeniusFixedTupleAlgebra q κ) := by
  classical
  have := Fintype.ofFinite κ
  have hN : Submodule.span R (Set.range fun e : ι × κ → Fin q ↦
      ∏ x, (universalMatrix : Matrix ι κ (A.FrobeniusFixedTupleAlgebra q κ)) x.1 x.2 ^
        (e x : ℕ)) = ⊤ := by
    rw [eq_top_iff, ← Ideal.span_range_mk_monomial_eq_top, Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    simpa [monomial_eq, map_finsuppProd, Finsupp.prod_fintype, universalMatrix_apply] using
      prod_pow_mem_span hA hq ⇑u
  exact ⟨hN ▸ Submodule.fg_span (Set.finite_range _)⟩

end Finite

section ExpChar

variable [DecidableEq ι] (p a : ℕ) [ExpChar R p]

/-- In exponential characteristic `p`, with `q = p ^ a`, the determinant `s` of the universal
square matrix satisfies `s = det A * s ^ q`, because `x ↦ x ^ q` is a ring endomorphism. -/
theorem det_universalMatrix_eq :
    (universalMatrix : Matrix ι ι (A.FrobeniusFixedTupleAlgebra (p ^ a) ι)).det =
      algebraMap R _ A.det * universalMatrix.det ^ p ^ a := by
  set mk := Ideal.Quotient.mk (Ideal.span (Set.range (A.frobeniusFixedRelation (p ^ a) ι)))
  set X : Matrix ι ι (MvPolynomial (ι × ι) R) := of fun i k ↦ MvPolynomial.X (i, k)
  have hU : (universalMatrix : Matrix ι ι (A.FrobeniusFixedTupleAlgebra (p ^ a) ι)) =
      X.map mk := by
    ext i k
    simp [universalMatrix_apply, X, mk]
  -- Over the polynomial ring `x ↦ x ^ q` is the ring endomorphism `iterateFrobenius`, whose
  -- underlying function is `(· ^ p ^ a)` by `iterateFrobenius_def`, so it commutes with `det`.
  have hpow : X.det ^ p ^ a = (X.map (· ^ p ^ a)).det := by
    have hF : ⇑(iterateFrobenius (MvPolynomial (ι × ι) R) p a) = (· ^ p ^ a) :=
      funext fun x ↦ by rw [iterateFrobenius_def]
    simpa [hF] using RingHom.map_det (iterateFrobenius _ p a) X
  have hcomm : (X.map mk).map (· ^ p ^ a) = mk.mapMatrix (X.map (· ^ p ^ a)) := by
    ext i k
    simp
  conv_lhs => rw [← frobeniusMul_universalMatrix, frobeniusMul_def]
  rw [det_mul, hU, hcomm, ← RingHom.map_det, ← hpow]
  simp [RingHom.map_det]

end ExpChar

end FrobeniusFixedTupleAlgebra

variable [DecidableEq ι]

/-- The algebra of bases of `R ^ ι` fixed by the Frobenius `x ↦ A * x ^ q`: the algebra of
`ι`-tuples of fixed vectors localized away from the determinant of the universal matrix. Its
`R`-algebra maps to `S` are the invertible matrices over `S` whose columns are fixed
(`Matrix.FrobeniusFixedBasisAlgebra.homEquiv`), that is, it represents the bases of `S ^ ι` made of
fixed vectors. That it is the coordinate algebra of a `GL_ι(𝔽_q)`-torsor, in characteristic `p` with
`q = p ^ a`, `a ≥ 1` and `A` invertible, is not proved here. -/
abbrev FrobeniusFixedBasisAlgebra : Type _ :=
  Localization.Away
    (FrobeniusFixedTupleAlgebra.universalMatrix : Matrix ι ι (A.FrobeniusFixedTupleAlgebra q ι)).det

namespace FrobeniusFixedBasisAlgebra

variable {A q}

/-- The tautological fixed basis over the algebra of fixed bases: the image of the universal
matrix of the algebra of `ι`-tuples. -/
noncomputable def universalMatrix : Matrix ι ι (A.FrobeniusFixedBasisAlgebra q) :=
  (FrobeniusFixedTupleAlgebra.universalMatrix : Matrix ι ι (A.FrobeniusFixedTupleAlgebra q ι)).map
    (algebraMap _ _)

theorem universalMatrix_def :
    (universalMatrix : Matrix ι ι (A.FrobeniusFixedBasisAlgebra q)) =
      (FrobeniusFixedTupleAlgebra.universalMatrix :
        Matrix ι ι (A.FrobeniusFixedTupleAlgebra q ι)).map (algebraMap _ _) :=
  (rfl)

/-- The tautological fixed basis is a basis: its determinant is a unit. -/
theorem isUnit_det_universalMatrix :
    IsUnit (universalMatrix : Matrix ι ι (A.FrobeniusFixedBasisAlgebra q)).det := by
  rw [universalMatrix_def, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact IsLocalization.Away.algebraMap_isUnit _

variable {S : Type*} [CommRing S] [Algebra R S]

/-- An algebra map out of the algebra of fixed bases, read on the universal matrix of the algebra
of `ι`-tuples. -/
private theorem map_universalMatrix (f : A.FrobeniusFixedBasisAlgebra q →ₐ[R] S) :
    universalMatrix.map f =
      FrobeniusFixedTupleAlgebra.universalMatrix.map
        (f.comp (IsScalarTower.toAlgHom R (A.FrobeniusFixedTupleAlgebra q ι) _)) := by
  ext i k
  simp [universalMatrix_def]

/-- The image of the tautological basis under an algebra map has fixed columns. -/
theorem frobeniusMul_map_universalMatrix (f : A.FrobeniusFixedBasisAlgebra q →ₐ[R] S) :
    A.frobeniusMul q (universalMatrix.map f) = universalMatrix.map f := by
  rw [map_universalMatrix]
  exact FrobeniusFixedTupleAlgebra.frobeniusMul_map_universalMatrix _

/-- The columns of the tautological basis are fixed by the Frobenius `x ↦ A * x ^ q`. -/
@[simp]
theorem frobeniusMul_universalMatrix :
    A.frobeniusMul q (universalMatrix : Matrix ι ι (A.FrobeniusFixedBasisAlgebra q)) =
      universalMatrix := by
  simpa using frobeniusMul_map_universalMatrix (AlgHom.id R (A.FrobeniusFixedBasisAlgebra q))

/-- Two algebra maps out of the algebra of fixed bases agree when they agree on the tautological
basis. -/
@[ext]
theorem algHom_ext {f g : A.FrobeniusFixedBasisAlgebra q →ₐ[R] S}
    (h : universalMatrix.map f = universalMatrix.map g) : f = g := by
  refine IsLocalization.algHom_ext (Submonoid.powers (FrobeniusFixedTupleAlgebra.universalMatrix :
    Matrix ι ι (A.FrobeniusFixedTupleAlgebra q ι)).det) (FrobeniusFixedTupleAlgebra.algHom_ext ?_)
  rw [map_universalMatrix, map_universalMatrix] at h
  exact h

/-- The algebra map out of the algebra of fixed bases attached to an invertible matrix `Y` over
`S` whose columns are fixed. -/
noncomputable def lift (Y : Matrix ι ι S) (hY : A.frobeniusMul q Y = Y)
    (hdet : IsUnit Y.det) : A.FrobeniusFixedBasisAlgebra q →ₐ[R] S :=
  IsLocalization.Away.liftAlgHom (A := R)
    (FrobeniusFixedTupleAlgebra.universalMatrix : Matrix ι ι (A.FrobeniusFixedTupleAlgebra q ι)).det
    (f := FrobeniusFixedTupleAlgebra.lift Y hY) <| by
    rwa [AlgHom.map_det, AlgHom.mapMatrix_apply,
      FrobeniusFixedTupleAlgebra.map_universalMatrix_lift]

@[simp]
theorem lift_algebraMap (Y : Matrix ι ι S) (hY : A.frobeniusMul q Y = Y)
    (hdet : IsUnit Y.det) (x : A.FrobeniusFixedTupleAlgebra q ι) :
    lift Y hY hdet (algebraMap _ _ x) = FrobeniusFixedTupleAlgebra.lift Y hY x := by
  simp [lift]

@[simp]
theorem lift_universalMatrix (Y : Matrix ι ι S) (hY : A.frobeniusMul q Y = Y)
    (hdet : IsUnit Y.det) (i k : ι) :
    lift Y hY hdet (universalMatrix i k) = Y i k := by
  simp [universalMatrix_def]

@[simp]
theorem map_universalMatrix_lift (Y : Matrix ι ι S)
    (hY : A.frobeniusMul q Y = Y) (hdet : IsUnit Y.det) :
    universalMatrix.map (lift Y hY hdet) = Y := by
  ext i k
  simp

variable (A q S) in
/-- The `R`-algebra maps from the algebra of fixed bases to `S` are the invertible matrices over
`S` whose columns are fixed by the Frobenius `x ↦ A * x ^ q`, that is, the bases of `S ^ ι` made of
fixed vectors. -/
noncomputable def homEquiv :
    (A.FrobeniusFixedBasisAlgebra q →ₐ[R] S) ≃
      {Y : Matrix ι ι S // A.frobeniusMul q Y = Y ∧ IsUnit Y.det} where
  toFun f := ⟨universalMatrix.map f, frobeniusMul_map_universalMatrix f, by
    rw [← AlgHom.coe_toRingHom, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact isUnit_det_universalMatrix.map f⟩
  invFun Y := lift Y.val Y.property.1 Y.property.2
  left_inv _ := algHom_ext (map_universalMatrix_lift _ _ _)
  right_inv _ := Subtype.ext (map_universalMatrix_lift _ _ _)

@[simp]
theorem homEquiv_apply_coe (f : A.FrobeniusFixedBasisAlgebra q →ₐ[R] S) :
    (homEquiv A q S f : Matrix ι ι S) = universalMatrix.map f :=
  (rfl)

@[simp]
theorem homEquiv_symm_apply
    (Y : {Y : Matrix ι ι S // A.frobeniusMul q Y = Y ∧ IsUnit Y.det}) :
    (homEquiv A q S).symm Y = lift Y.val Y.property.1 Y.property.2 :=
  (rfl)

/-- When `q` vanishes in `R`, the algebra of fixed bases is étale over `R`, as a localization of
the étale algebra of `ι`-tuples of fixed vectors. -/
theorem etale (hq : (q : R) = 0) : Algebra.Etale R (A.FrobeniusFixedBasisAlgebra q) := by
  have := FrobeniusFixedTupleAlgebra.etale (A := A) (κ := ι) hq
  infer_instance

section CharP

variable (p a : ℕ) [Fact p.Prime] [CharP R p]

/-- In characteristic `p`, with `q = p ^ a` and `a ≠ 0`, the algebra of fixed bases is a quotient of
the algebra of `ι`-tuples of fixed vectors: the determinant `s` of the universal matrix satisfies
`s = det A * s ^ q`, so it becomes invertible on the clopen piece cut out by the idempotent
`det A * s ^ (q - 1)`, with inverse `det A * s ^ (q - 2)`. -/
theorem algebraMap_surjective (ha : a ≠ 0) :
    Function.Surjective
      (algebraMap (A.FrobeniusFixedTupleAlgebra (p ^ a) ι)
        (A.FrobeniusFixedBasisAlgebra (p ^ a))) := by
  set s := (FrobeniusFixedTupleAlgebra.universalMatrix :
    Matrix ι ι (A.FrobeniusFixedTupleAlgebra (p ^ a) ι)).det
  obtain ⟨r, hr⟩ : ∃ r, p ^ a = r + 2 :=
    Nat.exists_eq_add_of_le' (le_trans (Fact.out : p.Prime).two_le
      (Nat.le_self_pow ha p))
  set t := algebraMap R _ A.det * s ^ r
  have hst : s * (s * t) = s := by
    calc s * (s * t) = algebraMap R _ A.det * s ^ (r + 2) := by ring
      _ = s := by rw [← hr]; exact (FrobeniusFixedTupleAlgebra.det_universalMatrix_eq p a).symm
  -- `t` becomes a unit, so the localization away from `s` is also the localization away from the
  -- idempotent `s * t`.
  have ht : IsUnit (algebraMap _ (A.FrobeniusFixedBasisAlgebra (p ^ a)) t) := by
    refine IsUnit.of_mul_eq_one_right (algebraMap _ _ s)
      ((IsLocalization.Away.algebraMap_isUnit s).mul_left_cancel ?_)
    rw [← map_mul, ← map_mul, hst, mul_one]
  have := IsLocalization.Away.mul_of_isUnit s t ht
  refine IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem (s * t) ?_
  calc s * t * (s * t) = s * (s * t) * t := by ring
    _ = s * t := by rw [hst]

/-- In characteristic `p`, with `q = p ^ a`, `a ≠ 0` and `A` invertible, the algebra of fixed bases
is a finite `R`-module. Together with `Matrix.FrobeniusFixedBasisAlgebra.etale` it is a finite
étale `R`-algebra. -/
theorem finite (ha : a ≠ 0) (hA : IsUnit A.det) :
    Module.Finite R (A.FrobeniusFixedBasisAlgebra (p ^ a)) := by
  have := FrobeniusFixedTupleAlgebra.finite (κ := ι) hA
    (le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow ha p))
  exact Module.Finite.of_surjective
    (IsScalarTower.toAlgHom R (A.FrobeniusFixedTupleAlgebra (p ^ a) ι) _).toLinearMap
    (algebraMap_surjective p a ha)

/-- In characteristic `p`, with `q = p ^ a`, `a ≠ 0` and `A` invertible, the algebra of fixed bases
has a point with values in every algebraically closed field `K` over `R`: over `K` the free
Frobenius module with matrix `A` has a basis of fixed vectors, by Lang's theorem for `GL_ι(K)`
(`Matrix.exists_isUnit_mul_map_iterateFrobenius_eq`). -/
theorem nonempty_algHom_of_isAlgClosed (ha : a ≠ 0) (hA : IsUnit A.det) (K : Type*) [Field K]
    [IsAlgClosed K] [Algebra R K] :
    Nonempty (A.FrobeniusFixedBasisAlgebra (p ^ a) →ₐ[R] K) := by
  have : CharP K p := (CharP.charP_iff_prime_eq_zero Fact.out).2 <| by
    rw [← map_natCast (algebraMap R K), CharP.cast_eq_zero, map_zero]
  have hAK : IsUnit (A.map (algebraMap R K)) := by
    rw [isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hA.map _
  obtain ⟨Y, hY, hAY⟩ := exists_isUnit_mul_map_iterateFrobenius_eq (p := p) ha hAK
  have hmap : Y.map (· ^ p ^ a) = Y.map (iterateFrobenius K p a) := by
    ext
    simp [iterateFrobenius_def]
  exact ⟨lift Y (by rw [frobeniusMul_def, hmap, hAY]) ((isUnit_iff_isUnit_det Y).1 hY)⟩

/-- In characteristic `p`, with `q = p ^ a`, `a ≠ 0` and `A` invertible, the algebra of fixed bases
is faithfully flat over `R`: it is flat, being étale, and each prime `P` of `R` is the contraction
of the kernel of a point with values in an algebraic closure of the residue field at `P`
(`Matrix.FrobeniusFixedBasisAlgebra.nonempty_algHom_of_isAlgClosed`). With
`Matrix.FrobeniusFixedBasisAlgebra.etale` and `Matrix.FrobeniusFixedBasisAlgebra.finite`, it is a
faithfully flat finite étale `R`-algebra over which the free Frobenius module with matrix `A`
acquires a basis of fixed vectors, the columns of
`Matrix.FrobeniusFixedBasisAlgebra.universalMatrix`. -/
theorem faithfullyFlat (ha : a ≠ 0) (hA : IsUnit A.det) :
    Module.FaithfullyFlat R (A.FrobeniusFixedBasisAlgebra (p ^ a)) := by
  have := etale (A := A) (q := p ^ a) (by simp [ha])
  refine .of_comap_surjective fun P ↦ ?_
  obtain ⟨f⟩ := nonempty_algHom_of_isAlgClosed p a ha hA
    (AlgebraicClosure P.asIdeal.ResidueField)
  refine ⟨⟨RingHom.ker f, RingHom.ker_isPrime f⟩, PrimeSpectrum.ext ?_⟩
  simp only [PrimeSpectrum.comap_asIdeal]
  rw [← RingHom.ker_coe_toRingHom, RingHom.comap_ker, AlgHom.comp_algebraMap,
    IsScalarTower.algebraMap_eq R P.asIdeal.ResidueField,
    RingHom.ker_comp_of_injective _ (FaithfulSMul.algebraMap_injective _ _),
    Ideal.ker_algebraMap_residueField]

end CharP

end FrobeniusFixedBasisAlgebra

end Matrix
