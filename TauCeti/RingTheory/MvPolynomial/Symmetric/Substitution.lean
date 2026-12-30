/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
import TauCeti.Data.Fin.VecNotation
import TauCeti.Data.Multiset.Bind
import TauCeti.Data.Multiset.Fintype

/-!
# Substitution in symmetric multivariate polynomials

Substituting into a symmetric multivariate polynomial a family of polynomials that is permuted
along with the variables, for instance the same univariate polynomial in every variable,
preserves symmetry. For finitely many variables over a commutative ring, Mathlib's fundamental
theorem of symmetric polynomials (`MvPolynomial.esymmAlgHom_surjective`) then expresses the
substituted polynomial in the elementary symmetric polynomials.

In the other direction, substituting the elementary symmetric polynomials for the variables
gives the ring endomorphism `TauCeti.esymmSubst` of `MvPolynomial (Fin n) R`. It agrees with
Mathlib's `MvPolynomial.esymmAlgHom`, so over a commutative ring it is injective: an expression of
a symmetric polynomial in the elementary symmetric polynomials is unique.

## Main declarations

* `MvPolynomial.IsSymmetric.bind₁`: substituting an equivariant family of polynomials preserves
  symmetry.
* `MvPolynomial.IsSymmetric.bind₁_aeval_X`: uniform univariate substitution preserves
  symmetry.
* `MvPolynomial.IsSymmetric.exists_aeval_eq_aeval_esymm`: the values of a symmetric polynomial are
  polynomial expressions in the elementary symmetric functions of the arguments.
* `MvPolynomial.exists_esymm_map_product_eq_aeval_esymm`: the elementary symmetric functions of the
  values `f(a, b)` of a polynomial at the pairs of elements of a multiset `s`, for instance of the
  differences `a - b`, are polynomial expressions in those of `s`.
* `MvPolynomial.exists_esymm_map_product_sub_eq_aeval_esymm`: the case of the differences.
* `TauCeti.esymmSubst`: the substitution of the elementary symmetric polynomials
  `e_1, …, e_n` for the variables `X_0, …, X_(n-1)`.
* `TauCeti.esymmSubst_injective`: over a commutative ring, elementary-symmetric substitution is
  injective, by the fundamental theorem of symmetric polynomials.
-/

public section

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R] {p : MvPolynomial σ R}

/-- Substituting into a symmetric polynomial a family of polynomials `f` that is equivariant
under permutations of the variables, `rename e (f i) = f (e i)`, yields a symmetric
polynomial. -/
protected theorem IsSymmetric.bind₁ (hp : p.IsSymmetric) {f : σ → MvPolynomial σ R}
    (hf : ∀ (e : Equiv.Perm σ) (i : σ), rename e (f i) = f (e i)) :
    (aeval f p).IsSymmetric := fun e => by
  conv_rhs => rw [← hp e, aeval_rename, Function.comp_def]
  simp_rw [rename_aeval, hf]

/-- Substituting the same univariate polynomial into every variable of a symmetric multivariate
polynomial preserves symmetry. -/
theorem IsSymmetric.bind₁_aeval_X (hp : p.IsSymmetric) (q : Polynomial R) :
    (aeval (fun i => Polynomial.aeval (X i : MvPolynomial σ R) q) p).IsSymmetric :=
  hp.bind₁ fun e i => by rw [← Polynomial.aeval_algHom_apply, rename_X]

section Esymm

/-- **A symmetric polynomial is evaluated through the elementary symmetric functions of the
values.** For a symmetric polynomial `p` in at most `m` variables there is a polynomial `q` in `m`
variables with `p(w) = q(e₁(w), …, e_m(w))` for every family `w` of elements of a commutative
algebra. This is the fundamental theorem of symmetric polynomials (`MvPolynomial.esymmAlgHom`)
after evaluation. -/
theorem IsSymmetric.exists_aeval_eq_aeval_esymm {σ R : Type*} [Fintype σ] [CommRing R]
    {p : MvPolynomial σ R} (hp : p.IsSymmetric) (m : ℕ) (hm : Fintype.card σ ≤ m) :
    ∃ q : MvPolynomial (Fin m) R, ∀ {A : Type*} [CommSemiring A] [Algebra R A] (w : σ → A),
      aeval w p = aeval (fun i : Fin m ↦ (Finset.univ.val.map w).esymm (i + 1)) q :=
  ⟨rename (Fin.castLE hm) ((esymmAlgEquiv σ R rfl).symm ⟨p, hp⟩), fun w ↦ by
    rw [aeval_rename, ← symmetricSubalgebra.aevalMultiset_map w ⟨p, hp⟩,
      symmetricSubalgebra.aevalMultiset_apply]
    simp only [Function.comp_def, Fin.val_castLE]⟩

/-- **The elementary symmetric functions of the values of a polynomial at the pairs of roots.** For
a polynomial `f` in two variables, the elementary symmetric functions of the multiset of the values
`f(a, b)`, for `a` and `b` in a multiset `s` of `m` elements of a commutative algebra, are
polynomials in the elementary symmetric functions `e₁(s), …, e_m(s)`, which do not depend on `s`.
For `f = X 0 - X 1` these are the elementary symmetric functions of the differences of the elements
of `s`. -/
theorem exists_esymm_map_product_eq_aeval_esymm {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin 2) R) (m j : ℕ) :
    ∃ q : MvPolynomial (Fin m) R, ∀ {A : Type*} [CommSemiring A] [Algebra R A] (s : Multiset A),
      Multiset.card s = m →
        ((s ×ˢ s).map fun x ↦ aeval ![x.1, x.2] f).esymm j =
          aeval (fun i : Fin m ↦ s.esymm (i + 1)) q := by
  let g (x : Fin m × Fin m) : MvPolynomial (Fin m) R := aeval ![X x.1, X x.2] f
  have hsymm : (aeval g (esymm (Fin m × Fin m) R j)).IsSymmetric := fun e ↦ by
    have hg (x : Fin m × Fin m) : rename e (g x) = g (e.prodCongr e x) := by
      have h := congrArg (aeval · f) (Matrix.comp_vec2 (rename (R := R) e) (X x.1) (X x.2))
      simp only [Function.comp_def, rename_X] at h
      rw [rename_aeval]
      exact h
    conv_rhs => rw [← rename_esymm _ R j (e.prodCongr e), aeval_rename, Function.comp_def]
    simp_rw [rename_aeval, hg]
  obtain ⟨q, hq⟩ := hsymm.exists_aeval_eq_aeval_esymm m (Fintype.card_fin m).le
  refine ⟨q, fun s hs ↦ ?_⟩
  obtain ⟨w, rfl⟩ := Multiset.exists_fin_univ_val_map_eq hs
  rw [← hq w, ← AlgHom.comp_apply, comp_aeval, aeval_esymm_eq_multiset_esymm,
    ← Multiset.prodMap_map_product, Multiset.map_map, ← Finset.product_val,
    Finset.univ_product_univ]
  congr 1
  refine Multiset.map_congr rfl fun x _ ↦ ?_
  have h := congrArg (aeval · f) (Matrix.comp_vec2 (aeval (R := R) w) (X x.1) (X x.2))
  simp only [Function.comp_def, aeval_X] at h
  rw [← AlgHom.comp_apply, comp_aeval]
  exact h.symm

/-- **The elementary symmetric functions of the differences of the elements of a multiset.** The
elementary symmetric functions of the multiset of the `m²` differences `a - b` of the elements of a
multiset `s` of `m` elements of a commutative algebra are polynomials in the elementary symmetric
functions `e₁(s), …, e_m(s)`, which do not depend on `s`. This is
`MvPolynomial.exists_esymm_map_product_eq_aeval_esymm` for `f = X 0 - X 1`. -/
theorem exists_esymm_map_product_sub_eq_aeval_esymm (R : Type*) [CommRing R] (m j : ℕ) :
    ∃ q : MvPolynomial (Fin m) R, ∀ {A : Type*} [CommRing A] [Algebra R A] (s : Multiset A),
      Multiset.card s = m →
        ((s ×ˢ s).map fun x ↦ x.1 - x.2).esymm j =
          aeval (fun i : Fin m ↦ s.esymm (i + 1)) q := by
  obtain ⟨q, hq⟩ :=
    exists_esymm_map_product_eq_aeval_esymm (X 0 - X 1 : MvPolynomial (Fin 2) R) m j
  refine ⟨q, fun s hs ↦ ?_⟩
  simpa only [map_sub, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one] using hq s hs

end Esymm

end MvPolynomial

namespace TauCeti

section esymmSubst

variable {R : Type*}

/-- The substitution sending variable `i` to the elementary symmetric polynomial `e_(i+1)`. -/
noncomputable def esymmSubst [CommSemiring R] (n : ℕ) :
    MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) R :=
  (MvPolynomial.aeval fun i : Fin n => MvPolynomial.esymm (Fin n) R ((i : ℕ) + 1)).toRingHom

/-- Elementary-symmetric substitution sends `X i` to `e_(i+1)`. -/
@[simp]
theorem esymmSubst_X [CommSemiring R] (n : ℕ) (i : Fin n) :
    esymmSubst n (MvPolynomial.X i) = MvPolynomial.esymm (Fin n) R ((i : ℕ) + 1) := by
  simp [esymmSubst]

/-- Elementary-symmetric substitution agrees with Mathlib's fundamental-theorem map. -/
theorem esymmSubst_apply [CommSemiring R] (n : ℕ) (p : MvPolynomial (Fin n) R) :
    esymmSubst n p = (MvPolynomial.esymmAlgHom (Fin n) R n p).val :=
  (MvPolynomial.esymmAlgHom_apply p).symm

/-- Substitution by the elementary symmetric polynomials is injective. -/
lemma esymmSubst_injective [CommRing R] (n : ℕ) :
    Function.Injective (esymmSubst (R := R) n) := fun p q hpq =>
  (MvPolynomial.esymmAlgHom_fin_bijective R n).1 <| Subtype.ext <| by
    simpa only [← esymmSubst_apply] using hpq

end esymmSubst

end TauCeti
