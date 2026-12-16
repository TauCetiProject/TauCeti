/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.Algebra.MvPolynomial.Rename
public import TauCeti.Combinatorics.Enumerative.Composition
import TauCeti.Data.Finsupp.Single
import TauCeti.Data.Finsupp.Weight
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Quasisymmetric polynomials

A polynomial in a linearly ordered alphabet `σ` is *quasisymmetric* when, for every sequence of
positive exponents `a_0, …, a_(k-1)`, the monomials `x_(φ 0)^(a_0) ⋯ x_(φ (k-1))^(a_(k-1))` have the
same coefficient for every strictly increasing choice of letters `φ 0 < ⋯ < φ (k-1)`
(`MvPolynomial.IsQuasisymmetric`). Symmetric polynomials are quasisymmetric, but not conversely:
in two letters `x_0² x_1` is quasisymmetric and not symmetric.

Quasisymmetry has a second, coordinate-free form. For an order embedding `φ : Fin k ↪o σ`, Mathlib's
`MvPolynomial.killCompl` sends `x_(φ i)` to `x_i` and every other letter to `0`. A polynomial is
quasisymmetric exactly when all order embeddings of the same `Fin k` give the same image
(`MvPolynomial.isQuasisymmetric_iff_killCompl`). Since each `killCompl` is an algebra map, the
quasisymmetric polynomials form a subalgebra (`TauCeti.quasisymmetricSubalgebra`), and since
order embeddings compose, discarding the letters outside the range of a strictly increasing map of
alphabets preserves quasisymmetry (`MvPolynomial.IsQuasisymmetric.killCompl`). In particular,
setting the last of `d + 1` variables to zero sends quasisymmetric polynomials to quasisymmetric
polynomials, so that quasisymmetric polynomials in the alphabets `Fin d` can be assembled into
families compatible under this map, as the stable symmetric functions are. The homogeneous
components of a quasisymmetric polynomial are quasisymmetric as well.

Reversing the order of the alphabet preserves quasisymmetry too: for a strictly antitone
surjection `f : σ → τ`, such as `Fin.rev`, renaming along `f` sends quasisymmetric polynomials to
quasisymmetric polynomials (`MvPolynomial.IsQuasisymmetric.rename_of_strictAnti`). After reversing
the variables `Fin (d + 1)`, setting the last variable to zero sets the first variable of the
original polynomial to zero, and for a quasisymmetric polynomial this gives the same result as
setting its last variable to zero. So on quasisymmetric polynomials, reversing the variables
commutes with setting the last variable to zero
(`MvPolynomial.IsQuasisymmetric.aeval_snoc_zero_rename_rev`), and reversing the variables in each
alphabet `Fin d` carries compatible families of quasisymmetric polynomials to compatible families.

## Main definitions

* `MvPolynomial.IsQuasisymmetric`: the coefficient of `∏ᵢ x_(φ i)^(aᵢ)`, for positive exponents
  `a`, does not depend on the order embedding `φ : Fin k ↪o σ`.
* `TauCeti.quasisymmetricSubalgebra`: the subalgebra of quasisymmetric polynomials.
* `TauCeti.quasisymmetricHomogeneousSubmodule σ R n`: the quasisymmetric polynomials that are
  homogeneous of degree `n`.

## Main results

* `MvPolynomial.isQuasisymmetric_iff`: the defining condition, for downstream use.
* `MvPolynomial.isQuasisymmetric_iff_coeff_mapDomain`: the condition also holds for exponents that
  are allowed to vanish.
* `MvPolynomial.isQuasisymmetric_iff_killCompl`: the form through `MvPolynomial.killCompl`.
* `MvPolynomial.IsSymmetric.isQuasisymmetric`: symmetric polynomials are quasisymmetric.
* `TauCeti.symmetricSubalgebra_le_quasisymmetricSubalgebra`: the symmetric polynomials form a
  subalgebra of the quasisymmetric polynomials.
* `MvPolynomial.IsQuasisymmetric.killCompl`: discarding the letters outside the range of a strictly
  increasing map preserves quasisymmetry.
* `MvPolynomial.IsQuasisymmetric.aeval_snoc_zero`: setting the last variable to zero preserves
  quasisymmetry.
* `MvPolynomial.IsQuasisymmetric.rename_of_strictAnti`: reversing the order of the alphabet
  preserves quasisymmetry.
* `MvPolynomial.IsQuasisymmetric.aeval_snoc_zero_rename_rev`: on quasisymmetric polynomials,
  reversing the variables commutes with setting the last variable to zero.
* `MvPolynomial.IsQuasisymmetric.homogeneousComponent`: the homogeneous components of a
  quasisymmetric polynomial are quasisymmetric.
* `MvPolynomial.IsQuasisymmetric.eq_of_aeval_snoc_zero_eq`: a quasisymmetric polynomial of total
  degree at most `d` in `d + 1` variables is determined by its value at `x_d = 0`.

## References

* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984), where quasisymmetric functions are introduced.
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.19.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, Definition 5.1.1.
-/

public section

namespace MvPolynomial

open Finsupp

variable {σ τ R S : Type*} [LinearOrder σ] [CommSemiring R] [CommSemiring S]

/-- A polynomial in a linearly ordered alphabet is **quasisymmetric** when, for every sequence of
positive exponents `a : Fin k → ℕ`, the monomial `∏ᵢ x_(φ i)^(aᵢ)` has the same coefficient for
every order embedding `φ : Fin k ↪o σ`, that is, for every strictly increasing choice of letters. -/
def IsQuasisymmetric (p : MvPolynomial σ R) : Prop :=
  ∀ (k : ℕ) (a : Fin k → ℕ), (∀ i, 0 < a i) → ∀ φ ψ : Fin k ↪o σ,
    p.coeff (∑ i, single (φ i) (a i)) = p.coeff (∑ i, single (ψ i) (a i))

/-- The defining condition of `MvPolynomial.IsQuasisymmetric`: for positive exponents
`a : Fin k → ℕ`, the coefficient of `∏ᵢ x_(φ i)^(aᵢ)` does not depend on the order embedding
`φ : Fin k ↪o σ`. -/
theorem isQuasisymmetric_iff {p : MvPolynomial σ R} :
    p.IsQuasisymmetric ↔ ∀ (k : ℕ) (a : Fin k → ℕ), (∀ i, 0 < a i) → ∀ φ ψ : Fin k ↪o σ,
      p.coeff (∑ i, single (φ i) (a i)) = p.coeff (∑ i, single (ψ i) (a i)) :=
  Iff.rfl

/-- **Quasisymmetry with vanishing exponents**: a polynomial is quasisymmetric exactly when, for
every exponent vector `s` on `Fin k`, whose entries may vanish, the coefficients at
`s.mapDomain φ` agree for all order embeddings `φ : Fin k ↪o σ`. -/
theorem isQuasisymmetric_iff_coeff_mapDomain {p : MvPolynomial σ R} :
    p.IsQuasisymmetric ↔ ∀ (k : ℕ) (φ ψ : Fin k ↪o σ) (s : Fin k →₀ ℕ),
      p.coeff (s.mapDomain φ) = p.coeff (s.mapDomain ψ) := by
  refine ⟨fun hp k φ ψ s => ?_, fun hp k a _ φ ψ => ?_⟩
  · -- Enumerate the support of `s` increasingly by `ι`; on it the exponents of `s` are positive.
    set ι := s.support.orderEmbOfFin rfl
    have hs : (equivFunOnFinite.symm fun i => s (ι i)).mapDomain ι = s := by
      have hι : equivFunOnFinite.symm (fun i => s (ι i)) = s.comapDomain ι ι.injective.injOn := by
        ext i
        simp only [coe_equivFunOnFinite_symm, comapDomain_apply]
      rw [hι]
      exact mapDomain_comapDomain ι ι.injective s (by rw [Finset.range_orderEmbOfFin])
    have key : ∀ χ : Fin k ↪o σ, s.mapDomain χ = ∑ i, single ((ι.trans χ) i) (s (ι i)) := by
      intro χ
      rw [← mapDomain_equivFunOnFinite_symm, RelEmbedding.coe_trans, mapDomain_comp, hs]
    rw [key, key]
    exact hp _ _ (fun i => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
      (s.support.orderEmbOfFin_mem rfl i))) _ _
  · rw [← mapDomain_equivFunOnFinite_symm, ← mapDomain_equivFunOnFinite_symm]
    exact hp k φ ψ _

/-- **Quasisymmetry through `killCompl`**: a polynomial is quasisymmetric exactly when discarding
the letters outside the range of an order embedding `φ : Fin k ↪o σ`, and renaming `x_(φ i)` to
`x_i`, gives a result independent of `φ`. -/
theorem isQuasisymmetric_iff_killCompl {p : MvPolynomial σ R} :
    p.IsQuasisymmetric ↔
      ∀ (k : ℕ) (φ ψ : Fin k ↪o σ), killCompl φ.injective p = killCompl ψ.injective p := by
  simp only [isQuasisymmetric_iff_coeff_mapDomain, MvPolynomial.ext_iff, coeff_killCompl]

namespace IsQuasisymmetric

variable {p q : MvPolynomial σ R}

/-- The coefficients of a quasisymmetric polynomial at `s.mapDomain φ` and `s.mapDomain ψ` agree,
for order embeddings `φ ψ : Fin k ↪o σ` and any exponent vector `s` on `Fin k`. -/
theorem coeff_mapDomain_eq (hp : p.IsQuasisymmetric) {k : ℕ} (φ ψ : Fin k ↪o σ)
    (s : Fin k →₀ ℕ) : p.coeff (s.mapDomain φ) = p.coeff (s.mapDomain ψ) :=
  isQuasisymmetric_iff_coeff_mapDomain.mp hp k φ ψ s

/-- Discarding the letters outside the range of two order embeddings of the same `Fin k` turns a
quasisymmetric polynomial into the same polynomial in `Fin k`. -/
theorem killCompl_eq (hp : p.IsQuasisymmetric) {k : ℕ} (φ ψ : Fin k ↪o σ) :
    killCompl φ.injective p = killCompl ψ.injective p :=
  isQuasisymmetric_iff_killCompl.mp hp k φ ψ

@[simp]
theorem C (r : R) : IsQuasisymmetric (C r : MvPolynomial σ R) :=
  isQuasisymmetric_iff_killCompl.mpr fun _ _ _ => by rw [killCompl_C, killCompl_C]

@[simp]
theorem zero : IsQuasisymmetric (0 : MvPolynomial σ R) := by
  simpa only [map_zero] using C (σ := σ) (0 : R)

@[simp]
theorem one : IsQuasisymmetric (1 : MvPolynomial σ R) := by
  simpa only [map_one] using C (σ := σ) (1 : R)

theorem add (hp : p.IsQuasisymmetric) (hq : q.IsQuasisymmetric) : (p + q).IsQuasisymmetric :=
  isQuasisymmetric_iff_killCompl.mpr fun _ φ ψ => by
    rw [map_add, map_add, hp.killCompl_eq φ ψ, hq.killCompl_eq φ ψ]

theorem mul (hp : p.IsQuasisymmetric) (hq : q.IsQuasisymmetric) : (p * q).IsQuasisymmetric :=
  isQuasisymmetric_iff_killCompl.mpr fun _ φ ψ => by
    rw [map_mul, map_mul, hp.killCompl_eq φ ψ, hq.killCompl_eq φ ψ]

theorem smul (r : R) (hp : p.IsQuasisymmetric) : (r • p).IsQuasisymmetric := by
  simpa only [smul_eq_C_mul] using (C r).mul hp

/-- Changing the coefficients along a ring homomorphism preserves quasisymmetry. -/
@[simp]
theorem map (hp : p.IsQuasisymmetric) (f : R →+* S) : (map f p).IsQuasisymmetric :=
  isQuasisymmetric_iff_killCompl.mpr fun k φ ψ => by
    rw [killCompl_map, killCompl_map, hp.killCompl_eq φ ψ]

/-- **Discarding letters preserves quasisymmetry**: for a strictly increasing map of alphabets
`f : τ → σ`, discarding the letters outside the range of `f` and renaming `x_(f j)` to `x_j` sends
quasisymmetric polynomials to quasisymmetric polynomials. -/
theorem killCompl [LinearOrder τ] (hp : p.IsQuasisymmetric) {f : τ → σ} (hf : StrictMono f) :
    (killCompl hf.injective p).IsQuasisymmetric :=
  isQuasisymmetric_iff_coeff_mapDomain.mpr fun k φ ψ s => by
    have h := hp.coeff_mapDomain_eq (.ofStrictMono _ (hf.comp φ.strictMono))
      (.ofStrictMono _ (hf.comp ψ.strictMono)) s
    simp only [OrderEmbedding.coe_ofStrictMono, mapDomain_comp] at h
    simpa only [coeff_killCompl] using h

/-- **Setting the last variable to zero preserves quasisymmetry**: evaluating a quasisymmetric
polynomial in `d + 1` variables at `x_0, …, x_(d-1), 0` gives a quasisymmetric polynomial in `d`
variables. -/
theorem aeval_snoc_zero {d : ℕ} {p : MvPolynomial (Fin (d + 1)) R} (hp : p.IsQuasisymmetric) :
    (aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) p).IsQuasisymmetric := by
  rw [aeval_snoc_X_zero_eq_killCompl]
  exact hp.killCompl Fin.strictMono_castSucc

/-- **Reversing the alphabet preserves quasisymmetry**: for a strictly antitone surjection
`f : σ → τ` of linearly ordered alphabets, such as `Fin.rev`, renaming `x_a` to `x_(f a)` sends
quasisymmetric polynomials to quasisymmetric polynomials. -/
theorem rename_of_strictAnti [LinearOrder τ] (hp : p.IsQuasisymmetric) {f : σ → τ}
    (hf : StrictAnti f) (hf' : Function.Surjective f) : (rename f p).IsQuasisymmetric := by
  obtain ⟨e, rfl⟩ : ∃ e : σ ≃ τ, ⇑e = f :=
    ⟨.ofBijective f ⟨hf.injective, hf'⟩, Equiv.coe_ofBijective _ _⟩
  have he := Function.strictAnti_of_rightInverse hf e.rightInverse_symm
  refine isQuasisymmetric_iff_coeff_mapDomain.mpr fun k φ ψ s => ?_
  -- The monomial `s.mapDomain χ` is the image under `e` of the monomial with the exponents of `s`
  -- reversed, placed along the order embedding `e.symm ∘ χ ∘ Fin.rev`.
  have key (χ : Fin k ↪o τ) : (rename e p).coeff (s.mapDomain χ) =
      p.coeff ((s.mapDomain Fin.rev).mapDomain (OrderEmbedding.ofStrictMono _
        ((he.comp_strictMono χ.strictMono).comp Fin.rev_strictAnti))) := by
    have hχ : (e ∘ (e.symm ∘ χ) ∘ Fin.rev) ∘ Fin.rev = χ := funext fun i => by
      simp only [Function.comp_apply, Fin.rev_rev, Equiv.apply_symm_apply]
    rw [← coeff_rename_mapDomain e e.injective, ← mapDomain_comp, ← mapDomain_comp,
      OrderEmbedding.coe_ofStrictMono, hχ]
  rw [key φ, key ψ, hp.coeff_mapDomain_eq]

/-- **Reversing the alphabet commutes with setting the last variable to zero** on quasisymmetric
polynomials: for `p` quasisymmetric in `d + 1` variables, reversing the order of the variables and
then setting the last one to zero gives the reversal of `p` evaluated at `x_0, …, x_(d-1), 0`.

Without quasisymmetry this fails: in two variables, `x_0` reverses to `x_1`, which vanishes at
`x_1 = 0`, while `x_0` itself does not. -/
theorem aeval_snoc_zero_rename_rev {d : ℕ} {p : MvPolynomial (Fin (d + 1)) R}
    (hp : p.IsQuasisymmetric) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) (rename Fin.rev p) =
      rename Fin.rev (aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) p) := by
  rw [aeval_snoc_X_zero_eq_killCompl, killCompl_castSucc_rename_rev]
  -- `Fin.succOrderEmb d` and `Fin.castSuccOrderEmb` coerce to `Fin.succ` and `Fin.castSucc` by
  -- `rfl` (`Fin.coe_succOrderEmb`, `Fin.coe_castSuccOrderEmb`).
  exact congrArg (rename Fin.rev) (hp.killCompl_eq (Fin.succOrderEmb d) Fin.castSuccOrderEmb)

/-- The homogeneous components of a quasisymmetric polynomial are quasisymmetric. -/
theorem homogeneousComponent (hp : p.IsQuasisymmetric) (n : ℕ) :
    (homogeneousComponent n p).IsQuasisymmetric :=
  isQuasisymmetric_iff_coeff_mapDomain.mpr fun k φ ψ s => by
    simp only [coeff_homogeneousComponent, degree_mapDomain, hp.coeff_mapDomain_eq φ ψ s]

/-- **Moving a monomial along the alphabet**: a quasisymmetric polynomial has the same coefficient
at an exponent vector `t` of degree `n` as at the monomial `∏ᵢ x_(φ i)^(aᵢ)` of the composition
`(a_0, …, a_(k-1))` of `t` (`Composition.ofFinsupp`), along any order embedding
`φ : Fin k ↪o σ`. -/
theorem coeff_eq_coeff_sum_single_ofFinsupp (hp : p.IsQuasisymmetric) {n : ℕ} {t : σ →₀ ℕ}
    (ht : t.degree = n) (φ : Fin (Composition.ofFinsupp t ht).length ↪o σ) :
    p.coeff t = p.coeff (∑ i, single (φ i) ((Composition.ofFinsupp t ht).blocksFun i)) := by
  rw [← congrArg p.coeff (Composition.sum_single_ofFinsupp_blocksFun t ht)]
  exact isQuasisymmetric_iff.mp hp _ _ (Composition.ofFinsupp t ht).one_le_blocksFun _ _

/-- **A quasisymmetric polynomial of total degree at most `d` in `d + 1` variables is determined by
its value at `x_d = 0`.** Each of its monomials involves at most `d` letters, and by quasisymmetry
its coefficient does not change when these letters are moved, in order, onto the first `d`
letters. -/
theorem eq_of_aeval_snoc_zero_eq {d : ℕ} {p q : MvPolynomial (Fin (d + 1)) R}
    (hp : p.IsQuasisymmetric) (hq : q.IsQuasisymmetric) (hpd : p.totalDegree ≤ d)
    (hqd : q.totalDegree ≤ d)
    (h : aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) p =
      aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) q) : p = q := by
  rw [aeval_snoc_X_zero_eq_killCompl] at h
  ext t
  by_cases ht : t.support.card ≤ d
  · -- Move the letters of `t` onto the first `d` letters, which survive `x_d = 0`.
    have hk : (Composition.ofFinsupp t rfl).length ≤ d :=
      (Composition.ofFinsupp_length t rfl).trans_le ht
    have key (r : MvPolynomial (Fin (d + 1)) R) (hr : r.IsQuasisymmetric) :
        r.coeff t = (MvPolynomial.killCompl (Fin.castSucc_injective d) r).coeff
          (∑ i, single (Fin.castLE hk i) ((Composition.ofFinsupp t rfl).blocksFun i)) := by
      rw [coeff_killCompl, mapDomain_finsetSum, hr.coeff_eq_coeff_sum_single_ofFinsupp rfl
        ((Fin.castLEOrderEmb hk).trans Fin.castSuccOrderEmb)]
      simp only [mapDomain_single, RelEmbedding.coe_trans, Fin.coe_castLEOrderEmb,
        Fin.coe_castSuccOrderEmb, Function.comp_apply]
    rw [key p hp, key q hq, h]
  · -- Otherwise `t` has degree more than `d`, so it is a monomial of neither polynomial.
    have hdeg : d < t.degree := (not_le.mp ht).trans_le t.card_support_le_degree
    rw [coeff_eq_zero_of_totalDegree_lt (by simpa [degree_apply] using hpd.trans_lt hdeg),
      coeff_eq_zero_of_totalDegree_lt (by simpa [degree_apply] using hqd.trans_lt hdeg)]

end IsQuasisymmetric

namespace IsQuasisymmetric

variable {R : Type*} [CommRing R] {p q : MvPolynomial σ R}

theorem neg (hp : p.IsQuasisymmetric) : (-p).IsQuasisymmetric :=
  isQuasisymmetric_iff_killCompl.mpr fun _ φ ψ => by rw [map_neg, map_neg, hp.killCompl_eq φ ψ]

theorem sub (hp : p.IsQuasisymmetric) (hq : q.IsQuasisymmetric) : (p - q).IsQuasisymmetric := by
  simpa only [sub_eq_add_neg] using hp.add hq.neg

end IsQuasisymmetric

/-- **Symmetric polynomials are quasisymmetric**: two order embeddings `φ ψ : Fin k ↪o σ` differ by
a permutation of the alphabet, which does not change the coefficients of a symmetric polynomial. -/
theorem IsSymmetric.isQuasisymmetric {p : MvPolynomial σ R} (hp : p.IsSymmetric) :
    p.IsQuasisymmetric := by
  refine isQuasisymmetric_iff_coeff_mapDomain.mpr fun k φ ψ s => ?_
  -- Extend the bijection `φ i ↦ ψ i` between the two finite ranges to a permutation `g` of `σ`.
  let f : Set.range φ ↪ σ := (Equiv.ofInjective φ φ.injective).symm.toEmbedding.trans ψ.toEmbedding
  obtain ⟨g, hg⟩ : ∃ g : σ ≃ σ, ∀ x : Set.range φ, g x = f x := by
    rcases finite_or_infinite σ with hσ | hσ
    · exact Cardinal.extend_function_finite f ⟨Equiv.refl σ⟩
    · exact Cardinal.extend_function_of_lt f
        ((Cardinal.mk_lt_aleph0 _).trans_le (Cardinal.aleph0_le_mk σ)) ⟨Equiv.refl σ⟩
  have hgφ : ⇑g ∘ ⇑φ = ⇑ψ := funext fun i => by
    simpa only [Function.comp_apply, f, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      Equiv.ofInjective_symm_apply, RelEmbedding.coe_toEmbedding] using hg ⟨φ i, i, rfl⟩
  rw [← hgφ, mapDomain_comp, ← coeff_rename_mapDomain g g.injective p (s.mapDomain φ), hp g]

end MvPolynomial

namespace TauCeti

open MvPolynomial

variable (σ R : Type*) [LinearOrder σ] [CommSemiring R]

/-- The subalgebra of quasisymmetric polynomials. -/
def quasisymmetricSubalgebra : Subalgebra R (MvPolynomial σ R) where
  carrier := Set.ofPred IsQuasisymmetric
  algebraMap_mem' := IsQuasisymmetric.C
  mul_mem' := IsQuasisymmetric.mul
  add_mem' := IsQuasisymmetric.add

variable {σ R}

@[simp]
theorem mem_quasisymmetricSubalgebra (p : MvPolynomial σ R) :
    p ∈ quasisymmetricSubalgebra σ R ↔ p.IsQuasisymmetric :=
  Iff.rfl

/-- The symmetric polynomials form a subalgebra of the quasisymmetric polynomials. -/
theorem symmetricSubalgebra_le_quasisymmetricSubalgebra :
    symmetricSubalgebra σ R ≤ quasisymmetricSubalgebra σ R :=
  fun _ => IsSymmetric.isQuasisymmetric

variable (σ R) in
/-- **The quasisymmetric polynomials of degree `n`**: those polynomials in the alphabet `σ` over
`R` that are both quasisymmetric and homogeneous of degree `n`. -/
noncomputable def quasisymmetricHomogeneousSubmodule (n : ℕ) : Submodule R (MvPolynomial σ R) :=
  (quasisymmetricSubalgebra σ R).toSubmodule ⊓ homogeneousSubmodule σ R n

/-- Membership in `TauCeti.quasisymmetricHomogeneousSubmodule` is the conjunction of the two
conditions defining it. -/
@[simp]
theorem mem_quasisymmetricHomogeneousSubmodule {n : ℕ} {p : MvPolynomial σ R} :
    p ∈ quasisymmetricHomogeneousSubmodule σ R n ↔ p.IsQuasisymmetric ∧ p.IsHomogeneous n :=
  Iff.rfl

end TauCeti
