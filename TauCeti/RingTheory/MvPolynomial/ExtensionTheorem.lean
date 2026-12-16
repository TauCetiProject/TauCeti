/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import TauCeti.Algebra.MvPolynomial.Equiv

/-!
# The extension theorem of elimination theory

Let `K` be an algebraically closed field and `S` a set of polynomials in `x₀, x₁, …, xₙ` over `K`.
A common zero `a = (a₁, …, aₙ)` of the first elimination ideal `⟨S⟩ ∩ K[x₁, …, xₙ]` need not be
the projection of a common zero of `S`. The extension theorem says that it is one as soon as the
leading coefficient in `x₀` of some member of `S`, a polynomial in `x₁, …, xₙ`, does not vanish
at `a`. The set `S` may be infinite, and no Gröbner basis is involved.

The variable that is eliminated is `X 0`, and `K[x₁, …, xₙ]` is embedded in `K[x₀, …, xₙ]` by
`MvPolynomial.rename Fin.succ`, so the elimination ideal is the preimage of `Ideal.span S` under
that map. The leading coefficient in `x₀` is taken through `MvPolynomial.finSuccEquiv`.

The theorem is a statement about ideals `I` of `A[X]` for a commutative ring `A` with a
homomorphism `φ` to `K`, and it is proved in this form: if `φ` vanishes on the constants that lie
in `I`, and `φ` does not vanish at the leading coefficient of some member of `I`, then the members
of `I`, with their coefficients mapped to `K`, have a common root in `K`. With `A = K[x₁, …, xₙ]`
and `φ` the evaluation at `a` this is the extension theorem; other choices of `A` and `φ` cover
coefficients in a subring of `K` and arbitrary families of parameters.

## Main results

* `Polynomial.exists_eval₂_eq_zero_of_comap_C_le_ker`: the extension theorem for an ideal of
  `A[X]` and a ring homomorphism from `A` to an algebraically closed field.
* `MvPolynomial.exists_extension`: the extension theorem for polynomials in `n + 1` variables.
* `MvPolynomial.exists_extension_of_isUnit_leadingCoeff`: if the leading coefficient in `x₀` of
  some member of `S` is a nonzero constant, every zero of the elimination ideal extends.
* `MvPolynomial.zeroLocus_comap_rename_succ_eq_union`: the geometric extension theorem, which
  describes the zero set of the elimination ideal as the union of the projection of the zero set
  of `S` and the part on which all the leading coefficients vanish.

## References

* D. Cox, J. Little and D. O'Shea, *Ideals, Varieties, and Algorithms*, 4th ed., Springer, 2015,
  §3.1, Theorem 3, p. 125, and Corollary 4, p. 126; §3.2, Theorem 2, p. 130; §3.5, Theorem 3,
  p. 159; §3.6, Theorem 8, pp. 169–170.

The use of the resultant, and the statement for `n + 1` variables, are adapted from
B. Braams, `lean-POLY`, <https://github.com/bjbraams/lean-POLY>, `POLY/Groebner/Extension.lean`.
-/

public section

namespace Polynomial

variable {A K : Type*} [CommRing A] [Field K] {φ : A →+* K} {I : Ideal A[X]}

/-- If `g` has an image of least degree in `K[X]` among the members of the ideal `I` of `A[X]`
with nonzero image, then that image divides the image of every member of `I`. -/
private theorem map_dvd_map_of_minimalFor {g : A[X]}
    (hg : MinimalFor (fun p : A[X] ↦ p ∈ I ∧ p.map φ ≠ 0) (fun p ↦ (p.map φ).degree) g)
    {p : A[X]} (hp : p ∈ I) : g.map φ ∣ p.map φ := by
  obtain ⟨⟨hgI, hg0⟩, hmin⟩ := hg
  induction hn : (p.map φ).degree using WellFoundedLT.induction generalizing p with
  | _ n ih =>
  by_cases hp0 : p.map φ = 0
  · exact hp0 ▸ dvd_zero _
  have hle : (g.map φ).natDegree ≤ (p.map φ).natDegree := natDegree_le_natDegree <|
    not_lt.1 fun h ↦ h.not_ge (hmin ⟨hp, hp0⟩ h.le)
  have hb := leadingCoeff_ne_zero.2 hg0
  have hc := leadingCoeff_ne_zero.2 hp0
  set d := (g.map φ).natDegree with hd
  set e := (p.map φ).natDegree with he
  -- One step of pseudo-division of `p` by `g` lowers the degree of the image.
  have hq : (C (g.coeff d) * p - C (p.coeff e) * (X ^ (e - d) * g)).map φ =
      C (g.map φ).leadingCoeff * p.map φ -
        C (p.map φ).leadingCoeff * (X ^ (e - d) * g.map φ) := by
    simp only [Polynomial.map_sub, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X,
      ← coeff_natDegree, coeff_map, ← hd, ← he]
  have hlt : ((C (g.coeff d) * p - C (p.coeff e) * (X ^ (e - d) * g)).map φ).degree < n := by
    rw [hq, ← hn, ← degree_C_mul (p := p.map φ) hb]
    refine degree_sub_lt_left ?_ (mul_ne_zero (C_ne_zero.2 hb) hp0) ?_
    · rw [degree_C_mul hb, degree_C_mul hc, degree_mul, degree_X_pow, degree_eq_natDegree hp0,
        degree_eq_natDegree hg0, ← Nat.cast_add, Nat.sub_add_cancel hle]
    · simp only [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow, one_mul, mul_comm]
  have h := ih _ hlt (sub_mem (I.mul_mem_left _ hp)
    (I.mul_mem_left _ (I.mul_mem_left _ hgI))) rfl
  rw [hq, dvd_sub_left ((dvd_mul_left _ _).mul_left _)] at h
  exact ((isUnit_C.2 hb.isUnit).dvd_mul_left).1 h

/-- **The extension theorem, over a coefficient ring.** Let `I` be an ideal of `A[X]` and `φ` a
ring homomorphism from `A` to an algebraically closed field `K` that vanishes on the constants
in `I`. If `φ` does not vanish at the leading coefficient of some `f ∈ I`, then the members of
`I`, with their coefficients mapped to `K` by `φ`, have a common root in `K`. -/
theorem exists_eval₂_eq_zero_of_comap_C_le_ker [IsAlgClosed K]
    (hI : I.comap C ≤ RingHom.ker φ) {f : A[X]} (hf : f ∈ I) (hlc : φ f.leadingCoeff ≠ 0) :
    ∃ x : K, ∀ p ∈ I, p.eval₂ φ x = 0 := by
  obtain ⟨g, hg⟩ := exists_minimalFor_of_wellFoundedLT
    (fun p : A[X] ↦ p ∈ I ∧ p.map φ ≠ 0) (fun p ↦ (p.map φ).degree)
    ⟨f, hf, fun h ↦ hlc (by rw [← coeff_natDegree, ← coeff_map, h, coeff_zero])⟩
  have hdeg : (g.map φ).degree ≠ 0 := by
    -- Otherwise the resultant of `f` and `g` is a constant in `I` with nonzero image in `K`.
    intro hdeg
    obtain ⟨P, Q, -, -, hPQ⟩ := exists_mul_add_mul_eq_C_resultant f g
      (m := f.natDegree) (n := g.natDegree + 1) le_rfl (Nat.le_succ _) (Or.inr (Nat.succ_ne_zero _))
    have hr : φ (f.resultant g f.natDegree (g.natDegree + 1)) = 0 := hI <| by
      rw [Ideal.mem_comap, ← hPQ]
      exact add_mem (I.mul_mem_right _ hf) (I.mul_mem_right _ hg.prop.1)
    have hC := eq_C_of_degree_eq_zero hdeg
    rw [← resultant_map_map, hC, resultant_C_right, coeff_map, coeff_natDegree] at hr
    exact mul_ne_zero (pow_ne_zero _ hlc)
      (pow_ne_zero _ fun h ↦ hg.prop.2 (by rw [hC, h, C_0])) hr
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg
  refine ⟨x, fun p hp ↦ ?_⟩
  rw [← eval_map]
  exact eval_eq_zero_of_dvd_of_eval_eq_zero (map_dvd_map_of_minimalFor hg hp) hx

end Polynomial

namespace MvPolynomial

variable {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}

/-- **The extension theorem.** Over an algebraically closed field, let `a` be a common zero of the
first elimination ideal of `Ideal.span S`. If the leading coefficient in `X 0` of some member of
`S` does not vanish at `a`, then there is `a₀` such that `(a₀, a)` is a common zero of
`Ideal.span S` (Cox–Little–O'Shea, §3.1, Theorem 3, p. 125, and §3.6, Theorem 8, p. 169). -/
theorem exists_extension {S : Set (MvPolynomial (Fin (n + 1)) K)} {a : Fin n → K}
    (ha : ∀ f ∈ (Ideal.span S).comap (rename (R := K) (Fin.succ (n := n))), eval a f = 0)
    (hc : ∃ f ∈ S, eval a (finSuccEquiv K n f).leadingCoeff ≠ 0) :
    ∃ a₀ : K, ∀ f ∈ Ideal.span S, eval (Fin.cons a₀ a : Fin (n + 1) → K) f = 0 := by
  obtain ⟨f, hfS, hf⟩ := hc
  -- Read `Ideal.span S` as an ideal `J` of `K[x₁, …, xₙ][x₀]`.
  set J : Ideal (Polynomial (MvPolynomial (Fin n) K)) :=
    (Ideal.span S).comap (finSuccEquiv K n).symm with hJ
  have hmem (p) : finSuccEquiv K n p ∈ J ↔ p ∈ Ideal.span S := by simp [hJ]
  have hconst : J.comap Polynomial.C ≤ RingHom.ker (eval a) := fun g hg ↦ ha g <| by
    have hg' : finSuccEquiv K n (rename Fin.succ g) = Polynomial.C g := by
      simpa only [finSuccEquiv'_zero, Fin.succAbove_zero] using finSuccEquiv'_rename_succAbove 0 g
    rw [Ideal.mem_comap, ← hg', hmem] at hg
    exact hg
  obtain ⟨a₀, h⟩ := Polynomial.exists_eval₂_eq_zero_of_comap_C_le_ker hconst
    ((hmem f).2 (Ideal.subset_span hfS)) hf
  refine ⟨a₀, fun p hp ↦ ?_⟩
  rw [eval_eq_eval_mv_eval', Polynomial.eval_map]
  exact h _ ((hmem p).2 hp)

/-- If the leading coefficient in `X 0` of some member of `S` is a unit, that is, a nonzero
constant, then every common zero of the first elimination ideal of `Ideal.span S` extends to a
common zero of `Ideal.span S` (Cox–Little–O'Shea, §3.1, Corollary 4, p. 126). -/
theorem exists_extension_of_isUnit_leadingCoeff {S : Set (MvPolynomial (Fin (n + 1)) K)}
    {a : Fin n → K}
    (ha : ∀ f ∈ (Ideal.span S).comap (rename (R := K) (Fin.succ (n := n))), eval a f = 0)
    (hc : ∃ f ∈ S, IsUnit (finSuccEquiv K n f).leadingCoeff) :
    ∃ a₀ : K, ∀ f ∈ Ideal.span S, eval (Fin.cons a₀ a : Fin (n + 1) → K) f = 0 :=
  let ⟨f, hfS, hf⟩ := hc
  exists_extension ha ⟨f, hfS, (hf.map (eval a)).ne_zero⟩

/-- **The geometric extension theorem.** Over an algebraically closed field, the zero set of the
first elimination ideal of `Ideal.span S` is the union of the projection of the zero set of `S`
along the first coordinate and the part of it on which the leading coefficients in `X 0` of all
members of `S` vanish (Cox–Little–O'Shea, §3.2, Theorem 2, p. 130). -/
theorem zeroLocus_comap_rename_succ_eq_union (S : Set (MvPolynomial (Fin (n + 1)) K)) :
    zeroLocus (k := K) K ((Ideal.span S).comap (rename (R := K) (Fin.succ (n := n)))) =
      Fin.tail '' zeroLocus K (Ideal.span S) ∪
        {a | ∀ f ∈ S, eval a (finSuccEquiv K n f).leadingCoeff = 0} ∩
          zeroLocus (k := K) K
            ((Ideal.span S).comap (rename (R := K) (Fin.succ (n := n)))) := by
  ext a
  refine ⟨fun ha ↦ ?_, ?_⟩
  · by_cases hc : ∀ f ∈ S, eval a (finSuccEquiv K n f).leadingCoeff = 0
    · exact Or.inr ⟨hc, ha⟩
    push Not at hc
    simp only [mem_zeroLocus_iff, aeval_eq_eval] at ha
    obtain ⟨a₀, h⟩ := exists_extension ha hc
    exact Or.inl ⟨Fin.cons a₀ a, by simpa only [mem_zeroLocus_iff, aeval_eq_eval] using h,
      Fin.tail_cons _ _⟩
  · rintro (⟨b, hb, rfl⟩ | ha)
    · refine mem_zeroLocus_iff.2 fun p hp ↦ ?_
      have h := mem_zeroLocus_iff.1 hb _ hp
      rwa [RingHom.coe_coe, aeval_rename] at h
    · exact ha.2

end MvPolynomial
