/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Norm.Defs
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import TauCeti.Algebra.Module.LinearMap.Polynomial
import TauCeti.RingTheory.MvPolynomial.Line.Restriction

/-!
# Multiplicative homogeneous polynomial functions on an algebra

Let `D` be an algebra over an infinite field `k` without zero divisors, possibly
noncommutative, and let `δ : D →* k` be multiplicative and a *homogeneous polynomial function of
degree `d`*: for every finite family `e₁, …, eₙ` in `D` there is a homogeneous polynomial `P` of
degree `d` over `k` with `δ (c₁ e₁ + ⋯ + cₙ eₙ) = P(c₁, …, cₙ)`. The degree of an endomorphism of
an abelian variety and the regular norm `N_{D/k}`, the determinant of left multiplication, are
such functions.

For every `x ∈ D` integral over `k`, with minimal polynomial `p` of degree `f`, the
characteristic polynomial `c ↦ δ (c - x)` of `δ` at `x` is a power `p ^ r` of `p`, and
`d = f r` (`MonoidHom.exists_apply_algebraMap_sub_eq_eval_minpoly_pow`). Consequently any two such
functions `δ₁`, `δ₂`, of degrees `d₁`, `d₂`, satisfy `δ₁ x ^ d₂ = δ₂ x ^ d₁`
(`MonoidHom.apply_pow_eq_apply_pow`); for `δ₂` the regular norm,
`δ x ^ dim D = N_{D/k}(x) ^ d` (`MonoidHom.apply_pow_finrank_eq_norm_pow`).

## Implementation notes

The proof that the characteristic polynomial `q` is a power of `p` is a variant of Milne's
argument for the characteristic polynomial of an endomorphism of an abelian variety, which extends
a multiplicative polynomial law to a splitting field. Here the function `δ` on
`k[x] ≅ k[X] / (p)` is a polynomial `P` in the coordinates of the power basis of `k[x]`; evaluated
at coordinates in any commutative `k`-algebra `R`, it is multiplicative on `R[X] / (p)`, since
multiplicativity is a polynomial identity and `k` is infinite. If an irreducible factor `h` of `q`
were prime to `p`, then `h(x)` would be a unit of `k[x]`, so `δ (h(x)) ≠ 0`. But over
`R = k[X] / (h)`, with root `θ` of `h`, the polynomial `h` has the factor `X - θ`, at which the
extended function takes the value `q(θ) = 0`, so multiplicativity would force `δ (h(x)) = 0`.
Homogeneity makes `q` monic of degree `d`.

## Main results

* `MonoidHom.exists_apply_algebraMap_sub_eq_eval_minpoly_pow`: `δ (c - x) = p(c) ^ r` with
  `d = deg p · r`.
* `MonoidHom.apply_pow_eq_apply_pow`: two such functions satisfy `δ₁ x ^ d₂ = δ₂ x ^ d₁`.
* `Algebra.exists_isHomogeneous_eval_eq_norm`: the regular norm of a free algebra is a
  homogeneous polynomial function of degree its rank.
* `MonoidHom.apply_pow_finrank_eq_norm_pow`: `δ x ^ dim D = N_{D/k}(x) ^ d`.

## References

* J. S. Milne, [*Abelian Varieties*, course notes, §10, Lemma 10.22 and Proposition 10.23](https://www.jmilne.org/math/CourseNotes/AV.pdf#page=52).
* D. W. Masser and G. Wüstholz, *Factorization estimates for abelian varieties*, Publ. Math.
  IHÉS 81 (1995), proof of Lemma 4.2, for the comparison of the degree with the regular norm.
-/

public section

open Polynomial Module

namespace MonoidHom

variable {k D : Type*} [Field k] [Ring D] [Algebra k D]

noncomputable section Extension

/-! ### The function on `k[x]` with coefficients in an algebra -/

variable {x : D} {P : MvPolynomial (Fin (minpoly k x).natDegree) k}

/-- The polynomial `P` evaluated at the power-basis coordinates of `G` modulo the minimal
polynomial of `x`, for `G` with coefficients in a commutative `k`-algebra `R`. When `P` computes
`δ` on the power basis of `k[x]`, this extends `δ ∘ aeval x` to `R[X]`. -/
private def extend (x : D) (P : MvPolynomial (Fin (minpoly k x).natDegree) k)
    (R : Type*) [CommRing R] [Algebra k R] (G : R[X]) : R :=
  MvPolynomial.aeval (fun i : Fin _ ↦ (G %ₘ (minpoly k x).map (algebraMap k R)).coeff i) P

variable {R S : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- The coordinates of `G` modulo the minimal polynomial recover `aeval x G`. -/
private lemma sum_coeff_modByMonic_smul_pow [Nontrivial D] (hx : IsIntegral k x) (G : k[X]) :
    ∑ i : Fin (minpoly k x).natDegree, (G %ₘ minpoly k x).coeff i • x ^ (i : ℕ) = aeval x G := by
  rw [← aeval_modByMonic_eq_self_of_root (minpoly.aeval k x),
    aeval_eq_sum_range' (natDegree_modByMonic_lt _ (minpoly.monic hx) (minpoly.ne_one k x)),
    Fin.sum_univ_eq_sum_range (fun i ↦ (G %ₘ minpoly k x).coeff i • x ^ i)]

private lemma extend_self [Nontrivial D] (δ : D →* k) (hx : IsIntegral k x)
    (hP : ∀ c, P.eval c = δ (∑ i, c i • x ^ (i : ℕ))) (G : k[X]) :
    extend x P k G = δ (aeval x G) := by
  rw [extend, Algebra.algebraMap_self, Polynomial.map_id, MvPolynomial.aeval_eq_eval, hP,
    sum_coeff_modByMonic_smul_pow hx]

private lemma map_extend (hx : IsIntegral k x) (φ : R →ₐ[k] S) (G : R[X]) :
    φ (extend x P R G) = extend x P S (G.map φ) := by
  rw [extend, extend, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  refine congrArg (fun v ↦ MvPolynomial.aeval v P) (funext fun i ↦ ?_)
  rw [← AlgHom.comp_algebraMap φ, ← Polynomial.map_map,
    ← map_modByMonic _ ((minpoly.monic hx).map _), coeff_map, RingHom.coe_coe]

/-- Reducing modulo the minimal polynomial does not change the extended function. -/
private lemma extend_modByMonic [Nontrivial R] (hx : IsIntegral k x) (G : R[X]) :
    extend x P R (G %ₘ (minpoly k x).map (algebraMap k R)) = extend x P R G := by
  have hq := (minpoly.monic hx).map (algebraMap k R)
  rw [extend, extend, (modByMonic_eq_self_iff hq).2 (degree_modByMonic_lt _ hq)]

/-- The generic polynomial of degree less than `f` with coefficients the variables `X (e i)`. -/
private def generic {ι : Type*} (f : ℕ) (e : Fin f → ι) : (MvPolynomial ι k)[X] :=
  ∑ i : Fin f, C (MvPolynomial.X (e i)) * X ^ (i : ℕ)

private lemma map_generic {ι : Type*} {f : ℕ} (e : Fin f → ι) (φ : MvPolynomial ι k →ₐ[k] R)
    {G : R[X]} (hG : G.natDegree < f) (hφ : ∀ i, φ (MvPolynomial.X (e i)) = G.coeff i) :
    (generic f e).map (φ : MvPolynomial ι k →+* R) = G := by
  conv_rhs => rw [as_sum_range' G f hG]
  simp only [generic, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ monomial i (G.coeff i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RingHom.coe_coe, hφ, C_mul_X_pow_eq_monomial]

/-- **Multiplicativity after scalar extension.** If `δ` is multiplicative and `P` computes it on
the power basis of `k[x]`, then the extended function is multiplicative on `R[X]` for every
commutative `k`-algebra `R`: multiplicativity is a polynomial identity over the infinite field
`k`. -/
private lemma extend_mul [Infinite k] [Nontrivial D] (δ : D →* k) (hx : IsIntegral k x)
    (hP : ∀ c, P.eval c = δ (∑ i, c i • x ^ (i : ℕ))) (G H : R[X]) :
    extend x P R (G * H) = extend x P R G * extend x P R H := by
  nontriviality R
  set q := (minpoly k x).map (algebraMap k R)
  have hq : q.Monic := (minpoly.monic hx).map _
  -- The identity for the generic polynomials of degree less than `f`.
  let f := (minpoly k x).natDegree
  let G₀ : (MvPolynomial (Fin f ⊕ Fin f) k)[X] := generic f Sum.inl
  let H₀ : (MvPolynomial (Fin f ⊕ Fin f) k)[X] := generic f Sum.inr
  have hgen : extend x P _ (G₀ * H₀) = extend x P _ G₀ * extend x P _ H₀ :=
    MvPolynomial.funext fun z ↦ by
      rw [← MvPolynomial.aeval_eq_eval, map_mul, map_extend hx, map_extend hx, map_extend hx,
        Polynomial.map_mul, extend_self δ hx hP, extend_self δ hx hP, extend_self δ hx hP,
        map_mul, map_mul]
  -- Specialize to the reductions of `G` and `H` modulo `q`.
  have hlt (F : R[X]) : (F %ₘ q).natDegree < f := by
    refine (natDegree_modByMonic_lt F hq fun h ↦ ?_).trans_eq
      ((minpoly.monic hx).natDegree_map _)
    have := congrArg natDegree h
    rw [(minpoly.monic hx).natDegree_map, natDegree_one] at this
    exact (minpoly.natDegree_pos hx).ne' this
  let ψ : MvPolynomial (Fin f ⊕ Fin f) k →ₐ[k] R :=
    MvPolynomial.aeval (Sum.elim (fun i ↦ (G %ₘ q).coeff i) fun i ↦ (H %ₘ q).coeff i)
  have hG : G₀.map (ψ : _ →+* R) = G %ₘ q := map_generic _ ψ (hlt G) fun i ↦ by simp [ψ]
  have hH : H₀.map (ψ : _ →+* R) = H %ₘ q := map_generic _ ψ (hlt H) fun i ↦ by simp [ψ]
  rw [extend, mul_modByMonic, ← extend, ← hG, ← hH, ← Polynomial.map_mul, ← map_extend hx, hgen,
    map_mul, map_extend hx, map_extend hx, hG, hH, extend_modByMonic hx, extend_modByMonic hx]

end Extension

/-! ### The characteristic polynomial of `δ` -/

section CharPoly

variable {x : D} {d : ℕ}

/-- `δ` does not vanish on `G(x)` when `G` is prime to the minimal polynomial of `x`: then `G(x)`
is a unit of `k[x]`. -/
private lemma apply_aeval_ne_zero [IsDomain D] (δ : D →* k) (hx : IsIntegral k x) {G : k[X]}
    (hG : ¬minpoly k x ∣ G) : δ (aeval x G) ≠ 0 := by
  obtain ⟨a, b, hab⟩ := ((minpoly.irreducible hx).coprime_iff_not_dvd).2 hG
  have h := congrArg (fun F ↦ δ (aeval x F)) hab
  simp only [map_add, map_mul, minpoly.aeval, mul_zero, zero_add, map_one] at h
  exact right_ne_zero_of_mul_eq_one h

/-- A polynomial whose irreducible factors are all associated to the irreducible `p` is a
constant multiple of a power of `p`. -/
private lemma exists_eq_pow_mul_C {p q : k[X]} (hp : Irreducible p) (hq : q ≠ 0)
    (h : ∀ g, Irreducible g → g ∣ q → Associated g p) : ∃ r u, u ≠ 0 ∧ q = p ^ r * C u := by
  obtain ⟨q', hq', hndvd⟩ :=
    (FiniteMultiplicity.of_not_isUnit hp.not_isUnit hq).exists_eq_pow_mul_and_not_dvd
  have hunit : IsUnit q' := by
    by_contra hnu
    have hq'0 : q' ≠ 0 := by rintro rfl; exact hq (by simpa using hq')
    obtain ⟨g, hg, hgq⟩ := WfDvdMonoid.exists_irreducible_factor hnu hq'0
    exact hndvd ((h g hg (hgq.trans (Dvd.intro_left _ hq'.symm))).symm.dvd.trans hgq)
  obtain ⟨u, hu, rfl⟩ := Polynomial.isUnit_iff.1 hunit
  exact ⟨_, u, hu.ne_zero, hq'⟩

/-- The polynomial `q = extend x P k[X] (C X - X)`, evaluated at any `θ` in a commutative
`k`-algebra, is the extended function at `θ - X`. -/
private lemma aeval_extend_C_X_sub_X {P : MvPolynomial (Fin (minpoly k x).natDegree) k}
    (hx : IsIntegral k x) {R : Type*} [CommRing R] [Algebra k R] (θ : R) :
    aeval θ (extend x P k[X] (C X - X)) = extend x P R (C θ - X) := by
  rw [map_extend hx]
  simp

private lemma eval_extend_C_X_sub_X [Nontrivial D] (δ : D →* k) (hx : IsIntegral k x)
    {P : MvPolynomial (Fin (minpoly k x).natDegree) k}
    (hP : ∀ c, P.eval c = δ (∑ i, c i • x ^ (i : ℕ))) (c : k) :
    (extend x P k[X] (C X - X)).eval c = δ (algebraMap k D c - x) := by
  rw [← coe_aeval_eq_eval, aeval_extend_C_X_sub_X hx, extend_self δ hx hP]
  simp

/-- The characteristic polynomial `c ↦ δ (c - x)` is nonzero, since `c - x ≠ 0` for `c = 0` or
`c = 1`. -/
private lemma extend_C_X_sub_X_ne_zero [IsDomain D] (δ : D →* k) (hx : IsIntegral k x)
    {P : MvPolynomial (Fin (minpoly k x).natDegree) k}
    (hP : ∀ c, P.eval c = δ (∑ i, c i • x ^ (i : ℕ))) :
    extend x P k[X] (C X - X) ≠ 0 := by
  have hne (c : k) (hc : δ (algebraMap k D c - x) = 0) : x = algebraMap k D c := by
    by_contra hxc
    refine apply_aeval_ne_zero δ hx (G := C c - X) (fun hdvd ↦ hxc ?_) (by simpa using hc)
    have := (minpoly.dvd_iff).1 hdvd
    simp only [map_sub, aeval_C, aeval_X] at this
    exact (sub_eq_zero.1 this).symm
  intro h0
  have h₀ := hne 0 (by rw [← eval_extend_C_X_sub_X δ hx hP, h0, eval_zero])
  have h₁ := hne 1 (by rw [← eval_extend_C_X_sub_X δ hx hP, h0, eval_zero])
  exact zero_ne_one ((algebraMap k D).injective (h₀.symm.trans h₁))

/-- Every irreducible factor `h` of the characteristic polynomial `q` of `δ` at `x` is associated
to the minimal polynomial of `x`. Otherwise `δ (h(x)) ≠ 0`, while over `k[X] / (h)` the factor
`X - θ` of `h`, at a root `θ`, has extended value `q(θ) = 0`. -/
private lemma associated_minpoly_of_dvd [Infinite k] [IsDomain D] (δ : D →* k)
    (hx : IsIntegral k x) {P : MvPolynomial (Fin (minpoly k x).natDegree) k}
    (hP : ∀ c, P.eval c = δ (∑ i, c i • x ^ (i : ℕ))) {h : k[X]} (hh : Irreducible h)
    (hdvd : h ∣ extend x P k[X] (C X - X)) : Associated h (minpoly k x) := by
  by_contra hne
  have hpn : ¬minpoly k x ∣ h := fun hd ↦
    hne ((minpoly.irreducible hx).associated_of_dvd hh hd).symm
  have : Fact (Irreducible h) := ⟨hh⟩
  set θ := AdjoinRoot.root h
  have hθ : extend x P (AdjoinRoot h) (C θ - X) = 0 := by
    obtain ⟨t, ht⟩ := hdvd
    rw [← aeval_extend_C_X_sub_X hx, ht, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self,
      zero_mul]
  have hsplit : h.map (algebraMap k (AdjoinRoot h)) =
      (C θ - X) * -(h.map (algebraMap k (AdjoinRoot h)) /ₘ (X - C θ)) := by
    rw [mul_neg, ← neg_mul, neg_sub, mul_divByMonic_eq_iff_isRoot.2]
    simpa [AdjoinRoot.algebraMap_eq] using AdjoinRoot.isRoot_root h
  have h0 : algebraMap k (AdjoinRoot h) (δ (aeval x h)) = 0 := by
    have hmap := map_extend (P := P) hx (Algebra.ofId k (AdjoinRoot h)) h
    rw [Algebra.ofId_apply, Algebra.toRingHom_ofId, extend_self δ hx hP] at hmap
    rw [hmap, hsplit, extend_mul δ hx hP, hθ, zero_mul]
  exact apply_aeval_ne_zero δ hx hpn
    ((map_eq_zero_iff _ (algebraMap k (AdjoinRoot h)).injective).1 h0)

variable [Infinite k] [IsDomain D]

/-- **The characteristic polynomial of a multiplicative homogeneous polynomial function.** Let
`δ : D →* k` be a homogeneous polynomial function of degree `d` on a domain `D` over an infinite
field `k`: for every finite family `e` in `D` there is a homogeneous polynomial `P` of degree `d`
with `δ (∑ᵢ cᵢ eᵢ) = P(c)`. For `x ∈ D` integral over `k` with minimal polynomial `p`, there is
`r` with `d = deg p · r` and `δ (c - x) = p(c) ^ r` for every `c ∈ k`. -/
theorem exists_apply_algebraMap_sub_eq_eval_minpoly_pow (δ : D →* k) (hx : IsIntegral k x)
    (hδ : ∀ (n : ℕ) (e : Fin n → D), ∃ P : MvPolynomial (Fin n) k,
      P.IsHomogeneous d ∧ ∀ c, P.eval c = δ (∑ i, c i • e i)) :
    ∃ r, d = (minpoly k x).natDegree * r ∧
      ∀ c : k, δ (algebraMap k D c - x) = (minpoly k x ^ r).eval c := by
  obtain ⟨P, hPd, hP⟩ := hδ (minpoly k x).natDegree fun i ↦ x ^ (i : ℕ)
  -- The characteristic polynomial `q(c) = δ (c - x)` is `p ^ r` up to a nonzero constant.
  set q : k[X] := extend x P k[X] (C X - X) with hq_def
  obtain ⟨r, u, hu, hqr⟩ : ∃ r u, u ≠ 0 ∧ q = minpoly k x ^ r * C u :=
    exists_eq_pow_mul_C (minpoly.irreducible hx)
    (extend_C_X_sub_X_ne_zero δ hx hP) fun _ hh hdvd ↦ associated_minpoly_of_dvd δ hx hP hh hdvd
  -- By homogeneity, `q` is the restriction of `P` to a line, monic of degree `d`.
  let a : Fin (minpoly k x).natDegree → k := fun i ↦ ((1 : k[X]) %ₘ (minpoly k x)).coeff i
  let b : Fin (minpoly k x).natDegree → k := fun i ↦ ((-X : k[X]) %ₘ (minpoly k x)).coeff i
  have ha : P.eval a = 1 := by
    rw [hP, sum_coeff_modByMonic_smul_pow hx, map_one, map_one]
  have hline : q = MvPolynomial.aeval (fun i ↦ C (b i) + C (a i) * X) P := funext fun c ↦ by
    rw [eval_extend_C_X_sub_X δ hx hP, MvPolynomial.eval_aeval_C_add_C_mul_X, hP]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib, ← Finset.smul_sum, b, a, sum_coeff_modByMonic_smul_pow hx]
    simp [Algebra.algebraMap_eq_smul_one, sub_eq_neg_add]
  have hdeg : q.natDegree = d := by
    rw [hline]
    exact MvPolynomial.natDegree_aeval_C_add_C_mul_X_of_isHomogeneous hPd b (by simp [ha])
  have hlead : q.leadingCoeff = 1 := by
    rw [hline, MvPolynomial.leadingCoeff_aeval_C_add_C_mul_X_of_isHomogeneous hPd b (by simp [ha]),
      ha]
  have hpr : (minpoly k x ^ r).Monic := (minpoly.monic hx).pow r
  rw [hqr, leadingCoeff_mul, hpr.leadingCoeff, leadingCoeff_C, one_mul] at hlead
  rw [hqr, natDegree_mul hpr.ne_zero (C_ne_zero.2 hu), natDegree_C, add_zero,
    (minpoly.monic hx).natDegree_pow] at hdeg
  refine ⟨r, hdeg.symm.trans (mul_comm _ _), fun c ↦ ?_⟩
  rw [← eval_extend_C_X_sub_X δ hx hP, ← hq_def, hqr, hlead, C_1, mul_one]

omit [Infinite k] [IsDomain D] in
/-- A homogeneous polynomial function of degree `d` takes the value `(-1) ^ d` at `-1`. -/
private lemma apply_neg_one (δ : D →* k)
    (hδ : ∀ (n : ℕ) (e : Fin n → D), ∃ P : MvPolynomial (Fin n) k,
      P.IsHomogeneous d ∧ ∀ c, P.eval c = δ (∑ i, c i • e i)) :
    δ (-1) = (-1) ^ d := by
  obtain ⟨P, hPd, hP⟩ := hδ 1 fun _ ↦ 1
  have h := hPd.eval_smul (-1) fun _ ↦ 1
  rw [hP, hP] at h
  simpa using h

/-- **Comparison of multiplicative homogeneous polynomial functions.** If `δ₁` and `δ₂` are
multiplicative homogeneous polynomial functions on a domain `D` over an infinite field `k`, of
degrees `d₁` and `d₂`, then `δ₁ x ^ d₂ = δ₂ x ^ d₁` for every `x ∈ D` integral over `k`. -/
theorem apply_pow_eq_apply_pow {d₁ d₂ : ℕ} (δ₁ δ₂ : D →* k) (hx : IsIntegral k x)
    (hδ₁ : ∀ (n : ℕ) (e : Fin n → D), ∃ P : MvPolynomial (Fin n) k,
      P.IsHomogeneous d₁ ∧ ∀ c, P.eval c = δ₁ (∑ i, c i • e i))
    (hδ₂ : ∀ (n : ℕ) (e : Fin n → D), ∃ P : MvPolynomial (Fin n) k,
      P.IsHomogeneous d₂ ∧ ∀ c, P.eval c = δ₂ (∑ i, c i • e i)) :
    δ₁ x ^ d₂ = δ₂ x ^ d₁ := by
  -- Both values are `±` powers of the constant coefficient of the minimal polynomial of `x`.
  have key {d : ℕ} (δ : D →* k) (hδ : ∀ (n : ℕ) (e : Fin n → D), ∃ P : MvPolynomial (Fin n) k,
      P.IsHomogeneous d ∧ ∀ c, P.eval c = δ (∑ i, c i • e i)) :
      ∃ r, d = (minpoly k x).natDegree * r ∧
        δ x = (-1) ^ d * (minpoly k x).eval 0 ^ r := by
    obtain ⟨r, hd, hr⟩ := exists_apply_algebraMap_sub_eq_eval_minpoly_pow δ hx hδ
    refine ⟨r, hd, ?_⟩
    have h := hr 0
    rw [map_zero, zero_sub, eval_pow] at h
    rw [← h, ← apply_neg_one δ hδ, ← map_mul, neg_one_mul, neg_neg]
  obtain ⟨r₁, rfl, h₁⟩ := key δ₁ hδ₁
  obtain ⟨r₂, rfl, h₂⟩ := key δ₂ hδ₂
  rw [h₁, h₂]
  ring

end CharPoly

end MonoidHom

namespace Algebra

variable (R : Type*) {D : Type*} [CommRing R] [Ring D] [Algebra R D] [Module.Free R D]

/-- **The regular norm is a homogeneous polynomial function.** For every finite family `e` in an
`R`-algebra `D` that is free as an `R`-module, the norm `N_{D/R}(∑ᵢ cᵢ eᵢ)` is a homogeneous
polynomial of degree the rank of `D` in the coefficients `c`: the determinant polynomial of left
multiplication. If `D` has infinite rank, the norm is `1` and the rank is `0`. -/
theorem exists_isHomogeneous_eval_eq_norm {n : ℕ} (e : Fin n → D) :
    ∃ P : MvPolynomial (Fin n) R, P.IsHomogeneous (finrank R D) ∧
      ∀ c, P.eval c = Algebra.norm R (∑ i, c i • e i) := by
  by_cases hD : Module.Finite R D
  · let φ : (Fin n → R) →ₗ[R] Module.End R D :=
      (Algebra.lmul R D).toLinearMap ∘ₗ Fintype.linearCombination R e
    refine ⟨LinearMap.detPoly φ (Pi.basisFun R (Fin n)), LinearMap.isHomogeneous_detPoly _ _,
      fun c ↦ ?_⟩
    rw [LinearMap.eval_detPoly_eq_det, Algebra.norm_apply]
    simp [φ, Fintype.linearCombination_apply]
  · rcases subsingleton_or_nontrivial R with hR | hR
    · exact ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, fun _ ↦ Subsingleton.elim _ _⟩
    refine ⟨1, ?_, fun c ↦ ?_⟩
    · rw [finrank_of_not_finite hD]
      exact MvPolynomial.isHomogeneous_one _ _
    · rw [map_one, Algebra.norm_eq_one_of_not_module_finite hD]

end Algebra

namespace MonoidHom

variable {k D : Type*} [Field k] [Infinite k] [Ring D] [IsDomain D] [Algebra k D]

/-- **A multiplicative homogeneous polynomial function is a power of the norm.** If `δ` is a
multiplicative homogeneous polynomial function of degree `d` on a domain `D` over an infinite field
`k`, then `δ x ^ dim D = N_{D/k}(x) ^ d` for every `x ∈ D`, where `N_{D/k}` is the regular norm,
the determinant of left multiplication. If `D` is infinite-dimensional, both sides are `1`. -/
theorem apply_pow_finrank_eq_norm_pow {d : ℕ} (δ : D →* k)
    (hδ : ∀ (n : ℕ) (e : Fin n → D), ∃ P : MvPolynomial (Fin n) k,
      P.IsHomogeneous d ∧ ∀ c, P.eval c = δ (∑ i, c i • e i)) (x : D) :
    δ x ^ finrank k D = Algebra.norm k x ^ d := by
  by_cases hD : FiniteDimensional k D
  · exact apply_pow_eq_apply_pow δ (Algebra.norm k) (Algebra.IsIntegral.isIntegral x) hδ
      fun _ ↦ Algebra.exists_isHomogeneous_eval_eq_norm k
  · rw [finrank_of_not_finite hD, Algebra.norm_eq_one_of_not_module_finite hD, pow_zero, one_pow]

end MonoidHom
