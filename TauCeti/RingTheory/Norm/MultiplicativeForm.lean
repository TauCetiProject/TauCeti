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
import TauCeti.Algebra.Polynomial.Div
import TauCeti.RingTheory.MvPolynomial.Line.Restriction
import TauCeti.RingTheory.Norm.Generic
import TauCeti.RingTheory.Polynomial.Resultant.FormDiscriminant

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
(`MonoidHom.apply_pow_eq_apply_pow`). The regular norm is such a function
(`Algebra.exists_isHomogeneous_eval_eq_norm`), which gives `δ x ^ dim D = N_{D/k}(x) ^ d`
(`MonoidHom.apply_pow_finrank_eq_norm_pow`).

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
* `MonoidHom.apply_pow_eq_apply_pow`: two such functions satisfy `δ₁ x ^ d₂ = δ₂ x ^ d₁` for every
  `x` integral over `k`.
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

private lemma extend_self (δ : D →* k) (hx : IsIntegral k x)
    (hP : ∀ c, P.eval c = δ (∑ i, c i • x ^ (i : ℕ))) (G : k[X]) :
    extend x P k G = δ (aeval x G) := by
  rw [extend, Algebra.algebraMap_self, Polynomial.map_id, MvPolynomial.aeval_eq_eval, hP,
    sum_coeff_modByMonic_smul_pow (minpoly.monic hx) (minpoly.aeval k x)]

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
  -- The identity for two universal polynomials of degree `f`, in separate variables.
  let f := (minpoly k x).natDegree
  let ι := Fin (f + 1) ⊕ Fin (f + 1)
  let G₀ : (MvPolynomial ι k)[X] := (TauCeti.universalPoly f).map
    (MvPolynomial.aeval fun i ↦ MvPolynomial.X (Sum.inl i)).toRingHom
  let H₀ : (MvPolynomial ι k)[X] := (TauCeti.universalPoly f).map
    (MvPolynomial.aeval fun i ↦ MvPolynomial.X (Sum.inr i)).toRingHom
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
  let ψ : MvPolynomial ι k →ₐ[k] R :=
    MvPolynomial.aeval (Sum.elim (fun i ↦ (G %ₘ q).coeff i) fun i ↦ (H %ₘ q).coeff i)
  have hG : G₀.map (ψ : _ →+* R) = G %ₘ q := by
    rw [Polynomial.map_map]
    convert TauCeti.map_universalPoly_of_natDegree_le (hlt G).le using 2
    exact MvPolynomial.ringHom_ext (by simp) (by simp [ψ])
  have hH : H₀.map (ψ : _ →+* R) = H %ₘ q := by
    rw [Polynomial.map_map]
    convert TauCeti.map_universalPoly_of_natDegree_le (hlt H).le using 2
    exact MvPolynomial.ringHom_ext (by simp) (by simp [ψ])
  -- Reduce modulo `q`, apply the generic identity, and reduce back.
  calc extend x P R (G * H) = extend x P R ((G %ₘ q) * (H %ₘ q)) := by
        rw [← extend_modByMonic hx (G * H), mul_modByMonic, extend_modByMonic hx]
    _ = ψ (extend x P _ (G₀ * H₀)) := by rw [map_extend hx, Polynomial.map_mul, hG, hH]
    _ = ψ (extend x P _ G₀) * ψ (extend x P _ H₀) := by rw [hgen, map_mul]
    _ = extend x P R G * extend x P R H := by
        rw [map_extend hx, map_extend hx, hG, hH, extend_modByMonic hx, extend_modByMonic hx]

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

/-- The polynomial `q = extend x P k[X] (C X - X)`, evaluated at any `θ` in a commutative
`k`-algebra, is the extended function at `θ - X`. -/
private lemma aeval_extend_C_X_sub_X {P : MvPolynomial (Fin (minpoly k x).natDegree) k}
    (hx : IsIntegral k x) {R : Type*} [CommRing R] [Algebra k R] (θ : R) :
    aeval θ (extend x P k[X] (C X - X)) = extend x P R (C θ - X) := by
  rw [map_extend hx]
  simp

private lemma eval_extend_C_X_sub_X (δ : D →* k) (hx : IsIntegral k x)
    {P : MvPolynomial (Fin (minpoly k x).natDegree) k}
    (hP : ∀ c, P.eval c = δ (∑ i, c i • x ^ (i : ℕ))) (c : k) :
    (extend x P k[X] (C X - X)).eval c = δ (algebraMap k D c - x) := by
  rw [← coe_aeval_eq_eval, aeval_extend_C_X_sub_X hx, extend_self δ hx hP]
  simp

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
  have hp := minpoly.monic hx
  have hsum := sum_coeff_modByMonic_smul_pow hp (minpoly.aeval k x)
  set q : k[X] := extend x P k[X] (C X - X) with hq_def
  -- By homogeneity, `q(c) = δ (c - x)` is the restriction of `P` to a line, monic of degree `d`.
  let a : Fin (minpoly k x).natDegree → k := fun i ↦ ((1 : k[X]) %ₘ (minpoly k x)).coeff i
  let b : Fin (minpoly k x).natDegree → k := fun i ↦ ((-X : k[X]) %ₘ (minpoly k x)).coeff i
  have ha : P.eval a = 1 := by
    rw [hP, hsum, map_one, map_one]
  have hline : q = MvPolynomial.aeval (fun i ↦ C (b i) + C (a i) * X) P := funext fun c ↦ by
    rw [eval_extend_C_X_sub_X δ hx hP, MvPolynomial.eval_aeval_C_add_C_mul_X, hP]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib, ← Finset.smul_sum, b, a, hsum]
    simp [Algebra.algebraMap_eq_smul_one, sub_eq_neg_add]
  have hdeg : q.natDegree = d := by
    rw [hline]
    exact MvPolynomial.natDegree_aeval_C_add_C_mul_X_of_isHomogeneous hPd b (by simp [ha])
  have hq : q.Monic := by
    rw [Monic, hline,
      MvPolynomial.leadingCoeff_aeval_C_add_C_mul_X_of_isHomogeneous hPd b (by simp [ha]), ha]
  -- Every monic irreducible factor of `q` is `p`, so `q` is a power of `p`.
  classical
  have hfac {m : k[X]} (hm : m ∈ UniqueFactorizationMonoid.normalizedFactors q) :
      m = minpoly k x := by
    obtain ⟨hirr, hmon, hdvd⟩ := (Polynomial.mem_normalizedFactors_iff hq.ne_zero).1 hm
    exact eq_of_monic_of_associated hmon hp (associated_minpoly_of_dvd δ hx hP hirr hdvd)
  obtain ⟨r, hr⟩ :=
    UniqueFactorizationMonoid.exists_associated_prime_pow_of_unique_normalized_factor hfac
      hq.ne_zero
  have hqr : minpoly k x ^ r = q := eq_of_monic_of_associated (hp.pow r) hq hr
  refine ⟨r, ?_, fun c ↦ ?_⟩
  · rw [← hdeg, ← hqr, hp.natDegree_pow, mul_comm]
  · rw [hqr, hq_def, eval_extend_C_X_sub_X δ hx hP]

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

/-- **Comparison of a multiplicative homogeneous polynomial function with the norm.** If `δ` is a
multiplicative homogeneous polynomial function of degree `d` on a domain `D` over an infinite field
`k`, then `δ x ^ dim D = N_{D/k}(x) ^ d` for every `x ∈ D`, where `N_{D/k}` is the regular norm,
the determinant of left multiplication. If `D` is infinite-dimensional, both sides are `1`. -/
theorem apply_pow_finrank_eq_norm_pow (δ : D →* k)
    (hδ : ∀ (n : ℕ) (e : Fin n → D), ∃ P : MvPolynomial (Fin n) k,
      P.IsHomogeneous d ∧ ∀ c, P.eval c = δ (∑ i, c i • e i)) (x : D) :
    δ x ^ finrank k D = Algebra.norm k x ^ d := by
  by_cases hD : FiniteDimensional k D
  · exact apply_pow_eq_apply_pow δ (Algebra.norm k) (Algebra.IsIntegral.isIntegral x) hδ
      fun _ ↦ Algebra.exists_isHomogeneous_eval_eq_norm k
  · rw [finrank_of_not_finite hD, Algebra.norm_eq_one_of_not_module_finite hD, pow_zero, one_pow]

end CharPoly

end MonoidHom
