/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.RingTheory.Kaehler.Transcendental

/-!
# The tangent derivations of a polynomial

Let `P` be a polynomial over a commutative ring, in any set of variables. The *tangent derivations*
of `P` are the derivations

`D_{ab} = ∂ₐP • ∂_b - ∂_bP • ∂ₐ`

of the polynomial ring. They kill `P`, so they preserve the ideal `(P)`: they are vector fields
tangent to the hypersurface `P = 0`.

Over a field of characteristic zero they detect the constants of the hypersurface. Let `x` be a
point of `P = 0` with coordinates in an extension field `F` of `K`, at which some `∂ᵢP` does not
vanish. If the numerators `g D_{ia} f - f D_{ia} g` of the derivatives of `f / g` all vanish at
`x`, then `f(x) / g(x)` is algebraic over `K`. For `P` irreducible and `x` the generic point of the
hypersurface this is the *constants lemma*: if `K` is algebraically closed, `P` does not divide `g`
and `P` divides every `g D_{ab} f - f D_{ab} g`, then `f ≡ c g` modulo `P` for a constant `c`.

As an application, a hypersurface whose tangent hyperplane does not vary is a hyperplane: if `K` is
algebraically closed of characteristic zero and `P` is irreducible, then the ratios of the partial
derivatives of `P` are constant along the tangent derivations, modulo `P`, only if `P` has total
degree one.

## Main definitions

* `MvPolynomial.tangentDerivation P a b`: the derivation `∂ₐP • ∂_b - ∂_bP • ∂ₐ`.

## Main results

* `MvPolynomial.dvd_tangentDerivation_apply`: tangent derivations preserve the multiples of `P`.
* `MvPolynomial.exists_not_dvd_pderiv`: in characteristic zero a nonconstant polynomial does not
  divide all its partial derivatives.
* `MvPolynomial.isAlgebraic_aeval_div_aeval_of_tangentDerivation`: a quotient of polynomials killed
  by the tangent derivations at a point of `P = 0` with nonzero gradient has an algebraic value
  there.
* `MvPolynomial.exists_dvd_sub_C_mul_of_dvd_tangentDerivation`: the constants lemma.
* `MvPolynomial.totalDegree_eq_one_iff_forall_dvd_tangentDerivation`: over an algebraically closed
  field of characteristic zero, an irreducible polynomial has total degree one exactly when the
  ratios of its partial derivatives are constant along the tangent derivations, modulo `P`.

## References

* L. Guth, *The Polynomial Method*, lecture notes for MIT course 18.S997 (2012), lecture *Special
  points and lines of algebraic surfaces*, proof of Proposition 4.3, for the argument that a
  surface with constant normal direction is a plane. It is carried out there on a real surface near
  a regular point; the algebraic form given here replaces the local parametrization by the
  differentials of the function field.
-/

public section

namespace MvPolynomial

variable {σ : Type*}

section CommRing

variable {R : Type*} [CommRing R]

/-- The tangent derivation `∂ₐP • ∂_b - ∂_bP • ∂ₐ` of a polynomial `P`. -/
noncomputable def tangentDerivation (P : MvPolynomial σ R) (a b : σ) :
    Derivation R (MvPolynomial σ R) (MvPolynomial σ R) :=
  pderiv a P • pderiv b - pderiv b P • pderiv a

/-- The defining formula of the tangent derivations. -/
theorem tangentDerivation_apply (P : MvPolynomial σ R) (a b : σ) (f : MvPolynomial σ R) :
    tangentDerivation P a b f = pderiv a P * pderiv b f - pderiv b P * pderiv a f := (rfl)

/-- The tangent derivations of `P` kill `P`. -/
@[simp]
theorem tangentDerivation_apply_self (P : MvPolynomial σ R) (a b : σ) :
    tangentDerivation P a b P = 0 := by
  rw [tangentDerivation_apply, mul_comm, sub_self]

/-- The tangent derivation with two equal indices is zero. -/
@[simp]
theorem tangentDerivation_self (P : MvPolynomial σ R) (a : σ) : tangentDerivation P a a = 0 :=
  sub_self _

/-- Exchanging the two variables changes the sign of a tangent derivation. -/
theorem tangentDerivation_swap (P : MvPolynomial σ R) (a b : σ) :
    tangentDerivation P b a = -tangentDerivation P a b :=
  (neg_sub _ _).symm

/-- The tangent derivations of `P` map multiples of `P` to multiples of `P`. -/
theorem dvd_tangentDerivation_apply {P f : MvPolynomial σ R} (h : P ∣ f) (a b : σ) :
    P ∣ tangentDerivation P a b f := by
  obtain ⟨q, rfl⟩ := h
  simp [Derivation.leibniz]

/-- In characteristic zero, a nonconstant polynomial does not divide all its partial derivatives:
one of them is nonzero, and it has smaller total degree. -/
theorem exists_not_dvd_pderiv [IsDomain R] [CharZero R] {P : MvPolynomial σ R}
    (hP : P.totalDegree ≠ 0) : ∃ i, ¬ P ∣ pderiv i P := by
  contrapose! hP
  refine totalDegree_eq_zero_iff_eq_C.2 (eq_C_constantCoeff_of_forall_pderiv_eq_zero fun i ↦ ?_)
  by_contra hi
  have hle := totalDegree_le_of_dvd_of_isDomain (hP i) hi
  have hlt := totalDegree_pderiv_le i P
  have h0 : P.totalDegree = 0 := by omega
  exact hi (by rw [totalDegree_eq_zero_iff_eq_C.1 h0, pderiv_C])

end CommRing

section Field

variable {K : Type*} [Field K] [CharZero K]

/-- Let `x` be a point of the hypersurface `P = 0` with coordinates in an extension field of `K`, a
field of characteristic zero, and let `∂ᵢP(x) ≠ 0`. If the numerators `g D f - f D g` of the
derivatives of `f / g` along the tangent derivations `D = D_{ia}` of `P` vanish at `x`, then the
value of `f / g` at `x` is algebraic over `K`. -/
theorem isAlgebraic_aeval_div_aeval_of_tangentDerivation {F : Type*} [Field F] [Algebra K F]
    {x : σ → F} {P f g : MvPolynomial σ K} (hx : aeval x P = 0) {i : σ}
    (hi : aeval x (pderiv i P) ≠ 0)
    (h : ∀ a, aeval x (g * tangentDerivation P i a f - f * tangentDerivation P i a g) = 0) :
    IsAlgebraic K (aeval x f / aeval x g) := by
  classical
  -- In characteristic zero it suffices that the differential of `f(x) / g(x)` over `K` vanishes.
  rw [← TauCeti.D_eq_zero_iff_isAlgebraic, Derivation.leibniz_div]
  let d := KaehlerDifferential.D K F
  let s := P.vars ∪ (f.vars ∪ g.vars)
  have hdP : ∑ a ∈ s, aeval x (pderiv a P) • d (x a) = 0 := by
    rw [← d.map_aeval_eq_sum_of_vars_subset x Finset.subset_union_left, hx, map_zero]
  -- Since `∑ ∂ₐP(x) dxₐ = 0`, the differential of `q(x)` is, up to the factor `∂ᵢP(x)`, a
  -- combination of the values at `x` of the tangent derivatives `D_{ia} q`.
  have hd {q : MvPolynomial σ K} (hq : q.vars ⊆ s) : aeval x (pderiv i P) • d (aeval x q) =
      ∑ a ∈ s, aeval x (tangentDerivation P i a q) • d (x a) := by
    calc aeval x (pderiv i P) • d (aeval x q)
        = aeval x (pderiv i P) • d (aeval x q) -
            aeval x (pderiv i q) • ∑ a ∈ s, aeval x (pderiv a P) • d (x a) := by
          rw [hdP, smul_zero, sub_zero]
      _ = _ := by
          rw [d.map_aeval_eq_sum_of_vars_subset x hq, Finset.smul_sum, Finset.smul_sum,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [tangentDerivation_apply, smul_smul, smul_smul, ← sub_smul]
          simp only [map_sub, map_mul]
          rw [mul_comm (aeval x (pderiv i q))]
  have hzero : aeval x (pderiv i P) • (aeval x g • d (aeval x f) - aeval x f • d (aeval x g)) =
      0 := by
    rw [smul_sub, smul_comm _ (aeval x g), smul_comm _ (aeval x f),
      hd (Finset.subset_union_left.trans Finset.subset_union_right),
      hd (Finset.subset_union_right.trans Finset.subset_union_right), Finset.smul_sum,
      Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [smul_smul, smul_smul, ← sub_smul, ← map_mul, ← map_mul, ← map_sub, h, zero_smul]
  rw [(smul_eq_zero.1 hzero).resolve_left hi, smul_zero]

variable [IsAlgClosed K] {P : MvPolynomial σ K}

/-- **The constants lemma.** Let `P` be an irreducible polynomial over an algebraically closed field
of characteristic zero. If `P` does not divide `g` and `f / g` is constant along the tangent
derivations of `P`, modulo `P`, then `f` is a constant multiple of `g` modulo `P`.

The field must be algebraically closed: for `P = X² + 1` over `ℝ`, in several variables, every
tangent derivation kills `X`, which is not constant modulo `P`. -/
theorem exists_dvd_sub_C_mul_of_dvd_tangentDerivation (hP : Irreducible P)
    {f g : MvPolynomial σ K} (hg : ¬ P ∣ g)
    (h : ∀ a b, P ∣ g * tangentDerivation P a b f - f * tangentDerivation P a b g) :
    ∃ c : K, P ∣ f - C c * g := by
  -- Apply the previous theorem to the generic point `x` of the hypersurface `P = 0`.
  have hprime : (Ideal.span {P}).IsPrime :=
    (Ideal.span_singleton_prime hP.ne_zero).2 hP.prime
  let A := MvPolynomial σ K ⧸ Ideal.span {P}
  let x : σ → FractionRing A := fun a ↦ algebraMap A _ (Ideal.Quotient.mk _ (X a))
  have hx (q : MvPolynomial σ K) : aeval x q = algebraMap A _ (Ideal.Quotient.mk _ q) :=
    congr($(algHom_ext (f := aeval x) (g := (IsScalarTower.toAlgHom K A (FractionRing A)).comp
      (Ideal.Quotient.mkₐ K (Ideal.span {P}))) fun a ↦ by
        rw [aeval_X, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
          IsScalarTower.coe_toAlgHom']) q)
  have hx0 {q : MvPolynomial σ K} : aeval x q = 0 ↔ P ∣ q := by
    rw [hx, FaithfulSMul.algebraMap_eq_zero_iff, Ideal.Quotient.eq_zero_iff_dvd]
  obtain ⟨i, hi⟩ := exists_not_dvd_pderiv
    (mt (isUnit_iff_totalDegree_eq_zero hP.ne_zero).2 hP.not_isUnit)
  have halg := isAlgebraic_aeval_div_aeval_of_tangentDerivation (hx0.2 dvd_rfl)
    (hx0.not.2 hi) fun a ↦ hx0.2 (h i a)
  -- An element algebraic over the algebraically closed field `K` lies in `K`.
  obtain ⟨c, hc⟩ := TauCeti.isIntegrallyClosedIn_iff_forall_isAlgebraic.1
    TauCeti.isIntegrallyClosedIn_of_isAlgClosed _ halg
  refine ⟨c, hx0.1 ?_⟩
  rw [map_sub, map_mul, aeval_C, hc, div_mul_cancel₀ _ (hx0.not.2 hg), sub_self]

/-- **A hypersurface with constant normal direction is a hyperplane.** Let `P` be an irreducible
polynomial over an algebraically closed field of characteristic zero. If the ratios of the partial
derivatives of `P` are constant along the tangent derivations of `P`, modulo `P`, then `P` has total
degree one; the converse is clear. -/
theorem totalDegree_eq_one_iff_forall_dvd_tangentDerivation (hP : Irreducible P) :
    P.totalDegree = 1 ↔ ∀ a b k l, P ∣ pderiv l P * tangentDerivation P a b (pderiv k P) -
      pderiv k P * tangentDerivation P a b (pderiv l P) := by
  refine ⟨fun h a b k l ↦ ?_, fun h ↦ ?_⟩
  · -- The partial derivatives of a polynomial of total degree one are constants.
    have hC (i : σ) : ∃ c, pderiv i P = C c :=
      ⟨_, totalDegree_eq_zero_iff_eq_C.1 (by have := totalDegree_pderiv_le i P; omega)⟩
    obtain ⟨c, hc⟩ := hC k
    obtain ⟨d, hd⟩ := hC l
    simp [hc, hd]
  have hdeg := mt (isUnit_iff_totalDegree_eq_zero hP.ne_zero).2 hP.not_isUnit
  obtain ⟨i, hi⟩ := exists_not_dvd_pderiv hdeg
  have hC {u : K} (hu : P ∣ C u * pderiv i P) : u = 0 := by
    by_contra hne
    exact hi ((((isUnit_iff_ne_zero.2 hne).map C).dvd_mul_left).1 hu)
  -- By the constants lemma the gradient of `P` is `∂ᵢP • c` modulo `P`, for a constant vector `c`.
  choose c hc using fun a ↦
    exists_dvd_sub_C_mul_of_dvd_tangentDerivation hP hi fun b b' ↦ h b b' a i
  have hci : c i = 1 := by
    refine (sub_eq_zero.1 (hC ?_)).symm
    rw [C_sub, C_1, sub_mul, one_mul]
    exact hc i
  -- So the linear form `L` with coefficients `c` is killed by the tangent derivations modulo `P`.
  let L : MvPolynomial σ K := ∑ a ∈ P.vars, C (c a) * X a
  have hL (a : σ) : pderiv a L = C (c a) := by
    classical
    have hvars (ha : a ∉ P.vars) : c a = 0 := hC <| by
      simpa [pderiv_eq_zero_of_notMem_vars ha] using hc a
    simp only [L, map_sum, pderiv_C_mul, pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq']
    split_ifs with ha
    · rfl
    · rw [hvars ha, C_0]
  obtain ⟨b, hb⟩ := exists_dvd_sub_C_mul_of_dvd_tangentDerivation (f := L) (g := 1) hP
    (fun h1 ↦ hP.not_isUnit (isUnit_of_dvd_one h1)) fun a a' ↦ by
      convert ((hc a).mul_left (C (c a'))).sub ((hc a').mul_left (C (c a))) using 1
      simp only [tangentDerivation_apply, hL, Derivation.map_one_eq_zero]
      ring
  -- Hence `P` divides the polynomial `L - b`, which is nonzero of total degree at most one.
  have hL0 : L - C b * 1 ≠ 0 := fun h0 ↦ by
    have := congr(pderiv i $h0)
    simp [hL, hci] at this
  have hle : (L - C b * 1).totalDegree ≤ 1 := by
    rw [mul_one]
    refine (totalDegree_sub_C_le _ _).trans (totalDegree_finsetSum_le fun a _ ↦ ?_)
    exact (totalDegree_mul _ _).trans (by simp)
  have := totalDegree_le_of_dvd_of_isDomain hb hL0
  omega

end Field

end MvPolynomial
