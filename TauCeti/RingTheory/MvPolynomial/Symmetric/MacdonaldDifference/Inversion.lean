/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference
import TauCeti.Data.Finsupp.Weight
import TauCeti.Data.Nat.Choose.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.BaseChange

/-!
# Macdonald's difference operators at the inverse parameters

Let `R` be a commutative domain and let `q` and `t` be units of `R`. We compare Macdonald's
difference operators `D_N^r(q⁻¹, t⁻¹)` and `D_N^{N-r}(q, t)` in `N` variables. For `r ≤ N` and
every polynomial `f`,

`D_N^r(q⁻¹, t⁻¹) f = t^{-N(N-1)/2} D_N^{N-r}(q, t) (τ_{q⁻¹} f)`,

where `τ_{q⁻¹}` replaces every variable `xᵢ` by `q⁻¹ xᵢ` (`TauCeti.Macdonald.difference_inv_inv`).
Indeed, inverting `t` turns the coefficient of a set `I` of variables into a power of `t` times the
coefficient of the complement of `I`, and shifting the variables in `I` by `q⁻¹` is shifting all
variables by `q⁻¹` and then those outside `I` by `q`.

On a homogeneous polynomial `f` of degree `d` the shift `τ_{q⁻¹}` is multiplication by `q^{-d}`,
so `D_N^{N-r}(q, t) f` is the unit `t^{N(N-1)/2} q^d` times `D_N^r(q⁻¹, t⁻¹) f`
(`TauCeti.Macdonald.difference_inv_inv_of_isHomogeneous`), and `f` is an eigenpolynomial of one of
the two operators if and only if it is one of the other
(`TauCeti.Macdonald.difference_inv_inv_eq_iff`).

The joint eigenpolynomials (among which we count `0`) of the operators with parameters `q⁻¹, t⁻¹`
are those of the operators with parameters `q, t`, homogeneous or not
(`TauCeti.Macdonald.forall_exists_difference_inv_inv_eq_iff`). Indeed, since `D_N^N(q, t)` is
`t^{N(N-1)/2}` times the rescaling of all variables by `q`, that rescaling multiplies an
eigenpolynomial of `D_N^N(q, t)` by a power of `q`
(`TauCeti.Macdonald.exists_rescale_eq_C_pow_mul_of_difference_self_eq`).

Suppose moreover that a ring homomorphism `φ` inverts `q` and `t`, as the automorphism of `ℚ(q, t)`
with `q ↦ q⁻¹` and `t ↦ t⁻¹` does. For `r ≤ N`, applying `φ` to the coefficients of a homogeneous
eigenpolynomial of `D_N^r(q, t)` then gives an eigenpolynomial of `D_N^{N-r}(q, t)`
(`TauCeti.Macdonald.difference_map_eq_of_map_eq_inv`, for homomorphisms to any domain). In
particular `φ` preserves the joint homogeneous eigenpolynomials. As it also preserves the monic
dominance-triangular combinations of monomial symmetric polynomials, it fixes each Macdonald
polynomial that is determined by these two properties, which is the symmetry
`P_λ(q⁻¹, t⁻¹) = P_λ(q, t)`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter VI,
  Section 3, for the operators `D_N^r`, and Section 4, (4.14)(iv), for the symmetry
  `P_λ(q⁻¹, t⁻¹) = P_λ(q, t)`, deduced there from the scalar product instead of the operators.
-/

public section

open Finset MvPolynomial

namespace TauCeti.Macdonald

variable {R : Type*} [CommRing R] {N : ℕ}

/-- Shifting the variables in `I` by `q⁻¹` is rescaling all variables by `q⁻¹` and then shifting
the variables outside `I` by `q`. -/
theorem shift_inv (q : Rˣ) (I : Finset (Fin N)) (f : MvPolynomial (Fin N) R) :
    shift (↑q⁻¹ : R) I f = shift (q : R) Iᶜ (rescale (fun _ ↦ (↑q⁻¹ : R)) f) := by
  rw [shift_eq_algebraMap, shift_eq_algebraMap, rescale_rescale]
  refine congrArg (fun a ↦ algebraMap _ _ (rescale a f)) (funext fun i ↦ ?_)
  by_cases hi : i ∈ I <;> simp [hi]

variable [IsDomain R]

/-- Inverting `t` turns the coefficient of `I` into the coefficient of the complement of `I`, up to
the factor `t⁻¹` for each pair of a variable in `I` and a variable outside `I`. -/
theorem coefficient_inv (t : Rˣ) (I : Finset (Fin N)) :
    (coefficient (↑t⁻¹ : R) I : FractionRing (MvPolynomial (Fin N) R)) =
      algebraMap R _ ((↑t⁻¹ : R) ^ (#I * #Iᶜ)) * coefficient (t : R) Iᶜ := by
  simp only [coefficient_def, ← compl_eq_univ_sdiff, compl_compl]
  rw [prod_comm (s := Iᶜ), mul_comm #I, map_pow, pow_mul]
  simp only [← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦ ?_
  rw [← neg_div_neg_eq, neg_sub, neg_sub, ← mul_div_assoc]
  simp [mul_sub]

/-- **Macdonald's difference operators at the inverse parameters**: for `r ≤ N`,
`D_N^r(q⁻¹, t⁻¹) f = t^{-N(N-1)/2} D_N^{N-r}(q, t) (τ_{q⁻¹} f)`, where `τ_{q⁻¹}` rescales every
variable by `q⁻¹`. -/
theorem difference_inv_inv (q t : Rˣ) {r : ℕ} (hr : r ≤ N) (f : MvPolynomial (Fin N) R) :
    difference (↑q⁻¹ : R) (↑t⁻¹ : R) r f = algebraMap R _ ((↑t⁻¹ : R) ^ (N * (N - 1) / 2)) *
      difference (q : R) (t : R) (N - r) (rescale (fun _ ↦ (↑q⁻¹ : R)) f) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
  have hpow : (↑t⁻¹ : R) ^ ((r + s) * (r + s - 1) / 2) * (t : R) ^ (s * (s - 1) / 2) =
      (↑t⁻¹ : R) ^ (r * (r - 1) / 2) * (↑t⁻¹ : R) ^ (r * s) := by
    simp only [← Nat.choose_two_right, Nat.add_choose_two, pow_add]
    rw [mul_right_comm, mul_assoc (_ ^ _), ← mul_pow, t.inv_mul, one_pow, mul_one]
  simp only [difference_def, Nat.add_sub_cancel_left]
  rw [← mul_assoc, ← map_mul, hpow, map_mul, mul_assoc, mul_sum (s := univ.powersetCard s)]
  congr 1
  refine sum_nbij' compl compl ?_ ?_ (fun _ _ ↦ compl_compl _) (fun _ _ ↦ compl_compl _) ?_
  · simp +contextual [card_compl]
  · simp +contextual [card_compl]
  · intro I hI
    rw [mem_powersetCard_univ] at hI
    rw [shift_inv, coefficient_inv, card_compl, Fintype.card_fin, hI, Nat.add_sub_cancel_left,
      mul_assoc]

/-- On a homogeneous polynomial of degree `d`, Macdonald's difference operator `D_N^r(q⁻¹, t⁻¹)` is
`t^{-N(N-1)/2} q^{-d}` times `D_N^{N-r}(q, t)`, for `r ≤ N`. -/
theorem difference_inv_inv_of_isHomogeneous (q t : Rˣ) {r d : ℕ} (hr : r ≤ N)
    {f : MvPolynomial (Fin N) R} (hf : f.IsHomogeneous d) :
    difference (↑q⁻¹ : R) (↑t⁻¹ : R) r f =
      algebraMap R _ ((↑t⁻¹ : R) ^ (N * (N - 1) / 2) * (↑q⁻¹ : R) ^ d) *
        difference (q : R) (t : R) (N - r) f := by
  have hq : rescale (fun _ ↦ (↑q⁻¹ : R)) f = C ((↑q⁻¹ : R) ^ d) * f := by
    simpa [rescale_eq_aeval, Pi.smul_def, smul_eq_C_mul, aeval_X_left_apply]
      using hf.aeval_smul (↑q⁻¹ : R) (X (R := R))
  rw [difference_inv_inv q t hr, hq, difference_C_mul, map_mul, mul_assoc]

/-- For `r ≤ N`, a homogeneous polynomial of degree `d` is an eigenpolynomial of
`D_N^r(q⁻¹, t⁻¹)` with eigenvalue `e` if and only if it is an eigenpolynomial of `D_N^{N-r}(q, t)`
with eigenvalue `t^{N(N-1)/2} q^d e`. -/
theorem difference_inv_inv_eq_iff {q t : Rˣ} {r d : ℕ} (hr : r ≤ N)
    {f : MvPolynomial (Fin N) R} (hf : f.IsHomogeneous d) {e : R} :
    difference (↑q⁻¹ : R) (↑t⁻¹ : R) r f =
        algebraMap R (FractionRing (MvPolynomial (Fin N) R)) e *
          algebraMap (MvPolynomial (Fin N) R) _ f ↔
      difference (q : R) (t : R) (N - r) f =
        algebraMap R (FractionRing (MvPolynomial (Fin N) R))
          ((t : R) ^ (N * (N - 1) / 2) * (q : R) ^ d * e) *
          algebraMap (MvPolynomial (Fin N) R) _ f := by
  have hu := (Units.map (algebraMap R (FractionRing (MvPolynomial (Fin N) R))).toMonoidHom
    (t ^ (N * (N - 1) / 2) * q ^ d)).inv_mul_eq_iff_eq_mul
      (b := difference (q : R) (t : R) (N - r) f) (c := algebraMap R _ e * algebraMap _ _ f)
  rw [difference_inv_inv_of_isHomogeneous q t hr hf]
  simpa [mul_assoc, mul_left_comm] using hu

/-- If `t ≠ 0`, then on an eigenpolynomial of the top operator `D_N^N(q, t)`, rescaling every
variable by `q` is multiplication by a power of `q`. The polynomial need not be homogeneous, since
different powers of `q` may coincide. -/
theorem exists_rescale_eq_C_pow_mul_of_difference_self_eq {q t : R} (ht : t ≠ 0)
    {f : MvPolynomial (Fin N) R} {e : R}
    (h : difference q t N f = algebraMap R (FractionRing (MvPolynomial (Fin N) R)) e *
      algebraMap (MvPolynomial (Fin N) R) _ f) :
    ∃ d : ℕ, rescale (fun _ ↦ q) f = C (q ^ d) * f := by
  have hf : C (t ^ (N * (N - 1) / 2)) * rescale (fun _ ↦ q) f = C e * f := by
    refine IsFractionRing.injective _ (FractionRing (MvPolynomial (Fin N) R)) ?_
    simpa only [difference_self, shift_eq_algebraMap, mem_univ, ite_true, map_mul, ← algebraMap_eq,
      ← IsScalarTower.algebraMap_apply] using h
  have hq (n : Fin N →₀ ℕ) : (rescale (fun _ ↦ q) f).coeff n = q ^ n.degree * f.coeff n := by
    rw [coeff_rescale, Finsupp.prod_pow_eq_pow_degree]
  have hcoeff {n : Fin N →₀ ℕ} (hn : f.coeff n ≠ 0) :
      t ^ (N * (N - 1) / 2) * q ^ n.degree = e := by
    have := congrArg (fun p ↦ p.coeff n) hf
    rw [coeff_C_mul, coeff_C_mul, hq, ← mul_assoc] at this
    exact mul_right_cancel₀ hn this
  obtain rfl | hf0 := eq_or_ne f 0
  · exact ⟨0, by simp⟩
  obtain ⟨m, hm⟩ := ne_zero_iff.1 hf0
  refine ⟨m.degree, ext _ _ fun n ↦ ?_⟩
  rw [hq, coeff_C_mul]
  obtain hn | hn := eq_or_ne (f.coeff n) 0
  · rw [hn, mul_zero, mul_zero]
  · rw [mul_left_cancel₀ (pow_ne_zero _ ht) ((hcoeff hn).trans (hcoeff hm).symm)]

/-- **Inverting both parameters preserves the joint eigenpolynomials** of Macdonald's difference
operators: a polynomial is an eigenpolynomial of `D_N^r(q⁻¹, t⁻¹)` for every `r` if and only if it
is an eigenpolynomial of `D_N^r(q, t)` for every `r`. -/
theorem forall_exists_difference_inv_inv_eq_iff {q t : Rˣ} {f : MvPolynomial (Fin N) R} :
    (∀ r, ∃ e : R, difference (↑q⁻¹ : R) (↑t⁻¹ : R) r f =
        algebraMap R (FractionRing (MvPolynomial (Fin N) R)) e *
          algebraMap (MvPolynomial (Fin N) R) _ f) ↔
      ∀ r, ∃ e : R, difference (q : R) (t : R) r f =
        algebraMap R (FractionRing (MvPolynomial (Fin N) R)) e *
          algebraMap (MvPolynomial (Fin N) R) _ f := by
  have key {q t : Rˣ} (h : ∀ r, ∃ e : R, difference (q : R) (t : R) r f =
      algebraMap R (FractionRing (MvPolynomial (Fin N) R)) e * algebraMap _ _ f) (r : ℕ) :
      ∃ e : R, difference (↑q⁻¹ : R) (↑t⁻¹ : R) r f =
        algebraMap R (FractionRing (MvPolynomial (Fin N) R)) e * algebraMap _ _ f := by
    obtain hr | hr := le_or_gt r N
    · -- The top operator shows that rescaling by `q`, hence by `q⁻¹`, multiplies `f` by a scalar.
      obtain ⟨c, hc⟩ := h N
      obtain ⟨d, hd⟩ := exists_rescale_eq_C_pow_mul_of_difference_self_eq t.ne_zero hc
      have hd' : rescale (fun _ ↦ (↑q⁻¹ : R)) f = C ((↑q⁻¹ : R) ^ d) * f := by
        have hd := congrArg (rescale fun _ ↦ (↑q⁻¹ : R)) hd
        rw [rescale_rescale_of_mul_eq_one fun _ ↦ q.mul_inv, map_mul, algHom_C] at hd
        simpa using ((q ^ d).map (C (σ := Fin N)).toMonoidHom).eq_inv_mul_iff_mul_eq.2 hd.symm
      obtain ⟨e, he⟩ := h (N - r)
      refine ⟨(↑t⁻¹ : R) ^ (N * (N - 1) / 2) * ((↑q⁻¹ : R) ^ d * e), ?_⟩
      rw [difference_inv_inv q t hr, hd', difference_C_mul, he, map_mul, map_mul, mul_assoc,
        mul_assoc]
    · exact ⟨0, by simp [hr]⟩
  exact ⟨fun h ↦ by simpa using key h, key⟩

/-- **Inverting the parameters in the coefficients of an eigenpolynomial.** Let `φ : R →+* S` send
`q` and `t` to the inverses of the units `q'` and `t'`. If `f` is homogeneous of degree `d` and
`D_N^r(q, t) f = e f` with `r ≤ N`, then `φ(f)` is an eigenpolynomial of `D_N^{N-r}(q', t')`, with
eigenvalue `t'^{N(N-1)/2} q'^d φ(e)`. For `S = R` and `φ` the substitution of `q⁻¹, t⁻¹` for `q, t`,
this compares the eigenpolynomials for `q, t` with those obtained by inverting the parameters. -/
theorem difference_map_eq_of_map_eq_inv {S : Type*} [CommRing S] [IsDomain S] (φ : R →+* S)
    {q t : R} {q' t' : Sˣ} (hq : φ q = (↑q'⁻¹ : S)) (ht : φ t = (↑t'⁻¹ : S)) {r d : ℕ} (hr : r ≤ N)
    {f : MvPolynomial (Fin N) R} (hf : f.IsHomogeneous d) {e : R}
    (h : difference q t r f = algebraMap R (FractionRing (MvPolynomial (Fin N) R)) e *
      algebraMap (MvPolynomial (Fin N) R) _ f) :
    difference (q' : S) (t' : S) (N - r) (map φ f) =
      algebraMap S (FractionRing (MvPolynomial (Fin N) S))
        ((t' : S) ^ (N * (N - 1) / 2) * (q' : S) ^ d * φ e) *
        algebraMap (MvPolynomial (Fin N) S) _ (map φ f) := by
  refine (difference_inv_inv_eq_iff hr (hf.map φ)).1 ?_
  have h' : algebraMap _ (FractionRing (MvPolynomial (Fin N) R)) (C e * f) =
      difference q t r f := by
    rw [h, map_mul, ← algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  rw [← hq, ← ht, ← algebraMap_map_eq_difference_map φ h', map_mul, map_C, map_mul,
    ← algebraMap_eq, ← IsScalarTower.algebraMap_apply]

end TauCeti.Macdonald
