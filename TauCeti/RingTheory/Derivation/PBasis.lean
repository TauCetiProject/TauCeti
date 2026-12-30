/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Frobenius.PBasis
public import TauCeti.RingTheory.Derivation.Frobenius.Basic
import TauCeti.Data.Fin.Basic

/-!
# Derivations and `p`-bases

Given a `p`-basis `b : ι → k` of a field `k` of prime characteristic `p`, the `p`-monomials
`∏ i, b i ^ (e i : ℕ)` (`e : ι →₀ Fin p`) form a basis of `k` over `k ^ p`. Differentiating
each `p`-monomial in the `j`-th variable—returning `0` when `e j = 0`, and otherwise decrementing
that exponent and multiplying by its original value to give
`(e j : k) * ∏ i, b i ^ (e i - δ_{ij} : ℕ)`—defines a `k ^ p`-derivation `hb.coordDerivation j`
satisfying `hb.coordDerivation j (b j) = 1` and `hb.coordDerivation j (b i) = 0` for `i ≠ j`.

## Main definitions

* `TauCeti.IsPBasis.coordDerivation`: the coordinate `k ^ p`-derivation associated to a member of a
  `p`-basis.

## Main results

* `TauCeti.IsPBasis.coordDerivation_apply_pMonomial`: evaluation of `coordDerivation` on a
  `p`-monomial.
* `TauCeti.IsPBasis.coordDerivation_apply_self`: `hb.coordDerivation j (b j) = 1`.
* `TauCeti.IsPBasis.coordDerivation_apply_ne`: `hb.coordDerivation j (b i) = 0` for `i ≠ j`.
-/

public section

noncomputable section

namespace TauCeti

section CoordDerivation

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [ExpChar k p] {ι : Type*}

private def coordDerivationLinear {b : ι → k} (hb : IsPBasis p b) (j : ι) :
    k →ₗ[(frobenius k p).fieldRange] k :=
  hb.basis.constr (frobenius k p).fieldRange fun e ↦
    ((e j : ℕ) : k) * pMonomial p b (e - Finsupp.single j 1)

private theorem coordDerivationLinear_apply_pMonomial {b : ι → k} (hb : IsPBasis p b) (j : ι)
    (e : ι →₀ Fin p) :
    coordDerivationLinear hb j (pMonomial p b e) =
      ((e j : ℕ) : k) * pMonomial p b (e - Finsupp.single j 1) := by
  rw [← hb.basis_apply, coordDerivationLinear, hb.basis.constr_basis]

private theorem mul_coordDerivationLinear_pMonomial {b : ι → k} (hb : IsPBasis p b) (j : ι)
    (e : ι →₀ Fin p) :
    b j * coordDerivationLinear hb j (pMonomial p b e) = ((e j : ℕ) : k) * pMonomial p b e := by
  rw [coordDerivationLinear_apply_pMonomial]
  by_cases hj : e j = 0
  · simp [hj]
  · rw [mul_left_comm, mul_pMonomial_sub_single p b e hj]

private theorem coordDerivationLinear_leibniz_pMonomial {b : ι → k} (hb : IsPBasis p b) (j : ι)
    (e e' : ι →₀ Fin p) :
    coordDerivationLinear hb j (pMonomial p b e * pMonomial p b e') =
      pMonomial p b e * coordDerivationLinear hb j (pMonomial p b e') +
        pMonomial p b e' * coordDerivationLinear hb j (pMonomial p b e) := by
  have : CharP k p := (expChar_prime_iff k Fact.out).mp ‹_›
  obtain ⟨c, hc⟩ := exists_mul_pMonomial_eq_pow_mul_pMonomial_add p b e e'
  have hsmul : coordDerivationLinear hb j (c ^ p * pMonomial p b (e + e')) =
      c ^ p * coordDerivationLinear hb j (pMonomial p b (e + e')) :=
    (coordDerivationLinear hb j).map_smul ⟨c ^ p, c, frobenius_def ..⟩ (pMonomial p b (e + e'))
  refine mul_left_cancel₀ (hb.isPIndependent.ne_zero j) ?_
  calc
    b j * coordDerivationLinear hb j (pMonomial p b e * pMonomial p b e')
        = c ^ p * (b j * coordDerivationLinear hb j (pMonomial p b (e + e'))) := by
          rw [hc, hsmul, mul_left_comm]
    _ = (((e + e') j : ℕ) : k) * (pMonomial p b e * pMonomial p b e') := by
          rw [mul_coordDerivationLinear_pMonomial, hc]; ring
    _ = (((e j : ℕ) : k) + ((e' j : ℕ) : k)) * (pMonomial p b e * pMonomial p b e') := by
          rw [add_apply, Fin.val_add, ← CharP.cast_eq_mod k p, Nat.cast_add]
    _ = b j * (pMonomial p b e * coordDerivationLinear hb j (pMonomial p b e') +
          pMonomial p b e' * coordDerivationLinear hb j (pMonomial p b e)) := by
          rw [mul_add, mul_left_comm (b j) (pMonomial p b e), mul_coordDerivationLinear_pMonomial,
            mul_left_comm (b j) (pMonomial p b e'), mul_coordDerivationLinear_pMonomial]
          ring

private theorem coordDerivationLinear_leibniz {b : ι → k} (hb : IsPBasis p b) (j : ι) (x y : k) :
    coordDerivationLinear hb j (x * y) =
      x * coordDerivationLinear hb j y + y * coordDerivationLinear hb j x := by
  let R := (frobenius k p).fieldRange
  let f := coordDerivationLinear hb j
  let mul := LinearMap.mul R k
  let B₁ : k →ₗ[R] k →ₗ[R] k := mul.compr₂ f
  let B₂ : k →ₗ[R] k →ₗ[R] k := mul.compl₂ f + (mul.compl₂ f).flip
  have heq : B₁ = B₂ := hb.basis.ext fun e ↦ hb.basis.ext fun e' ↦ by
    rw [hb.basis_apply, hb.basis_apply]
    rw [LinearMap.compr₂_apply, LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.compl₂_apply, LinearMap.flip_apply, LinearMap.compl₂_apply,
      LinearMap.mul_apply', LinearMap.mul_apply']
    exact coordDerivationLinear_leibniz_pMonomial hb j e e'
  exact LinearMap.congr_fun (LinearMap.congr_fun heq x) y

/-- The `j`-th coordinate `k ^ p`-derivation associated to a `p`-basis `b : ι → k`, returning `0`
on `∏ i, b i ^ (e i)` when `e j = 0`, and otherwise decrementing the `j`-th exponent and
multiplying by its original value `(e j : k) * ∏ i, b i ^ (e i - δ_{ij})`. -/
def IsPBasis.coordDerivation {b : ι → k} (hb : IsPBasis p b) (j : ι) :
    Derivation (frobenius k p).fieldRange k k :=
  Derivation.mk' (coordDerivationLinear hb j) (coordDerivationLinear_leibniz hb j)

/-- Evaluating `IsPBasis.coordDerivation` on a `p`-monomial returns `0` when `e j = 0`, and
otherwise decrements the `j`-th exponent and multiplies by its original value. -/
theorem IsPBasis.coordDerivation_apply_pMonomial {b : ι → k} (hb : IsPBasis p b) (j : ι)
    (e : ι →₀ Fin p) :
    hb.coordDerivation j (pMonomial p b e) =
      ((e j : ℕ) : k) * pMonomial p b (e - Finsupp.single j 1) :=
  coordDerivationLinear_apply_pMonomial hb j e

/-- The `j`-th coordinate derivation maps `b j` to `1`. -/
@[simp]
theorem IsPBasis.coordDerivation_apply_self {b : ι → k} (hb : IsPBasis p b) (j : ι) :
    hb.coordDerivation j (b j) = 1 := by
  have h := hb.coordDerivation_apply_pMonomial j (Finsupp.single j 1)
  rw [pMonomial_single_one p (Fact.out : p.Prime).one_lt, Finsupp.single_eq_same,
    Fin.val_one_of_two_le (Fact.out : p.Prime).one_lt, Nat.cast_one, sub_self, pMonomial_zero,
    mul_one] at h
  exact h

/-- The `j`-th coordinate derivation vanishes on `b i` for `i ≠ j`. -/
@[simp]
theorem IsPBasis.coordDerivation_apply_ne {b : ι → k} (hb : IsPBasis p b) {i j : ι}
    (hij : i ≠ j) : hb.coordDerivation j (b i) = 0 := by
  have h := hb.coordDerivation_apply_pMonomial j (Finsupp.single i 1)
  rw [pMonomial_single_one p (Fact.out : p.Prime).one_lt] at h
  simpa [Finsupp.single_apply, hij] using h

/-- The coordinate derivations of a `p`-basis commute pairwise. -/
theorem IsPBasis.coordDerivation_commute {b : ι → k} (hb : IsPBasis p b) (i j : ι) (x : k) :
    hb.coordDerivation i (hb.coordDerivation j x) =
      hb.coordDerivation j (hb.coordDerivation i x) := by
  have heq : (hb.coordDerivation i).toLinearMap.comp (hb.coordDerivation j).toLinearMap =
      (hb.coordDerivation j).toLinearMap.comp (hb.coordDerivation i).toLinearMap := by
    refine hb.basis.ext fun e ↦ ?_
    simp only [LinearMap.comp_apply, Derivation.coeFn_coe, hb.basis_apply,
      hb.coordDerivation_apply_pMonomial, ← nsmul_eq_mul, map_nsmul]
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · have hi : (e - Finsupp.single j (1 : Fin p)) i = e i := by simp [hij.symm]
      have hj : (e - Finsupp.single i (1 : Fin p)) j = e j := by simp [hij]
      rw [hi, hj, sub_right_comm, smul_comm]
  exact LinearMap.congr_fun heq x

/-- The `p`-th iterate of each coordinate derivation of a `p`-basis vanishes. -/
@[simp]
theorem IsPBasis.coordDerivation_iterate_char {b : ι → k} (hb : IsPBasis p b) (j : ι) (x : k) :
    (hb.coordDerivation j)^[p] x = 0 := by
  have hpow : (hb.coordDerivation j).toLinearMap ^ p = 0 := by
    refine hb.basis.ext fun e ↦ ?_
    rw [LinearMap.zero_apply, hb.basis_apply]
    have key : ∀ n : ℕ, ∀ e : ι →₀ Fin p, (e j : ℕ) < n →
        ((hb.coordDerivation j).toLinearMap ^ n) (pMonomial p b e) = 0 := by
      intro n
      induction n with
      | zero => intro _ h; exact absurd h (Nat.not_lt_zero _)
      | succ n ih =>
        intro e he
        rw [pow_succ, mul_apply_eq_comp, Derivation.coeFn_coe, hb.coordDerivation_apply_pMonomial,
          ← nsmul_eq_mul, map_nsmul]
        rcases eq_or_ne (e j) 0 with h0 | hne
        · simp [h0]
        · have hpos : 0 < (e j : ℕ) := Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
          have hval : ((e - Finsupp.single j (1 : Fin p)) j : ℕ) = (e j : ℕ) - 1 := by
            simp [Fin.val_sub_one_of_ne_zero hne]
          have hlt : ((e - Finsupp.single j (1 : Fin p)) j : ℕ) < n := by rw [hval]; omega
          rw [ih _ hlt, smul_zero]
    exact key p e (e j).isLt
  have h1 := LinearMap.congr_fun hpow x
  simpa [pow_apply_eq_iterate] using h1

end CoordDerivation

end TauCeti

end
