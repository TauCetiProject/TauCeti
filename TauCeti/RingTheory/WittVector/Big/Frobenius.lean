/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Big.Basic

import Mathlib.Algebra.Module.Torsion.Free
import TauCeti.NumberTheory.Basic
import TauCeti.RingTheory.Coprime.Lemmas
import TauCeti.RingTheory.MvPolynomial.Expand

/-!
# Big Witt Frobenius

The Frobenius `F_n : W_S(R) → W_{S/n}(R)` shifts ghost components by multiplication
of the index by `n`. Integral universal polynomials construct it over every commutative
ring, including rings with torsion. It commutes with coefficient maps and restriction.

For a prime `p`, the Frobenius `F_p` lifts the `p`-th power map: `F_p(x) ≡ x ^ p` modulo
`p W_{S/p}(R)`, where `x ^ p` is restricted from `S` to `S / p`
(`TauCeti.BigWittVector.frobenius_sub_pow_mem_span`).

## References

* L. Hesselholt, *The big de Rham–Witt complex*, Acta Math. 214 (2015), Lemma 1.4, and
  Lemma 1.18 of arXiv:1006.3125v3.
-/

public section

noncomputable section

namespace TauCeti.BigWittVector

open BigWitt _root_.MvPolynomial Function

universe u

variable {S T : TruncationSet} {R R' : Type*} [CommRing R] [CommRing R']

private theorem exists_frobeniusPolynomial (S : TruncationSet) (n : ℕ) :
    ∃ a : ℕ → MvPolynomial ℕ ℤ, ∀ k ∈ S / n,
      ghostPolynomial k a = ghostPolynomial (n * k) X := by
  have hφ : ∀ p : ℕ, p.Prime → ∀ a : MvPolynomial ℕ ℤ,
      (expand p : _ →ₐ[ℤ] _).toRingHom a - a ^ p ∈ Ideal.span {(p : MvPolynomial ℕ ℤ)} :=
    fun p hp a ↦ have := Fact.mk hp; Ideal.mem_span_singleton.2 (natCast_dvd_expand_sub_pow p a)
  refine (ghost_image (S / n) (fun p ↦ (expand p : _ →ₐ[ℤ] _).toRingHom)
    (fun p hp _ ↦ hφ p hp) _).2 fun p hp k hk hpk ↦ ?_
  have hle : multiplicity p k ≤ multiplicity p (n * k) :=
    (Nat.finiteMultiplicity_iff.2
      ⟨hp.ne_one, S.pos_of_mem (TruncationSet.mem_div.mp hk)⟩).le_multiplicity_of_pow_dvd
      ((pow_multiplicity_dvd p k).trans (dvd_mul_left k n))
  rw [← Nat.mul_div_assoc n hpk]
  exact Ideal.mem_span_singleton.2 ((pow_dvd_pow _ hle).trans
    (Ideal.mem_span_singleton.1
      (ghostPolynomial_sub_map_ghostPolynomial_div_mem hp _ (hφ p hp) (n * k) X)))

private def frobeniusFun (n : ℕ) (x : BigWittVector S R) : BigWittVector (S / n) R :=
  mk' fun k ↦ aeval x.coeff ((exists_frobeniusPolynomial S n).choose k)

private theorem ghost_frobeniusFun (n : ℕ) (x : BigWittVector S R) (k : S / n) :
    ghostMap (frobeniusFun n x) k = ghostMap x ⟨n * k, TruncationSet.mem_div.mp k.property⟩ := by
  rw [ghostMap_apply, ghostMap_apply]
  refine (ghostPolynomial_congr fun d hd ↦
    coeff_mk'_of_mem _ ((S / n).mem_of_dvd k.property hd)).trans ?_
  have h := congrArg (aeval x.coeff) ((exists_frobeniusPolynomial S n).choose_spec k k.property)
  simpa only [map_ghostPolynomial, Function.comp_def, aeval_X] using h

private theorem frobeniusFun_map (n : ℕ) (f : R →+* R') (x : BigWittVector S R) :
    frobeniusFun n (map f x) = map f (frobeniusFun n x) := by
  ext k
  by_cases hk : k ∈ S / n
  · have hcoeff : (map f x).coeff = fun k ↦ f (x.coeff k) :=
      funext (coeff_map f x)
    simp only [frobeniusFun, coeff_mk'_of_mem _ hk, coeff_map, hcoeff]
    exact (comp_aeval_apply x.coeff f.toIntAlgHom
      ((exists_frobeniusPolynomial S n).choose k)).symm
  · simp [coeff_eq_zero_of_notMem _ k hk]

-- A surjective parametrization lifts all inputs at once, including pairs of Witt vectors.
-- Naturality then specializes an identity proved by comparing integral polynomial ghosts.
private theorem eq_of_ghostMap_eq_of_surjective {D₀ D : Type*}
    (π : D₀ → D) (hπ : Surjective π)
    {P : D → Prop} (f₀ g₀ : D₀ → BigWittVector T (MvPolynomial R ℤ))
    (hspecialize : ∀ a, map (counit R) (f₀ a) = map (counit R) (g₀ a) → P (π a))
    (hghost : ∀ a, ghostMap (f₀ a) = ghostMap (g₀ a)) : ∀ a, P a :=
  hπ.forall.mpr fun a ↦ hspecialize a (map_counit_eq_of_ghostMap_eq (hghost a))

private theorem frobeniusFun_one (n : ℕ) : frobeniusFun n (1 : BigWittVector S R) = 1 := by
  simpa only [map_one, ← frobeniusFun_map] using
    (map_counit_eq_of_ghostMap_eq (x := frobeniusFun n (1 : BigWittVector S (MvPolynomial R ℤ)))
      (y := 1) (by ext k; simp [ghost_frobeniusFun]))

-- The same operation commutes with both ghost components and coefficient specialization.
private theorem frobeniusFun_map₂ {A : Type u} [CommRing A] (n : ℕ)
    (op : ∀ {B : Type u} [CommRing B], B → B → B)
    (hop : ∀ {B C : Type u} [CommRing B] [CommRing C] (f : B →+* C) (x y : B),
      f (op x y) = op (f x) (f y))
    (x y : BigWittVector S A) :
    frobeniusFun n (op x y) = op (frobeniusFun n x) (frobeniusFun n y) := by
  have hop_ghost {U : TruncationSet} (a b : BigWittVector U (MvPolynomial A ℤ)) (k : U) :
      ghostMap (op a b) k = op (ghostMap a k) (ghostMap b k) :=
    hop ((Pi.evalRingHom _ k).comp ghostMap) a b
  have hsurj := map_surjective (S := S) (counit A) (counit_surjective A)
  exact eq_of_ghostMap_eq_of_surjective _ (hsurj.prodMap hsurj)
    (P := fun a : BigWittVector S A × BigWittVector S A ↦
      frobeniusFun n (op a.1 a.2) = op (frobeniusFun n a.1) (frobeniusFun n a.2))
    (fun a ↦ frobeniusFun n (op a.1 a.2))
    (fun a ↦ op (frobeniusFun n a.1) (frobeniusFun n a.2))
    (fun a e ↦ by simpa only [hop, ← frobeniusFun_map, Prod.map_fst, Prod.map_snd] using e)
    (fun a ↦ by ext k; simp only [hop_ghost, ghost_frobeniusFun]) (x, y)

private theorem frobeniusFun_add (n : ℕ) (x y : BigWittVector S R) :
    frobeniusFun n (x + y) = frobeniusFun n x + frobeniusFun n y :=
  frobeniusFun_map₂ n (· + ·) map_add x y

private theorem frobeniusFun_mul (n : ℕ) (x y : BigWittVector S R) :
    frobeniusFun n (x * y) = frobeniusFun n x * frobeniusFun n y :=
  frobeniusFun_map₂ n (· * ·) map_mul x y

/-- The big Witt Frobenius, satisfying `w_k(F_n(x)) = w_{n*k}(x)`. -/
def frobenius (n : ℕ) : BigWittVector S R →+* BigWittVector (S / n) R :=
  RingHom.mk'
    { toFun := frobeniusFun n
      map_one' := frobeniusFun_one n
      map_mul' := frobeniusFun_mul n } (frobeniusFun_add n)

/-- Frobenius shifts the index of each ghost component. -/
@[simp]
theorem ghostMap_frobenius (n : ℕ) (x : BigWittVector S R) (k : S / n) :
    ghostMap (frobenius n x) k = ghostMap x ⟨n * k, TruncationSet.mem_div.mp k.property⟩ :=
  ghost_frobeniusFun n x k

/-- Frobenius commutes with coefficient homomorphisms. -/
@[simp]
theorem frobenius_map (n : ℕ) (f : R →+* R') (x : BigWittVector S R) :
    frobenius n (map f x) = map f (frobenius n x) :=
  frobeniusFun_map n f x

-- Lift the input along the polynomial counit and specialize the equality of the two outputs.
private theorem eq_of_ghostMap_eq_of_counit {A : Type u} [CommRing A]
    (f g : ∀ {B : Type u} [CommRing B], BigWittVector S B → BigWittVector T B)
    (hspecialize : ∀ a : BigWittVector S (MvPolynomial A ℤ),
      map (counit A) (f a) = map (counit A) (g a) → f (map (counit A) a) = g (map (counit A) a))
    (hghost : ∀ a : BigWittVector S (MvPolynomial A ℤ), ghostMap (f a) = ghostMap (g a))
    (x : BigWittVector S A) : f x = g x :=
  eq_of_ghostMap_eq_of_surjective _ (map_surjective (counit A) (counit_surjective A))
    (P := fun a ↦ f a = g a) f g hspecialize hghost x

/-- Frobenius commutes with restriction to smaller truncation sets. -/
theorem frobenius_restrict (n : ℕ) (h : T ≤ S) (x : BigWittVector S R) :
    frobenius n (restrict h x) =
      restrict (TruncationSet.div_le_div h n) (frobenius n x) :=
  eq_of_ghostMap_eq_of_counit (fun a ↦ frobenius n (restrict h a))
    (fun a ↦ restrict (TruncationSet.div_le_div h n) (frobenius n a))
    (fun a e ↦ by simpa only [← frobenius_map, map_restrict] using e)
    (fun a ↦ by ext k; simp) x

/-- Frobenius at index one is the identity, with its target presented as `S / 1`. -/
@[simp]
theorem frobenius_one (x : BigWittVector S R) :
    frobenius 1 x = restrict (le_of_eq (TruncationSet.div_one S)) x :=
  eq_of_ghostMap_eq_of_counit (fun a ↦ frobenius 1 a)
    (fun a ↦ restrict (le_of_eq (TruncationSet.div_one S)) a)
    (fun a e ↦ by simpa only [← frobenius_map, map_restrict] using e)
    (fun a ↦ by ext k; simp) x

/-- Successive Frobenius maps multiply their indices. -/
theorem frobenius_frobenius (n k : ℕ) (x : BigWittVector S R) :
    frobenius k (frobenius n x) =
      restrict (le_of_eq (TruncationSet.div_div S n k)) (frobenius (n * k) x) :=
  eq_of_ghostMap_eq_of_counit (fun a ↦ frobenius k (frobenius n a))
    (fun a ↦ restrict (le_of_eq (TruncationSet.div_div S n k)) (frobenius (n * k) a))
    (fun a e ↦ by simpa only [← frobenius_map, map_restrict] using e)
    (fun a ↦ by ext i; simp [mul_assoc]) x

/-- The first coordinate of Frobenius is the shifted ghost component. -/
@[simp]
theorem coeff_one_frobenius (n : ℕ) (hn : n ∈ S) (x : BigWittVector S R) :
    (frobenius n x).coeff 1 = ghostPolynomial n x.coeff := by
  have h := ghostMap_frobenius n x ⟨1, (TruncationSet.one_mem_div_iff).2 hn⟩
  simpa only [ghostMap_apply, ghostPolynomial_one, Nat.mul_one] using h

/-- Frobenius at index zero is zero because its target truncation set is empty. -/
@[simp]
theorem frobenius_zero (x : BigWittVector S R) : frobenius 0 x = 0 := by
  have : Subsingleton (BigWittVector (S / 0) R) := by
    rw [TruncationSet.div_zero]
    infer_instance
  exact Subsingleton.elim _ _

/-! ### The Frobenius congruence -/

section Congruence

variable {A : Type*} [CommRing A] {p : ℕ}

/-- The congruences satisfied by `w_{pk}(x) - w_k(x) ^ p`, one power of `p` better at `p` than
those of a ghost sequence. -/
private theorem pow_multiplicity_dvd_ghostPolynomial_sub_pow (hp : p.Prime) {l : ℕ}
    (hl : l.Prime) (φ : A →+* A) (hφ : ∀ a : A, φ a - a ^ l ∈ Ideal.span {(l : A)}) {k : ℕ}
    (hk : k ≠ 0) (hlk : l ∣ k) (x : ℕ → A) :
    (l : A) ^ multiplicity l (p * k) ∣ ghostPolynomial (p * k) x - ghostPolynomial k x ^ p -
      φ (ghostPolynomial (p * (k / l)) x - ghostPolynomial (k / l) x ^ p) := by
  have h₁ := Ideal.mem_span_singleton.1
    (ghostPolynomial_sub_map_ghostPolynomial_div_mem hl φ hφ (p * k) x)
  have h₂ := Ideal.mem_span_singleton.1
    (ghostPolynomial_sub_map_ghostPolynomial_div_mem hl φ hφ k x)
  have := Fact.mk hl
  rw [Nat.mul_div_assoc p hlk] at h₁
  rw [map_sub, map_pow, sub_sub_sub_comm]
  refine dvd_sub h₁ ?_
  rw [Nat.multiplicity_mul hp.ne_zero hk]
  rcases eq_or_ne l p with rfl | hlp
  · -- at `p`, the `p`-th power improves the congruence for `w_k` by one factor `p`
    rw [Nat.Prime.multiplicity_self, pow_add, pow_one, ← Commute.geom_sum₂_mul (Commute.all _ _)]
    refine mul_dvd_mul (dvd_geom_sum₂_self ((dvd_pow_self _ ?_).trans h₂)) h₂
    exact (multiplicity_pos_of_dvd hlk
      (Nat.finiteMultiplicity_iff.2 ⟨hl.ne_one, Nat.pos_of_ne_zero hk⟩)).ne'
  · rw [multiplicity_eq_zero_of_not_dvd fun h ↦ hlp ((Nat.prime_dvd_prime_iff_eq hl hp).1 h),
      zero_add]
    exact h₂.trans (sub_dvd_pow_sub_pow _ _ _)

/-- Dwork's criterion for the quotient of `w_{pk}(x) - w_k(x) ^ p` by `p`. -/
private theorem exists_natCast_mul_ghostPolynomial_eq (hp : p.Prime)
    [HasUniqueDiv A] (φ : ℕ → A →+* A)
    (hφ : ∀ l : ℕ, l.Prime → ∀ a : A, φ l a - a ^ l ∈ Ideal.span {(l : A)}) (T : TruncationSet)
    (x : ℕ → A) :
    ∃ y : ℕ → A, ∀ k ∈ T,
      (p : A) * ghostPolynomial k y = ghostPolynomial (p * k) x - ghostPolynomial k x ^ p := by
  have hdvd (k : ℕ) : (p : A) ∣ ghostPolynomial (p * k) x - ghostPolynomial k x ^ p := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp [hp.ne_zero]
    have := Fact.mk hp
    have h := Ideal.mem_span_singleton.1
      (ghostPolynomial_sub_map_ghostPolynomial_div_mem hp (φ p) (hφ p hp) (p * k) x)
    rw [Nat.mul_div_cancel_left k hp.pos, Nat.multiplicity_mul hp.ne_zero hk,
      Nat.Prime.multiplicity_self, pow_add, pow_one] at h
    rw [← sub_add_sub_cancel _ (φ p (ghostPolynomial k x))]
    exact dvd_add (dvd_of_mul_right_dvd h) (Ideal.mem_span_singleton.1 (hφ p hp _))
  choose b hb using hdvd
  obtain ⟨y, hy⟩ := (ghost_image T φ (fun l hl _ ↦ hφ l hl) b).2 fun l hl k hk hlk ↦ by
    have := Fact.mk hl
    have hk0 := T.ne_zero_of_mem hk
    have h := pow_multiplicity_dvd_ghostPolynomial_sub_pow hp hl (φ l) (hφ l hl) hk0 hlk x
    rw [hb, hb, map_mul, map_natCast, ← mul_sub, Nat.multiplicity_mul hp.ne_zero hk0] at h
    rw [Ideal.mem_span_singleton]
    rcases eq_or_ne l p with rfl | hlp
    · rw [Nat.Prime.multiplicity_self, pow_add, pow_one] at h
      obtain ⟨c, hc⟩ := h
      exact ⟨c, nsmul_right_injective hl.ne_zero (by simpa [mul_assoc] using hc)⟩
    · have hcop : IsCoprime ((l : A) ^ multiplicity l k) (p : A) :=
        IsCoprime.pow_left (Nat.Coprime.cast ((Nat.coprime_primes hl hp).2 hlp))
      exact hcop.dvd_of_dvd_mul_left ((pow_dvd_pow _ (Nat.le_add_left _ _)).trans h)
  exact ⟨y, fun k hk ↦ by rw [hy k hk, ← hb]⟩

end Congruence

/-- **The Frobenius congruence.** For a prime `p`, the big Witt Frobenius `F_p` lifts the `p`-th
power map modulo `p`: for `x ∈ W_S(R)`, the difference of `F_p(x)` and the `p`-th power of the
restriction of `x` is divisible by `p` in `W_{S/p}(R)`. -/
theorem frobenius_sub_pow_mem_span {p : ℕ} (hp : p.Prime) (x : BigWittVector S R) :
    frobenius p x - restrict (S.div_le p) x ^ p ∈
      Ideal.span {(p : BigWittVector (S / p) R)} := by
  obtain ⟨x, rfl⟩ := map_surjective (S := S) (counit R) (counit_surjective R) x
  obtain ⟨y, hy⟩ := exists_natCast_mul_ghostPolynomial_eq hp
    (fun l ↦ (expand l : _ →ₐ[ℤ] _).toRingHom)
    (fun l hl a ↦ have := Fact.mk hl; Ideal.mem_span_singleton.2 (natCast_dvd_expand_sub_pow l a))
    (S / p) x.coeff
  have h : (p : BigWittVector (S / p) (MvPolynomial R ℤ)) * mk' y =
      frobenius p x - restrict (S.div_le p) x ^ p := by
    refine ghostMap_injective (fun _ _ hq ↦ .of_ne_zero (Nat.cast_ne_zero.2 hq.ne_zero))
      (funext fun k ↦ ?_)
    have hk : ghostMap (mk' y) k = ghostPolynomial k y := by
      rw [ghostMap_apply]
      exact ghostPolynomial_congr fun d hd ↦ coeff_mk'_of_mem _ ((S / p).mem_of_dvd k.property hd)
    simp only [map_mul, map_natCast, map_sub, map_pow, Pi.mul_apply, Pi.natCast_apply,
      Pi.sub_apply, Pi.pow_apply, hk, hy k k.property, ghostMap_frobenius, ghostMap_restrict]
    simp only [ghostMap_apply]
  rw [frobenius_map, ← map_restrict, ← map_pow, ← map_sub, ← h, map_mul, map_natCast]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end TauCeti.BigWittVector
