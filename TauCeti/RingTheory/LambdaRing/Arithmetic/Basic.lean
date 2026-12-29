/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Epi
public import TauCeti.RingTheory.WittVector.Big.Comonad

import TauCeti.Algebra.Algebra.Epi
import TauCeti.Algebra.Module.Torsion.Int
import TauCeti.Data.PNat.PrimesLift

/-!
# Arithmetic `Λ`-rings

The full big Witt vectors `W` form a comonad on commutative rings, with counit the first ghost
component `w_1 : W(A) → A` and comultiplication `Δ : W(A) → W(W(A))`. An *arithmetic
`Λ`-structure* on a commutative ring `A` is a coalgebra structure for this comonad: a ring
homomorphism `s : A → W(A)` with `w_1 ∘ s = id` and `W(s) ∘ s = Δ ∘ s`. A `Λ`-map is a ring
homomorphism compatible with the coactions.

The *Adams operations* of a `Λ`-structure are the ring endomorphisms `ψ_n = w_n ∘ s` of `A`, for
`n ≥ 1`. They satisfy `ψ_1 = id` and `ψ_m ∘ ψ_n = ψ_{mn}`, and `ψ_p(a) ≡ a ^ p` modulo `p` for
every prime `p`; each of them is a `Λ`-map. The definition makes sense for rings with torsion,
where the coaction carries more information than the Adams operations. For instance every nonzero
ring with a `Λ`-structure has characteristic zero
(`TauCeti.ArithmeticLambdaStructure.charZero`), although the identity maps of `𝔽_p` satisfy all
the relations above.

A pre-`λ`-structure (`TauCeti.PreLambdaStructure`) is given by operations `λ^n` instead of a
coaction, and is a weaker notion: its Adams operations need not be multiplicative.

## Main definitions

* `TauCeti.ArithmeticLambdaStructure A`: `Λ`-structures on the commutative ring `A`.
* `TauCeti.ArithmeticLambdaStructure.adams`: the Adams operation `ψ_n : A →+* A`.
* `TauCeti.ArithmeticLambdaHom Λ Λ'`: `Λ`-maps.
* `TauCeti.ArithmeticLambdaHom.inverse`: the inverse of a bijective `Λ`-map.
* `TauCeti.ArithmeticLambdaStructure.adamsHom`: the Adams operation `ψ_n` as a `Λ`-map.

## Main results

* `TauCeti.ArithmeticLambdaStructure.adams_adams`: `ψ_m ∘ ψ_n = ψ_{mn}`.
* `TauCeti.ArithmeticLambdaStructure.adams_algebraMap`: `ψ_n` fixes the image of a ring that is epi
  over `ℤ`.
* `TauCeti.ArithmeticLambdaStructure.adams_eq_pow_of_coaction_eq_teichmuller`: if `s(x) = [x]`,
  then `ψ_n(x) = x ^ n`.
* `TauCeti.ArithmeticLambdaStructure.adams_sub_pow_mem_span`: `ψ_p(a) ≡ a ^ p` modulo `p`.
* `TauCeti.ArithmeticLambdaStructure.charZero`: a nonzero ring with a `Λ`-structure has
  characteristic zero.
* `TauCeti.ArithmeticLambdaStructure.adams_eq_zero_of_natCast_mul_eq_zero`: if `n * a = 0`, then
  `ψ_n(a) = 0`.
* `TauCeti.ArithmeticLambdaStructure.hasUniqueDiv_of_injective_adams_prime`: if the Adams operations
  at the primes are injective, then the additive group of the ring is torsion-free.
* `TauCeti.ArithmeticLambdaStructure.coaction_adams`: `s ∘ ψ_n = F_n ∘ s`.
* `TauCeti.ArithmeticLambdaHom.coaction_eq_teichmuller`: `Λ`-maps preserve the elements `x` with
  `s(x) = [x]`.
* `TauCeti.ArithmeticLambdaStructure.map_adams_of_map_adams_prime`: a map commuting with the Adams
  operations at the primes commutes with all of them.
* `TauCeti.ArithmeticLambdaHom.map_adams`: `Λ`-maps commute with the Adams operations.

## References

* L. Hesselholt, *The big de Rham–Witt complex*, Acta Math. 214 (2015), §1; Definitions 1.21
  and 1.23 and Lemma 1.24 of arXiv:1006.3125v3.
* J. Borger, *The basic geometry of Witt vectors, I: The affine case*, Algebra Number Theory 5
  (2011), §1.17.
* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Lemma 2.28, for the `δ`-ring version of the argument that Adams operations kill torsion.
-/

public section

noncomputable section

namespace TauCeti

open BigWittVector

variable {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]

/-- An arithmetic `Λ`-structure on a commutative ring `A`: a coalgebra structure on `A` for the
comonad of full big Witt vectors. -/
@[ext]
structure ArithmeticLambdaStructure (A : Type*) [CommRing A] where
  /-- The coaction `s : A → W(A)`. -/
  coaction : A →+* BigWittVector ⊤ A
  /-- The counit law: the first Witt coordinate of `s(a)` is `a`. -/
  coeff_one_coaction (a : A) : (coaction a).coeff 1 = a
  /-- The coassociativity law `W(s) ∘ s = Δ ∘ s`. -/
  map_coaction_coaction (a : A) : map coaction (coaction a) = comul (coaction a)

namespace ArithmeticLambdaStructure

attribute [simp] coeff_one_coaction map_coaction_coaction

variable (Λ : ArithmeticLambdaStructure A)

theorem coaction_injective : Function.Injective Λ.coaction :=
  Function.LeftInverse.injective (g := (coeff · 1)) Λ.coeff_one_coaction

/-- The `n`-th Adams operation `ψ_n = w_n ∘ s` of a `Λ`-structure, for `n ≥ 1`. -/
def adams (n : ℕ+) : A →+* A :=
  (ghostComponent n).comp Λ.coaction

@[simp]
theorem ghostComponent_coaction (n : ℕ+) (a : A) :
    ghostComponent n (Λ.coaction a) = Λ.adams n a :=
  (rfl)

@[simp]
theorem adams_one : Λ.adams 1 = RingHom.id A := by
  ext a
  simp [← ghostComponent_coaction]

/-- The Adams operations fix the image of a ring that is epi over `ℤ`, for instance a localization
of `ℤ`. -/
@[simp]
theorem adams_algebraMap {R : Type*} [CommRing R] [Algebra R A] [Algebra.IsEpi ℤ R] (n : ℕ+)
    (r : R) : Λ.adams n (algebraMap R A r) = algebraMap R A r :=
  Algebra.IsEpi.ringHom_apply_algebraMap_eq (Λ.adams n) (RingHom.id A) r

/-- **Adams operations on elements of rank one**: if `s(x) = [x]`, then `ψ_n(x) = x ^ n`. -/
theorem adams_eq_pow_of_coaction_eq_teichmuller {x : A} (h : Λ.coaction x = teichmuller ⊤ x)
    (n : ℕ+) : Λ.adams n x = x ^ (n : ℕ) := by
  rw [← ghostComponent_coaction, h, ghostComponent_teichmuller]

/-- The coaction carries the Adams operation `ψ_n` to the Frobenius `F_n`. -/
@[simp]
theorem coaction_adams (n : ℕ+) (a : A) :
    Λ.coaction (Λ.adams n a) = frobeniusEnd n (Λ.coaction a) := by
  rw [← ghostComponent_coaction, ← ghostComponent_map, map_coaction_coaction,
    ghostComponent_comul]

/-- Applying `ψ_n` to the coordinates of `s(a)` gives `F_n(s(a))`. -/
@[simp]
theorem map_adams_coaction (n : ℕ+) (a : A) :
    map (Λ.adams n) (Λ.coaction a) = frobeniusEnd n (Λ.coaction a) := by
  rw [adams, map_comp, RingHom.comp_apply, map_coaction_coaction, map_ghostComponent_comul]

/-- `W(g)(s(ψ_n a)) = W(g ∘ ψ_n)(s(a))`, since `ψ_n` is compatible with the coaction. -/
theorem map_coaction_adams (g : A →+* B) (n : ℕ+) (a : A) :
    map g (Λ.coaction (Λ.adams n a)) = map (g.comp (Λ.adams n)) (Λ.coaction a) := by
  rw [coaction_adams, ← map_adams_coaction, map_map]

/-- The Adams operations multiply their indices. -/
@[simp]
theorem adams_adams (m n : ℕ+) (a : A) : Λ.adams m (Λ.adams n a) = Λ.adams (m * n) a := by
  rw [← ghostComponent_coaction, coaction_adams, ghostComponent_frobeniusEnd,
    ghostComponent_coaction]

/-- The Adams operations commute with each other. -/
theorem adams_adams_comm (m n : ℕ+) (a : A) :
    Λ.adams m (Λ.adams n a) = Λ.adams n (Λ.adams m a) := by
  rw [adams_adams, adams_adams, mul_comm]

/-- The Adams operations as an action of the multiplicative monoid of positive integers by ring
endomorphisms. -/
def adamsMonoidHom : ℕ+ →* (A →+* A) where
  toFun := Λ.adams
  map_one' := Λ.adams_one
  map_mul' m n := RingHom.ext fun a ↦ (Λ.adams_adams m n a).symm

@[simp]
theorem adamsMonoidHom_apply (n : ℕ+) : Λ.adamsMonoidHom n = Λ.adams n :=
  (rfl)

/-- A map between rings with `Λ`-structures that commutes with the Adams operations at the primes
commutes with all of them. The map need not be a ring homomorphism, and the rings may have
torsion. -/
theorem map_adams_of_map_adams_prime {Λ : ArithmeticLambdaStructure A}
    {Λ' : ArithmeticLambdaStructure B} {f : A → B}
    (hf : ∀ p : ℕ+, p.Prime → ∀ a, f (Λ.adams p a) = Λ'.adams p (f a)) (n : ℕ+) (a : A) :
    f (Λ.adams n a) = Λ'.adams n (f a) := by
  have hn : n ∈ Submonoid.closure {p : ℕ+ | p.Prime} := by simp [PNat.closure_setOf_prime]
  induction hn using Submonoid.closure_induction generalizing a with
  | mem p hp => exact hf p hp a
  | one => simp
  | mul m n _ _ hm hn => rw [← Λ.adams_adams, ← Λ'.adams_adams, hm, hn]

/-- For a prime `p`, the Adams operation `ψ_p` differs from the `p`-th power map by `p` times the
`p`-th Witt coordinate of the coaction. -/
theorem adams_eq_pow_add {p : ℕ+} (hp : p.Prime) (a : A) :
    Λ.adams p a = a ^ (p : ℕ) + p * (Λ.coaction a).coeff p := by
  rw [← ghostComponent_coaction, ghostComponent_prime hp, coeff_one_coaction]

/-- For a prime `p`, the Adams operation `ψ_p` lifts the `p`-th power map modulo `p`. -/
theorem adams_sub_pow_mem_span {p : ℕ+} (hp : p.Prime) (a : A) :
    Λ.adams p a - a ^ (p : ℕ) ∈ Ideal.span {(p : A)} := by
  rw [adams_eq_pow_add Λ hp, add_sub_cancel_left]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

/-- **Adams operations kill torsion**: if `n * a = 0`, then `ψ_n(a) = 0`. -/
theorem adams_eq_zero_of_natCast_mul_eq_zero {n : ℕ+} {a : A} (h : (n : A) * a = 0) :
    Λ.adams n a = 0 := by
  have hn : n ∈ Submonoid.closure {p : ℕ+ | p.Prime} := by simp [PNat.closure_setOf_prime]
  induction hn using Submonoid.closure_induction generalizing a with
  | mem p hp =>
    -- the `p`-th coordinate of `p * s(a) = s(p * a) = 0` is `ψ_p(a) - p ^ (p - 1) * a ^ p`
    have h₂ := coeff_natCast_self_mul hp (Λ.coaction a)
    rw [← map_natCast Λ.coaction, ← map_mul, h, map_zero, coeff_zero, ghostComponent_coaction,
      coeff_one_coaction] at h₂
    obtain ⟨k, hk⟩ : ∃ k, (p : ℕ) = k + 2 := Nat.exists_eq_add_of_le' hp.two_le
    have hpow : (p : A) ^ ((p : ℕ) - 1) * a ^ (p : ℕ) = 0 := by
      rw [show (p : ℕ) - 1 = k + 1 by lia, hk, pow_succ, pow_succ' a, ← hk]
      linear_combination ((p : A) ^ k * a ^ (k + 1)) * h
    rw [hpow, sub_zero] at h₂
    exact h₂.symm
  | one => simpa using h
  | mul m n _ _ hm hn =>
    rw [← Λ.adams_adams]
    refine hm ?_
    rw [← map_natCast (Λ.adams n), ← map_mul]
    exact hn (by rw [← mul_assoc, mul_comm (n : A)]; simpa using h)

/-- If the Adams operations at the primes are injective, then the additive group of the ring is
torsion-free. -/
theorem hasUniqueDiv_of_injective_adams_prime
    (h : ∀ p : ℕ+, p.Prime → Function.Injective (Λ.adams p)) : HasUniqueDiv A :=
  hasUniqueDiv_of_forall_prime fun p hp ↦
    (injective_iff_map_eq_zero (nsmulAddMonoidHom (α := A) p)).2 fun a ha ↦
      (injective_iff_map_eq_zero _).1 (h ⟨p, hp.pos⟩ hp) a
        (Λ.adams_eq_zero_of_natCast_mul_eq_zero (by simpa using ha))

include Λ in
/-- A nonzero ring with a `Λ`-structure has characteristic zero. -/
theorem charZero [Nontrivial A] : CharZero A := by
  refine charZero_of_inj_zero fun n ↦ ?_
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro h
  by_contra hn
  have hn1 : n ≠ 1 := by rintro rfl; simp at h
  -- if `n = p * m` vanishes in `A`, then so does the `p`-th coordinate of `s(n)`, which is `m`
  obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd hn1
  have hW : ((p * m : ℕ) : BigWittVector ⊤ A) = 0 := by
    rw [← map_natCast Λ.coaction, h, map_zero]
  have hm := coeff_natCast_mul (R := A) hp m
  rw [hW, coeff_zero, ← Nat.cast_mul, h, zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt), mul_zero,
    sub_zero] at hm
  have hm0 : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn)
  exact hm0.ne' (ih m (lt_mul_of_one_lt_left hm0 hp.one_lt) hm.symm)

end ArithmeticLambdaStructure

/-! ### `Λ`-maps -/

/-- A `Λ`-map: a ring homomorphism compatible with the coactions. -/
structure ArithmeticLambdaHom (Λ : ArithmeticLambdaStructure A)
    (Λ' : ArithmeticLambdaStructure B) extends A →+* B where
  map_coaction' (a : A) : map toRingHom (Λ.coaction a) = Λ'.coaction (toFun a)

namespace ArithmeticLambdaHom

variable {Λ : ArithmeticLambdaStructure A} {Λ' : ArithmeticLambdaStructure B}
  {Λ'' : ArithmeticLambdaStructure C} {Λ''' : ArithmeticLambdaStructure D}

instance : FunLike (ArithmeticLambdaHom Λ Λ') A B where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨f, _⟩ := f
    obtain ⟨g, _⟩ := g
    congr
    exact DFunLike.coe_injective h

instance : RingHomClass (ArithmeticLambdaHom Λ Λ') A B where
  map_add f := f.map_add'
  map_zero f := f.map_zero'
  map_mul f := f.map_mul'
  map_one f := f.map_one'

@[simp]
theorem toRingHom_eq_coe (f : ArithmeticLambdaHom Λ Λ') : f.toRingHom = (f : A →+* B) :=
  (rfl)

@[simp]
theorem coe_mk (f : A →+* B) (h) : ⇑(⟨f, h⟩ : ArithmeticLambdaHom Λ Λ') = f :=
  (rfl)

/-- `Λ`-maps with the same underlying function are equal. -/
@[ext]
theorem ext {f g : ArithmeticLambdaHom Λ Λ'} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext _ _ h

/-- A `Λ`-map is compatible with the coactions. -/
@[simp]
theorem map_coaction (f : ArithmeticLambdaHom Λ Λ') (a : A) :
    map (f : A →+* B) (Λ.coaction a) = Λ'.coaction (f a) :=
  f.map_coaction' a

/-- A `Λ`-map sends elements of rank one, that is with `s(x) = [x]`, to elements of rank one. -/
theorem coaction_eq_teichmuller (f : ArithmeticLambdaHom Λ Λ') {x : A}
    (h : Λ.coaction x = teichmuller ⊤ x) : Λ'.coaction (f x) = teichmuller ⊤ (f x) := by
  rw [← f.map_coaction, h, map_teichmuller, RingHom.coe_coe]

/-- `Λ`-maps commute with the Adams operations. -/
@[simp]
theorem map_adams (f : ArithmeticLambdaHom Λ Λ') (n : ℕ+) (a : A) :
    f (Λ.adams n a) = Λ'.adams n (f a) := by
  rw [← Λ'.ghostComponent_coaction, ← map_coaction, ghostComponent_map,
    Λ.ghostComponent_coaction, RingHom.coe_coe]

variable (Λ) in
/-- The identity `Λ`-map. -/
protected def id : ArithmeticLambdaHom Λ Λ where
  __ := RingHom.id A
  map_coaction' a := by simp

@[simp]
theorem coe_id : ⇑(ArithmeticLambdaHom.id Λ) = id :=
  (rfl)

/-- The composite of two `Λ`-maps. -/
def comp (g : ArithmeticLambdaHom Λ' Λ'') (f : ArithmeticLambdaHom Λ Λ') :
    ArithmeticLambdaHom Λ Λ'' where
  __ := (g : B →+* C).comp (f : A →+* B)
  map_coaction' a := by simp [map_comp]

@[simp]
theorem coe_comp (g : ArithmeticLambdaHom Λ' Λ'') (f : ArithmeticLambdaHom Λ Λ') :
    ⇑(g.comp f) = g ∘ f :=
  (rfl)

theorem comp_apply (g : ArithmeticLambdaHom Λ' Λ'') (f : ArithmeticLambdaHom Λ Λ') (a : A) :
    g.comp f a = g (f a) :=
  (rfl)

@[simp]
theorem comp_id (f : ArithmeticLambdaHom Λ Λ') : f.comp (ArithmeticLambdaHom.id Λ) = f :=
  (rfl)

@[simp]
theorem id_comp (f : ArithmeticLambdaHom Λ Λ') : (ArithmeticLambdaHom.id Λ').comp f = f :=
  (rfl)

theorem comp_assoc (h : ArithmeticLambdaHom Λ'' Λ''') (g : ArithmeticLambdaHom Λ' Λ'')
    (f : ArithmeticLambdaHom Λ Λ') : (h.comp g).comp f = h.comp (g.comp f) :=
  (rfl)

/-- The inverse of a ring isomorphism whose underlying map is a `Λ`-map is a `Λ`-map. -/
def inverse (f : ArithmeticLambdaHom Λ Λ') (e : A ≃+* B) (he : ∀ a, e a = f a) :
    ArithmeticLambdaHom Λ' Λ where
  __ := (e.symm : B →+* A)
  map_coaction' b := by
    obtain ⟨a, rfl⟩ := e.surjective b
    have h : (e.symm : B →+* A).comp (f : A →+* B) = RingHom.id A := by
      ext x
      simp [← he]
    -- The ring homomorphism of the `Λ`-map under construction is `e.symm`.
    change map (e.symm : B →+* A) (Λ'.coaction (e a)) = Λ.coaction (e.symm (e a))
    rw [e.symm_apply_apply, he, ← f.map_coaction, map_map, h, map_id, RingHom.id_apply]

@[simp]
theorem coe_inverse (f : ArithmeticLambdaHom Λ Λ') (e : A ≃+* B) (he : ∀ a, e a = f a) :
    ⇑(f.inverse e he) = e.symm :=
  (rfl)

/-- The inverse of a bijective `Λ`-map composed with it is the identity of the source. -/
@[simp]
theorem inverse_comp_self (f : ArithmeticLambdaHom Λ Λ') (e : A ≃+* B) (he : ∀ a, e a = f a) :
    (f.inverse e he).comp f = ArithmeticLambdaHom.id Λ := by
  ext a
  simp [← he]

/-- A bijective `Λ`-map composed with its inverse is the identity of the target. -/
@[simp]
theorem self_comp_inverse (f : ArithmeticLambdaHom Λ Λ') (e : A ≃+* B) (he : ∀ a, e a = f a) :
    f.comp (f.inverse e he) = ArithmeticLambdaHom.id Λ' := by
  ext b
  simp [← he]

end ArithmeticLambdaHom

/-- Every Adams operation is a `Λ`-map. -/
def ArithmeticLambdaStructure.adamsHom (Λ : ArithmeticLambdaStructure A) (n : ℕ+) :
    ArithmeticLambdaHom Λ Λ where
  __ := Λ.adams n
  map_coaction' a := (Λ.map_adams_coaction n a).trans (Λ.coaction_adams n a).symm

@[simp]
theorem ArithmeticLambdaStructure.coe_adamsHom (Λ : ArithmeticLambdaStructure A) (n : ℕ+) :
    ⇑(Λ.adamsHom n) = Λ.adams n :=
  (rfl)

/-- The ring homomorphism underlying the `Λ`-map `ψ_n` is `ψ_n`. -/
@[simp]
theorem ArithmeticLambdaStructure.toRingHom_adamsHom (Λ : ArithmeticLambdaStructure A) (n : ℕ+) :
    (Λ.adamsHom n : A →+* A) = Λ.adams n :=
  RingHom.ext fun a ↦ congrFun (Λ.coe_adamsHom n) a

end TauCeti
