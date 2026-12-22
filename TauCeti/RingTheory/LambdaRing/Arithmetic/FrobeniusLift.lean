/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Expand
public import TauCeti.Data.PNat.PrimesLift
public import TauCeti.RingTheory.LambdaRing.Arithmetic.Basic

import Mathlib.FieldTheory.Finite.Basic
import TauCeti.RingTheory.MvPolynomial.Expand

/-!
# `Λ`-structures on torsion-free rings

On a torsion-free commutative ring `A`, an arithmetic `Λ`-structure is the same as a family of
pairwise commuting ring endomorphisms `ψ_p`, one for each prime `p`, with `ψ_p(a) ≡ a ^ p` modulo
`p`. The coaction is recovered from the ghost components `ψ_n(a)` of `s(a)`: Dwork's congruences
for the sequence `n ↦ ψ_n(a)` hold because `ψ_n = ψ_p ∘ ψ_{n/p}`. Likewise, a ring homomorphism to
a torsion-free ring is a `Λ`-map as soon as it commutes with the Adams operations at the primes.

Two families of examples are constructed this way: the unique `Λ`-structure on `ℤ`, whose Adams
operations are all the identity, and the toric `Λ`-structure on a polynomial ring over `ℤ`, whose
Adams operations raise every variable to a power.

## Main definitions

* `TauCeti.ArithmeticLambdaStructure.ofAdams`: the `Λ`-structure on a torsion-free ring with
  prescribed Adams operations.
* `TauCeti.ArithmeticLambdaStructure.ofFrobeniusLifts`: the `Λ`-structure on a torsion-free ring
  given by commuting lifts of the `p`-th power maps.
* `TauCeti.ArithmeticLambdaHom.ofMapAdams`: ring homomorphisms commuting with the Adams operations
  at the primes are `Λ`-maps, if the target is torsion-free.
* `TauCeti.ArithmeticLambdaStructure.int` and `TauCeti.ArithmeticLambdaStructure.toric`: the
  `Λ`-structures on `ℤ` and on `ℤ[X_i : i ∈ σ]`.

## Main results

* `TauCeti.ArithmeticLambdaStructure.ext_of_adams`: over a torsion-free ring, a `Λ`-structure is
  determined by its Adams operations at the primes.
* `TauCeti.ArithmeticLambdaStructure.existsUnique_adams_eq`: commuting lifts of the `p`-th power
  maps on a torsion-free ring are the Adams operations of exactly one `Λ`-structure.

## References

* C. Wilkerson, *Lambda rings, binomial domains, and vector bundles over CP(∞)*, Comm. Algebra 10
  (1982), Proposition 1.2.
* L. Hesselholt, *The big de Rham–Witt complex*, Acta Math. 214 (2015), §1.
* J. Borger, *The basic geometry of Witt vectors, I: The affine case*, Algebra Number Theory 5
  (2011), §1.17.
-/

public section

noncomputable section

namespace TauCeti

open BigWitt BigWittVector

variable {A B : Type*} [CommRing A] [CommRing B]

/-! ### `Λ`-maps to torsion-free rings -/

/-- Commutation with the Adams operations at the primes implies commutation with all of them. -/
private theorem map_adams_of_prime {Λ : ArithmeticLambdaStructure A}
    {Λ' : ArithmeticLambdaStructure B} {f : A →+* B}
    (hf : ∀ p : ℕ+, p.Prime → ∀ a, f (Λ.adams p a) = Λ'.adams p (f a)) (n : ℕ+) (a : A) :
    f (Λ.adams n a) = Λ'.adams n (f a) := by
  have hn : n ∈ Submonoid.closure {p : ℕ+ | p.Prime} := by simp [PNat.closure_setOf_prime]
  induction hn using Submonoid.closure_induction generalizing a with
  | mem p hp => exact hf p hp a
  | one => simp
  | mul m n _ _ hm hn => rw [← Λ.adams_adams, ← Λ'.adams_adams, hm, hn]

/-- A ring homomorphism to a torsion-free ring that commutes with the Adams operations at the
primes is a `Λ`-map. -/
def ArithmeticLambdaHom.ofMapAdams [HasUniqueDiv B] {Λ : ArithmeticLambdaStructure A}
    {Λ' : ArithmeticLambdaStructure B} (f : A →+* B)
    (hf : ∀ p : ℕ+, p.Prime → ∀ a, f (Λ.adams p a) = Λ'.adams p (f a)) :
    ArithmeticLambdaHom Λ Λ' where
  __ := f
  map_coaction' a := eq_of_ghostComponent_eq fun n ↦ by
    simpa using map_adams_of_prime hf n a

@[simp]
theorem ArithmeticLambdaHom.coe_ofMapAdams [HasUniqueDiv B] {Λ : ArithmeticLambdaStructure A}
    {Λ' : ArithmeticLambdaStructure B} (f : A →+* B)
    (hf : ∀ p : ℕ+, p.Prime → ∀ a, f (Λ.adams p a) = Λ'.adams p (f a)) :
    ⇑(ofMapAdams f hf) = f :=
  (rfl)

namespace ArithmeticLambdaStructure

variable [HasUniqueDiv A]

/-- A `Λ`-structure on a torsion-free ring is determined by its Adams operations at the primes. -/
theorem ext_of_adams {Λ Λ' : ArithmeticLambdaStructure A}
    (h : ∀ p : ℕ+, p.Prime → Λ.adams p = Λ'.adams p) : Λ = Λ' := by
  have hψ : Λ.adamsMonoidHom = Λ'.adamsMonoidHom :=
    MonoidHom.ext_pnat_prime fun p hp ↦ by simpa using h p hp
  ext1
  refine RingHom.ext fun a ↦ eq_of_ghostComponent_eq fun n ↦ ?_
  simpa using congrArg (· a) (DFunLike.congr_fun hψ n)

/-! ### `Λ`-structures from Adams operations -/

section OfAdams

variable (ψ : ℕ+ →* (A →+* A))
  (hψ : ∀ p : ℕ+, p.Prime → ∀ a, ψ p a - a ^ (p : ℕ) ∈ Ideal.span {(p : A)})

private def coactionFun (a : A) : BigWittVector ⊤ A :=
  (exists_ghostComponent_eq ψ hψ a).choose

omit [HasUniqueDiv A] in
private theorem ghostComponent_coactionFun (n : ℕ+) (a : A) :
    ghostComponent n (coactionFun ψ hψ a) = ψ n a :=
  (exists_ghostComponent_eq ψ hψ a).choose_spec n

/-- The coaction whose ghost components are the given Adams operations. -/
private def coactionOfAdams : A →+* BigWittVector ⊤ A where
  toFun := coactionFun ψ hψ
  map_one' := eq_of_ghostComponent_eq fun n ↦ by simp [ghostComponent_coactionFun]
  map_mul' a b := eq_of_ghostComponent_eq fun n ↦ by simp [ghostComponent_coactionFun]
  map_zero' := eq_of_ghostComponent_eq fun n ↦ by simp [ghostComponent_coactionFun]
  map_add' a b := eq_of_ghostComponent_eq fun n ↦ by simp [ghostComponent_coactionFun]

private theorem ghostComponent_coactionOfAdams (n : ℕ+) (a : A) :
    ghostComponent n (coactionOfAdams ψ hψ a) = ψ n a :=
  ghostComponent_coactionFun ψ hψ n a

/-- The `Λ`-structure on a torsion-free ring with prescribed Adams operations: an action of the
multiplicative monoid of positive integers by ring endomorphisms `ψ_n` such that `ψ_p` lifts the
`p`-th power map modulo `p` for every prime `p`. -/
def ofAdams : ArithmeticLambdaStructure A where
  coaction := coactionOfAdams ψ hψ
  coeff_one_coaction a := by
    rw [← ghostComponent_one, ghostComponent_coactionOfAdams, map_one, RingHom.one_def,
      RingHom.id_apply]
  map_coaction_coaction a := eq_of_ghostComponent_eq fun n ↦ eq_of_ghostComponent_eq fun m ↦ by
    simp [ghostComponent_coactionOfAdams]

@[simp]
theorem adams_ofAdams (n : ℕ+) : (ofAdams ψ hψ).adams n = ψ n :=
  RingHom.ext fun a ↦ ((ofAdams ψ hψ).ghostComponent_coaction n a).symm.trans
    (ghostComponent_coactionOfAdams ψ hψ n a)

end OfAdams

section OfFrobeniusLifts

variable (φ : Nat.Primes → A →+* A) (hcomm : ∀ p q, Commute (φ p) (φ q))
  (hφ : ∀ (p : Nat.Primes) (a : A), φ p a - a ^ (p : ℕ) ∈ Ideal.span {((p : ℕ) : A)})

/-- The `Λ`-structure on a torsion-free ring given by pairwise commuting ring endomorphisms `φ_p`
lifting the `p`-th power maps modulo `p`, one for each prime `p`. -/
def ofFrobeniusLifts : ArithmeticLambdaStructure A :=
  ofAdams (pnatPrimesLift φ hcomm) fun p hp a ↦ by
    have h : pnatPrimesLift φ hcomm p = φ ⟨p, hp⟩ :=
      pnatPrimesLift_apply_prime φ hcomm ⟨p, hp⟩
    rw [h]
    exact hφ ⟨p, hp⟩ a

@[simp]
theorem adams_ofFrobeniusLifts (p : Nat.Primes) :
    (ofFrobeniusLifts φ hcomm hφ).adams p = φ p := by
  simp [ofFrobeniusLifts]

include hcomm hφ in
/-- **`Λ`-structures on torsion-free rings.** Pairwise commuting lifts of the `p`-th power maps
modulo `p` on a torsion-free ring, one for each prime `p`, are the Adams operations of exactly one
`Λ`-structure. -/
theorem existsUnique_adams_eq :
    ∃! Λ : ArithmeticLambdaStructure A, ∀ p : Nat.Primes, Λ.adams p = φ p :=
  ⟨ofFrobeniusLifts φ hcomm hφ, adams_ofFrobeniusLifts φ hcomm hφ, fun _ hΛ ↦
    ext_of_adams fun p hp ↦
      (hΛ ⟨p, hp⟩).trans (adams_ofFrobeniusLifts φ hcomm hφ ⟨p, hp⟩).symm⟩

end OfFrobeniusLifts

/-! ### Examples -/

/-- The canonical `Λ`-structure on `ℤ`, whose Adams operations are all the identity. -/
def int : ArithmeticLambdaStructure ℤ :=
  ofAdams 1 fun p hp a ↦ Ideal.mem_span_singleton.2 <| by
    simpa using dvd_sub_comm.1 (Int.prime_dvd_pow_self_sub hp a)

@[simp]
theorem int_adams (n : ℕ+) : int.adams n = RingHom.id ℤ := by
  simp [int, RingHom.one_def]

/-- The canonical `Λ`-structure is the only one on `ℤ`. -/
instance : Unique (ArithmeticLambdaStructure ℤ) where
  default := int
  uniq _ := ext_of_adams fun _ _ ↦ Subsingleton.elim _ _

variable (σ : Type*)

/-- The toric `Λ`-structure on `ℤ[X_i : i ∈ σ]`: the Adams operation `ψ_n` raises every variable
to its `n`-th power. -/
def toric : ArithmeticLambdaStructure (MvPolynomial σ ℤ) :=
  ofAdams
    { toFun n := (MvPolynomial.expand n : MvPolynomial σ ℤ →ₐ[ℤ] MvPolynomial σ ℤ).toRingHom
      map_one' := by ext <;> simp
      map_mul' m n := by ext <;> simp [pow_mul] }
    fun p hp a ↦ have := Fact.mk hp
      Ideal.mem_span_singleton.2 (MvPolynomial.natCast_dvd_expand_sub_pow p a)

theorem toric_adams_apply (n : ℕ+) (f : MvPolynomial σ ℤ) :
    (toric σ).adams n f = MvPolynomial.expand n f := by
  simp [toric]

@[simp]
theorem toric_adams_X (n : ℕ+) (i : σ) :
    (toric σ).adams n (MvPolynomial.X i) = MvPolynomial.X i ^ (n : ℕ) := by
  simp [toric_adams_apply]

end ArithmeticLambdaStructure

end TauCeti
