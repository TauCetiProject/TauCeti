/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.PNat.PrimesLift
public import TauCeti.RingTheory.DeltaRing.Basic
public import TauCeti.RingTheory.LambdaRing.Arithmetic.Basic

import Mathlib.FieldTheory.Finite.Basic

/-!
# `Λ`-structures on torsion-free rings

On a torsion-free commutative ring `A`, an arithmetic `Λ`-structure is the same as a family of
pairwise commuting ring endomorphisms `ψ_p`, one for each prime `p`, with `ψ_p(a) ≡ a ^ p` modulo
`p`. The coaction is recovered from the ghost components `ψ_n(a)` of `s(a)`: Dwork's congruences
for the sequence `n ↦ ψ_n(a)` hold because `ψ_n = ψ_p ∘ ψ_{n/p}`. Likewise, a ring homomorphism to
a torsion-free ring is a `Λ`-map as soon as it commutes with the Adams operations at the primes.

The unique `Λ`-structure on `ℤ`, whose Adams operations are all the identity, is constructed this
way.

## Main definitions

* `TauCeti.ArithmeticLambdaStructure.ofAdams`: the `Λ`-structure on a torsion-free ring with
  prescribed Adams operations.
* `TauCeti.ArithmeticLambdaStructure.ofFrobeniusLifts`: the `Λ`-structure on a torsion-free ring
  given by commuting lifts of the `p`-th power maps.
* `TauCeti.ArithmeticLambdaHom.ofMapAdams`: ring homomorphisms commuting with the Adams operations
  at the primes are `Λ`-maps, if the target is torsion-free.
* `TauCeti.ArithmeticLambdaStructure.int`: the `Λ`-structure on `ℤ`.

## Main results

* `TauCeti.ArithmeticLambdaStructure.ext_of_adams`: over a torsion-free ring, a `Λ`-structure is
  determined by its Adams operations at the primes.
* `TauCeti.ArithmeticLambdaStructure.isFrobeniusLift_adams`: the Adams operation `ψ_p` at a prime
  `p` is a Frobenius lift, over any ring.
* `TauCeti.ArithmeticLambdaHom.instUniqueInt`: `ℤ` is initial among rings with a `Λ`-structure.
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

/-- A ring homomorphism to a torsion-free ring that commutes with the Adams operations at the
primes is a `Λ`-map. -/
def ArithmeticLambdaHom.ofMapAdams [HasUniqueDiv B] {Λ : ArithmeticLambdaStructure A}
    {Λ' : ArithmeticLambdaStructure B} (f : A →+* B)
    (hf : ∀ p : ℕ+, p.Prime → ∀ a, f (Λ.adams p a) = Λ'.adams p (f a)) :
    ArithmeticLambdaHom Λ Λ' where
  __ := f
  map_coaction' a := eq_of_ghostComponent_eq fun n ↦ by
    simpa using ArithmeticLambdaStructure.map_adams_of_map_adams_prime hf n a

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

omit [HasUniqueDiv A] in
/-- For a prime `p`, the Adams operation `ψ_p` is a Frobenius lift. The ring may have torsion. -/
theorem isFrobeniusLift_adams (Λ : ArithmeticLambdaStructure A) {p : ℕ+} (hp : p.Prime) :
    DeltaRing.IsFrobeniusLift p (Λ.adams p) :=
  ⟨fun a ↦ Ideal.mem_span_singleton.1 (Λ.adams_sub_pow_mem_span hp a)⟩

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

/-! ### The integers -/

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

end ArithmeticLambdaStructure

/-- Every ring with a `Λ`-structure receives exactly one `Λ`-map from `ℤ`. -/
instance ArithmeticLambdaHom.instUniqueInt (Λ : ArithmeticLambdaStructure A) :
    Unique (ArithmeticLambdaHom ArithmeticLambdaStructure.int Λ) where
  default :=
    { Int.castRingHom A with
      map_coaction' := RingHom.congr_fun <| Subsingleton.elim
        ((map (Int.castRingHom A)).comp ArithmeticLambdaStructure.int.coaction)
        (Λ.coaction.comp (Int.castRingHom A)) }
  uniq f := ext <| RingHom.congr_fun <| Subsingleton.elim (f : ℤ →+* A) _

end TauCeti
