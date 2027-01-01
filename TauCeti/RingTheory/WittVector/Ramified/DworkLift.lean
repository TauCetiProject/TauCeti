/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.Frobenius

/-!
# Ramified Witt vectors from a Frobenius lift

Let `O` be a local ring with finite residue field of cardinality `q` and regular uniformizer
`π`. If `A` is a `π`-torsion-free `O`-algebra with an algebra endomorphism `σ` lifting the
`q`-th power map modulo `π`, there is a canonical algebra map `A → W_π(A)` whose `n`-th ghost
component is `σ^[n]`. Its zeroth coordinate is the identity, so it is injective. The first
coordinate measures the difference between `σ a` and `a ^ q`.

The construction is natural for algebra maps intertwining the chosen Frobenius lifts. Applied
to the Witt Frobenius, this is the torsion-free construction underlying the coefficient
diagonal `W_π(A) → W_π(W_π(A))`. It uses Dwork's criterion, rather than an inverse of the ghost
map on an algebra with torsion; extension of the diagonal to such algebras requires universal
polynomials and specialization.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  author version of 16 April 2017, §1.2.1, Lemma 1.2.3 and the subsequent coefficient diagonal.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing

variable {O : Type*} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)] {π : O}
  [Fact (maximalIdeal O = Ideal.span {π})] [Fact (π ∈ nonZeroDivisors O)]
  {A : Type*} [CommRing A] [Algebra O A]

local notation "q" => Nat.card (ResidueField O)
local notation "W" => RamifiedWittVector π

/-- Dwork's criterion supplies the vector with ghosts `σ^[n](a)`: its successive Dwork
congruences are equalities. No torsion-freeness is needed for this existence step. -/
private theorem exists_ghost_eq_pow (σ : A →ₐ[O] A)
    (hσ : ∀ a, algebraMap O A π ∣ σ a - a ^ q) (a : A) :
    ∃ x : W A, ∀ n, ghostComponent n x = (σ ^ n) a := by
  obtain ⟨x, hx⟩ := (exists_ramifiedGhost_natCard_residueField_eq_iff
    (Fact.out : maximalIdeal O = Ideal.span {π}).le σ hσ (fun n ↦ (σ ^ n) a)).2
    (fun n ↦ by simp [pow_succ'])
  exact ⟨⟨x⟩, fun n ↦ by simpa only [ghostComponent_apply, coeff_mk] using hx n⟩

/-- A choice of the ghost preimage, before using torsion-freeness to prove the algebra laws. -/
private noncomputable def dworkFun (σ : A →ₐ[O] A)
    (hσ : ∀ a, algebraMap O A π ∣ σ a - a ^ q) (a : A) : W A :=
  (exists_ghost_eq_pow σ hσ a).choose

private theorem ghostComponent_dworkFun (σ : A →ₐ[O] A)
    (hσ : ∀ a, algebraMap O A π ∣ σ a - a ^ q) (a : A) (n : ℕ) :
    ghostComponent n (dworkFun σ hσ a) = (σ ^ n) a :=
  (exists_ghost_eq_pow σ hσ a).choose_spec n

/-- The canonical algebra map associated to a Frobenius lift on a `π`-torsion-free algebra.
Its ghost coordinates are the successive iterates of the given endomorphism. -/
noncomputable def dworkLift (hπ : algebraMap O A π ∈ nonZeroDivisors A)
    (σ : A →ₐ[O] A) (hσ : ∀ a, algebraMap O A π ∣ σ a - a ^ q) : A →ₐ[O] W A where
  toFun := dworkFun σ hσ
  map_zero' := ghostMap_injective hπ <| funext fun n ↦ by
    simp [ghostMap_apply, ghostComponent_dworkFun]
  map_one' := ghostMap_injective hπ <| funext fun n ↦ by
    simp [ghostMap_apply, ghostComponent_dworkFun]
  map_add' a b := ghostMap_injective hπ <| funext fun n ↦ by
    simp [ghostMap_apply, ghostComponent_dworkFun]
  map_mul' a b := ghostMap_injective hπ <| funext fun n ↦ by
    simp [ghostMap_apply, ghostComponent_dworkFun]
  commutes' a := ghostMap_injective hπ <| funext fun n ↦ by
    simp [ghostMap_apply, ghostComponent_dworkFun]

variable (hπ : algebraMap O A π ∈ nonZeroDivisors A) (σ : A →ₐ[O] A)
  (hσ : ∀ a, algebraMap O A π ∣ σ a - a ^ Nat.card (ResidueField O))

/-- The ghost coordinates of the canonical lift are the iterates of the Frobenius lift. -/
@[simp]
theorem ghostComponent_dworkLift (a : A) (n : ℕ) :
    ghostComponent n (dworkLift hπ σ hσ a) = (σ ^ n) a :=
  ghostComponent_dworkFun σ hσ a n

/-- The canonical lift is a section of the zeroth-coordinate map. -/
@[simp]
theorem coeff_zero_dworkLift (a : A) : (dworkLift hπ σ hσ a).coeff 0 = a := by
  simpa only [ghostComponent_zero, pow_zero, AlgHom.one_apply] using
    ghostComponent_dworkLift hπ σ hσ a 0

/-- The canonical lift is injective. -/
theorem dworkLift_injective : Function.Injective (dworkLift hπ σ hσ) := by
  intro a b hab
  simpa only [coeff_zero_dworkLift] using congrArg (fun x : W A ↦ x.coeff 0) hab

/-- The first coordinate is the divided difference between the Frobenius lift and the
`q`-th power map, expressed without division by `π`. -/
theorem mul_coeff_one_dworkLift (a : A) :
    algebraMap O A π * (dworkLift hπ σ hσ a).coeff 1 = σ a - a ^ q := by
  have h := ghostComponent_dworkLift hπ σ hσ a 1
  rw [ghostComponent_apply, ramifiedGhost_one, coeff_zero_dworkLift, pow_one] at h
  exact eq_sub_of_add_eq' h

/-- The Frobenius of `W_π(A)` restricts along the canonical lift to the chosen Frobenius lift. -/
@[simp]
theorem frobenius_dworkLift (a : A) :
    frobenius (dworkLift hπ σ hσ a) = dworkLift hπ σ hσ (σ a) :=
  ghostMap_injective hπ <| funext fun n ↦ by
    rw [ghostMap_apply, ghostMap_apply, ghostComponent_frobenius, ghostComponent_dworkLift,
      ghostComponent_dworkLift, pow_succ, AlgHom.mul_apply]

/-- The prescribed ghost coordinates uniquely determine the canonical lift. -/
theorem dworkLift_unique (f : A →ₐ[O] W A)
    (hf : ∀ a n, ghostComponent n (f a) = (σ ^ n) a) : f = dworkLift hπ σ hσ := by
  ext a : 1
  apply ghostMap_injective hπ
  funext n
  simp only [ghostMap_apply, hf, ghostComponent_dworkLift]

/-- Algebra maps intertwining Frobenius lifts commute with the canonical Witt lifts. -/
theorem map_dworkLift {B : Type*} [CommRing B] [Algebra O B]
    (hπB : algebraMap O B π ∈ nonZeroDivisors B) (τ : B →ₐ[O] B)
    (hτ : ∀ b, algebraMap O B π ∣ τ b - b ^ q) (f : A →ₐ[O] B)
    (hf : Function.Semiconj f σ τ) (a : A) :
    map f (dworkLift hπ σ hσ a) = dworkLift hπB τ hτ (f a) := by
  apply ghostMap_injective hπB
  funext n
  simpa only [ghostMap_apply, ghostComponent_map, ghostComponent_dworkLift, AlgHom.coe_pow]
    using hf.iterate_right n a

end TauCeti.RamifiedWittVector
