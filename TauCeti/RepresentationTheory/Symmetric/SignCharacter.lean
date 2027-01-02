/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.Algebra.MonoidAlgebra.CharacterTwist
public import TauCeti.GroupTheory.Perm.Coxeter
public import TauCeti.GroupTheory.Perm.SumCongr
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
import Mathlib.Algebra.CharP.Two

/-!
# The sign character of a symmetric group

Mathlib's `Equiv.Perm.sign` is valued in `ℤˣ`. Representation theory wants the *linear character*
it induces over a coefficient ring: the homomorphism `Equiv.Perm α →* kˣ` obtained by pushing the
sign forward along `ℤ → k`. That is `TauCeti.signLinearCharacter`, and it is the `sgn` of the
character tables and of the induction examples -- the one-dimensional representation it carries is
`FDRep.ofLinearCharacter (signLinearCharacter k α)`, and restricting it along a subgroup inclusion
is precomposition, so a subgroup meets it as `(signLinearCharacter k α).comp H.subtype`.

The facts needed to compute with it are recorded here: its value in `k` is the sign cast into `k`,
it sends a transposition to `-1`, and over a commutative ring it squares to the trivial character.
In characteristic two `-1 = 1`, so the character is trivial; every statement that needs it to be
nontrivial has to say so by excluding that characteristic.

Twisting the group algebra by the sign character gives the **sign automorphism**
`TauCeti.signTwist` of `R[Perm α]`, `σ ↦ sgn(σ) σ`, an involution.

## Main definitions

* `TauCeti.signLinearCharacter`: the sign of a permutation, as a linear character valued in `kˣ`.
* `TauCeti.signTwist R α`: the sign automorphism `ε` of `R[Perm α]`, the twist of the group
  algebra by the sign character.

## Main statements

* `TauCeti.coe_signLinearCharacter_apply`: its value in `k` is the sign of the permutation, cast.
* `TauCeti.signLinearCharacter_swap`: it sends a transposition to `-1`.
* `TauCeti.unitsMap_comp_signLinearCharacter`: mapping its values along a ring homomorphism gives
  the sign character over the target.
* `TauCeti.signLinearCharacter_mul_self`: its square is the trivial character.
* `TauCeti.signLinearCharacter_eq_one`: it is trivial in characteristic two.
* `TauCeti.signLinearCharacter_comp_permCongrHom`: it is invariant under relabelling.
* `TauCeti.signLinearCharacter_comp_finSumPermHom`: restricted along the block embedding
  `S_a × S_b → S_(a+b)`, it is the product of the signs of the two blocks.
* `TauCeti.lengthPowHom_neg_one_permCoxeterSystem_eq_signLinearCharacter`: the length-parity
  character `(-1) ^ ℓ(σ)` of `TauCeti.permCoxeterSystem n` in `kˣ` is
  `signLinearCharacter k (Fin n)`.
* `TauCeti.signLinearCharacter_comp_alternatingGroup_subtype`: it is trivial on the alternating
  group.
* `TauCeti.not_nonempty_equiv_trivial_sign`: when `2 ≠ 0` and `α` has two points, the sign line
  is not equivalent to the trivial line.
* `TauCeti.signTwist_signTwist`: the sign automorphism is an involution.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course* (1991), Lecture 4, §4.1.
-/

public section

namespace TauCeti

universe u v

/-- **The sign character of a symmetric group**: the linear character of `Equiv.Perm α` sending a
permutation to its sign, read in the units of `k` along the ring homomorphism `ℤ → k`. -/
def signLinearCharacter (k : Type u) [Ring k] (α : Type v) [DecidableEq α] [Fintype α] :
    Equiv.Perm α →* kˣ :=
  (Units.map (Int.castRingHom k).toMonoidHom).comp Equiv.Perm.sign

variable {k : Type u} [Ring k] {α : Type v} [DecidableEq α] [Fintype α]

/-- **The value of the sign character in `k` is the sign, cast into `k`.** This is the defining
equation: the definition itself is not exposed, and every computation with the character goes
through this lemma and `TauCeti.signLinearCharacter_swap`. -/
@[simp]
theorem coe_signLinearCharacter_apply (σ : Equiv.Perm α) :
    (signLinearCharacter k α σ : k) = ((Equiv.Perm.sign σ : ℤ) : k) :=
  -- `(rfl)`, not `rfl`: the body of `signLinearCharacter` is not `@[expose]`d, so this must not
  -- be inferred `@[defeq]`.
  (rfl)

/-- **The sign character sends a transposition to `-1`.** Over a ring of characteristic two this
value is `1`, which is why nontriviality of the character always carries a hypothesis on the
characteristic. -/
@[simp]
theorem signLinearCharacter_swap {i j : α} (h : i ≠ j) :
    signLinearCharacter k α (Equiv.swap i j) = -1 := by
  ext
  simp [h]

/-- **The sign character is compatible with ring homomorphisms**: mapping its values along
`f : k →+* l` gives the sign character over `l`. -/
@[simp]
theorem unitsMap_comp_signLinearCharacter {l : Type*} [Ring l] (f : k →+* l) :
    (Units.map (f : k →* l)).comp (signLinearCharacter k α) = signLinearCharacter l α := by
  ext σ
  simp

/-- **The sign character squares to the trivial character.** -/
@[simp]
theorem signLinearCharacter_mul_self {k : Type u} [CommRing k] :
    signLinearCharacter k α * signLinearCharacter k α = 1 := by
  ext
  simp [← Int.cast_mul]

/-- **The sign character is trivial in characteristic two**, where `-1 = 1`. -/
@[simp]
theorem signLinearCharacter_eq_one [CharP k 2] : signLinearCharacter k α = 1 := by
  ext σ
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, CharTwo.neg_eq]

/-- **The sign character is invariant under relabelling**: pulling it back along the identification
of the symmetric groups of two types gives the sign character of the first. -/
@[simp]
theorem signLinearCharacter_comp_permCongrHom {β : Type*} [DecidableEq β] [Fintype β]
    (e : α ≃ β) :
    (signLinearCharacter k β).comp (e.permCongrHom : Equiv.Perm α →* Equiv.Perm β) =
      signLinearCharacter k α := by
  ext σ
  simp [Equiv.Perm.sign_permCongr]

/-- **The sign of the block embedding is the product of the signs of the blocks**: restricted
along `Equiv.Perm.finSumPermHom a b`, the sign character of `S_(a+b)` is the external product
`sgn_a ⊠ sgn_b` of the sign characters of the two factors of `S_a × S_b`. -/
theorem signLinearCharacter_comp_finSumPermHom (k : Type*) [CommRing k] (a b : ℕ) :
    (signLinearCharacter k (Fin (a + b))).comp (Equiv.Perm.finSumPermHom a b) =
      (signLinearCharacter k (Fin a)).comp (MonoidHom.fst _ _) *
        (signLinearCharacter k (Fin b)).comp (MonoidHom.snd _ _) := by
  ext p
  simp [Equiv.Perm.sign_finSumPerm]

/-- **The length-parity character of `TauCeti.permCoxeterSystem n` in `kˣ` is the sign
character.** -/
@[simp]
theorem lengthPowHom_neg_one_permCoxeterSystem_eq_signLinearCharacter (n : ℕ)
    (h : (-1 : kˣ) ^ 2 = 1 := by simp) :
    (permCoxeterSystem n).lengthPowHom (-1 : kˣ) h = signLinearCharacter k (Fin n) := by
  ext σ
  simp [← lengthPowHom_neg_one_permCoxeterSystem n]

/-- **The sign character is trivial on the alternating group.** With
`FDRep.actionRes_obj_ofLinearCharacter`, the sign representation restricts to the trivial
one-dimensional representation `FDRep.ofLinearCharacter 1` of the alternating group. -/
@[simp]
theorem signLinearCharacter_comp_alternatingGroup_subtype :
    (signLinearCharacter k α).comp (alternatingGroup α).subtype = 1 :=
  MonoidHom.ext fun g => Units.ext <| by
    simp [coe_signLinearCharacter_apply, Equiv.Perm.mem_alternatingGroup.mp g.property]

/-- **The trivial and sign lines of a nontrivial symmetric group are not equivalent when
`2 ≠ 0`**: equivalent lines have equal characters, but the sign character is `-1 ≠ 1` on a
transposition. -/
theorem not_nonempty_equiv_trivial_sign (k : Type u) [CommRing k] [NeZero (2 : k)] (α : Type v)
    [DecidableEq α] [Fintype α] [Nontrivial α] :
    ¬ Nonempty ((Representation.trivial k (Equiv.Perm α) k).Equiv
      (Representation.ofLinearCharacter (signLinearCharacter k α))) := by
  rw [← Representation.ofLinearCharacter_one, Representation.nonempty_equiv_ofLinearCharacter_iff]
  intro h
  obtain ⟨i, j, hij⟩ := exists_pair_ne α
  have hswap := congrArg (fun χ : Equiv.Perm α →* kˣ => (χ (Equiv.swap i j) : k)) h
  simp only [one_apply, Units.val_one, signLinearCharacter_swap hij,
    Units.val_neg] at hswap
  have htwo : (2 : k) = 0 := by linear_combination hswap
  exact NeZero.ne (2 : k) htwo

/-! ## The sign automorphism -/

section SignTwist

variable (R : Type*) [CommRing R] (α : Type*) [DecidableEq α] [Fintype α]

/-- The **sign automorphism** `ε` of the group algebra `R[Perm α]`, which multiplies each
permutation `σ` by its sign: the twist of the group algebra by the sign character. -/
noncomputable def signTwist :
    MonoidAlgebra R (Equiv.Perm α) ≃ₐ[R] MonoidAlgebra R (Equiv.Perm α) :=
  MonoidAlgebra.charTwist (signLinearCharacter R α)

variable {R α}

/-- The sign automorphism multiplies `single σ r` by the sign of `σ`. -/
@[simp]
theorem signTwist_single (σ : Equiv.Perm α) (r : R) :
    signTwist R α (MonoidAlgebra.single σ r) =
      MonoidAlgebra.single σ (((Equiv.Perm.sign σ : ℤ) : R) * r) := by
  rw [signTwist, MonoidAlgebra.charTwist_single, coe_signLinearCharacter_apply]

/-- The coefficients of `ε(x)` are those of `x` multiplied by the sign. -/
@[simp]
theorem coeff_signTwist (x : MonoidAlgebra R (Equiv.Perm α)) (σ : Equiv.Perm α) :
    (signTwist R α x).coeff σ = ((Equiv.Perm.sign σ : ℤ) : R) * x.coeff σ := by
  rw [signTwist, MonoidAlgebra.coeff_charTwist, coe_signLinearCharacter_apply]

/-- The sign automorphism is an involution. -/
@[simp]
theorem signTwist_signTwist (x : MonoidAlgebra R (Equiv.Perm α)) :
    signTwist R α (signTwist R α x) = x :=
  MonoidAlgebra.charTwist_involutive signLinearCharacter_mul_self x

/-- The sign automorphism is its own inverse. -/
@[simp]
theorem signTwist_symm : (signTwist R α).symm = signTwist R α :=
  AlgEquiv.ext fun x ↦ (AlgEquiv.symm_apply_eq _).mpr (signTwist_signTwist x).symm

end SignTwist

end TauCeti
