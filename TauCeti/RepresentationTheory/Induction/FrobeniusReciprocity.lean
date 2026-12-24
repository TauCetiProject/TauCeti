/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Index.Basic
public import TauCeti.RepresentationTheory.CharacterTable.Pairing
public import TauCeti.RepresentationTheory.Induction.ClassFunction
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
public import TauCeti.RepresentationTheory.Induction.Restriction
public import Mathlib.RepresentationTheory.Character
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Character.Basic
import TauCeti.RepresentationTheory.Induction.Character

/-!
# Frobenius reciprocity as a character identity

For a finite-index subgroup `S` of a group `G`, the finite-dimensional induction adjunctions
identify the corresponding intertwining spaces. This file reads the dimension identities from
`Induction.FiniteDimensional.Adjunction` as identities of character scalar products:

`⟨Ind χ, ψ⟩_G = ⟨χ, Res ψ⟩_S`,

together with the identity in the other direction `⟨Res ψ, χ⟩_S = ⟨ψ, Ind χ⟩_G`.

The same identity holds for arbitrary class functions, with `Subgroup.indClassFun` in place of the
induced character and `TauCeti.ClassFunction.comap` in place of restriction.  That version is
proved here too, but by a double count over `G × G` rather than by the adjunction: no
representation is involved, so it also covers class functions that are not characters.

## Main statements

* `TauCeti.frobenius_reciprocity` and `TauCeti.frobenius_reciprocity_resFDRep`: the character form
  in both directions, with all scalar products written out as explicit normalized sums.
* `TauCeti.characterPairing_indFDRep`, `TauCeti.characterPairing_resFDRep`: the same two identities
  phrased against `TauCeti.ClassFunction.characterPairing`.
* `TauCeti.card_inv_mul_sum_character_indFDRep`: reciprocity against the trivial representation,
  which says that induction does not change the (normalized) average of a character.
* `FDRep.finrank_invariants_indFDRep`: induction does not change the dimension of invariants.
* `TauCeti.frobenius_reciprocity_classFunction` and `TauCeti.characterPairing_ind`: the class
  function form, `⟨Ind f, h⟩_G = ⟨f, Res h⟩_S`, for arbitrary class functions `f` on `S` and `h`
  on `G`.  `TauCeti.frobenius_reciprocity` is its special case for two characters and follows
  directly from the representation-theoretic reciprocity isomorphism.
* `Representation.sum_indClassFun_character_inv_smul_eq_zero_iff`: over a field of characteristic
  zero, the character sum `∑ g, (Ind χ)(g⁻¹) • ρ g` of an induced character vanishes in a
  finite-dimensional `ρ` exactly when `∑ s, χ(s⁻¹) • ρ s` vanishes on `S`.
* `FDRep.sum_indClassFun_character_inv_smul_apply_eq_zero_iff`: the same on the orbit of a vector
  `v` under linear maps `A g` with `A g (A x v) = A (g * x) v`: the character sum of `Ind χ` kills
  `v` exactly when the character sum of `χ` kills every `A y v`. The orbit is a quotient of the
  regular representation, so no finiteness of the ambient space is needed; this is the form used
  for functions on an adelic group, adapted from `New.sum_evalGL_prod_eq_zero_iff` in
  `src/Lib/LocalGL/Shintani/LiftingGreenCharacters.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).

## Implementation notes

The character identities assume only a coefficient field and the invertibility of `Nat.card G`;
no algebraic closure is needed, because each side is computed by
`TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank` rather than by orthogonality of
irreducible characters.  Invertibility of `Nat.card S` is not a separate hypothesis: it follows
from `Subgroup.card_mul_index`, via `TauCeti.isUnit_natCard_subgroup`.
The class-function identities need only a semifield of coefficients and the same invertibility
hypothesis.

That pairing-to-dimension lemma computes `⟨χ_V, χ_W⟩` as `finrank k (W ⟶ V)`, exchanging the two
arguments.  So the identity stated in the order `⟨Ind χ, ψ⟩ = ⟨χ, Res ψ⟩` is read off the *second*
reciprocity, `FDRep.finrank_hom_resFDRep`. The identity in the order
`⟨Res ψ, χ⟩ = ⟨ψ, Ind χ⟩` is then
just that one with both sides flipped, by `TauCeti.ClassFunction.characterPairing_symm`, so it is
derived rather than proved again from `FDRep.finrank_hom_indFDRep`. Neither direction needs a
reindexing of the sums.

The dimension identities use the two adjunctions on finite-dimensional representations. These
adjunctions lift the carriers to a universe containing both the field and the group, so the field
and group may lie in separate universes.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Chapter 7.2.
* I. M. Isaacs, *Character Theory of Finite Groups*, Lemma 5.2.
-/

public section

open CategoryTheory

universe u v

namespace FDRep

open TauCeti

section HomSpaces

variable {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G}

/-- **Induction preserves the dimension of invariants.** The invariant subspace of
`Ind_S^G A` has the same dimension as the invariant subspace of `A`. -/
theorem finrank_invariants_indFDRep [S.FiniteIndex] (A : FDRep k S) :
    Module.finrank k (Representation.invariants (indFDRep A).ρ) =
      Module.finrank k (Representation.invariants A.ρ) := by
  -- Intertwiners in `FDRep` out of the trivial line are the invariant vectors.
  have h {H : Type v} [Group H] (B : FDRep k H) :
      Module.finrank k (FDRep.of (Representation.trivial k H k) ⟶ B) =
        Module.finrank k (Representation.invariants B.ρ) :=
    ((FDRep.forget₂HomLinearEquiv _ B).symm.trans
      (Rep.trivialHomEquivInvariants ((forget₂ (FDRep k H) (Rep k H)).obj B))).finrank_eq
  rw [← h, ← h]
  exact (finrank_hom_resFDRep A (FDRep.of (Representation.trivial k G k))).symm

end HomSpaces

end FDRep

namespace TauCeti

section Characters

variable {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G}

open scoped Classical in
/-- **Frobenius reciprocity as a character identity.**  The scalar product over `G` of an induced
character with a character of `G` equals the scalar product over `S` of the original character with
the restricted character.

Both sides are written as explicit normalized sums, so the statement does not depend on the name of
any particular pairing; `TauCeti.characterPairing_indFDRep` is the same identity phrased against
`TauCeti.ClassFunction.characterPairing`.  The hypothesis `hG` is what makes the normalizing factors
meaningful; it also supplies the invertibility of `Nat.card S`. -/
theorem frobenius_reciprocity [Fintype G] (hG : IsUnit (Nat.card G : k))
    (A : FDRep k S) (B : FDRep k G) :
    (Nat.card G : k)⁻¹ * ∑ g : G, (indFDRep A).character g * B.character g⁻¹ =
      (Nat.card S : k)⁻¹ * ∑ s : S, A.character s * B.character ((s : G)⁻¹) := by
  let : Invertible (Nat.card G : k) := hG.invertible
  let : Invertible (Nat.card S : k) := (isUnit_natCard_subgroup S hG).invertible
  calc (Nat.card G : k)⁻¹ * ∑ g : G, (indFDRep A).character g * B.character g⁻¹
      = ClassFunction.characterPairing (ClassFunction.ofFDRep (indFDRep A))
          (ClassFunction.ofFDRep B) := (ClassFunction.characterPairing_ofFDRep _ _).symm
    _ = (Module.finrank k (B ⟶ indFDRep A) : k) :=
        ClassFunction.characterPairing_ofFDRep_eq_finrank _ _
    _ = (Module.finrank k (Subgroup.resFDRep S B ⟶ A) : k) := by rw [FDRep.finrank_hom_resFDRep]
    _ = ClassFunction.characterPairing (ClassFunction.ofFDRep A)
          (ClassFunction.ofFDRep (Subgroup.resFDRep S B)) :=
        (ClassFunction.characterPairing_ofFDRep_eq_finrank _ _).symm
    _ = (Nat.card S : k)⁻¹ * ∑ s : S, A.character s * (Subgroup.resFDRep S B).character s⁻¹ :=
        ClassFunction.characterPairing_ofFDRep _ _
    _ = (Nat.card S : k)⁻¹ * ∑ s : S, A.character s * B.character ((s : G)⁻¹) := by simp

open scoped Classical in
/-- Frobenius reciprocity, phrased against the normalized pairing of class functions used by the
character-theory development. -/
theorem characterPairing_indFDRep [Fintype G] (hG : IsUnit (Nat.card G : k))
    (A : FDRep k S) (B : FDRep k G) :
    ClassFunction.characterPairing (ClassFunction.ofFDRep (indFDRep A))
        (ClassFunction.ofFDRep B) =
      ClassFunction.characterPairing (ClassFunction.ofFDRep A)
        (ClassFunction.ofFDRep (Subgroup.resFDRep S B)) := by
  rw [ClassFunction.characterPairing_apply, ClassFunction.characterPairing_apply]
  simpa using frobenius_reciprocity hG A B

open scoped Classical in
/-- The reciprocity in the other direction, phrased against
`TauCeti.ClassFunction.characterPairing`.  The pairing is symmetric, so this is
`characterPairing_indFDRep` with both sides flipped. -/
theorem characterPairing_resFDRep [Fintype G] (hG : IsUnit (Nat.card G : k))
    (A : FDRep k S) (B : FDRep k G) :
    ClassFunction.characterPairing (ClassFunction.ofFDRep (Subgroup.resFDRep S B))
        (ClassFunction.ofFDRep A) =
      ClassFunction.characterPairing (ClassFunction.ofFDRep B)
        (ClassFunction.ofFDRep (indFDRep A)) := by
  rw [ClassFunction.characterPairing_symm (ClassFunction.ofFDRep (Subgroup.resFDRep S B)),
    ClassFunction.characterPairing_symm (ClassFunction.ofFDRep B)]
  exact (characterPairing_indFDRep hG A B).symm

open scoped Classical in
/-- **Frobenius reciprocity in the other direction**: the scalar product over `S` of a restricted
character with a character of `S` equals the scalar product over `G` of the original character with
the induced character.  This is `characterPairing_resFDRep` with the pairing unfolded. -/
theorem frobenius_reciprocity_resFDRep [Fintype G] (hG : IsUnit (Nat.card G : k))
    (A : FDRep k S) (B : FDRep k G) :
    (Nat.card S : k)⁻¹ * ∑ s : S, B.character (s : G) * A.character s⁻¹ =
      (Nat.card G : k)⁻¹ * ∑ g : G, B.character g * (indFDRep A).character g⁻¹ := by
  have h := characterPairing_resFDRep hG A B
  rw [ClassFunction.characterPairing_apply, ClassFunction.characterPairing_apply] at h
  simpa using h

open scoped Classical in
/-- Reciprocity against the trivial representation: the normalized average of an induced character
over `G` is the normalized average of the original character over `S`.  Equivalently, by
`FDRep.average_char_eq_finrank_invariants`, inducing does not change the dimension of the space of
invariants. -/
theorem card_inv_mul_sum_character_indFDRep [Fintype G]
    (hG : IsUnit (Nat.card G : k)) (A : FDRep k S) :
    (Nat.card G : k)⁻¹ * ∑ g : G, (indFDRep A).character g =
      (Nat.card S : k)⁻¹ * ∑ s : S, A.character s := by
  simpa [FDRep.character_of_trivial] using
    frobenius_reciprocity hG A (FDRep.of (Representation.trivial k G k))

end Characters

section ClassFunctions

variable {k : Type u} {G : Type v} [Group G] {S : Subgroup G}

/-! Both steps of the double count are cleared-denominator identities, so they need only a
semiring. The underlying group-sum formula `Subgroup.natCard_nsmul_indClassFun` needs only additive
coefficients. Only the normalized statements below divide and need a semifield. -/

section Semiring

variable [Semiring k]

open scoped Classical in
/-- **The inner sum of the double count.** For a fixed conjugating element `x`, pairing the
conjugation summand `Function.indTerm` against a class function of `G` over all of `G` already gives
the pairing over the subgroup, with no dependence on `x` left.

Reindexing by `y ↦ x y x⁻¹` turns the summand into the plain membership case split, and the sum
then collapses onto `S` because the case split vanishes off it. Only `h` need be a class function;
`f` is arbitrary. -/
private theorem sum_indTerm_mul_eq_sum_subtype [Fintype G] (f : S → k) {h : G → k}
    (hh : h ∈ ClassFunction k G) (x : G) :
    (∑ g : G, Function.indTerm f g x * h g⁻¹) = ∑ s : S, f s * h ((s : G)⁻¹) := by
  have hinv (y : G) : (x * y * x⁻¹)⁻¹ = x * y⁻¹ * x⁻¹ := by group
  calc (∑ g : G, Function.indTerm f g x * h g⁻¹)
      = ∑ y : G, Function.indTerm f (x * y * x⁻¹) x * h (x * y * x⁻¹)⁻¹ := by
        refine (Fintype.sum_equiv ((Equiv.mulRight x⁻¹).trans (Equiv.mulLeft x)) _ _ ?_).symm
        intro y
        simp [mul_assoc]
    _ = ∑ y : G, (if hy : y ∈ S then f ⟨y, hy⟩ else 0) * h y⁻¹ := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Function.indTerm_conj, inv_mul_cancel, Function.indTerm_one]
        congr 1
        rw [hinv y]
        exact ClassFunction.mem_iff.mp hh y⁻¹ x
    _ = ∑ s : S, f s * h ((s : G)⁻¹) := by
        exact Finset.sum_congr_set (S : Set G) _ _
          (fun y hy => by
            simp only [SetLike.mem_coe] at hy
            rw [dite_eq_left hy])
          (fun y hy => by
            simp only [SetLike.mem_coe] at hy
            rw [dite_eq_right hy, zero_mul])

open scoped Classical in
/-- **The double count, in cleared-denominator form.** Summing the induced class function against a
class function of `G` over the group, then unfolding the induction into a sum over conjugating
elements and exchanging the two sums, replaces the outer sum by `|G|` copies of the pairing over
`S`. -/
private theorem natCard_mul_sum_indClassFun_mul [Fintype G] {f : S → k}
    (hf : f ∈ ClassFunction k S) {h : G → k} (hh : h ∈ ClassFunction k G) :
    (Nat.card S : k) * ∑ g : G, Subgroup.indClassFun S f g * h g⁻¹
      = (Nat.card G : k) * ∑ s : S, f s * h ((s : G)⁻¹) :=
  calc (Nat.card S : k) * ∑ g : G, Subgroup.indClassFun S f g * h g⁻¹
      = ∑ g : G, ((Nat.card S : k) * Subgroup.indClassFun S f g) * h g⁻¹ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun g _ => (mul_assoc _ _ _).symm
    _ = ∑ g : G, (∑ x : G, Function.indTerm f g x) * h g⁻¹ := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← nsmul_eq_mul, Subgroup.natCard_nsmul_indClassFun S (ClassFunction.mem_iff.mp hf) g]
        simp only [Function.indTerm_apply]
    _ = ∑ x : G, ∑ g : G, Function.indTerm f g x * h g⁻¹ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun g _ => by rw [Finset.sum_mul]
    _ = ∑ _x : G, ∑ s : S, f s * h ((s : G)⁻¹) :=
        Finset.sum_congr rfl fun x _ => sum_indTerm_mul_eq_sum_subtype f hh x
    _ = (Nat.card G : k) * ∑ s : S, f s * h ((s : G)⁻¹) := by
        simp [Nat.card_eq_fintype_card]

end Semiring

variable [Semifield k]

open scoped Classical in
/-- **Frobenius reciprocity for class functions.**  The normalized pairing over `G` of an induced
class function with a class function of `G` is the normalized pairing over `S` of the original
class function with the restricted one.

Both sides are written as explicit normalized sums, so the statement does not depend on the name of
any particular pairing; `TauCeti.characterPairing_ind` is the same identity phrased against
`TauCeti.ClassFunction.characterPairing`.  Specialized to two characters this is
`TauCeti.frobenius_reciprocity`, but no representation is involved here: the identity is a
double count over `G × G` and holds for arbitrary class functions. -/
theorem frobenius_reciprocity_classFunction [Fintype G] (hG : IsUnit (Nat.card G : k))
    (f : ClassFunction k S) (h : ClassFunction k G) :
    (Nat.card G : k)⁻¹ * ∑ g : G, Subgroup.indClassFun S f.val g * h.val g⁻¹ =
      (Nat.card S : k)⁻¹ * ∑ s : S, f.val s * h.val ((s : G)⁻¹) := by
  have hS : IsUnit (Nat.card S : k) := isUnit_natCard_subgroup S hG
  set X : k := ∑ s : S, f.val s * h.val ((s : G)⁻¹) with hX
  refine mul_left_cancel₀ hS.ne_zero ?_
  calc (Nat.card S : k) * ((Nat.card G : k)⁻¹ * ∑ g : G, Subgroup.indClassFun S f.val g * h.val g⁻¹)
      = (Nat.card G : k)⁻¹ * ((Nat.card S : k) * ∑ g : G, Subgroup.indClassFun S f.val g * h.val
          g⁻¹)
        := by
        ring
    _ = (Nat.card G : k)⁻¹ * ((Nat.card G : k) * X) := by
        rw [hX, natCard_mul_sum_indClassFun_mul f.property h.property]
    _ = X := by rw [← mul_assoc, inv_mul_cancel₀ hG.ne_zero, one_mul]
    _ = (Nat.card S : k) * ((Nat.card S : k)⁻¹ * X) := by
        rw [← mul_assoc, mul_inv_cancel₀ hS.ne_zero, one_mul]

open scoped Classical in
/-- Frobenius reciprocity for class functions, phrased against the normalized pairing
`TauCeti.ClassFunction.characterPairing`. -/
theorem characterPairing_ind [Fintype G] (hG : IsUnit (Nat.card G : k))
    (f : ClassFunction k S) (h : ClassFunction k G) :
    ClassFunction.characterPairing (Subgroup.indClassFunction S f) h =
      ClassFunction.characterPairing f (ClassFunction.comap S.subtype h) := by
  rw [ClassFunction.characterPairing_apply, ClassFunction.characterPairing_apply]
  simpa only [Subgroup.indClassFunction_apply, ClassFunction.comap_apply, Subgroup.coe_subtype,
    Subgroup.coe_inv] using frobenius_reciprocity_classFunction hG f h

end ClassFunctions

section CharacterSums

open Representation

variable {k : Type*} {V : Type*} {G : Type v} [Field k] [CharZero k] [Group G] [Fintype G]
  [AddCommGroup V] [Module k V]

/-- **Frobenius reciprocity for character sums.** Over a field of characteristic zero, let `ρ` be a
finite-dimensional representation of a finite group `G`. For a subgroup `S` and a
finite-dimensional representation `τ` of `S`, the character sum of the induced character acting in
`ρ` vanishes exactly when the character sum of `τ` acting in the restriction of `ρ` to `S` does. -/
theorem _root_.Representation.sum_indClassFun_character_inv_smul_eq_zero_iff
    [FiniteDimensional k V] (ρ : Representation k G V) {S : Subgroup G} [DecidablePred (· ∈ S)]
    (τ : FDRep k S) :
    ∑ g, Subgroup.indClassFun S τ.character g⁻¹ • ρ g = 0 ↔
      ∑ s : S, τ.character s⁻¹ • ρ s = 0 := by
  have hG : IsUnit (Nat.card G : k) := (Nat.cast_ne_zero.mpr Nat.card_pos.ne').isUnit
  have hS : (Nat.card S : k) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hres := sum_character_inv_smul_eq_zero_iff (ρ.comp S.subtype) τ.ρ
  simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype] at hres
  rw [Subgroup.indClassFun_ofFDRep_character]
  refine (sum_character_inv_smul_eq_zero_iff ρ (indFDRep τ).ρ).trans (Iff.trans ?_ hres.symm)
  -- Both sides are the two sides of Frobenius reciprocity, with `g` replaced by `g⁻¹`. It is
  -- applied to class functions, as `FDRep.of ρ` would need `V` in the universe of `k`.
  have hfr : (Nat.card G : k)⁻¹ * ∑ g, character (indFDRep τ).ρ g⁻¹ * ρ.character g =
      (Nat.card S : k)⁻¹ * ∑ s : S, character τ.ρ s⁻¹ * character (ρ.comp S.subtype) s := by
    have h := frobenius_reciprocity_classFunction hG (ClassFunction.ofCharacter τ.ρ)
      (ClassFunction.ofCharacter ρ)
    rw [show ((ClassFunction.ofCharacter τ.ρ : ClassFunction k S) : S → k) = τ.character from
      funext fun s ↦ (ClassFunction.ofCharacter_apply τ.ρ s).trans (FDRep.character_ρ τ s)] at h
    simp only [ClassFunction.ofCharacter_apply] at h
    convert h using 2
    · exact Fintype.sum_equiv (Equiv.inv G) _ _ fun g ↦ by
        simp [← Subgroup.indClassFun_ofFDRep_character]
    -- The sum over `S` in `h` is for the classical `Fintype` instance.
    · refine (Fintype.sum_equiv (Equiv.inv S) _
        (fun s ↦ τ.character s * ρ.character ((s : G)⁻¹)) fun s ↦ by simp).trans ?_
      congr!
  constructor <;> intro h
  · rw [h, mul_zero, eq_comm] at hfr
    exact (mul_eq_zero.mp hfr).resolve_left (inv_ne_zero hS)
  · rw [h, mul_zero] at hfr
    exact (mul_eq_zero.mp hfr).resolve_left (inv_ne_zero hG.ne_zero)


/-- **Frobenius reciprocity for character sums on an orbit.** Over a field of characteristic zero,
let `G` be a finite group and `A g` linear maps that act on the orbit of `v` like a representation:
`A g (A x v) = A (g * x) v`. For a subgroup `S` and a finite-dimensional representation `τ` of `S`,
the character sum of the induced character kills `v` exactly when the character sum of `τ` kills
every translate `A y v`. The space `V` need not be finite-dimensional. -/
theorem _root_.FDRep.sum_indClassFun_character_inv_smul_apply_eq_zero_iff {S : Subgroup G}
    [DecidablePred (· ∈ S)] (τ : FDRep k S)
    (A : G → Module.End k V) {v : V} (hA : ∀ g x, A g (A x v) = A (g * x) v) :
    ∑ g, Subgroup.indClassFun S τ.character g⁻¹ • A g v = 0 ↔
      ∀ y, ∑ s : S, τ.character s⁻¹ • A (s * y) v = 0 := by
  -- The orbit of `v` is a quotient `Q` of the regular representation, through `L`.
  let L : MonoidAlgebra k G →ₗ[k] V := Finsupp.linearCombination k (fun g ↦ A g v) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
  have hLs (x : G) (c : k) : L (MonoidAlgebra.single x c) = c • A x v := by
    simp [L, Finsupp.linearCombination_single]
  have hL (g : G) (a : MonoidAlgebra k G) : L (leftRegular k G g a) = A g (L a) := by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single x c => simp [hLs, ofMulAction_single, hA]
  have h_ker (g : G) : LinearMap.ker L ≤ (LinearMap.ker L).comap (leftRegular k G g) :=
    fun a ha ↦ by simp_all [LinearMap.mem_ker]
  let ρQ := (leftRegular k G).quotient (LinearMap.ker L) h_ker
  let Lb := (LinearMap.ker L).liftQ L le_rfl
  have hLb : Function.Injective Lb :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  let e (y : G) : MonoidAlgebra k G ⧸ LinearMap.ker L :=
    Submodule.Quotient.mk (MonoidAlgebra.single y 1)
  have hsum {H : Type v} [Fintype H] (f : H → G) (c : H → k) (y : G) :
      Lb ((∑ h, c h • ρQ (f h)) (e y)) = ∑ h, c h • A (f h * y) v := by
    simp [ρQ, Lb, e, hLs, LinearMap.sum_apply, ofMulAction_single]
  -- A map out of `Q` vanishes once it vanishes at the classes of the points.
  have hext (T : Module.End k (MonoidAlgebra k G ⧸ LinearMap.ker L)) (hT : ∀ y, T (e y) = 0) :
      T = 0 := by
    refine Submodule.linearMap_qext _ (MonoidAlgebra.lhom_ext' fun y ↦ LinearMap.ext_ring ?_)
    simpa [e] using hT y
  have hzero {H : Type v} [Fintype H] (f : H → G) (c : H → k) :
      ∑ h, c h • ρQ (f h) = 0 ↔ ∀ y, ∑ h, c h • A (f h * y) v = 0 := by
    refine ⟨fun h y ↦ by rw [← hsum, h]; simp, fun h ↦ hext _ fun y ↦ hLb ?_⟩
    rw [hsum, h, map_zero]
  have hB := Representation.sum_indClassFun_character_inv_smul_eq_zero_iff ρQ τ
  rw [hzero (H := G) (fun g ↦ g), hzero (H := S) Subtype.val] at hB
  rw [← hB]
  refine ⟨fun h y ↦ ?_, fun h ↦ by simpa using h 1⟩
  -- The induced character is a class function, so the case `y = 1` gives every `y`.
  have hcl (g : G) : Subgroup.indClassFun S τ.character (y * g * y⁻¹)⁻¹ =
      Subgroup.indClassFun S τ.character g⁻¹ := by
    rw [show (y * g * y⁻¹)⁻¹ = y * g⁻¹ * y⁻¹ by group]
    exact Subgroup.indClassFun_conj S (fun a b ↦ τ.char_conj a b) _ _
  calc ∑ g, Subgroup.indClassFun S τ.character g⁻¹ • A (g * y) v
      = ∑ g, Subgroup.indClassFun S τ.character (y * g * y⁻¹)⁻¹ • A (y * g * y⁻¹ * y) v :=
        (Fintype.sum_equiv (MulAut.conj y).toEquiv _ _ fun g ↦ by simp).symm
    _ = ∑ g, Subgroup.indClassFun S τ.character g⁻¹ • A y (A g v) :=
        Finset.sum_congr rfl fun g _ ↦ by rw [hcl, show y * g * y⁻¹ * y = y * g by group, hA]
    _ = A y (∑ g, Subgroup.indClassFun S τ.character g⁻¹ • A g v) := by simp [map_sum]
    _ = 0 := by rw [h, map_zero]

end CharacterSums

end TauCeti
