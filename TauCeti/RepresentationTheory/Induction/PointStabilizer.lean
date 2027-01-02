/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.PointStabilizer
public import TauCeti.GroupTheory.GroupAction.Transitive
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Induction.DoubleCosetPairing
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
public import TauCeti.RepresentationTheory.Rep.OfMulAction
public import TauCeti.RepresentationTheory.Symmetric.Standard
import TauCeti.RepresentationTheory.Induction.CharTwist

/-!
# Inducing the trivial representation and restricted linear characters from a point stabilizer

Let `α` be a finite set and let `x₀ : α`.  The symmetric group `Equiv.Perm α` acts transitively on
`α`, so the coset space of the stabilizer of `x₀` is `α` itself, and inducing the trivial
representation of that stabilizer produces the permutation representation of `Equiv.Perm α` on
`α`. Over any commutative ring `k`, its character counts fixed points and is `1` plus the
standard character. The invariant line complements the standard representation exactly when
`|α|` is a unit in `k`, by `TauCeti.isCompl_invariantLine_augmentationSubrepresentation_iff`.

Over a field, inducing the restriction of a linear character `ε` of `Equiv.Perm α` instead
gives the twist of the same permutation representation by `ε`. This is the projection formula
for a line, with no restriction on the characteristic.

For `|α| ≥ 2` the stabilizer has two double cosets: a permutation either fixes `x₀` or does not,
and each possibility is a single double coset by `TauCeti.card_doubleCosetQuotient_stabilizer`.
The count holds for any doubly transitive action on at least two points. For a finite group
`G` whose order is invertible in the field `k`, it gives `⟨Ind 1, Ind 1⟩ = 2` in `k`.

## Main definitions

* `TauCeti.indTrivialStabilizerEquiv`: inducing the trivial representation of the stabilizer of
  `x₀` gives the permutation representation on `α`, as an equivalence of representations, read on
  generators by `TauCeti.indTrivialStabilizerEquiv_apply_mk`.
* `TauCeti.indFDRepLinearCharacterStabilizerEquiv`: the twisted point model for a restricted
  linear character, computed by `TauCeti.indFDRepLinearCharacterStabilizerEquiv_apply_mk`.

## Main statements

* `TauCeti.char_ind_trivial_stabilizer`: the character of the induced trivial representation at `σ`
  is the number of points fixed by `σ`, cast into `k`. Over a field,
  `TauCeti.finrank_ind_trivial_stabilizer` gives its dimension `|α|`.
* `TauCeti.char_ind_trivial_stabilizer_eq_one_add_char_standardRepresentation`: the induced
  character is the trivial character plus the standard character over any commutative ring.
* `TauCeti.characterPairing_ind_trivial_stabilizer`: for a finite group acting doubly transitively
  on at least two points, the self-pairing is `2` when the group order is invertible in `k`.
* `TauCeti.card_doubleCosetQuotient_stabilizer_fin_four`,
  `TauCeti.finrank_ind_trivial_stabilizer_fin_four`,
  `TauCeti.finrank_augmentationSubrepresentation_fin_four` and
  `TauCeti.isIrreducible_standardRepresentation_fin_four`: the `S₄` instance -- two double cosets,
  a `4`-dimensional induced representation, and a `3`-dimensional standard representation, which
  is an irreducible complement to the trivial line over a field in which `4 ≠ 0`.

## Implementation notes

The two double cosets of the point stabilizer are counted in
`TauCeti.GroupTheory.DoubleCoset.PointStabilizer`, which is pure group theory, and the
identification of the coset space with `α` is `TauCeti.quotientStabilizerEquiv`, in
`TauCeti.GroupTheory.GroupAction.Transitive`.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, §2.3 and §7.3.
-/

public section

open MulAction

namespace TauCeti

open ClassFunction

universe u v

/-! ### The induced representation is the permutation representation on the points -/

section Equivalence

variable (k : Type u) [CommRing k] {α : Type v} (x₀ : α)

/-- **Inducing the trivial representation of a point stabilizer.**  Because `Equiv.Perm α` acts
transitively on `α`, inducing the trivial representation of the stabilizer of `x₀` gives the
permutation representation of `Equiv.Perm α` on `α` itself. -/
noncomputable def indTrivialStabilizerEquiv :
    ((Representation.trivial k (stabilizer (Equiv.Perm α) x₀) k).ind
        (stabilizer (Equiv.Perm α) x₀).subtype).Equiv
      (Representation.ofMulAction k (Equiv.Perm α) α) :=
  (indTrivialEquiv k (stabilizer (Equiv.Perm α) x₀)).trans
    (ofMulActionEquivCongr k (quotientStabilizerEquiv (Equiv.Perm α) x₀)
      (quotientStabilizerEquiv_smul (Equiv.Perm α) x₀))

-- Pre-order simplification evaluates the map before `simp` unfolds `Representation.IndV.mk`.
/-- The generator computation rule for `TauCeti.indTrivialStabilizerEquiv`: the generator carried
by `σ` goes to the basis vector of the point `σ⁻¹ x₀`. -/
@[simp↓]
theorem indTrivialStabilizerEquiv_apply_mk (σ : Equiv.Perm α) (a : k) :
    indTrivialStabilizerEquiv k x₀
        (Representation.IndV.mk (stabilizer (Equiv.Perm α) x₀).subtype
          (Representation.trivial k (stabilizer (Equiv.Perm α) x₀) k) σ a) =
      MonoidAlgebra.single (σ⁻¹ x₀) a := by
  rw [indTrivialStabilizerEquiv, Representation.Equiv.trans_apply, indTrivialEquiv_apply_mk,
    ofMulActionEquivCongr_apply_single, quotientStabilizerEquiv_mk, Equiv.Perm.smul_def]

/-- **The permutation character.**  The character at `σ` of the trivial representation of the
stabilizer of `x₀` induced up to `Equiv.Perm α` is the number of points of `α` fixed by `σ`,
cast into `k`.

Not a `simp` lemma: the general `TauCeti.char_ind_trivial` is one, and it already rewrites this
left-hand side -- to the number of fixed *cosets* -- so tagging this specialisation fails the
`simpNF` linter. -/
theorem char_ind_trivial_stabilizer [Finite α] (σ : Equiv.Perm α) :
    ((Representation.trivial k (stabilizer (Equiv.Perm α) x₀) k).ind
        (stabilizer (Equiv.Perm α) x₀).subtype).character σ = Nat.card {x : α // σ x = x} := by
  rw [Representation.char_iso (indTrivialStabilizerEquiv k x₀), char_ofMulAction]
  simp only [Equiv.Perm.smul_def]

/-- **The permutation character is the trivial character plus the standard one.** The trivial
quotient contributes `1` over any commutative ring, even when `|α|` is not a unit in `k` and
the invariant line does not split off. -/
theorem char_ind_trivial_stabilizer_eq_one_add_char_standardRepresentation [Finite α]
    (σ : Equiv.Perm α) :
    ((Representation.trivial k (stabilizer (Equiv.Perm α) x₀) k).ind
        (stabilizer (Equiv.Perm α) x₀).subtype).character σ =
      1 + (standardRepresentation k α).character σ := by
  have : Nonempty α := ⟨x₀⟩
  rw [Representation.char_iso (indTrivialStabilizerEquiv k x₀), char_standardRepresentation,
    add_comm, sub_add_cancel]

end Equivalence

section TwistedPoints

open CategoryTheory

variable {k : Type u} [Field k] {α : Type v} [Finite α] (a : α) (ε : Equiv.Perm α →* kˣ)

local notation "H" => stabilizer (Equiv.Perm α) a
local notation "A" =>
  FDRep.of (Representation.ofLinearCharacter (MonoidHom.comp ε (Subgroup.subtype H)))

/-- Inducing the restriction of a linear character from a point stabilizer gives the
corresponding twist of the permutation representation. We use `FDRep.of` to keep the scalar
carrier of the line explicit on generators. -/
noncomputable def indFDRepLinearCharacterStabilizerEquiv :
    Representation.Equiv (indFDRep A).ρ
      (Representation.charTwist ε (Representation.ofMulAction k (Equiv.Perm α) α)) :=
  let ρ := Representation.trivial k H k
  let eA : Representation.Equiv ((forget₂ (FDRep k H) (Rep k H)).obj A).ρ
      (Representation.charTwist (ε.comp (H).subtype) ρ) :=
    .ofEq ((FDRep.forget₂_ρ A).trans ((FDRep.of_ρ' _).trans
      (Representation.charTwist_trivial (ε.comp (H).subtype)).symm))
  let e := (indFDRepForgetEquiv A).trans (eA.ind (H).subtype)
  ((Representation.Equiv.ofEq (FDRep.forget₂_ρ (indFDRep A)).symm).trans e).trans
    ((indCharTwistEquiv (H).subtype ε ρ).trans ((indTrivialStabilizerEquiv k a).charTwist ε))

-- Evaluate before `simp` unfolds the induced generator.
/-- The generator `⟦σ ⊗ r⟧` in the small induced model goes to the vector at `σ⁻¹ a` with
coefficient `ε(σ⁻¹) r`. -/
@[simp↓]
theorem indFDRepLinearCharacterStabilizerEquiv_apply_mk (σ : Equiv.Perm α) (r : k) :
    indFDRepLinearCharacterStabilizerEquiv a ε
        ((indFDRepForgetEquiv A).symm
          (Representation.IndV.mk (H).subtype ((forget₂ (FDRep k H) (Rep k H)).obj A).ρ σ r)) =
      MonoidAlgebra.single (σ⁻¹ a) ((ε σ⁻¹ : k) * r) := by
  -- Cancel the small-carrier comparison before passing the generator through induction.
  let x := Representation.IndV.mk (H).subtype ((forget₂ (FDRep k H) (Rep k H)).obj A).ρ σ r
  let e := indFDRepForgetEquiv A
  have hforget := Representation.Equiv.ofEq_apply (FDRep.forget₂_ρ (indFDRep A)).symm (e.symm x)
  have hx := (congrArg e hforget).trans (e.apply_symm_apply x)
  let ρ := Representation.trivial k H k
  let τ := Representation.charTwist (ε.comp (H).subtype) ρ
  have hA : ((forget₂ (FDRep k H) (Rep k H)).obj A).ρ = τ :=
    (FDRep.forget₂_ρ A).trans ((FDRep.of_ρ' _).trans
      (Representation.charTwist_trivial (ε.comp (H).subtype)).symm)
  let i := Representation.Equiv.ofEq hA
  have hind := (congrArg (i.ind (H).subtype) hx).trans
    (Representation.Equiv.ind_mk (H).subtype i σ r)
  have hgen := hind.trans (congrArg (Representation.IndV.mk (H).subtype τ σ)
    (Representation.Equiv.ofEq_apply hA r))
  have htwist := (congrArg (indCharTwistEquiv (H).subtype ε ρ) hgen).trans
    (indCharTwistEquiv_mk (H).subtype ε ρ σ r)
  let p := indTrivialStabilizerEquiv k a
  let y := Representation.IndV.mk (H).subtype ρ σ r
  let z : k := ε σ⁻¹
  have hpoint := (map_smul p z y).trans (congrArg (fun v : MonoidAlgebra k α => z • v)
    (indTrivialStabilizerEquiv_apply_mk k a σ r))
  -- `Equiv.trans` acts by composition on vectors. Compose the pointwise equalities rather
  -- than searching the whole composite for rewrites through the `FDRep` and `Rep` carriers.
  exact (congrArg (p.charTwist ε) htwist).trans
    ((Representation.Equiv.charTwist_apply p ε (z • y)).trans
      (hpoint.trans (MonoidAlgebra.smul_single' z (σ⁻¹ a) r)))

end TwistedPoints

section Induced

variable (k : Type u) [Field k] {α : Type v} (x₀ : α)

/-- The induced representation has dimension the number of points. -/
theorem finrank_ind_trivial_stabilizer [Fintype α] :
    Module.finrank k (Representation.IndV (stabilizer (Equiv.Perm α) x₀).subtype
        (Representation.trivial k (stabilizer (Equiv.Perm α) x₀) k)) = Fintype.card α := by
  rw [(indTrivialStabilizerEquiv k x₀).toLinearEquiv.finrank_eq,
    Module.finrank_eq_card_basis (MonoidAlgebra.basis α k)]

/-- If a finite group `G` acts doubly transitively on at least two points and `|G|` is
invertible in `k`, the character induced from the trivial representation of a point stabilizer
has self-pairing `2`, the number of double cosets cast into `k`. -/
theorem characterPairing_ind_trivial_stabilizer {G : Type*} [Group G] [Fintype G]
    [MulAction G α] [IsMultiplyPretransitive G α 2] [Nontrivial α]
    (hG : IsUnit (Nat.card G : k)) :
    characterPairing
        (ofCharacter ((Representation.trivial k (stabilizer G x₀) k).ind
          (stabilizer G x₀).subtype))
        (ofCharacter ((Representation.trivial k (stabilizer G x₀) k).ind
          (stabilizer G x₀).subtype)) = 2 := by
  rw [characterPairing_ind_trivial_eq_card_doubleCosetQuotient k _ _ hG,
    card_doubleCosetQuotient_stabilizer G x₀, Nat.cast_ofNat]

end Induced

/-! ### The `S₄` instance

`G = S₄` with `H` the stabilizer of a point is the worked example: the induced trivial
representation is the natural permutation representation on four points, there are two double
cosets, and over a field in which `4 ≠ 0` the representation splits as the trivial one plus a
three-dimensional irreducible. -/

section SymmetricFour

variable (k : Type u) [Field k] (x₀ : Fin 4)

/-- The stabilizer of a point of `Fin 4` has two double cosets in `S₄`: the two orbits of `S₄` on
ordered pairs of points, the diagonal and the off-diagonal one. -/
theorem card_doubleCosetQuotient_stabilizer_fin_four :
    Nat.card (DoubleCoset.Quotient (↑(stabilizer (Equiv.Perm (Fin 4)) x₀))
      (↑(stabilizer (Equiv.Perm (Fin 4)) x₀) : Set (Equiv.Perm (Fin 4)))) = 2 := by
  have := Equiv.Perm.isMultiplyPretransitive (Fin 4) 2
  exact card_doubleCosetQuotient_stabilizer (Equiv.Perm (Fin 4)) x₀

/-- `Ind_{S₃}^{S₄} 1` is four-dimensional: it is the permutation representation on four points. -/
theorem finrank_ind_trivial_stabilizer_fin_four :
    Module.finrank k (Representation.IndV (stabilizer (Equiv.Perm (Fin 4)) x₀).subtype
        (Representation.trivial k (stabilizer (Equiv.Perm (Fin 4)) x₀) k)) = 4 := by
  rw [finrank_ind_trivial_stabilizer k x₀]
  simp

/-- The complementary constituent of `Ind_{S₃}^{S₄} 1` is three-dimensional. -/
theorem finrank_augmentationSubrepresentation_fin_four :
    Module.finrank k
        (augmentationSubrepresentation k (Equiv.Perm (Fin 4)) (Fin 4)).toSubmodule = 3 := by
  simp

/-- The standard representation of `S₄` is irreducible over a field in which `4` is nonzero, so
`Ind_{S₃}^{S₄} 1` really is the trivial representation plus a three-dimensional irreducible. -/
theorem isIrreducible_standardRepresentation_fin_four (h : (4 : k) ≠ 0) :
    (standardRepresentation k (Fin 4)).IsIrreducible :=
  isIrreducible_standardRepresentation (by simp) (Or.inr (by simpa using h))

end SymmetricFour

end TauCeti
