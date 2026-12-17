/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Rep.OfMulAction
public import TauCeti.RepresentationTheory.Symmetric.PermutationModule.Basic
import TauCeti.RepresentationTheory.OfMulAction.Trace

/-!
# The two extreme Young permutation modules

Over a commutative ring `R`, the Young permutation module `M^μ` of a partition `μ` of `n`
interpolates between two extremes.
For the coarsest partition `(n)` there is a single `μ`-tabloid and `M^{(n)}` is the trivial
representation; for the all-ones partition `(1ⁿ)` the tabloids are the permutations themselves
and `M^{(1ⁿ)}` is the left regular representation `R[Sₙ]`. This is the ambient permutation
module, not its Specht submodule, which carries the sign action.

The proofs go through the Young subgroups: `youngSubgroup (n) = ⊤` and `youngSubgroup (1ⁿ) = ⊥`,
so the two modules are the permutation representations of `Sₙ` on the cosets of the whole group
and of the trivial subgroup respectively.

## Main definitions

* `TauCeti.permutationModuleIndiscreteIsoTrivial`: `M^{(n)} ≅ R` with the trivial action.
* `TauCeti.permutationModuleOnesIsoLeftRegular`: `M^{(1ⁿ)} ≅ R[Sₙ]` with the left regular action.

Both isomorphisms come with the lemmas reading them, and their inverses, on the tabloid basis.

## Main statements

* `TauCeti.finrank_permutationModule_indiscrete` and
  `TauCeti.finrank_permutationModule_ones`: the ranks are `1` and, for nontrivial `R`, `n !`.
* `TauCeti.char_permutationModule_indiscrete` and `TauCeti.char_permutationModule_ones`: the two
  characters, the constant `1` and the regular character, which vanishes off the identity.

## References

* G. D. James, *The Representation Theory of the Symmetric Groups*, §4.
-/

public section

open CategoryTheory

namespace TauCeti

variable {R : Type*} [CommRing R]

/-! ## The coarsest partition `(n)`

Mathlib's `Nat.Partition.indiscrete n` is the partition with the single part `n` when `n ≠ 0`,
and the empty partition of `0` when `n = 0`; either way its Young subgroup is all of `Sₙ`. -/

-- `quotientTopIsoTrivial` requires the group and the ring to share a universe. The unbundled
-- equivalence allows `R` to be larger: both carriers here still live in the universe of `R`.
/-- The Young permutation module of the coarsest partition `(n)` is the trivial representation:
there is only one `(n)`-tabloid. -/
noncomputable def permutationModuleIndiscreteIsoTrivial (n : ℕ) :
    permutationModule (R := R) (Nat.Partition.indiscrete n) ≅
      Rep.trivial R (Equiv.Perm (Fin n)) R :=
  let G := Equiv.Perm (Fin n)
  haveI := QuotientGroup.subsingleton_quotient_top (G := G)
  quotientIsoCongr R (youngSubgroup_indiscrete n) ≪≫
    Rep.mkIso (Representation.ofMulActionSubsingletonEquivTrivial R G (G ⧸ (⊤ : Subgroup G)))

/-- The inverse sends `r` to `r` times the unique `(n)`-tabloid. -/
@[simp]
theorem permutationModuleIndiscreteIsoTrivial_inv_hom_apply (n : ℕ) (r : R) :
    (permutationModuleIndiscreteIsoTrivial (R := R) n).inv.hom r =
      MonoidAlgebra.single
        ((1 : Equiv.Perm (Fin n)) :
          Equiv.Perm (Fin n) ⧸ youngSubgroup (Nat.Partition.indiscrete n)) r :=
  quotientIsoCongr_inv_hom_single_mk R (youngSubgroup_indiscrete n) 1 r

/-- The isomorphism reads off the coefficient of the unique `(n)`-tabloid. -/
@[simp]
theorem permutationModuleIndiscreteIsoTrivial_hom_hom_single (n : ℕ)
    (t : Equiv.Perm (Fin n) ⧸ youngSubgroup (Nat.Partition.indiscrete n)) (r : R) :
    (permutationModuleIndiscreteIsoTrivial (R := R) n).hom.hom (MonoidAlgebra.single t r) = r := by
  have : Subsingleton (Equiv.Perm (Fin n) ⧸ youngSubgroup (Nat.Partition.indiscrete n)) := by
    rw [youngSubgroup_indiscrete]
    exact QuotientGroup.subsingleton_quotient_top
  rw [Subsingleton.elim t (1 : Equiv.Perm (Fin n)),
    ← permutationModuleIndiscreteIsoTrivial_inv_hom_apply, Rep.hom_inv_apply]

/-- The Young permutation module of the coarsest partition `(n)` has rank one. -/
@[simp]
theorem finrank_permutationModule_indiscrete (n : ℕ) :
    Module.finrank R (permutationModule (R := R) (Nat.Partition.indiscrete n)).V = 1 := by
  rw [(Representation.equivOfIso
      (permutationModuleIndiscreteIsoTrivial (R := R) n)).toLinearEquiv.finrank_eq,
    CommSemiring.finrank_self]

/-- The character of the Young permutation module of `(n)` is constantly `1`.

Not a `simp` lemma: over a field, `char_ofMulAction` already rewrites the left-hand side to the
fixed-tabloid count. -/
theorem char_permutationModule_indiscrete (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (permutationModule (R := R) (Nat.Partition.indiscrete n)).ρ.character σ = 1 := by
  rw [Representation.char_iso
      (Representation.equivOfIso (permutationModuleIndiscreteIsoTrivial (R := R) n)),
    Representation.character, Rep.trivial_ρ, LinearMap.trace_id, CommSemiring.finrank_self,
    Nat.cast_one]

/-! ## The all-ones partition `(1ⁿ)` -/

/-- The Young permutation module of the all-ones partition `(1ⁿ)` is the regular representation
`R[Sₙ]`: the `(1ⁿ)`-tabloids are the permutations themselves. -/
noncomputable def permutationModuleOnesIsoLeftRegular (n : ℕ) :
    permutationModule (R := R) (Nat.Partition.ones n) ≅ Rep.leftRegular R (Equiv.Perm (Fin n)) :=
  quotientIsoCongr R (youngSubgroup_ones n) ≪≫ quotientBotIsoLeftRegular R

/-- A `(1ⁿ)`-tabloid is sent to the permutation it names. -/
@[simp]
theorem permutationModuleOnesIsoLeftRegular_hom_hom_single (n : ℕ)
    (t : Equiv.Perm (Fin n) ⧸ youngSubgroup (Nat.Partition.ones n)) (r : R) :
    (permutationModuleOnesIsoLeftRegular (R := R) n).hom.hom (MonoidAlgebra.single t r) =
      MonoidAlgebra.single
        (QuotientGroup.quotientBot (Subgroup.quotientEquivOfEq (youngSubgroup_ones n) t)) r := by
  simp only [permutationModuleOnesIsoLeftRegular, Iso.trans_hom, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply]
  rw [quotientIsoCongr_hom_hom_single, quotientBotIsoLeftRegular_hom_hom_single]

/-- The `(1ⁿ)`-tabloid of a permutation is sent to that permutation. -/
@[simp]
theorem permutationModuleOnesIsoLeftRegular_hom_hom_single_mk (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (r : R) :
    (permutationModuleOnesIsoLeftRegular (R := R) n).hom.hom
        (MonoidAlgebra.single
          (σ : Equiv.Perm (Fin n) ⧸ youngSubgroup (Nat.Partition.ones n)) r) =
      MonoidAlgebra.single σ r :=
  permutationModuleOnesIsoLeftRegular_hom_hom_single n _ r

/-- The inverse sends a permutation back to its `(1ⁿ)`-tabloid. -/
@[simp]
theorem permutationModuleOnesIsoLeftRegular_inv_hom_single (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (r : R) :
    (permutationModuleOnesIsoLeftRegular (R := R) n).inv.hom (MonoidAlgebra.single σ r) =
      MonoidAlgebra.single
        (σ : Equiv.Perm (Fin n) ⧸ youngSubgroup (Nat.Partition.ones n)) r := by
  simp only [permutationModuleOnesIsoLeftRegular, Iso.trans_inv, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply]
  rw [quotientBotIsoLeftRegular_inv_hom_single, quotientIsoCongr_inv_hom_single_mk]

/-- Over a nontrivial ring the Young permutation module of `(1ⁿ)` has rank `n !`. -/
@[simp]
theorem finrank_permutationModule_ones [Nontrivial R] (n : ℕ) :
    Module.finrank R (permutationModule (R := R) (Nat.Partition.ones n)).V = n.factorial := by
  rw [finrank_permutationModule_eq_index, youngSubgroup_ones, Subgroup.index_bot, Nat.card_perm,
    Nat.card_fin]

/-- The character of the Young permutation module of `(1ⁿ)` is the regular character: it vanishes
off the identity. Its value at the identity is `n !` cast into `R`, which can itself be zero.

Not a `simp` lemma: over a field, `char_ofMulAction` already rewrites the left-hand side to the
fixed-tabloid count. -/
theorem char_permutationModule_ones (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (permutationModule (R := R) (Nat.Partition.ones n)).ρ.character σ =
      if σ = 1 then (n.factorial : R) else 0 := by
  rw [Representation.char_iso
      (Representation.equivOfIso (permutationModuleOnesIsoLeftRegular (R := R) n)),
    Representation.character, Representation.trace_ofMulAction]
  rcases eq_or_ne σ 1 with rfl | hσ
  · rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun τ => one_smul _ τ), Nat.card_perm,
      Nat.card_fin, ite_eq_left rfl]
  · have : IsEmpty {τ : Equiv.Perm (Fin n) // σ • τ = τ} :=
      ⟨fun τ => hσ (mul_eq_right.mp τ.property)⟩
    rw [Nat.card_of_isEmpty, ite_eq_right hσ, Nat.cast_zero]

end TauCeti
