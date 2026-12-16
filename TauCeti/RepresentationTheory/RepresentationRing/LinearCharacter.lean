/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Module
public import TauCeti.RepresentationTheory.LinearCharacter.Tensor
public import TauCeti.RepresentationTheory.RepresentationRing.Continuous
public import TauCeti.RepresentationTheory.RepresentationRing.External
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Algebra.Group.Prod
import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter
import TauCeti.RepresentationTheory.RepresentationRing.Injective

/-!
# The representation ring of a finite abelian group is the group ring of its dual

For a monoid `G` and a field `k`, the lines `FDRep.ofLinearCharacter χ` of the linear characters
`χ : G →* kˣ` multiply like the characters themselves (`FDRep.ofLinearCharacterTensorIso`), so
`χ ↦ [χ]` extends to a ring homomorphism from the integral group ring of the character group,
`TauCeti.repRingLinearCharacterHom k G : ℤ[G →* kˣ] →+* R(G)`.

* In characteristic zero it is injective for every monoid `G`
  (`TauCeti.repRingLinearCharacterHom_injective`): distinct linear characters are linearly
  independent functions (Dedekind's lemma, `linearIndependent_monoidHom`), and the character of
  the image of `∑ nᵪ χ` is `∑ nᵪ χ`.
* For a finite commutative group over an algebraically closed field of characteristic zero it is
  also surjective (`TauCeti.repRingLinearCharacterHom_surjective`): every irreducible
  representation of a commutative group is a line by Schur's lemma, the irreducible characters span
  the virtual characters, and characters detect the representation ring of a finite group.

So for a finite abelian `G` the representation ring is `ℤ[G →* kˣ]`, with the classes of the linear
characters as a `ℤ`-basis (`TauCeti.repRingLinearCharacterBasis`); as the character group has as
many elements as `G`, the rank is `|G|`
(`TauCeti.finrank_repRing_eq_natCard`), also for continuous representations of a discrete `G`
(`TauCeti.finrank_contRepRing_eq_natCard`). The external tensor product of two lines is the line
of the product character `χ.coprod ψ`, and the external products of the two bases form a basis of
`R(G × H)` (`TauCeti.repRingLinearCharacterProdBasis`): in terms of bases, this is the Künneth
decomposition `R(G × H) ≅ R(G) ⊗ R(H)` of the representation ring of a product of finite abelian
groups.

## Main definitions

* `TauCeti.repRingLinearCharacterHom k G`: the ring homomorphism `ℤ[G →* kˣ] →+* R(G)`.
* `TauCeti.repRingLinearCharacterEquiv k G`: the ring isomorphism it is for a finite commutative
  group over an algebraically closed field of characteristic zero.
* `TauCeti.repRingLinearCharacterBasis k G`: the `ℤ`-basis `χ ↦ [χ]` of `R(G)`.
* `TauCeti.repRingLinearCharacterProdBasis k G H`: the `ℤ`-basis `(χ, ψ) ↦ [χ] ⊠ [ψ]` of
  `R(G × H)`.

## Main statements

* `TauCeti.repRingLinearCharacterHom_injective`, `TauCeti.repRingLinearCharacterHom_surjective`.
* `TauCeti.finrank_repRing_eq_natCard`, `TauCeti.finrank_contRepRing_eq_natCard`: the rank of
  `R(G)` is the order of `G`.
* `TauCeti.of_ofLinearCharacter_mul`: `[χψ] = [χ][ψ]`.
* `TauCeti.repRingExternalTensor_of_ofLinearCharacter`: `[χ] ⊠ [ψ] = [χ.coprod ψ]`.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Springer GTM 42 (1977), §3.1 (the
  irreducible representations of an abelian group are of degree one) and §9.1 (the representation
  ring `R(G)`).
* G. Segal, *The representation ring of a compact Lie group*, Publ. Math. IHÉS 34 (1968), for
  the representation ring of a compact abelian group as the group ring of its character group.
-/

public section

open CategoryTheory

namespace TauCeti

universe u v v'

section Monoid

variable (k : Type u) (G : Type v) [Field k] [Monoid G]

/-- The class of the line of a linear character, as a monoid homomorphism `(G →* kˣ) →* R(G)`:
it is multiplicative by `FDRep.ofLinearCharacterTensorIso`. -/
private noncomputable def linearCharacterClass : (G →* kˣ) →* repRing k G where
  toFun χ := SplitK0.of (FDRep.ofLinearCharacter χ)
  map_one' := by rw [FDRep.ofLinearCharacter_one, SplitK0.one_def]
  map_mul' χ ψ := by
    rw [SplitK0.of_mul_of]
    exact SplitK0.of_congr (FDRep.ofLinearCharacterTensorIso χ ψ).symm

private theorem linearCharacterClass_apply (χ : G →* kˣ) :
    linearCharacterClass k G χ = SplitK0.of (FDRep.ofLinearCharacter χ) :=
  (rfl)

variable {k G} in
/-- **The class of the line of a product of linear characters is the product of the classes**,
the tensor product of two lines being the line of the product character. -/
theorem of_ofLinearCharacter_mul (χ ψ : G →* kˣ) :
    (SplitK0.of (FDRep.ofLinearCharacter (χ * ψ)) : repRing k G) =
      SplitK0.of (FDRep.ofLinearCharacter χ) * SplitK0.of (FDRep.ofLinearCharacter ψ) :=
  map_mul (linearCharacterClass k G) χ ψ

variable {k G} in
/-- The class of the line of `χ ^ n` is the `n`-th power of the class of the line of `χ`. -/
theorem of_ofLinearCharacter_pow (χ : G →* kˣ) (n : ℕ) :
    (SplitK0.of (FDRep.ofLinearCharacter (χ ^ n)) : repRing k G) =
      SplitK0.of (FDRep.ofLinearCharacter χ) ^ n :=
  map_pow (linearCharacterClass k G) χ n

/-- **Linear characters in the representation ring.** The ring homomorphism
`ℤ[G →* kˣ] →+* R(G)` from the integral group ring of the character group, sending a linear
character `χ` to the class of its line `FDRep.ofLinearCharacter χ`. -/
-- It is multiplicative because the tensor product of two lines is the line of the product
-- character (`TauCeti.of_ofLinearCharacter_mul`).
noncomputable def repRingLinearCharacterHom : MonoidAlgebra ℤ (G →* kˣ) →+* repRing k G :=
  (MonoidAlgebra.lift ℤ (repRing k G) (G →* kˣ) (linearCharacterClass k G)).toRingHom

variable {k G}

/-- `TauCeti.repRingLinearCharacterHom` sends `n • χ` to `n` times the class of the line of `χ`. -/
@[simp]
theorem repRingLinearCharacterHom_single (χ : G →* kˣ) (n : ℤ) :
    repRingLinearCharacterHom k G (MonoidAlgebra.single χ n) =
      n • SplitK0.of (FDRep.ofLinearCharacter χ) := by
  simp [repRingLinearCharacterHom, linearCharacterClass_apply]

/-- **The character of the image of `∑ nᵪ χ` is the function `∑ nᵪ χ`.** -/
theorem repRingCharacter_repRingLinearCharacterHom (p : MonoidAlgebra ℤ (G →* kˣ)) :
    repRingCharacter k G (repRingLinearCharacterHom k G p) =
      p.coeff.sum fun χ n => n • fun g => (χ g : k) := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single p]
  rw [map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun χ _ => ?_
  rw [repRingLinearCharacterHom_single, map_zsmul, repRingCharacter_of]
  congr 1
  funext g
  exact FDRep.char_ofLinearCharacter χ g

/-- **Distinct linear characters give independent classes.** In characteristic zero the ring
homomorphism `ℤ[G →* kˣ] →+* R(G)` is injective, for every monoid `G`. -/
theorem repRingLinearCharacterHom_injective [CharZero k] :
    Function.Injective (repRingLinearCharacterHom k G) := by
  -- The character of the image of `∑ nᵪ χ` is `∑ nᵪ χ`, and distinct linear characters are
  -- linearly independent functions (Dedekind's lemma, `linearIndependent_monoidHom`).
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  have h := congrArg (repRingCharacter k G) hp
  rw [repRingCharacter_repRingLinearCharacterHom, map_zero] at h
  -- The linear characters, read as functions `G → k`, are linearly independent.
  have hli : LinearIndependent k fun (χ : G →* kˣ) (g : G) => (χ g : k) :=
    (linearIndependent_monoidHom G k).comp (fun χ => (Units.coeHom k).comp χ) fun χ ψ h =>
      MonoidHom.ext fun g => Units.ext (DFunLike.congr_fun h g)
  have h0 := linearIndependent_iff.1 hli (p.coeff.mapRange Int.cast Int.cast_zero) (by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
    simpa [Int.cast_smul_eq_zsmul] using h)
  have hc : p.coeff = 0 :=
    Finsupp.mapRange_injective _ Int.cast_zero Int.cast_injective (by simpa using h0)
  exact MonoidAlgebra.coeff_injective (by simpa using hc)

end Monoid

section ExternalTensor

variable {k : Type u} [Field k] {G : Type v} {H : Type v'} [Monoid G] [Monoid H]

/-- **The external tensor product of two lines is the line of the product character**:
`[χ] ⊠ [ψ] = [χ.coprod ψ]` in `R(G × H)`, where `χ.coprod ψ (g, h) = χ g * ψ h`. -/
-- Not a simp lemma: `TauCeti.repRingExternalTensor_of_of` rewrites the left-hand side first.
theorem repRingExternalTensor_of_ofLinearCharacter (χ : G →* kˣ) (ψ : H →* kˣ) :
    repRingExternalTensor k G H (SplitK0.of (FDRep.ofLinearCharacter χ))
        (SplitK0.of (FDRep.ofLinearCharacter ψ)) =
      SplitK0.of (FDRep.ofLinearCharacter (χ.coprod ψ)) := by
  rw [repRingExternalTensor_apply, repRingRes_of, repRingRes_of,
    FDRep.actionRes_obj_ofLinearCharacter, FDRep.actionRes_obj_ofLinearCharacter,
    ← of_ofLinearCharacter_mul]
  rw [show χ.comp (MonoidHom.fst G H) * ψ.comp (MonoidHom.snd G H) = χ.coprod ψ from
    MonoidHom.ext fun x => (MonoidHom.coprod_apply χ ψ x).symm]

end ExternalTensor

section CommGroup

variable (k : Type u) (G : Type v) [Field k] [CharZero k] [IsAlgClosed k] [CommGroup G]
  [Finite G]

/-- **Every virtual representation of a finite abelian group is an integer combination of
lines.** Over an algebraically closed field of characteristic zero, every element of `R(G)` for a
finite commutative group `G` is the image of some element of `ℤ[G →* kˣ]`. -/
theorem repRingLinearCharacterHom_surjective :
    Function.Surjective (repRingLinearCharacterHom k G) := by
  -- Every irreducible representation of a commutative group is a line (Schur's lemma), the
  -- irreducible characters span the virtual characters, and characters detect `R(G)`.
  have : Invertible (Nat.card G : k) := invertibleOfNonzero (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  let f : MonoidAlgebra ℤ (G →* kˣ) →+ (G → k) :=
    (repRingCharacter k G).toAddMonoidHom.comp (repRingLinearCharacterHom k G).toAddMonoidHom
  have hle : virtualCharacters k G ≤ f.range := by
    rw [virtualCharacters_eq_closure_irreducibleCharacters, AddSubgroup.closure_le]
    intro φ hφ
    obtain ⟨n, ρ, hρ, rfl⟩ := mem_irreducibleCharacters_iff.mp hφ
    have : Representation.IsIrreducible (FDRep.of ρ).ρ := by rw [FDRep.of_ρ']; exact hρ
    have : Simple (FDRep.of ρ) := FDRep.simple_of_isIrreducible _
    -- The operators of a representation of a commutative group commute, so it is a line.
    obtain ⟨χ, hχ⟩ := FDRep.exists_character_eq_of_commute (FDRep.of ρ) fun g h => by
      rw [FDRep.of_ρ', Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]
    refine ⟨MonoidAlgebra.single χ 1, ?_⟩
    rw [← FDRep.character_of, hχ]
    funext g
    simp [f]
  intro x
  obtain ⟨p, hp⟩ := hle (repRingCharacter_mem_virtualCharacters x)
  exact ⟨p, repRingCharacter_injective hp⟩

/-- **The representation ring of a finite abelian group is the integral group ring of its
character group**: over an algebraically closed field of characteristic zero,
`ℤ[G →* kˣ] ≃+* R(G)`, sending `χ` to the class of its line. -/
noncomputable def repRingLinearCharacterEquiv : MonoidAlgebra ℤ (G →* kˣ) ≃+* repRing k G :=
  RingEquiv.ofBijective (repRingLinearCharacterHom k G)
    ⟨repRingLinearCharacterHom_injective, repRingLinearCharacterHom_surjective k G⟩

@[simp]
theorem repRingLinearCharacterEquiv_apply (p : MonoidAlgebra ℤ (G →* kˣ)) :
    repRingLinearCharacterEquiv k G p = repRingLinearCharacterHom k G p :=
  (rfl)

variable {k G} in
/-- The inverse of `TauCeti.repRingLinearCharacterEquiv` sends the class of the line of `χ` to
`χ`. -/
@[simp]
theorem repRingLinearCharacterEquiv_symm_of (χ : G →* kˣ) :
    (repRingLinearCharacterEquiv k G).symm (SplitK0.of (FDRep.ofLinearCharacter χ)) =
      MonoidAlgebra.single χ 1 := by
  rw [RingEquiv.symm_apply_eq, repRingLinearCharacterEquiv_apply, repRingLinearCharacterHom_single,
    one_smul]

/-- **The classes of the linear characters are a `ℤ`-basis of the representation ring** of a
finite abelian group over an algebraically closed field of characteristic zero. -/
noncomputable def repRingLinearCharacterBasis : Module.Basis (G →* kˣ) ℤ (repRing k G) :=
  (MonoidAlgebra.basis (G →* kˣ) ℤ).map
    (repRingLinearCharacterEquiv k G).toAddEquiv.toIntLinearEquiv

@[simp]
theorem repRingLinearCharacterBasis_apply (χ : G →* kˣ) :
    repRingLinearCharacterBasis k G χ = SplitK0.of (FDRep.ofLinearCharacter χ) := by
  simp [repRingLinearCharacterBasis]

/-- **The rank of the representation ring of a finite abelian group is its order**: its basis is
indexed by the character group `G →* kˣ`, which has as many elements as `G`. -/
theorem finrank_repRing_eq_natCard : Module.finrank ℤ (repRing k G) = Nat.card G := by
  rw [Module.finrank_eq_nat_card_basis (repRingLinearCharacterBasis k G),
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G k]

/-- **The rank of the continuous representation ring of a finite discrete abelian group is its
order**, every representation of a discrete group being continuous. -/
theorem finrank_contRepRing_eq_natCard [TopologicalSpace k] [ContinuousAdd k] [ContinuousMul k]
    [TopologicalSpace G] [DiscreteTopology G] :
    Module.finrank ℤ (contRepRing k G) = Nat.card G := by
  rw [(contRepRingEquivRepRing k G).toAddEquiv.toIntLinearEquiv.finrank_eq,
    finrank_repRing_eq_natCard]

variable (H : Type v') [CommGroup H] [Finite H]

/-- **The Künneth basis of the representation ring of a product of finite abelian groups**: the
external tensor products `[χ] ⊠ [ψ]` of the classes of linear characters of `G` and of `H` form a
`ℤ`-basis of `R(G × H)`
(`TauCeti.repRingLinearCharacterProdBasis_apply_eq_repRingExternalTensor`). -/
noncomputable def repRingLinearCharacterProdBasis :
    Module.Basis ((G →* kˣ) × (H →* kˣ)) ℤ (repRing k (G × H)) :=
  (repRingLinearCharacterBasis k (G × H)).reindex MonoidHom.coprodEquiv.toEquiv.symm

@[simp]
theorem repRingLinearCharacterProdBasis_apply (p : (G →* kˣ) × (H →* kˣ)) :
    repRingLinearCharacterProdBasis k G H p =
      SplitK0.of (FDRep.ofLinearCharacter (p.1.coprod p.2)) := by
  rw [repRingLinearCharacterProdBasis, Module.Basis.reindex_apply, Equiv.symm_symm,
    repRingLinearCharacterBasis_apply]
  congr 2
  ext x
  simp [MonoidHom.coprod_apply]

/-- The element of `TauCeti.repRingLinearCharacterProdBasis` at `(χ, ψ)` is the external tensor
product `[χ] ⊠ [ψ]`. -/
theorem repRingLinearCharacterProdBasis_apply_eq_repRingExternalTensor
    (p : (G →* kˣ) × (H →* kˣ)) :
    repRingLinearCharacterProdBasis k G H p =
      repRingExternalTensor k G H (SplitK0.of (FDRep.ofLinearCharacter p.1))
        (SplitK0.of (FDRep.ofLinearCharacter p.2)) := by
  rw [repRingLinearCharacterProdBasis_apply, repRingExternalTensor_of_ofLinearCharacter]

end CommGroup

end TauCeti
