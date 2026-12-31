/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.RepresentationTheory.CentralCharacter
public import TauCeti.RepresentationTheory.Smooth.Basic
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
import TauCeti.RepresentationTheory.Smooth.Character
import TauCeti.RepresentationTheory.Smooth.Schur
import TauCeti.RepresentationTheory.Subrepresentation.Eigenvector
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

/-!
# The central character of an irreducible smooth representation

Let `G` be a topological group whose open subgroups have countable index, for instance the points
of a reductive group over a nonarchimedean local field, and let `V` be an irreducible smooth
representation of `G` over an uncountable algebraically closed field `k`, such as `ℂ`. By Schur's
lemma (`Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isSmooth`) the
endomorphisms of `V` are the scalars, so `V` has a central character `ω : Z(G) →* kˣ`
(`Representation.centralCharacterOfBijectiveAlgebraMap`). It is a smooth character: its kernel is
the intersection of `Z(G)` with the stabilizer of any nonzero vector
(`Representation.ker_centralCharacterOfBijectiveAlgebraMap_eq_subgroupOf_stabilizer`). No
admissibility is assumed.

## Main results

* `Representation.isSmoothCharacter_centralCharacterOfBijectiveAlgebraMap`: the central character
  of a smooth representation with scalar endomorphisms is smooth.
* `Representation.IsIrreducible.existsUnique_character_of_forall_mem_center_of_isSmooth`: a group
  mapping continuously into the centre, such as the scalar matrices in `GL n F`, acts on an
  irreducible smooth representation through a unique character, and this character is smooth.
* `IsIrreducible.existsUnique_character_of_forall_mem_center_of_isSmooth_of_separableSpace`:
  the same for a separable group with separately continuous multiplication.
* `Representation.IsIrreducible.existsUnique_centralCharacter_of_isSmooth`: the case of the centre
  itself.
* `Representation.IsIrreducible.finrank_eq_one_of_pairwise_commute_of_isSmooth`: an irreducible
  smooth representation by commuting operators is a line.
* `Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative_of_isSmooth`: the irreducible
  smooth representations of a commutative group are lines.

## References

* J. N. Bernstein, *Representations of p-adic groups*, lecture notes by K. E. Rumelhart, Harvard
  University, 1992, Chapter I, §4.2, Schur's Lemma.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren 335,
  Springer, 2006, §2.6.
-/

public section

open TauCeti

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V} [TopologicalSpace G] [ρ.IsSmooth]

/-- **The central character of a smooth representation is smooth.** -/
theorem isSmoothCharacter_centralCharacterOfBijectiveAlgebraMap
    (h : Function.Bijective (algebraMap k (IntertwiningMap ρ ρ))) :
    IsSmoothCharacter (ρ.centralCharacterOfBijectiveAlgebraMap h) := by
  have : Nontrivial V := by
    by_contra hV
    rw [not_nontrivial_iff_subsingleton] at hV
    exact one_ne_zero (h.injective (IntertwiningMap.ext (LinearMap.ext fun v ↦
      Subsingleton.elim _ _) : algebraMap k (IntertwiningMap ρ ρ) 1 = algebraMap k _ 0))
  exact isSmoothCharacter_of_forall_apply_eq_smul
    (comp_subtype_apply_eq_centralCharacterOfBijectiveAlgebraMap_smul h)

variable [IsAlgClosed k] [Uncountable k] [ρ.IsIrreducible]

/-- **The central character along a homomorphism into the centre.** Let every open subgroup of `G`
have countable index, and let `k` be an uncountable algebraically closed field. Let `f : Z → G` be a
continuous homomorphism with central values, such as the inclusion of a central subgroup or the
scalar matrices in `GL n F`. Then `Z` acts on an irreducible smooth representation of `G` through a
unique character, and this character is smooth. -/
theorem IsIrreducible.existsUnique_character_of_forall_mem_center_of_isSmooth
    (hG : ∀ U : Subgroup G, IsOpen (U : Set G) → Countable (G ⧸ U)) {Z : Type*} [Group Z]
    [TopologicalSpace Z] (f : Z →ₜ* G) (hf : ∀ z, f z ∈ Subgroup.center G) :
    ∃! ω : Z →* kˣ, IsSmoothCharacter ω ∧ ∀ (z : Z) (v : V), ρ (f z) v = ω z • v := by
  have h := algebraMap_intertwiningMap_bijective_of_isSmooth (ρ := ρ) hG
  refine ⟨(ρ.centralCharacterOfBijectiveAlgebraMap h).comp ((f : Z →* G).codRestrict _ hf),
    ⟨(isSmoothCharacter_centralCharacterOfBijectiveAlgebraMap h).comp (f.continuous.subtype_mk _),
      fun z ↦ apply_eq_centralCharacterOfBijectiveAlgebraMap_smul h ⟨f z, hf z⟩⟩,
    fun ω' h' ↦ MonoidHom.ext fun z ↦ Units.ext ?_⟩
  exact (val_centralCharacterOfBijectiveAlgebraMap_eq_of_apply_eq_smul h
    (z := ⟨f z, hf z⟩) (h'.2 z)).symm

/-- **The central character along a homomorphism into the centre of a separable group.** Let `G` be
a separable group with separately continuous multiplication, let `k` be an uncountable
algebraically closed field, and let `f : Z → G` be a continuous homomorphism with central values.
Then `Z` acts on an irreducible smooth representation of `G` through a unique character, and this
character is smooth. -/
theorem IsIrreducible.existsUnique_character_of_forall_mem_center_of_isSmooth_of_separableSpace
    [SeparatelyContinuousMul G] [TopologicalSpace.SeparableSpace G] {Z : Type*} [Group Z]
    [TopologicalSpace Z] (f : Z →ₜ* G) (hf : ∀ z, f z ∈ Subgroup.center G) :
    ∃! ω : Z →* kˣ, IsSmoothCharacter ω ∧ ∀ (z : Z) (v : V), ρ (f z) v = ω z • v :=
  existsUnique_character_of_forall_mem_center_of_isSmooth
    (fun _ ↦ QuotientGroup.countable_of_isOpen) f hf

/-- **The central character of an irreducible smooth representation.** Let every open subgroup of
`G` have countable index, and let `k` be an uncountable algebraically closed field. The centre of
`G` acts on an irreducible smooth representation through a unique character, and this character is
smooth. It is `Representation.centralCharacterOfBijectiveAlgebraMap`, for Schur's lemma
`Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isSmooth`. -/
theorem IsIrreducible.existsUnique_centralCharacter_of_isSmooth
    (hG : ∀ U : Subgroup G, IsOpen (U : Set G) → Countable (G ⧸ U)) :
    ∃! ω : Subgroup.center G →* kˣ,
      IsSmoothCharacter ω ∧ ∀ (z : Subgroup.center G) (v : V), ρ z v = ω z • v := by
  simpa only [ContinuousMonoidHom.subgroupSubtype_apply] using
    existsUnique_character_of_forall_mem_center_of_isSmooth (ρ := ρ) hG
      (ContinuousMonoidHom.subgroupSubtype (Subgroup.center G)) fun z ↦ z.property

/-- **An irreducible smooth representation by commuting operators is a line**, if every open subgroup
has countable index and the coefficients are an uncountable algebraically closed field. The group
itself need not be commutative. -/
theorem IsIrreducible.finrank_eq_one_of_pairwise_commute_of_isSmooth (ρ : Representation k G V)
    [hρ : ρ.IsIrreducible] [ρ.IsSmooth]
    (hG : ∀ U : Subgroup G, IsOpen (U : Set G) → Countable (G ⧸ U))
    (hc : Pairwise fun g g' : G ↦ Commute (ρ g) (ρ g')) : Module.finrank k V = 1 := by
  have := hρ.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine hρ.finrank_eq_one_of_forall_exists_apply_eq_smul hv fun g ↦ ?_
  have hcomm (g' : G) : Commute (ρ g) (ρ g') := by
    rcases eq_or_ne g g' with rfl | h
    · exact .refl _
    · exact hc h
  obtain ⟨c, h⟩ := exists_forall_apply_eq_smul_of_isSmooth (ρ := ρ) hG (ρ g) fun g' ↦
    LinearMap.congr_fun (hcomm g').eq
  exact ⟨c, h v⟩

/-- **The irreducible smooth representations of a commutative group are lines**, if every open
subgroup has countable index and the coefficients are an uncountable algebraically closed
field. -/
theorem IsIrreducible.finrank_eq_one_of_isMulCommutative_of_isSmooth (ρ : Representation k G V)
    [ρ.IsIrreducible] [ρ.IsSmooth] [IsMulCommutative G]
    (hG : ∀ U : Subgroup G, IsOpen (U : Set G) → Countable (G ⧸ U)) :
    Module.finrank k V = 1 :=
  finrank_eq_one_of_pairwise_commute_of_isSmooth ρ hG fun g g' _ ↦
    (show Commute g g' from mul_comm' g g').map ρ

end Representation
