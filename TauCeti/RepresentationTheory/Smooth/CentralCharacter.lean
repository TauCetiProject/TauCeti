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
import TauCeti.RepresentationTheory.Smooth.Schur

/-!
# The central character of an irreducible smooth representation

Let `G` be a topological group whose open subgroups have countable index, for instance the points
of a reductive group over a nonarchimedean local field, and let `V` be an irreducible smooth
representation of `G` over an uncountable algebraically closed field `k`, such as `ℂ`. By Schur's
lemma (`Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isSmooth`) the
endomorphisms of `V` are the scalars, so `V` has a central character `ω : Z(G) →* kˣ`
(`Representation.centralCharacter`). It is a smooth character: its kernel is the intersection of
`Z(G)` with the stabilizer of any nonzero vector. No admissibility is assumed.

## Main results

* `Representation.ker_centralCharacter_eq_subgroupOf_stabilizer`: the kernel of the central
  character is cut out by the stabilizer of any nonzero vector.
* `Representation.isSmoothCharacter_centralCharacter`: the central character of a smooth
  representation with scalar endomorphisms is smooth.
* `Representation.IsIrreducible.existsUnique_centralCharacter_of_isSmooth`: the centre acts on an
  irreducible smooth representation through a unique character, and this character is smooth.
* `Representation.IsIrreducible.finrank_eq_one_of_isSmooth`: the irreducible smooth
  representations of a commutative group are lines.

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
  {ρ : Representation k G V}

/-- The kernel of the central character is the intersection of the centre with the stabilizer of
any nonzero vector. -/
theorem ker_centralCharacter_eq_subgroupOf_stabilizer
    (h : Function.Bijective (algebraMap k (IntertwiningMap ρ ρ))) {v : V} (hv : v ≠ 0) :
    (ρ.centralCharacter h).ker = (ρ.stabilizer v).subgroupOf (Subgroup.center G) := by
  ext z
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_stabilizer,
    apply_eq_centralCharacter_smul h, Units.smul_def]
  exact ⟨fun hz ↦ by simp [hz],
    fun hz ↦ Units.ext (smul_left_injective k hv (hz.trans (one_smul k v).symm))⟩

variable [TopologicalSpace G] [ρ.IsSmooth]

/-- **The central character of a smooth representation is smooth.** -/
theorem isSmoothCharacter_centralCharacter
    (h : Function.Bijective (algebraMap k (IntertwiningMap ρ ρ))) :
    IsSmoothCharacter (ρ.centralCharacter h) := by
  have : Nontrivial V := by
    by_contra hV
    rw [not_nontrivial_iff_subsingleton] at hV
    exact one_ne_zero (h.injective (IntertwiningMap.ext (LinearMap.ext fun v ↦
      Subsingleton.elim _ _) : algebraMap k (IntertwiningMap ρ ρ) 1 = algebraMap k _ 0))
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  rw [isSmoothCharacter_iff, ker_centralCharacter_eq_subgroupOf_stabilizer h hv]
  exact (IsSmooth.isOpen_stabilizer v).preimage continuous_subtypeVal

variable [IsAlgClosed k] [Uncountable k] [ρ.IsIrreducible]

/-- **The central character of an irreducible smooth representation.** Let every open subgroup of
`G` have countable index, and let `k` be an uncountable algebraically closed field. The centre of
`G` acts on an irreducible smooth representation through a unique character, and this character is
smooth. It is `Representation.centralCharacter`, for Schur's lemma
`Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isSmooth`. -/
theorem IsIrreducible.existsUnique_centralCharacter_of_isSmooth
    (hG : ∀ U : Subgroup G, IsOpen (U : Set G) → Countable (G ⧸ U)) :
    ∃! ω : Subgroup.center G →* kˣ,
      IsSmoothCharacter ω ∧ ∀ (z : Subgroup.center G) (v : V), ρ z v = ω z • v := by
  have h := algebraMap_intertwiningMap_bijective_of_isSmooth (ρ := ρ) hG
  exact ⟨ρ.centralCharacter h,
    ⟨isSmoothCharacter_centralCharacter h, apply_eq_centralCharacter_smul h⟩,
    fun ω hω ↦ (eq_centralCharacter_iff h).2 hω.2⟩

/-- **The irreducible smooth representations of a commutative group are lines**, if every open
subgroup has countable index and the coefficients are an uncountable algebraically closed
field. -/
theorem IsIrreducible.finrank_eq_one_of_isSmooth (ρ : Representation k G V) [ρ.IsIrreducible]
    [ρ.IsSmooth] [IsMulCommutative G]
    (hG : ∀ U : Subgroup G, IsOpen (U : Set G) → Countable (G ⧸ U)) :
    Module.finrank k V = 1 :=
  finrank_eq_one_of_algebraMap_intertwiningMap_bijective
    (algebraMap_intertwiningMap_bijective_of_isSmooth hG : Function.Bijective
      (algebraMap k (IntertwiningMap ρ ρ)))

end Representation
