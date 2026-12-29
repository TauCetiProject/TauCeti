/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.CentralCharacter
public import TauCeti.RepresentationTheory.GKModule.CommutingAction.Schur
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic

/-!
# The central character of an irreducible admissible module for the joint action

Let `M` be a `(𝔤, K)`-module over an algebraically closed field with a commuting action `A` of a
topological group `G` that has a compact open subgroup, and suppose that `M` is irreducible and
admissible for the three actions together. Automorphic representations are of this kind, with `G`
the group of finite adelic points. Let a group `Z` act on `M` by operators that commute with `𝔤`,
`K` and `G`. By Schur's lemma `Z` acts through a character `ω : Z →* kˣ`, the *central character*
`TauCeti.GKModule.CommutingAction.centralCharacter`.

The group `Z` and its action are arbitrary because the centre of an adelic group acts on
automorphic forms by more than the action of `G`:

* a group mapping to the centre of `G` acts through `A`
  (`TauCeti.GKModule.CommutingAction.comp`,
  `TauCeti.GKModule.CommutingAction.commute_comp_of_mem_center`);
* the central elements of `K` acting trivially on `𝔤` act through `M`
  (`TauCeti.GKModule.CommutingAction.compactCenter`);
* the centre of the archimedean group, and hence that of the adelic group, acts on automorphic forms
  by right translation. It preserves `K`-finiteness, unlike right translation by a general element
  of the archimedean group.

For a space of functions on a group containing `Z`, on which `Z` acts by right translation, `ω` is
the central character of the functions in the sense of `TauCeti.HasCentralCharacter`.

## Main definitions

* `TauCeti.GKModule.CommutingAction.centralCharacter`: the central character.
* `TauCeti.GKModule.CommutingAction.compactCenter`: the commuting action of the central elements of
  `K` acting trivially on `𝔤`.

## Main statements

* `TauCeti.GKModule.CommutingAction.apply_eq_centralCharacter_smul` and
  `TauCeti.GKModule.CommutingAction.eq_centralCharacter_iff`: `Z` acts through `ω` and through no
  other character.
* `TauCeti.GKModule.CommutingAction.centralCharacter_eq_of_exists_ne_zero`: modules with a nonzero
  intertwiner between them have the same central character.
* `TauCeti.GKModule.CommutingAction.isSmoothCharacter_centralCharacter`: the central character of a
  smooth action is smooth.
* `TauCeti.GKModule.CommutingAction.IsSubquotientOf.centralCharacter_eq`: if `Z` acts on the ambient
  module through a character, that is the central character of every irreducible admissible
  subquotient.
* `TauCeti.GKModule.CommutingAction.hasCentralCharacter_iff_eq_centralCharacter`: comparison with
  the central character of a function.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §§4.3 and 4.6, pp. 195–196.
-/

public section

namespace TauCeti.GKModule.CommutingAction

open Representation

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤]

section Commute

variable [Monoid K] {Ad : Representation k K 𝔤} [IsLieAction Ad]
  {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]
  {M : GKModule Ad V} {G H : Type*} [Monoid H]

/-- Actions that commute still commute after one is restricted along a homomorphism. -/
theorem commute_comp [Monoid G] {A : CommutingAction M G} {C : CommutingAction M H}
    (hC : ∀ h g, Commute (C.ρ h) (A.ρ g)) {H' : Type*} [Monoid H'] (ψ : H' →* H) (h : H')
    (g : G) : Commute ((C.comp ψ).ρ h) (A.ρ g) := by
  simpa using hC (ψ h) g

/-- An element of `H` mapping into the centre of `G` acts by an operator commuting with `G`. -/
theorem commute_comp_of_mem_center [Group G] (A : CommutingAction M G) {φ : H →* G} {h : H}
    (hh : φ h ∈ Subgroup.center G) (g : G) : Commute ((A.comp φ).ρ h) (A.ρ g) := by
  rw [comp_ρ, MonoidHom.comp_apply]
  exact Commute.map (Subgroup.mem_center_iff.mp hh g).symm A.ρ

end Commute

section CompactCenter

variable [Group K] {Ad : Representation k K 𝔤} [IsLieAction Ad]
  {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]

/-- The commuting action on a `(𝔤, K)`-module of the central elements of `K` that act trivially on
`𝔤`. For `K = O(n)` in `GL n ℝ` it contains the action of `-1`. -/
def compactCenter (M : GKModule Ad V) :
    CommutingAction M (Subgroup.center K ⊓ Ad.ker : Subgroup K) where
  ρ := M.ρ.comp (Subgroup.subtype _)
  map_lie a x v := by
    have ha : Ad a = 1 := MonoidHom.mem_ker.mp (Subgroup.mem_inf.mp a.property).2
    simp [M.map_lie, ha]
  map_ρ a b v := by
    have ha : (a : K) * b = b * a :=
      (Subgroup.mem_center_iff.mp (Subgroup.mem_inf.mp a.property).1 b).symm
    simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, ← mul_apply_eq_comp, ← map_mul, ha]

@[simp]
theorem compactCenter_ρ (M : GKModule Ad V) :
    (compactCenter M).ρ = M.ρ.comp (Subgroup.center K ⊓ Ad.ker).subtype :=
  (rfl)

/-- The central elements of `K` that act trivially on `𝔤` commute with every commuting action. -/
theorem commute_compactCenter {M : GKModule Ad V} {G : Type*} [Monoid G] (A : CommutingAction M G)
    (a : (Subgroup.center K ⊓ Ad.ker : Subgroup K)) (g : G) :
    Commute ((compactCenter M).ρ a) (A.ρ g) :=
  LinearMap.ext fun v ↦ by simp [A.map_ρ]

end CompactCenter

variable [Monoid K] {Ad : Representation k K 𝔤} [IsLieAction Ad]
  {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]
  {W : Type*} [AddCommGroup W] [Module k W] [LieRingModule 𝔤 W] [LieModule k 𝔤 W]
  {M : GKModule Ad V} {N : GKModule Ad W}
  {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  {Z : Type*} [Group Z] [IsAlgClosed k]

section Existence

variable (A : CommutingAction M G) (hA : A.IsIrreducible) (hadm : A.IsAdmissible)
  (hG : ∃ J : OpenSubgroup G, IsCompact (J : Set G))
  (C : CommutingAction M Z) (hC : ∀ z g, Commute (C.ρ z) (A.ρ g))

include hA hadm hG hC in
/-- **Existence and uniqueness of the central character.** If `M` is irreducible and admissible for
the joint action of `𝔤`, `K` and `G`, a group acting by operators that commute with the three
actions acts through a unique character. -/
theorem existsUnique_forall_apply_eq_smul : ∃! ω : Z →* kˣ, ∀ z v, C.ρ z v = ω z • v := by
  have h (z : Z) : ∃ c : k, ∀ v, C.ρ z v = c • v :=
    hA.exists_forall_ρ_apply_eq_smul hadm hG C (hC z)
  choose c hc using h
  have := hA.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine ⟨C.ρ.unitHomOfJointEigenvector c v hv fun z ↦ Module.End.mem_eigenspace_iff.2 (hc z v),
    fun z v ↦ by simp [Units.smul_def, hc], fun χ hχ ↦ MonoidHom.ext fun z ↦ Units.ext ?_⟩
  refine smul_left_injective k hv ?_
  simpa [Units.smul_def, hc] using (hχ z v).symm

/-- **The central character** of a `(𝔤, K)`-module that is irreducible and admissible for the joint
action with `G`: the character `ω` through which a group `Z` acts, if it acts by operators that
commute with `𝔤`, `K` and `G`. For the centre of `G` itself, take
`C = A.comp (Subgroup.center G).subtype`. -/
noncomputable def centralCharacter : Z →* kˣ :=
  (A.existsUnique_forall_apply_eq_smul hA hadm hG C hC).choose

variable {A C}

/-- **The group `Z` acts through the central character.** -/
theorem apply_eq_centralCharacter_smul (z : Z) (v : V) :
    C.ρ z v = A.centralCharacter hA hadm hG C hC z • v :=
  (A.existsUnique_forall_apply_eq_smul hA hadm hG C hC).choose_spec.1 z v

/-- **Uniqueness of the central character**: `Z` acts through no other character. -/
theorem eq_centralCharacter_iff {χ : Z →* kˣ} :
    χ = A.centralCharacter hA hadm hG C hC ↔ ∀ z v, C.ρ z v = χ z • v :=
  ⟨fun h ↦ h ▸ apply_eq_centralCharacter_smul hA hadm hG hC,
    (A.existsUnique_forall_apply_eq_smul hA hadm hG C hC).choose_spec.2 χ⟩

/-- The central character at `z` is the scalar by which `z` acts on any single nonzero vector. -/
theorem val_centralCharacter_eq_of_apply_eq_smul {z : Z} {c : k} {v : V} (hv : v ≠ 0)
    (hc : C.ρ z v = c • v) : (A.centralCharacter hA hadm hG C hC z : k) = c :=
  smul_left_injective k hv <| by
    simpa [Units.smul_def] using (apply_eq_centralCharacter_smul hA hadm hG hC z v).symm.trans hc

/-- The kernel of the central character is the stabilizer of any nonzero vector. -/
theorem ker_centralCharacter_eq_stabilizer {v : V} (hv : v ≠ 0) :
    (A.centralCharacter hA hadm hG C hC).ker = C.ρ.stabilizer v := by
  ext z
  rw [MonoidHom.mem_ker, mem_stabilizer]
  refine ⟨fun hz ↦ by simp [apply_eq_centralCharacter_smul hA hadm hG hC, hz], fun hz ↦
    Units.ext (val_centralCharacter_eq_of_apply_eq_smul hA hadm hG hC hv ?_)⟩
  simpa using hz

/-- The kernel of the central character consists of the elements that act trivially. -/
theorem mem_ker_centralCharacter_iff {z : Z} :
    z ∈ (A.centralCharacter hA hadm hG C hC).ker ↔ C.ρ z = 1 := by
  refine ⟨fun hz ↦ LinearMap.ext fun v ↦ ?_, fun hz ↦ ?_⟩
  · rw [apply_eq_centralCharacter_smul hA hadm hG hC, MonoidHom.mem_ker.mp hz, one_smul,
      one_apply_eq_self]
  · have := hA.nontrivial
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    simp [ker_centralCharacter_eq_stabilizer hA hadm hG hC hv, mem_stabilizer, hz]

/-- Restricting the action along a homomorphism `ψ` composes the central character with `ψ`. -/
theorem centralCharacter_comp {Z' : Type*} [Group Z'] (ψ : Z' →* Z) :
    A.centralCharacter hA hadm hG (C.comp ψ) (commute_comp hC ψ) =
      (A.centralCharacter hA hadm hG C hC).comp ψ :=
  ((eq_centralCharacter_iff hA hadm hG _).2 fun z v ↦ by
    simpa using apply_eq_centralCharacter_smul hA hadm hG hC (ψ z) v).symm

/-- **The central character of a smooth action is smooth.** -/
theorem isSmoothCharacter_centralCharacter [TopologicalSpace Z] [C.ρ.IsSmooth] :
    IsSmoothCharacter (A.centralCharacter hA hadm hG C hC) := by
  have := hA.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  rw [isSmoothCharacter_iff, ker_centralCharacter_eq_stabilizer hA hadm hG hC hv]
  exact IsSmooth.isOpen_stabilizer v

/-- **The central character of the centre of `G` is smooth.** More generally, so is that of a
topological group with a continuous homomorphism to `G` whose values are central. -/
theorem isSmoothCharacter_centralCharacter_comp [TopologicalSpace Z] {φ : Z →* G}
    (hφ : Continuous φ) (hφ' : ∀ z, φ z ∈ Subgroup.center G) :
    IsSmoothCharacter (A.centralCharacter hA hadm hG (A.comp φ)
      fun z ↦ A.commute_comp_of_mem_center (hφ' z)) := by
  have := hadm.isSmooth
  have : (A.comp φ).ρ.IsSmooth := A.comp_ρ φ ▸ IsSmooth.comp hφ
  exact isSmoothCharacter_centralCharacter hA hadm hG _

/-- **Comparison with the central character of a function.** Realize `M` by functions on a group `P`
so that a subgroup `Z` of `P` acts by right translation. Then a nonzero function in the realization
has central character `χ` exactly when `χ` is the central character of `M`. -/
theorem hasCentralCharacter_iff_eq_centralCharacter {P : Type*} [Group P] {Z : Subgroup P}
    {C : CommutingAction M Z} (hC : ∀ z g, Commute (C.ρ z) (A.ρ g)) (ι : V →ₗ[k] P → k)
    (hι : ∀ (z : Z) (v : V) (p : P), ι (C.ρ z v) p = ι v (p * z)) {v : V} (hv : ι v ≠ 0)
    {χ : Z →* kˣ} :
    TauCeti.HasCentralCharacter Z χ (ι v) ↔ χ = A.centralCharacter hA hadm hG C hC := by
  have h : TauCeti.HasCentralCharacter Z (A.centralCharacter hA hadm hG C hC) (ι v) :=
    hasCentralCharacter_iff.2 fun z p ↦ by
      rw [← hι, apply_eq_centralCharacter_smul hA hadm hG hC, Units.smul_def, map_smul,
        Pi.smul_apply, smul_eq_mul]
  exact ⟨fun hχ ↦ hχ.character_unique_of_nonzero h hv, fun hχ ↦ hχ ▸ h⟩

end Existence

/-- **Modules with a nonzero intertwiner between them have the same central character.** The
intertwiner has to commute with `Z` only. -/
theorem centralCharacter_eq_of_exists_ne_zero {A : CommutingAction M G} {B : CommutingAction N G}
    (hA : A.IsIrreducible) (hadm : A.IsAdmissible) (hB : B.IsIrreducible)
    (hadm' : B.IsAdmissible) (hG : ∃ J : OpenSubgroup G, IsCompact (J : Set G))
    {C : CommutingAction M Z} {D : CommutingAction N Z}
    (hC : ∀ z g, Commute (C.ρ z) (A.ρ g)) (hD : ∀ z g, Commute (D.ρ z) (B.ρ g))
    (q : IntertwiningMap C.ρ D.ρ) (hq : ∃ v, q v ≠ 0) :
    A.centralCharacter hA hadm hG C hC = B.centralCharacter hB hadm' hG D hD := by
  obtain ⟨v, hv⟩ := hq
  refine MonoidHom.ext fun z ↦ Units.ext ?_
  refine (val_centralCharacter_eq_of_apply_eq_smul hB hadm' hG hD hv ?_).symm
  rw [← IntertwiningMap.isIntertwining, apply_eq_centralCharacter_smul hA hadm hG hC,
    Units.smul_def, map_smul]

/-- **Constituents inherit the central character of the ambient module.** Let `B` be irreducible and
admissible, and let `Z` act on `B` as on a subquotient of an ambient module on which `Z` acts
through a character `χ`. Then `χ` is the central character of `B`. If `Z` maps to the centre of `G`
and `B` is a subquotient of `A` for `G`, use
`TauCeti.GKModule.CommutingAction.IsSubquotientOf.comp`. -/
theorem IsSubquotientOf.centralCharacter_eq {C : CommutingAction M Z} {D : CommutingAction N Z}
    (h : D.IsSubquotientOf C) {B : CommutingAction N G} (hB : B.IsIrreducible)
    (hadm : B.IsAdmissible) (hG : ∃ J : OpenSubgroup G, IsCompact (J : Set G))
    (hD : ∀ z g, Commute (D.ρ z) (B.ρ g)) {χ : Z →* kˣ} (hχ : ∀ z v, C.ρ z v = χ z • v) :
    B.centralCharacter hB hadm hG D hD = χ :=
  ((eq_centralCharacter_iff hB hadm hG hD).2 fun z ↦ h.apply_eq_smul (hχ z)).symm

end TauCeti.GKModule.CommutingAction
