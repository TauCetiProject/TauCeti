/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.CentralCharacter
public import TauCeti.RepresentationTheory.GKModule.CommutingAction.Schur
public import TauCeti.RepresentationTheory.GKModule.CommutingAction.Twist
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.RepresentationTheory.ScalarAction
import TauCeti.RepresentationTheory.Smooth.Character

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
  (`TauCeti.GKModule.CommutingAction.centerInfKerAction`);
* the centre of the archimedean group, and hence that of the adelic group, acts on automorphic forms
  by right translation. It preserves `K`-finiteness, unlike right translation by a general element
  of the archimedean group.

For a space of functions on a group containing `Z`, on which `Z` acts by right translation, `ω` is
the central character of the functions in the sense of `TauCeti.HasCentralCharacter`.

## Main definitions

* `TauCeti.GKModule.CommutingAction.centralCharacter`: the central character.

## Main statements

* `TauCeti.GKModule.CommutingAction.apply_eq_centralCharacter_smul` and
  `TauCeti.GKModule.CommutingAction.eq_centralCharacter_iff`: `Z` acts through `ω` and through no
  other character.
* `TauCeti.GKModule.CommutingAction.centralCharacter_eq_of_exists_ne_zero`: modules with a nonzero
  intertwiner between them have the same central character.
* `TauCeti.GKModule.CommutingAction.centralCharacter_twist`: twisting multiplies the central
  character by the character of `Z`.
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
  simpa using val_eq_of_forall_apply_eq_smul hχ hv (hc z v)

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
  val_eq_of_forall_apply_eq_smul (apply_eq_centralCharacter_smul hA hadm hG hC) hv hc

/-- The kernel of the central character is the stabilizer of any nonzero vector. -/
theorem ker_centralCharacter_eq_stabilizer {v : V} (hv : v ≠ 0) :
    (A.centralCharacter hA hadm hG C hC).ker = C.ρ.stabilizer v :=
  ker_eq_stabilizer_of_forall_apply_eq_smul (apply_eq_centralCharacter_smul hA hadm hG hC) hv

/-- The kernel of the central character consists of the elements that act trivially. -/
theorem mem_ker_centralCharacter_iff {z : Z} :
    z ∈ (A.centralCharacter hA hadm hG C hC).ker ↔ C.ρ z = 1 := by
  have := hA.nontrivial
  exact mem_ker_iff_of_forall_apply_eq_smul (apply_eq_centralCharacter_smul hA hadm hG hC)

/-- Restricting the action along a homomorphism `ψ` composes the central character with `ψ`. -/
theorem centralCharacter_comp {Z' : Type*} [Group Z'] (ψ : Z' →* Z) :
    A.centralCharacter hA hadm hG (C.comp ψ) (commute_comp hC ψ) =
      (A.centralCharacter hA hadm hG C hC).comp ψ :=
  ((eq_centralCharacter_iff hA hadm hG _).2 fun z v ↦ by
    simpa using apply_eq_centralCharacter_smul hA hadm hG hC (ψ z) v).symm

/-- **The central character of a twist.** Twist the actions of `𝔤`, `K` and `G` by characters, and
the action of `Z` by `η`. This multiplies the central character by `η`. If `Z` is a group mapping to
the centre of `G`, then `η` is the restriction to `Z` of the character of `G`, by
`TauCeti.GKModule.CommutingAction.twist_comp`. -/
theorem centralCharacter_twist {χ : PairCharacter Ad} {ω : G →* kˣ} {η : Z →* kˣ}
    (hA' : (A.twist χ ω).IsIrreducible) (hadm' : (A.twist χ ω).IsAdmissible) :
    (A.twist χ ω).centralCharacter hA' hadm' hG (C.twist χ η) (commute_twist hC) =
      η * A.centralCharacter hA hadm hG C hC :=
  ((eq_centralCharacter_iff hA' hadm' hG _).2 fun z v ↦ LieCharacterTwist.ofTwist_injective <| by
    simp [apply_eq_centralCharacter_smul hA hadm hG hC, Units.smul_def, mul_smul]).symm

/-- **The central character of a smooth action is smooth.** -/
theorem isSmoothCharacter_centralCharacter [TopologicalSpace Z] [C.ρ.IsSmooth] :
    IsSmoothCharacter (A.centralCharacter hA hadm hG C hC) := by
  have := hA.nontrivial
  exact isSmoothCharacter_of_forall_apply_eq_smul (apply_eq_centralCharacter_smul hA hadm hG hC)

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
    A.centralCharacter hA hadm hG C hC = B.centralCharacter hB hadm' hG D hD :=
  q.eq_of_forall_apply_eq_smul (apply_eq_centralCharacter_smul hA hadm hG hC)
    (apply_eq_centralCharacter_smul hB hadm' hG hD) (DFunLike.ne_iff.2 hq)

/-- **Constituents inherit the central character of the ambient module.** Let `B` be irreducible and
admissible, and let `Z` act on `B` as on a subquotient of an ambient module on which `Z` acts
through a character `χ`. Then `χ` is the central character of `B`. If `Z` maps to the centre of `G`
and `B` is a subquotient of `A` for `G`, use
`TauCeti.GKModule.CommutingAction.IsSubquotientOf.comp`. For the central elements of `K` acting
trivially on `𝔤`, use `TauCeti.GKModule.CommutingAction.IsSubquotientOf.centerInfKerAction`. -/
theorem IsSubquotientOf.centralCharacter_eq {C : CommutingAction M Z} {D : CommutingAction N Z}
    (h : D.IsSubquotientOf C) {B : CommutingAction N G} (hB : B.IsIrreducible)
    (hadm : B.IsAdmissible) (hG : ∃ J : OpenSubgroup G, IsCompact (J : Set G))
    (hD : ∀ z g, Commute (D.ρ z) (B.ρ g)) {χ : Z →* kˣ} (hχ : ∀ z v, C.ρ z v = χ z • v) :
    B.centralCharacter hB hadm hG D hD = χ :=
  ((eq_centralCharacter_iff hB hadm hG hD).2 fun z w ↦ by
    simpa only [Units.smul_def] using h.apply_eq_smul (c := (χ z : k))
      (fun v ↦ by rw [hχ, Units.smul_def]) w).symm

end TauCeti.GKModule.CommutingAction
