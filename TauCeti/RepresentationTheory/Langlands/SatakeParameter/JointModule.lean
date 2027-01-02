/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Basic
public import TauCeti.RepresentationTheory.GKModule.CommutingAction.Equivalence
public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.LocalClasses
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ValuationSubring
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.SphericalCharacter
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# The Satake systems of the constituents of a joint module of `GL_n`

Let `F` be a number field. An automorphic representation of `GL_n` is an irreducible admissible
subquotient `π` of the joint module of automorphic forms: a `(𝔤, K)`-module with a commuting action
of the finite adelic points of the algebraic group `GL_n`. At every finite place `v` the
representation `π` has a set of Satake classes (`TauCeti.Langlands.satakeClasses`), with one element
if the Hecke algebra of `(GL_n(F_v), GL_n(𝒪_v))` acts on the nonzero space of `GL_n(𝒪_v)`-fixed
vectors through a character, and with none otherwise. The family of these sets is the *Satake
system* of `π`.

This file defines the set of Satake systems of all irreducible admissible subquotients of a joint
module of `GL_n`. For the module of automorphic forms, these are the systems between which
Langlands' principle of functoriality predicts a transfer. The factorization `π = ⊗ π_v` is not
used: a matrix over `F_v` acts on `π` through the embedding of `GL_n(F_v)` in `GL_n(𝔸_f)`.

## Main definitions

* `TauCeti.GKModule.CommutingAction.satakeSystem`: the Satake system of a joint module.
* `TauCeti.GKModule.CommutingAction.satakeSystems`: the set of Satake systems of the irreducible
  admissible subquotients of a joint module.

## Main results

* `TauCeti.GKModule.CommutingAction.IsIrreducible.eventually_exists_hasSatakeParameterAt`: an
  irreducible admissible joint module of `GL_n` has a Satake parameter at almost all places.
* `TauCeti.GKModule.CommutingAction.IsIrreducibleAdmissibleSubquotientOf.satakeSystem_mem`:
  the Satake system of every irreducible admissible subquotient, in any universe, belongs to the
  set.
* `TauCeti.GKModule.CommutingAction.IsSubquotientOf.satakeSystems_subset`: the Satake systems of a
  subquotient are among those of the joint module.
* `TauCeti.GKModule.CommutingAction.conj_satakeSystems`: the set does not depend on the choice of
  the local homomorphisms in their conjugacy classes.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §10.
* D. Flath, *Decomposition of representations into tensor products*, Proc. Sympos. Pure Math. 33,
  Part 1 (1979), 179–183.
-/

public section

noncomputable section

open CategoryTheory Filter IsDedekindDomain Matrix Representation TauCeti.AdelicPoints
  TauCeti.Langlands
open TauCeti.GeneralLinear (coordinateHopfAlgebra pointsMulEquiv pointsContinuousMulEquiv
  pointsContinuousMulEquiv_symm_apply)
open TauCeti.Langlands.LGroup (LocalClasses)

namespace TauCeti.GKModule.CommutingAction

universe u

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R] {F : Type u}
  [Field F] [Algebra R F] [IsFractionRing R F] {n : ℕ} {W : Type*} [Group W]
  {Wl : HeightOneSpectrum R → Type*} [∀ v, Group (Wl v)] (ι ι' : ∀ v, Wl v →* W)
  (I : ∀ v, Subgroup (Wl v)) [∀ v, (I v).Normal] (Fr : ∀ v, Wl v ⧸ I v)
  {𝔤 K : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [Monoid K] {Ad : Representation ℂ K 𝔤}
  [IsLieAction Ad] {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V]
  [LieModule ℂ 𝔤 V] {M : GKModule Ad V}
  (A : M.CommutingAction (FiniteAdelicPoints R F (coordinateHopfAlgebra F n)))
  {V' : Type*} [AddCommGroup V'] [Module ℂ V'] [LieRingModule 𝔤 V'] [LieModule ℂ 𝔤 V']
  {N : GKModule Ad V'} {B : N.CommutingAction (FiniteAdelicPoints R F (coordinateHopfAlgebra F n))}

/-- The representation of the matrix group `GL_n(𝔸_f)` on a joint module of the algebraic group
`GL_n`. -/
abbrev matrixRepresentation : Representation ℂ (GL (Fin n) (FiniteAdeleRing R F)) V :=
  A.ρ.comp ((pointsMulEquiv (R := F) (A := FiniteAdeleRing R F) n).symm :
    GL (Fin n) (FiniteAdeleRing R F) →* FiniteAdelicPoints R F (coordinateHopfAlgebra F n))

/-! ### Almost all places -/

/-- **Almost all places are unramified**: an irreducible admissible joint module of `GL_n` has a
Satake parameter at almost all places. -/
theorem IsIrreducible.eventually_exists_hasSatakeParameterAt (hB : B.IsIrreducible)
    (hadm : B.IsAdmissible) :
    ∀ᶠ v in cofinite, ∃ t, B.matrixRepresentation.HasSatakeParameterAt v t := by
  classical
  let φ : GL (Fin n) (FiniteAdeleRing R F) →* FiniteAdelicPoints R F (coordinateHopfAlgebra F n) :=
    ((pointsMulEquiv (R := F) (A := FiniteAdeleRing R F) n).symm : _ →* _)
  let e := (pointsContinuousMulEquiv (k := F) (R := FiniteAdeleRing R F) n).symm
  have hφ : ⇑φ = e := funext fun g ↦ (pointsContinuousMulEquiv_symm_apply n g).symm
  have hφs : Function.Surjective φ := (pointsMulEquiv n).symm.surjective
  have h := (hB.comp hφs).eventually_existsUnique_hasSphericalCharacter_generalLinearGroup
    (hadm.comp (hφ ▸ e.toHomeomorph.continuous) (hφ ▸ e.toHomeomorph.isOpenMap))
  refine h.mono fun v hv ↦ exists_hasSatakeParameterAt_iff.2 ?_
  have hi : ((FiniteAdeleRing.generalLinearGroupContinuousMulEquiv R F (Fin n)).symm :
      RestrictedProductGL R F (Fin n) →* GL (Fin n) (FiniteAdeleRing R F)).comp
        (RestrictedProduct.mulSingleMonoidHom _ v) = FiniteAdeleRing.ofAdicCompletionGL F v :=
    MonoidHom.ext fun g ↦ by simp [ContinuousMulEquiv.symm_apply_eq]
  rw [hi, ← ValuationSubring.map_algebraMap_eq_map_subtype] at hv
  simp only [comp_ρ] at hv
  exact hv.exists

/-! ### Satake systems -/

/-- **The Satake system of a joint module** of `GL_n`: the family of its sets of Satake classes at
the finite places `v`, for the homomorphisms `ι v`, the subgroups `I v` and the elements `Fr v`. -/
abbrev satakeSystem : ∀ v, LocalClasses (1 : W →* Aut (coordinateHopfAlgebra ℂ n)) (ι v) (I v) ℂ :=
  fun v ↦ satakeClasses (ι v) (I v) (Fr v) A.matrixRepresentation v

/-- **The Satake systems of the constituents of a joint module** `A` of `GL_n`: the Satake systems
of its irreducible admissible subquotients. Every subquotient is equivalent to a quotient `U / T` of
stable submodules, so these suffice; see `IsIrreducibleAdmissibleSubquotientOf.satakeSystem_mem` for
all subquotients. -/
def satakeSystems :
    Set (∀ v, LocalClasses (1 : W →* Aut (coordinateHopfAlgebra ℂ n)) (ι v) (I v) ℂ) :=
  {c | ∃ (U : GKSubmodule M) (hU : A.IsStable U) (T : GKSubmodule (M.submodule U))
    (hT : (A.submodule U hU).IsStable T),
      ((A.submodule U hU).quotient T hT).IsIrreducibleAdmissibleSubquotientOf A ∧
        ((A.submodule U hU).quotient T hT).satakeSystem ι I Fr = c}

variable {ι ι' I Fr A}

/-- The definition of the set of Satake systems. -/
theorem mem_satakeSystems_iff
    {c : ∀ v, LocalClasses (1 : W →* Aut (coordinateHopfAlgebra ℂ n)) (ι v) (I v) ℂ} :
    c ∈ A.satakeSystems ι I Fr ↔
      ∃ (U : GKSubmodule M) (hU : A.IsStable U) (T : GKSubmodule (M.submodule U))
        (hT : (A.submodule U hU).IsStable T),
          ((A.submodule U hU).quotient T hT).IsIrreducibleAdmissibleSubquotientOf A ∧
            ((A.submodule U hU).quotient T hT).satakeSystem ι I Fr = c :=
  .rfl

variable (ι I Fr) in
/-- Equivalent joint modules have the same Satake system. -/
theorem IsEquivalent.satakeSystem_eq (h : B.IsEquivalent A) :
    B.satakeSystem ι I Fr = A.satakeSystem ι I Fr := by
  obtain ⟨e⟩ := h.nonempty_equiv
  ext1 v
  exact (e.res _).satakeClasses_eq ..

variable (ι I Fr) in
/-- **The Satake system of every irreducible admissible subquotient of `A`**, in any universe,
belongs to the Satake systems of `A`. -/
theorem IsIrreducibleAdmissibleSubquotientOf.satakeSystem_mem
    (h : B.IsIrreducibleAdmissibleSubquotientOf A) :
    B.satakeSystem ι I Fr ∈ A.satakeSystems ι I Fr := by
  obtain ⟨U, hU, T, hT, he⟩ := h.isSubquotientOf.exists_isEquivalent_quotient
  exact ⟨U, hU, T, hT, he.isIrreducibleAdmissibleSubquotientOf_iff.2 h,
    he.satakeSystem_eq ι I Fr⟩

variable (ι I Fr) in
/-- **The Satake systems of a subquotient** of `A` are Satake systems of `A`. -/
theorem IsSubquotientOf.satakeSystems_subset (h : B.IsSubquotientOf A) :
    B.satakeSystems ι I Fr ⊆ A.satakeSystems ι I Fr := by
  rintro _ ⟨U, hU, T, hT, hX, rfl⟩
  exact IsIrreducibleAdmissibleSubquotientOf.satakeSystem_mem ι I Fr
    ⟨hX.isIrreducible, hX.isAdmissible, hX.isSubquotientOf.trans h⟩

variable (ι I Fr) in
/-- Equivalent joint modules have the same Satake systems. -/
theorem IsEquivalent.satakeSystems_eq (h : B.IsEquivalent A) :
    B.satakeSystems ι I Fr = A.satakeSystems ι I Fr :=
  (h.isSubquotientOf.satakeSystems_subset ι I Fr).antisymm
    (h.symm.isSubquotientOf.satakeSystems_subset ι I Fr)

/-- **Almost all places are unramified** for the Satake systems of a joint module. -/
theorem eventually_exists_nonempty_of_mem_satakeSystems
    {c : ∀ v, LocalClasses (1 : W →* Aut (coordinateHopfAlgebra ℂ n)) (ι v) (I v) ℂ}
    (hc : c ∈ A.satakeSystems ι I Fr) : ∀ᶠ v in cofinite, ∃ h, (c v h).Nonempty := by
  obtain ⟨U, hU, T, hT, h, rfl⟩ := hc
  filter_upwards [h.isIrreducible.eventually_exists_hasSatakeParameterAt h.isAdmissible] with v hv
  exact ⟨fun _ _ ↦ by simp, satakeClasses_nonempty_iff.2 hv⟩

/-- **The Satake systems of a joint module have at most one class at each place.** -/
theorem subsingleton_of_mem_satakeSystems
    {c : ∀ v, LocalClasses (1 : W →* Aut (coordinateHopfAlgebra ℂ n)) (ι v) (I v) ℂ}
    (hc : c ∈ A.satakeSystems ι I Fr) {v} {h} : (c v h).Subsingleton := by
  obtain ⟨_, _, _, _, _, rfl⟩ := hc
  exact subsingleton_satakeClasses

/-- The classes in the Satake systems of a joint module are semisimple. -/
theorem isSemisimple_of_mem_satakeSystems
    {c : ∀ v, LocalClasses (1 : W →* Aut (coordinateHopfAlgebra ℂ n)) (ι v) (I v) ℂ}
    (hc : c ∈ A.satakeSystems ι I Fr) {v} {h} {x} (hx : x ∈ c v h) : x.IsSemisimple := by
  obtain ⟨_, _, _, _, _, rfl⟩ := hc
  exact isSemisimple_of_mem_satakeClasses hx

/-- **The Satake systems do not depend on the choice of the homomorphisms `ι v`** in their conjugacy
classes: the transports of the systems for `ι` are the systems for `ι'`. -/
theorem conj_satakeSystems {u : HeightOneSpectrum R → W}
    (hι : ∀ v w, ι' v w = u v * ι v w * (u v)⁻¹) :
    (fun c v ↦ (c v).conj (hι v)) '' A.satakeSystems ι I Fr = A.satakeSystems ι' I Fr := by
  ext c
  simp only [Set.mem_image, mem_satakeSystems_iff]
  have key {U hU T hT} : (fun v ↦ (((A.submodule U hU).quotient T hT).satakeSystem ι I Fr v).conj
      (hι v)) = ((A.submodule U hU).quotient T hT).satakeSystem ι' I Fr :=
    funext fun v ↦ conj_satakeClasses (hι v)
  constructor
  · rintro ⟨_, ⟨U, hU, T, hT, h, rfl⟩, rfl⟩
    exact ⟨U, hU, T, hT, h, key.symm⟩
  · rintro ⟨U, hU, T, hT, h, rfl⟩
    exact ⟨_, ⟨U, hU, T, hT, h, rfl⟩, key⟩

end TauCeti.GKModule.CommutingAction
