/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LHom.WeakTransfer.GeneralLinear
public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.JointModule

/-!
# Weak functoriality between joint modules of general linear groups

Let `A` and `B` be joint modules of `GL_n` and `GL_m`, for example the modules of automorphic forms
or of cusp forms over a number field. The Satake systems of their irreducible admissible
subquotients are two sets of systems of local classes
(`TauCeti.GKModule.CommutingAction.satakeSystems`). This file treats weak functoriality between
these sets along an L-homomorphism `φ`, for arbitrary homomorphisms `ι v`, subgroups `I v` and
Frobenius elements `Fr v`.

## Main results

* `TauCeti.Langlands.LHom.isWeaklyFunctorial_id_satakeSystems`: weak functoriality along the
  identity.
* `TauCeti.Langlands.LHom.IsWeaklyFunctorial.eventually_isSemisimple_mapConjClass`: if the target
  consists of the Satake systems of `B`, then the images of the classes of the source are semisimple
  at almost all places.
* `TauCeti.Langlands.LHom.isWeaklyFunctorial_satakeSystems_iff`: weak functoriality is the existence
  of weak lifts in the sense of `TauCeti.Langlands.LHom.IsWeakLift`.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §15.
-/

public section

noncomputable section

open CategoryTheory Filter IsDedekindDomain Representation TauCeti.AdelicPoints
  TauCeti.GKModule.CommutingAction
open TauCeti.Langlands.LGroup (LocalClasses)
open TauCeti.GeneralLinear (coordinateHopfAlgebra)

namespace TauCeti.Langlands.LHom

universe u

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R] {F : Type u}
  [Field F] [Algebra R F] [IsFractionRing R F] {n m : ℕ} {W : Type*} [Group W] [TopologicalSpace W]
  {Wl : HeightOneSpectrum R → Type*} [∀ v, Group (Wl v)] [∀ v, TopologicalSpace (Wl v)]
  {ι : ∀ v, Wl v →ₜ* W} {I : ∀ v, Subgroup (Wl v)} [∀ v, (I v).Normal] {Fr : ∀ v, Wl v ⧸ I v}
  {𝔤 K : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [Monoid K] {Ad : Representation ℂ K 𝔤}
  [IsLieAction Ad] {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V]
  [LieModule ℂ 𝔤 V] {M : GKModule Ad V}
  {A : M.CommutingAction (FiniteAdelicPoints R F (coordinateHopfAlgebra F n))}
  {𝔤' K' : Type*} [LieRing 𝔤'] [LieAlgebra ℂ 𝔤'] [Monoid K'] {Ad' : Representation ℂ K' 𝔤'}
  [IsLieAction Ad'] {V' : Type*} [AddCommGroup V'] [Module ℂ V'] [LieRingModule 𝔤' V']
  [LieModule ℂ 𝔤' V'] {N : GKModule Ad' V'}
  {B : N.CommutingAction (FiniteAdelicPoints R F (coordinateHopfAlgebra F m))}

/-- **Weak functoriality along the identity** holds for the Satake systems of a joint module,
because an irreducible admissible joint module has a Satake parameter at almost all places. -/
theorem isWeaklyFunctorial_id_satakeSystems :
    (LHom.id (1 : W →* Aut (coordinateHopfAlgebra ℂ n))).IsWeaklyFunctorial ι I
      (A.satakeSystems (fun v ↦ (ι v : Wl v →* W)) I Fr)
      (A.satakeSystems (fun v ↦ (ι v : Wl v →* W)) I Fr) :=
  isWeaklyFunctorial_id_iff.2 fun _ hc ↦ eventually_exists_nonempty_of_mem_satakeSystems hc

/-- **The images of the classes along a weakly functorial L-homomorphism are semisimple** at almost
all places, if the target consists of the Satake systems of a joint module `B` of `GL_m`. The source
is arbitrary. -/
theorem IsWeaklyFunctorial.eventually_isSemisimple_mapConjClass
    {H : _root_.CommHopfAlgCat.{0} ℂ} {σ : W →* Aut H}
    {φ : LHom σ (1 : W →* Aut (coordinateHopfAlgebra ℂ m))}
    {𝒜 : Set (∀ v, LocalClasses σ (ι v : Wl v →* W) (I v) ℂ)}
    (h : φ.IsWeaklyFunctorial ι I 𝒜 (B.satakeSystems (fun v ↦ (ι v : Wl v →* W)) I Fr))
    {c : ∀ v, LocalClasses σ (ι v : Wl v →* W) (I v) ℂ} (hc : c ∈ 𝒜) :
    ∀ᶠ v in cofinite, ∃ hσ hτ hφ, (c v hσ).Nonempty ∧
      ∀ x ∈ c v hσ, ((φ.atPlace hσ hτ hφ).mapConjClass x).IsSemisimple := by
  obtain ⟨c', hc', hcc'⟩ := isWeaklyFunctorial_iff.1 h c hc
  filter_upwards [isWeakTransfer_iff.1 hcc'] with v hv
  obtain ⟨hσ, hτ, hφ, hne, hm⟩ := isLocalTransfer_iff_exists.1 hv
  exact ⟨hσ, hτ, hφ, hne, fun x hx ↦ isSemisimple_of_mem_satakeSystems hc' (hm hx)⟩

/-- **Weak functoriality between joint modules of general linear groups is the existence of weak
lifts.** It holds along `φ` exactly if for every irreducible admissible subquotient `π` of `A` there
is an irreducible admissible subquotient `P` of `B` such that `φ` is unramified at almost all places
and `P` is a weak lift of `π` along `φ`, where the Frobenius elements at `v` are the images in `W`
of the elements of the class `Fr v`. The subquotients are written as quotients of stable
submodules. -/
theorem isWeaklyFunctorial_satakeSystems_iff
    {φ : LHom (1 : W →* Aut (coordinateHopfAlgebra ℂ n))
      (1 : W →* Aut (coordinateHopfAlgebra ℂ m))} :
    φ.IsWeaklyFunctorial ι I (A.satakeSystems (fun v ↦ (ι v : Wl v →* W)) I Fr)
        (B.satakeSystems (fun v ↦ (ι v : Wl v →* W)) I Fr) ↔
      ∀ U (hU : A.IsStable U) T (hT : (A.submodule U hU).IsStable T),
        ((A.submodule U hU).quotient T hT).IsIrreducibleAdmissibleSubquotientOf A →
        ∃ U', ∃ (hU' : B.IsStable U'), ∃ T', ∃ (hT' : (B.submodule U' hU').IsStable T'),
          ((B.submodule U' hU').quotient T' hT').IsIrreducibleAdmissibleSubquotientOf B ∧
          (∀ᶠ v in cofinite, I v ≤ (φ.comap (ι v)).cocycle.ker) ∧
          φ.IsWeakLift (fun v ↦ ι v '' {w | (w : Wl v ⧸ I v) = Fr v})
            ((A.submodule U hU).quotient T hT).matrixRepresentation
            ((B.submodule U' hU').quotient T' hT').matrixRepresentation := by
  simp only [← isWeakTransfer_satakeClasses_iff]
  rw [isWeaklyFunctorial_iff]
  constructor
  · intro h U hU T hT hX
    obtain ⟨_, hc, hXY⟩ := h _ (mem_satakeSystems_iff.2 ⟨U, hU, T, hT, hX, rfl⟩)
    obtain ⟨U', hU', T', hT', hY, rfl⟩ := mem_satakeSystems_iff.1 hc
    exact ⟨U', hU', T', hT', hY, hXY⟩
  · intro h c hc
    obtain ⟨U, hU, T, hT, hX, rfl⟩ := mem_satakeSystems_iff.1 hc
    obtain ⟨U', hU', T', hT', hY, hXY⟩ := h U hU T hT hX
    exact ⟨_, mem_satakeSystems_iff.2 ⟨U', hU', T', hT', hY, rfl⟩, hXY⟩

end TauCeti.Langlands.LHom
