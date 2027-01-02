/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LGroup.InnerTwist
public import TauCeti.RepresentationTheory.Langlands.LHom.Unramified.PinnedAction
public import TauCeti.RepresentationTheory.Langlands.LHom.WeakTransfer.ChangeOfPinning

/-!
# Weak transfer between reductive groups

Let `G₁` and `G₂` be reductive groups, and let `φ` be an L-homomorphism between their L-groups. Weak
functoriality along `φ`, as defined in
`TauCeti.RepresentationTheory.Langlands.LHom.WeakTransfer.Basic`, is stated for actions of a group
`W` on two affine groups. This file shows two facts that are needed to read it as a statement about
`G₁` and `G₂`.

* It does not depend on the choices in the definition of the L-groups: the absolute root data, the
  pinned dual groups and the lifts of the Galois actions. More generally, it does not change if the
  two reductive groups are replaced by inner twists, whose L-groups are the same. This holds over
  every base field, and for dual groups over every field of characteristic zero.
* Over a number field, for the Weil form of the L-groups and the local Weil maps, the conditions on
  ramification in the definition of weak transfer hold at almost all places. So weak transfer is a
  condition on the classes only, and every system that has classes at almost all places has a weak
  transfer as a system of classes.

Automorphic representations do not occur, and nothing is claimed about the truth of functoriality.

## Main results

* `TauCeti.Langlands.LHom.exists_isPinnedIso_isWeaklyFunctorial_changeOfPinning_iff`: independence
  of the choices and of inner twists.
* `TauCeti.Langlands.LHom.isWeakTransfer_localWeilMap_iff`: weak transfer over a number field
  without conditions on ramification.
* `TauCeti.Langlands.LHom.exists_isWeakTransfer_localWeilMap_iff`: existence of weak transfers as
  systems of classes.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §§2 and 15.
* J. Arthur, *The principle of functoriality*, Bull. Amer. Math. Soc. 40 (2003), §4.
-/

public section

noncomputable section

open CategoryTheory Filter IsDedekindDomain NumberField TauCeti.ClassFieldTheory
  TauCeti.GaloisPoints TauCeti.SplitMaximalTorus.RootModel

namespace TauCeti.Langlands.LHom

open LGroup (LocalClasses)

universe u v

/-! ### Independence of the choices -/

section InnerTwist

variable {k : Type v} [Field k] {G₁ G₁' G₂ G₂' : FiniteTypeCommHopfAlgCat.{v, v} k}
  {ι₁ X₁ Y₁ ι₁' X₁' Y₁' ι₂ X₂ Y₂ ι₂' X₂' Y₂' : Type*} [AddCommGroup X₁] [AddCommGroup Y₁]
  [AddCommGroup X₁'] [AddCommGroup Y₁'] [AddCommGroup X₂] [AddCommGroup Y₂] [AddCommGroup X₂']
  [AddCommGroup Y₂'] {D₁ : AbsoluteRootData G₁ ι₁ X₁ Y₁} {D₁' : AbsoluteRootData G₁' ι₁' X₁' Y₁'}
  {D₂ : AbsoluteRootData G₂ ι₂ X₂ Y₂} {D₂' : AbsoluteRootData G₂' ι₂' X₂' Y₂'}
  {ψ₁ : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G₁'.obj ≅
    CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G₁.obj}
  {ψ₂ : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G₂'.obj ≅
    CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G₂.obj}
  {E : Type u} [Field E] [CharZero E] [TopologicalSpace E] [IsTopologicalSemiring E]
  {H₁ H₁' H₂ H₂' : _root_.CommHopfAlgCat.{u} E} [Algebra.FiniteType E H₁] [Algebra.Smooth E H₁]
  [Algebra.FiniteType E H₁'] [Algebra.Smooth E H₁'] [Algebra.FiniteType E H₂] [Algebra.Smooth E H₂]
  [Algebra.FiniteType E H₂'] [Algebra.Smooth E H₂'] {r s : ℕ} {p₁ : Pinning E H₁ r}
  {p₁' : Pinning E H₁' r} {p₂ : Pinning E H₂ s} {p₂' : Pinning E H₂' s}
  {N₁ : p₁.torus.RootModel p₁.borel D₁.base.flip}
  {N₁' : p₁'.torus.RootModel p₁'.borel D₁'.base.flip}
  {N₂ : p₂.torus.RootModel p₂.borel D₂.base.flip}
  {N₂' : p₂'.torus.RootModel p₂'.borel D₂'.base.flip}
  {W : Type*} [Group W] [TopologicalSpace W] {f : W →* Field.absoluteGaloisGroup k} {P : Type*}
  {Wl : P → Type*} [∀ v, Group (Wl v)] [∀ v, TopologicalSpace (Wl v)] {ι : ∀ v, Wl v →ₜ* W}
  {I : ∀ v, Subgroup (Wl v)} [∀ v, (I v).Normal]

/-- **Weak functoriality between two reductive groups does not depend on the choice of the
L-groups.** Let `G₁'` and `G₂'` be inner twists of the reductive groups `G₁` and `G₂` over a field
`k`, for example `G₁` and `G₂` themselves with the identities. Choose absolute root data, pinned
dual groups over a field `E` of characteristic zero and lifts of the Galois actions for the four
groups. Then there are pinned isomorphisms of the dual groups over the canonical equivalences of the
dual based root data. For every L-homomorphism `φ` between the L-groups of `G₁` and `G₂`, they carry
weak functoriality along `φ` to weak functoriality along the corresponding L-homomorphism between
the L-groups of `G₁'` and `G₂'`. By `TauCeti.SplitMaximalTorus.RootModel.IsPinnedIso.eq` the pinned
isomorphisms are unique. -/
theorem exists_isPinnedIso_isWeaklyFunctorial_changeOfPinning_iff (hψ₁ : IsInnerTwist ψ₁)
    (hψ₂ : IsInnerTwist ψ₂)
    (L₁ : N₁.PinnedAction (D₁.base.dualGaloisAction (D₁.basedGaloisAction.comp f)))
    (L₁' : N₁'.PinnedAction (D₁'.base.dualGaloisAction (D₁'.basedGaloisAction.comp f)))
    (L₂ : N₂.PinnedAction (D₂.base.dualGaloisAction (D₂.basedGaloisAction.comp f)))
    (L₂' : N₂'.PinnedAction (D₂'.base.dualGaloisAction (D₂'.basedGaloisAction.comp f))) :
    ∃ (e₁ : H₁ ≅ H₁') (e₂ : H₂ ≅ H₂')
      (h₁ : N₁.IsPinnedIso N₁' (RootPairing.Equiv.symm _ _ (D₁.comparison D₁' ψ₁).flip) e₁)
      (h₂ : N₂.IsPinnedIso N₂' (RootPairing.Equiv.symm _ _ (D₂.comparison D₂' ψ₂).flip) e₂),
      ∀ (φ : LHom L₁.coordinate L₂.coordinate)
        (𝒜 : Set (∀ v, LocalClasses L₁.coordinate (ι v : Wl v →* W) (I v) E))
        (ℬ : Set (∀ v, LocalClasses L₂.coordinate (ι v : Wl v →* W) (I v) E)),
        (changeOfPinning h₁ L₁ L₁' (D₁.dualGaloisAction_comp_eq_autCongr D₁' hψ₁ f) h₂ L₂ L₂'
          (D₂.dualGaloisAction_comp_eq_autCongr D₂' hψ₂ f) φ).IsWeaklyFunctorial ι I
          ((fun c v ↦ .changeOfPinning h₁ L₁ L₁'
            (D₁.dualGaloisAction_comp_eq_autCongr D₁' hψ₁ f) (ι v : Wl v →* W) (I v) E
              (c v)) '' 𝒜)
          ((fun c v ↦ .changeOfPinning h₂ L₂ L₂'
            (D₂.dualGaloisAction_comp_eq_autCongr D₂' hψ₂ f) (ι v : Wl v →* W) (I v) E
              (c v)) '' ℬ) ↔
          φ.IsWeaklyFunctorial ι I 𝒜 ℬ := by
  obtain ⟨e₁, h₁, -⟩ := LGroup.existsUnique_isPinnedIso_comparison N₁ N₁' ψ₁
  obtain ⟨e₂, h₂, -⟩ := LGroup.existsUnique_isPinnedIso_comparison N₂ N₂' ψ₂
  exact ⟨e₁, e₂, h₁, h₂, fun _ _ _ ↦ isWeaklyFunctorial_changeOfPinning_iff ..⟩

end InnerTwist

/-! ### The places of a number field -/

section NumberField

variable {F : Type} [Field F] [NumberField F] {f : GlobalWeilGroup F →* Field.absoluteGaloisGroup F}
  {G₁ G₂ : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι₁ X₁ Y₁ ι₂ X₂ Y₂ : Type*} [AddCommGroup X₁]
  [AddCommGroup Y₁] [AddCommGroup X₂] [AddCommGroup Y₂] {D₁ : AbsoluteRootData G₁ ι₁ X₁ Y₁}
  {D₂ : AbsoluteRootData G₂ ι₂ X₂ Y₂} {E : Type u} [NormedCommRing E] [NormSMulClass ℤ E]
  [IsDomain E] {H₁ H₂ : _root_.CommHopfAlgCat.{u} E} [Algebra.Smooth E H₁] [Algebra.Smooth E H₂]
  {r₁ r₂ : ℕ} {p₁ : Pinning E H₁ r₁} {p₂ : Pinning E H₂ r₂}
  {N₁ : p₁.torus.RootModel p₁.borel D₁.base.flip} {N₂ : p₂.torus.RootModel p₂.borel D₂.base.flip}
  {L₁ : N₁.PinnedAction (D₁.base.dualGaloisAction (D₁.basedGaloisAction.comp f))}
  {L₂ : N₂.PinnedAction (D₂.base.dualGaloisAction (D₂.basedGaloisAction.comp f))}
  {φ : LHom L₁.coordinate L₂.coordinate}
  {j : ∀ v : HeightOneSpectrum (𝓞 F),
    SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)}
  {c : ∀ v, LocalClasses L₁.coordinate ((j v).localWeilMap : _ →* GlobalWeilGroup F)
    (weilDegree (v.adicCompletion F)).ker E}
  {d : ∀ v, LocalClasses L₂.coordinate ((j v).localWeilMap : _ →* GlobalWeilGroup F)
    (weilDegree (v.adicCompletion F)).ker E}

variable (j φ) in
/-- At almost all places, inertia, as the kernel of the degree of the local Weil group, acts
trivially on both dual groups, and `φ` is unramified. -/
private theorem eventually_ker_weilDegree_le (hf : Continuous f) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite,
      (weilDegree (v.adicCompletion F)).ker ≤
          (L₁.coordinate.comp ((j v).localWeilMap : _ →* GlobalWeilGroup F)).ker ∧
        (weilDegree (v.adicCompletion F)).ker ≤
          (L₂.coordinate.comp ((j v).localWeilMap : _ →* GlobalWeilGroup F)).ker ∧
        (weilDegree (v.adicCompletion F)).ker ≤ (φ.comap (j v).localWeilMap).cocycle.ker := by
  filter_upwards [
    eventually_range_inertiaToWeil_le_ker_coordinate_and_le_ker_cocycle_comap_localWeilMap
      D₁ D₂ L₁ L₂ φ hf] with v hv
  simpa only [range_inertiaToWeil, ker_weilDegree] using hv (j v)

/-- **Weak transfer between reductive groups over a number field is a condition on the classes
only.** Inertia acts trivially on the dual groups and the L-homomorphism is unramified at almost all
places, so the conditions on ramification in the definition of weak transfer hold automatically. The
inertia group is given as the kernel of the degree of the local Weil group. -/
theorem isWeakTransfer_localWeilMap_iff (hf : Continuous f) :
    φ.IsWeakTransfer (fun v ↦ (j v).localWeilMap) (fun v ↦ (weilDegree (v.adicCompletion F)).ker)
        c d ↔
      ∀ᶠ v in cofinite, ∀ h₁ h₂ h, (c v h₁).Nonempty ∧
        Set.MapsTo (φ.atPlace (ι := (j v).localWeilMap) h₁ h₂ h).mapConjClass (c v h₁) (d v h₂) :=
  have h := eventually_ker_weilDegree_le φ j hf
  isWeakTransfer_iff_of_eventually (h.mono fun _ h ↦ h.1) (h.mono fun _ h ↦ h.2.1)
    (h.mono fun _ h ↦ h.2.2)

/-- **Every system of classes has a weak transfer as a system of classes**: for reductive groups
over a number field, a system for the source has a weak transfer along `φ` exactly if it has classes
at almost all places. So ramification is never an obstruction to functoriality. The remaining
assertion of the principle of functoriality is that the transfer comes from an automorphic
representation. -/
theorem exists_isWeakTransfer_localWeilMap_iff (hf : Continuous f) :
    (∃ d, φ.IsWeakTransfer (fun v ↦ (j v).localWeilMap)
        (fun v ↦ (weilDegree (v.adicCompletion F)).ker) c d) ↔
      ∀ᶠ v in cofinite, ∃ h₁, (c v h₁).Nonempty :=
  have h := eventually_ker_weilDegree_le φ j hf
  exists_isWeakTransfer_iff (h.mono fun _ h ↦ h.2.1) (h.mono fun _ h ↦ h.2.2)

end NumberField

end TauCeti.Langlands.LHom
