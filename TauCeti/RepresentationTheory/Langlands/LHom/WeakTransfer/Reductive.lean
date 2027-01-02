/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LGroup.InnerTwist
public import TauCeti.RepresentationTheory.Langlands.LHom.WeakTransfer.ChangeOfPinning

/-!
# Weak transfer between reductive groups

Let `G₁` and `G₂` be reductive groups, and let `φ` be an L-homomorphism between their L-groups. Weak
functoriality along `φ`, as defined in
`TauCeti.RepresentationTheory.Langlands.LHom.WeakTransfer.Basic`, is stated for actions of a group
`W` on two affine groups. To read it as a statement about `G₁` and `G₂`, one needs that it does not
depend on the choices in the definition of the L-groups: the absolute root data, the pinned dual
groups and the lifts of the Galois actions. This file proves this: the isomorphisms between the
L-groups for two choices carry weak functoriality for given sets of systems of local classes to weak
functoriality for the transported sets. This holds over every base field, and for dual groups over
every field of characteristic zero.

Inner twists of `G₁` and `G₂` have isomorphic L-groups, and the same statement holds for them. It is
a statement about systems of classes only. The systems of the automorphic representations of a group
and of an inner twist do not correspond to each other in general, so it does not transfer the
principle of functoriality between inner twists.

Over a number field the conditions on ramification in the definition of weak transfer hold at almost
all places, for example for the complex L-groups of two reductive groups. This is shown in
`TauCeti.RepresentationTheory.Langlands.LHom.WeakTransfer.WeilGroup`.

Automorphic representations do not occur, and nothing is claimed about the truth of functoriality.

## Main results

* `TauCeti.Langlands.LHom.exists_isPinnedIso_isWeaklyFunctorial_changeOfPinning_iff`: weak
  functoriality for two choices, and for inner twists, with the systems of classes transported.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §§2 and 15.
* J. Arthur, *The principle of functoriality*, Bull. Amer. Math. Soc. 40 (2003), §4.
-/

public section

noncomputable section

open CategoryTheory TauCeti.GaloisPoints TauCeti.SplitMaximalTorus.RootModel

namespace TauCeti.Langlands.LHom

open LGroup (LocalClasses)

universe u v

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
the L-groups of `G₁'` and `G₂'`, for the transported sets of systems of local classes. By
`TauCeti.SplitMaximalTorus.RootModel.IsPinnedIso.eq` the pinned isomorphisms are unique. -/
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

end TauCeti.Langlands.LHom
