/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.InnerTwist
public import TauCeti.RepresentationTheory.Langlands.LGroup.ChangeOfPinning
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.IsomorphismTheorem

/-!
# Inner twists have the same L-group

Let `G` and `G'` be reductive groups over a field `k`, and let `ψ : G ≃ G'` be an inner twist: an
isomorphism over an algebraic closure that every absolute Galois automorphism changes by an inner
automorphism. Then the dual based root data of `G` and `G'` are canonically equivalent, and the
equivalence commutes with the Galois actions. So the L-groups of `G` and `G'` are isomorphic. This
file gives the isomorphism.

The L-groups are formed with a group `W` that maps to the absolute Galois group, for instance the
Galois group itself or a Weil group. The dual groups are pinned groups over a domain `R` of
characteristic zero with root models for the dual based root data, and the actions of `W` are lifts
of the dual Galois actions. A pinned isomorphism of the dual groups over the canonical equivalence
gives the isomorphism of L-groups. If `R` is a field, for instance `ℂ` or an algebraic closure of
`ℚ_ℓ`, then such a pinned isomorphism exists by the isomorphism theorem.

The isomorphism depends on `ψ` only up to inner automorphisms of `G`, and it is compatible with
composition of inner twists. It does depend on `ψ`: if `ψ` is changed by an outer automorphism of
`G` over `k`, then the isomorphism changes by an automorphism of the L-group.

## Main definitions

* `TauCeti.Langlands.LGroup.innerTwistEquiv`: the isomorphism of L-groups of an inner twist.

## Main results

* `TauCeti.Langlands.LGroup.innerTwistEquiv_trans_conjIso`: changing `ψ` by an inner automorphism
  does not change the isomorphism.
* `TauCeti.Langlands.LGroup.innerTwistEquiv_self`, `TauCeti.Langlands.LGroup.innerTwistEquiv_symm`
  and `TauCeti.Langlands.LGroup.innerTwistEquiv_trans`: compatibility with identities, inverses and
  composition.
* `TauCeti.Langlands.LGroup.existsUnique_isPinnedIso_comparison`: the pinned isomorphism of dual
  groups, if these are defined over a field `R` of characteristic zero.
* `TauCeti.Langlands.LGroup.exists_continuousMulEquiv_of_isInnerTwist`: inner twists have isomorphic
  L-groups, if the dual groups are defined over a field `R` of characteristic zero. The base field
  `k` is arbitrary.

## References

* A. Borel, *Automorphic L-functions*, §2.
* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations
  and Galois representations*, arXiv:1009.0785v3, §2.1.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.GaloisPoints TauCeti.SplitMaximalTorus.RootModel

namespace TauCeti.Langlands.LGroup

universe u v

variable {k : Type v} [Field k] {G G' G'' : FiniteTypeCommHopfAlgCat.{v, v} k}
  {ι X Y ι' X' Y' ι'' X'' Y'' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] [AddCommGroup X''] [AddCommGroup Y''] {D : AbsoluteRootData G ι X Y}
  {D' : AbsoluteRootData G' ι' X' Y'} {D'' : AbsoluteRootData G'' ι'' X'' Y''}
  {ψ : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G'.obj ≅
    CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G.obj}
  {ψ' : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G''.obj ≅
    CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G'.obj}
  {W : Type*} [Group W] {φ : W →* Field.absoluteGaloisGroup k}

section Domain

variable {R : Type u} [CommRing R] [IsDomain R] [CharZero R]
  {H H' H'' : _root_.CommHopfAlgCat.{u} R}
  [Algebra.FiniteType R H] [Algebra.FiniteType R H'] [Algebra.FiniteType R H'']
  [Algebra.Smooth R H] [Algebra.Smooth R H'] [Algebra.Smooth R H''] {r : ℕ} {p : Pinning R H r}
  {p' : Pinning R H' r} {p'' : Pinning R H'' r} {N : p.torus.RootModel p.borel D.base.flip}
  {N' : p'.torus.RootModel p'.borel D'.base.flip}
  {N'' : p''.torus.RootModel p''.borel D''.base.flip} {e : H ≅ H'} {e' : H' ≅ H''} {f₀ : H ≅ H}
  {f : H ≅ H'} {f' : H ≅ H''} (K : Type*) [CommRing K] [Algebra R K] (hψ : IsInnerTwist ψ)
  (hψ' : IsInnerTwist ψ')
  (he : N.IsPinnedIso N' (RootPairing.Equiv.symm _ _ (D.comparison D' ψ).flip) e)
  (he' : N'.IsPinnedIso N'' (RootPairing.Equiv.symm _ _ (D'.comparison D'' ψ').flip) e')
  (L : N.PinnedAction ((D.base.dualGaloisAction D.basedGaloisAction).comp φ))
  (L' : N'.PinnedAction ((D'.base.dualGaloisAction D'.basedGaloisAction).comp φ))
  (L'' : N''.PinnedAction ((D''.base.dualGaloisAction D''.basedGaloisAction).comp φ))

/-- **Inner twists have the same L-group.** Let `ψ : G ≃ G'` be an inner twist, and let `e` be a
pinned isomorphism of the dual groups over the canonical equivalence of the dual based root data.
This is the isomorphism of the L-groups of `G` and `G'` which `e` induces on the dual groups and
which is the identity on `W`. It is a case of `TauCeti.Langlands.LGroup.changeOfPinning`, whose
lemmas compute it. -/
abbrev innerTwistEquiv : LGroup L.coordinate K ≃* LGroup L'.coordinate K :=
  changeOfPinning K he L L' fun w ↦
    (D.autCongr_comparison_dualGaloisAction_of_isInnerTwist D' hψ (φ w)).symm

/-- **The isomorphism of L-groups depends on the inner twist only up to inner automorphisms** of
`G`: `ψ` and `ψ ∘ Ad(g)` give the same one. -/
theorem innerTwistEquiv_trans_conjIso (g : GaloisPoints k G.obj (AlgebraicClosure k))
    (hf : N.IsPinnedIso N'
      (RootPairing.Equiv.symm _ _ (D.comparison D' (ψ ≪≫ conjIso g)).flip) f) :
    innerTwistEquiv K ((isInnerTwist_conjIso g).trans hψ) hf L L' =
      innerTwistEquiv K hψ he L L' := by
  rw [AbsoluteRootData.comparison_trans_conjIso] at hf
  obtain rfl := he.eq hf
  exact MulEquiv.ext fun x ↦ SemidirectProduct.ext (by simp) (by simp)

/-- **The isomorphisms of L-groups of inner twists compose.** -/
theorem innerTwistEquiv_trans
    (hf : N.IsPinnedIso N'' (RootPairing.Equiv.symm _ _ (D.comparison D'' (ψ' ≪≫ ψ)).flip) f') :
    (innerTwistEquiv K hψ he L L').trans (innerTwistEquiv K hψ' he' L' L'') =
      innerTwistEquiv K (hψ.trans hψ') hf L L'' := by
  rw [← D.comp_comparison D' D'', RootPairing.Equiv.flip_comp, RootPairing.Equiv.symm_comp] at hf
  obtain rfl := (he.trans he').eq hf
  exact MulEquiv.ext fun x ↦ SemidirectProduct.ext (by simp [BialgHom.mapDomain_comp]) (by simp)

/-- **The identity of `G` gives the identity of the L-group.** -/
theorem innerTwistEquiv_self
    (hf : N.IsPinnedIso N
      (RootPairing.Equiv.symm _ _ (D.comparison D (.refl _)).flip) f₀) :
    innerTwistEquiv K (isInnerTwist_refl _ _) hf L L = .refl _ := by
  rw [AbsoluteRootData.comparison_self, RootPairing.Equiv.flip_id] at hf
  obtain rfl := (IsPinnedIso.refl N).symm.eq hf
  exact MulEquiv.ext fun x ↦ SemidirectProduct.ext (by simp) (by simp)

/-- **The inverse of the isomorphism of L-groups of an inner twist is that of the inverse inner
twist.** -/
theorem innerTwistEquiv_symm {f : H' ≅ H}
    (hf : N'.IsPinnedIso N (RootPairing.Equiv.symm _ _ (D'.comparison D ψ.symm).flip) f) :
    (innerTwistEquiv K hψ he L L').symm = innerTwistEquiv K hψ.symm hf L' L := by
  rw [← D.symm_comparison D', RootPairing.Equiv.flip_symm] at hf
  obtain rfl := he.symm.eq hf
  rw [changeOfPinning_symm]
  exact MulEquiv.ext fun x ↦ SemidirectProduct.ext (by simp) (by simp)

end Domain

section Field

variable {R : Type u} [Field R] [CharZero R] {H H' : _root_.CommHopfAlgCat.{u} R}
  [Algebra.FiniteType R H] [Algebra.FiniteType R H'] [Algebra.Smooth R H] [Algebra.Smooth R H']
  {r : ℕ} {p : Pinning R H r} {p' : Pinning R H' r}

/-- **The dual groups are isomorphic as pinned groups**, if they are defined over a field `R` of
characteristic zero: for every isomorphism `ψ : G ≃ G'` over an algebraic closure of the base field
`k` there is exactly one pinned isomorphism of dual groups over the canonical equivalence of the
dual based root data. The field `k` is arbitrary, and it is not assumed that `ψ` is an inner
twist. -/
theorem existsUnique_isPinnedIso_comparison (N : p.torus.RootModel p.borel D.base.flip)
    (N' : p'.torus.RootModel p'.borel D'.base.flip)
    (ψ : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G'.obj ≅
      CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G.obj) :
    ∃! e : H ≅ H', N.IsPinnedIso N' (RootPairing.Equiv.symm _ _ (D.comparison D' ψ).flip) e := by
  obtain ⟨e, he, -⟩ := N.existsUnique_pinning_comapOfIso_eq_reindex N'
    (RootPairing.Equiv.symm _ _ (D.comparison D' ψ).flip)
    (by rw [RootPairing.Base.flip_map_symm_flip, AbsoluteRootData.map_base_comparison])
  -- The two ways to identify the characters of the tori agree.
  have he' : N.IsPinnedIso N' (RootPairing.Equiv.symm _ _ (D.comparison D' ψ).flip) e :=
    isPinnedIso_iff.mpr <| he.trans <| congrArg p.reindex <|
      AddEquiv.ext <| N.characterEquiv.surjective.forall.mpr fun x ↦ by simp
  exact ⟨e, he', fun _ hf ↦ hf.eq he'⟩

/-- **Inner twists have isomorphic L-groups**, if the dual groups are defined over a field `R` of
characteristic zero. The base field `k` is arbitrary. The isomorphism is one of topological groups,
and it is `(g, w) ↦ (e⁻¹(g), w)` for the pinned isomorphism `e` of the coordinate Hopf algebras of
the dual groups over the canonical equivalence of the dual based root data. So it is
`TauCeti.Langlands.LGroup.innerTwistEquiv`, it lies over `W`, it preserves the section of `W`, and
it is algebraic on the dual group. -/
theorem exists_continuousMulEquiv_of_isInnerTwist (hψ : IsInnerTwist ψ)
    {N : p.torus.RootModel p.borel D.base.flip} {N' : p'.torus.RootModel p'.borel D'.base.flip}
    (L : N.PinnedAction ((D.base.dualGaloisAction D.basedGaloisAction).comp φ))
    (L' : N'.PinnedAction ((D'.base.dualGaloisAction D'.basedGaloisAction).comp φ))
    (K : Type*) [CommRing K] [Algebra R K] [TopologicalSpace K] [TopologicalSpace W] :
    ∃ (e : H ≅ H')
      (he : N.IsPinnedIso N' (RootPairing.Equiv.symm _ _ (D.comparison D' ψ).flip) e)
      (E : LGroup L.coordinate K ≃ₜ* LGroup L'.coordinate K),
      (E : LGroup L.coordinate K ≃* LGroup L'.coordinate K) = innerTwistEquiv K hψ he L L' ∧
        ∀ x, E x = ⟨BialgHom.mapDomain e.inv.hom x.left, x.right⟩ := by
  obtain ⟨e, he, -⟩ := existsUnique_isPinnedIso_comparison N N' ψ
  exact ⟨e, he, changeOfPinningContinuousMulEquiv K he L L' fun w ↦
    (D.autCongr_comparison_dualGaloisAction_of_isInnerTwist D' hψ (φ w)).symm,
      coe_changeOfPinningContinuousMulEquiv .., fun x ↦
        SemidirectProduct.ext (by simp) (by simp)⟩

end Field

end TauCeti.Langlands.LGroup
