/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.PinnedRepresentative
public import TauCeti.RepresentationTheory.Langlands.LGroup.ChangeOfPinning

/-!
# The L-group of an outer action

Let `G = Spec H` be a reductive group over an algebraically closed field `k` of characteristic zero,
and let `Γ` act on `G` by pinned automorphisms for a pinning of `G`. This file shows that the
L-group `G(K) ⋊ Γ` depends only on the homomorphism from `Γ` to the outer automorphisms of `G`. Two
pinnings with the same outer action give L-groups which are isomorphic over `Γ`. The isomorphism is
canonical: it does not depend on a choice, and it is compatible with identities, inverses and
composition.

In terms of points, let `x` be a point that conjugates the first pinning to the second. Then the
isomorphism is `(y, γ) ↦ (x y x⁻¹, γ)`. The point `x` is unique up to central points, which do not
change this formula.

The same holds for an isomorphism between two groups that carries one outer action to the other. The
isomorphism of the L-groups depends only on its class up to inner automorphisms. The dual group of a
reductive group is a group with an outer action of the Galois group, and it is unique only up to
such isomorphisms. This is what makes its L-group well defined.

For pinned groups with root models, `TauCeti.Langlands.LGroup.changeOfPinning` is the isomorphism of
L-groups given by a pinned isomorphism over an equivalence of root data. Over a field `k` as above
it is a case of the isomorphism here (`TauCeti.Langlands.LGroup.changeOfPinning_eq_outerCongr`).
Here no pinned isomorphism is given in advance.

The L-group of an outer action `μ` is `LGroup (P.pinnedLift μ) K` for any pinning `P`, by
`TauCeti.Pinning.pinnedLift`.

## Main definitions

* `TauCeti.Langlands.LGroup.outerCongr`: the isomorphism of L-groups for two actions by pinned
  automorphisms with corresponding outer actions.

## Main results

* `TauCeti.Langlands.LGroup.outerCongr_innerConjugationIso_trans` and
  `TauCeti.Langlands.LGroup.outerCongr_trans_innerConjugationIso`: the isomorphism depends only on
  the class of the isomorphism of groups up to inner automorphisms.
* `TauCeti.Langlands.LGroup.outerCongr_refl`, `TauCeti.Langlands.LGroup.outerCongr_symm` and
  `TauCeti.Langlands.LGroup.outerCongr_trans`: compatibility with identities, inverses and
  composition.
* `TauCeti.Langlands.LGroup.outerCongr_refl_left`: the formula by conjugation for two pinnings of
  one group.
* `TauCeti.Langlands.LGroup.changeOfPinning_eq_outerCongr`: the comparison with `changeOfPinning`.

## References

* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations
  and Galois representations*, arXiv:1009.0785v3, §2.1.
* A. Borel, *Automorphic L-functions*, §2.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.Pinning

open TauCeti.CommHopfAlgCat (outerAutCongr outerAutCongr_innerConjugationIso_symm_trans
  outerAutCongr_innerConjugationIso_trans outerAutCongr_mk outerAutCongr_refl outerAutCongr_symm
  outerAutCongr_trans outerAutCongr_trans_innerConjugationIso
  outerAutCongr_trans_innerConjugationIso_symm)

namespace TauCeti.Langlands.LGroup

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H H' H'' : CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.Smooth k H] [Algebra.FiniteType k H'] [Algebra.Smooth k H']
  [Algebra.FiniteType k H''] [Algebra.Smooth k H''] {r : ℕ} {P : Pinning k H r}
  {P' : Pinning k H' r} {P'' : Pinning k H'' r} {Γ : Type*} [Group Γ] {σ : Γ →* Aut H}
  {σ' : Γ →* Aut H'} {σ'' : Γ →* Aut H''} (hσ : ∀ γ, σ γ ∈ P.pinnedAut)
  (hσ' : ∀ γ, σ' γ ∈ P'.pinnedAut) (hσ'' : ∀ γ, σ'' γ ∈ P''.pinnedAut) (e : H ≅ H')
  (h : ∀ γ, outerAutCongr e (QuotientGroup.mk (σ γ)) = QuotientGroup.mk (σ' γ)) (e' : H' ≅ H'')
  (h' : ∀ γ, outerAutCongr e' (QuotientGroup.mk (σ' γ)) = QuotientGroup.mk (σ'' γ))
  (K : Type*) [CommRing K] [Algebra k K]

/-- **The L-group depends only on the outer action.** Let `σ` and `σ'` be actions of `Γ` by pinned
automorphisms, for pinnings of two groups, and let `e` be an isomorphism of the groups under which
the outer actions correspond. The pinned representative of `e` is equivariant, and it gives this
isomorphism of L-groups, which is the identity on `Γ`. -/
def outerCongr : LGroup σ K ≃* LGroup σ' K :=
  congr (P.pinnedIso P' e) (.refl Γ) (fun γ ↦ hom_comp_pinnedIso_hom (hσ γ) (hσ' γ) (h γ)) K

/-- The isomorphism is the homomorphism of L-groups induced by the inverse of the pinned
representative of `e`. -/
theorem outerCongr_apply (z : LGroup σ K) :
    outerCongr hσ hσ' e h K z = map (P.pinnedIso P' e).inv (.id Γ)
      (fun γ ↦ (CommSq.mk (hom_comp_pinnedIso_hom (hσ γ) (hσ' γ) (h γ)).symm).horiz_inv.w.symm)
      K z :=
  congr_apply ..

@[simp]
theorem outerCongr_left (z : LGroup σ K) :
    (outerCongr hσ hσ' e h K z).left = BialgHom.mapDomain (P.pinnedIso P' e).inv.hom z.left :=
  congr_left ..

/-- **The isomorphism lies over `Γ`.** -/
@[simp]
theorem outerCongr_right (z : LGroup σ K) : (outerCongr hσ hσ' e h K z).right = z.right :=
  congr_right ..

@[simp]
theorem outerCongr_inl (y : WithConv (H →ₐ[k] K)) :
    outerCongr hσ hσ' e h K (inl y) =
      inl (BialgHom.mapDomain (P.pinnedIso P' e).inv.hom y) :=
  congr_inl ..

/-- The isomorphism preserves the section `Γ → G(K) ⋊ Γ`. -/
@[simp]
theorem outerCongr_inr (γ : Γ) : outerCongr hσ hσ' e h K (inr γ) = inr γ :=
  congr_inr ..

/-- **The isomorphism depends only on the class of `e` up to inner automorphisms.** -/
@[simp]
theorem outerCongr_innerConjugationIso_trans (g : WithConv (H →ₐ[k] k))
    (hg : ∀ γ, outerAutCongr (H.innerConjugationIso g ≪≫ e) (QuotientGroup.mk (σ γ)) =
      QuotientGroup.mk (σ' γ)) :
    outerCongr hσ hσ' (H.innerConjugationIso g ≪≫ e) hg K =
      outerCongr hσ hσ' e
        (fun γ ↦ by rw [← outerAutCongr_innerConjugationIso_trans g e, hg]) K :=
  MulEquiv.ext fun _ ↦ SemidirectProduct.ext (by simp) (by simp)

/-- The isomorphism depends only on the class of `e` up to inner automorphisms of the target of the
coordinate map. -/
@[simp]
theorem outerCongr_trans_innerConjugationIso (g : WithConv (H' →ₐ[k] k))
    (hg : ∀ γ, outerAutCongr (e ≪≫ H'.innerConjugationIso g) (QuotientGroup.mk (σ γ)) =
      QuotientGroup.mk (σ' γ)) :
    outerCongr hσ hσ' (e ≪≫ H'.innerConjugationIso g) hg K =
      outerCongr hσ hσ' e
        (fun γ ↦ by rw [← outerAutCongr_trans_innerConjugationIso e g, hg]) K :=
  MulEquiv.ext fun _ ↦ SemidirectProduct.ext (by simp) (by simp)

@[simp]
theorem outerCongr_innerConjugationIso_symm_trans (g : WithConv (H →ₐ[k] k))
    (hg : ∀ γ, outerAutCongr ((H.innerConjugationIso g).symm ≪≫ e) (QuotientGroup.mk (σ γ)) =
      QuotientGroup.mk (σ' γ)) :
    outerCongr hσ hσ' ((H.innerConjugationIso g).symm ≪≫ e) hg K =
      outerCongr hσ hσ' e
        (fun γ ↦ by rw [← outerAutCongr_innerConjugationIso_symm_trans g e, hg]) K :=
  MulEquiv.ext fun _ ↦ SemidirectProduct.ext (by simp) (by simp)

@[simp]
theorem outerCongr_trans_innerConjugationIso_symm (g : WithConv (H' →ₐ[k] k))
    (hg : ∀ γ, outerAutCongr (e ≪≫ (H'.innerConjugationIso g).symm) (QuotientGroup.mk (σ γ)) =
      QuotientGroup.mk (σ' γ)) :
    outerCongr hσ hσ' (e ≪≫ (H'.innerConjugationIso g).symm) hg K =
      outerCongr hσ hσ' e
        (fun γ ↦ by rw [← outerAutCongr_trans_innerConjugationIso_symm e g, hg]) K :=
  MulEquiv.ext fun _ ↦ SemidirectProduct.ext (by simp) (by simp)

/-- For one pinning, the identity gives the identity of the L-group. -/
@[simp]
theorem outerCongr_refl :
    outerCongr hσ hσ (Iso.refl H) (fun γ ↦ by rw [outerAutCongr_refl, MulEquiv.refl_apply]) K =
      .refl _ :=
  MulEquiv.ext fun _ ↦ SemidirectProduct.ext (by simp) (by simp)

/-- **The isomorphisms of L-groups compose.** -/
@[simp]
theorem outerCongr_trans :
    (outerCongr hσ hσ' e h K).trans (outerCongr hσ' hσ'' e' h' K) =
      outerCongr hσ hσ'' (e ≪≫ e')
        (fun γ ↦ by rw [← outerAutCongr_trans, MulEquiv.trans_apply, h, h']) K :=
  MulEquiv.ext fun _ ↦ SemidirectProduct.ext
    (by simp only [MulEquiv.trans_apply, outerCongr_left, ← pinnedIso_trans P P' P'',
      Iso.trans_inv, CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply])
    (by simp)

/-- The inverse is the isomorphism of L-groups given by the inverse of `e`. -/
@[simp]
theorem outerCongr_symm :
    (outerCongr hσ hσ' e h K).symm =
      outerCongr hσ' hσ e.symm
        (fun γ ↦ by rw [← outerAutCongr_symm, MulEquiv.symm_apply_eq, h]) K := by
  refine MulEquiv.ext fun z ↦ (MulEquiv.symm_apply_eq _).mpr ?_
  rw [← MulEquiv.trans_apply, outerCongr_trans]
  exact SemidirectProduct.ext (by simp) (by simp)

/-- **The isomorphism is natural in the coefficients.** -/
theorem mapValue_outerCongr {K' : Type*} [CommRing K'] [Algebra k K'] (f : K →ₐ[k] K')
    (z : LGroup σ K) :
    mapValue _ f (outerCongr hσ hσ' e h K z) = outerCongr hσ hσ' e h K' (mapValue _ f z) :=
  mapValue_congr ..

/-- The isomorphism is continuous. By `outerCongr_symm` this also applies to its inverse. -/
theorem continuous_outerCongr [TopologicalSpace K] [TopologicalSpace Γ] :
    Continuous (outerCongr hσ hσ' e h K) :=
  continuous_congr _ _ _ K continuous_id

/-- **Two pinnings of one group.** If the inner automorphism of `x` carries the first pinning to the
second, then the isomorphism of L-groups is `(y, γ) ↦ (x y x⁻¹, γ)`. Such a point `x` exists by
`TauCeti.Pinning.exists_comapOfIso_innerAut_eq_reindex`. -/
theorem outerCongr_refl_left {P₂ : Pinning k H r} {σ₂ : Γ →* Aut H}
    (hσ₂ : ∀ γ, σ₂ γ ∈ P₂.pinnedAut)
    (h₂ : ∀ γ, outerAutCongr (Iso.refl H) (QuotientGroup.mk (σ γ)) = QuotientGroup.mk (σ₂ γ))
    {x : WithConv (H →ₐ[k] k)} (hx : ∃ φ, P₂.comapOfIso (H.innerAut x).asIso = P.reindex φ)
    (z : LGroup σ K) :
    (outerCongr hσ hσ₂ (Iso.refl H) h₂ K z).left =
      AlgHom.mapValue (Algebra.ofId k K) x * z.left *
        (AlgHom.mapValue (Algebra.ofId k K) x)⁻¹ := by
  rw [outerCongr_left, pinnedIso_refl_eq_innerAut_iff.mpr hx, CommHopfAlgCat.innerAut_asIso,
    CommHopfAlgCat.mapDomain_innerConjugationIso_inv, map_inv, inv_inv]

section RootModel

open SplitMaximalTorus.RootModel

variable {ι X Y ι' X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] {R : RootDatum ι X Y} {R' : RootDatum ι' X' Y'} {b : R.Base} {b' : R'.Base}
  {M : P.torus.RootModel P.borel b} {M' : P'.torus.RootModel P'.borel b'} {g : R.Equiv R'} {e}
  {a : Γ →* b.basedAut} {a' : Γ →* b'.basedAut}

/-- **The change of pinning is the isomorphism given by the outer actions.** A pinned isomorphism
over an equivalence of root data is its own pinned representative. -/
theorem changeOfPinning_eq_outerCongr (he : M.IsPinnedIso M' g e) (L : M.PinnedAction a)
    (L' : M'.PinnedAction a') (ha : ∀ γ, (a' γ : R'.Aut) = g.autCongr (a γ : R.Aut)) :
    changeOfPinning K he L L' ha =
      outerCongr L.coordinate_mem_pinnedAut L'.coordinate_mem_pinnedAut e
        (fun γ ↦ by rw [outerAutCongr_mk, he.conjAut_coordinate L L' (ha γ)]) K :=
  MulEquiv.ext fun _ ↦ SemidirectProduct.ext
    (by rw [changeOfPinning_left, outerCongr_left,
      pinnedIso_eq_self_iff.mpr ⟨_, isPinnedIso_iff.mp he⟩]) (by simp)

end RootModel

end TauCeti.Langlands.LGroup
