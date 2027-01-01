/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LGroup.OuterAction
public import TauCeti.RepresentationTheory.Langlands.LHom.Congr

/-!
# L-homomorphisms do not depend on the choice of the pinned dual groups

The L-group of a reductive group is the semidirect product `G(E) ⋊ W` for a pinned dual group `G`
and the lift of the Galois action on the dual based root datum. It depends on the choice of the dual
group, of the pinning and of the based root datum, but any two choices give canonically isomorphic
L-groups (`TauCeti.Langlands.LGroup.changeOfPinning` and `TauCeti.Langlands.LGroup.outerCongr`).
This file shows that the same holds for the L-homomorphisms between the L-groups of two reductive
groups: for any two choices for both groups there is a canonical bijection between the sets of
L-homomorphisms.

The bijection is a case of `TauCeti.Langlands.LHom.congr`. So it is compatible with composition,
conjugation, pull-back and the map on conjugacy classes, and it preserves ramification and
admissibility. Weak lifts, which the principle of functoriality is about, are not treated here.

There are two forms, as for L-groups.

* If the based root data are given, the bijection belongs to equivalences of the root data that
  intertwine the actions of `W`, and to pinned isomorphisms over them. The coefficients are a domain
  of characteristic zero, and the bijection depends only on the equivalences of root data. The
  existence of the pinned isomorphisms is the isomorphism theorem for pinned groups, and it is a
  hypothesis here.
* If only the outer actions of `W` are given, over an algebraically closed field of characteristic
  zero, every isomorphism of the groups under which the outer actions correspond gives a bijection.
  It depends only on the class of the isomorphism up to inner automorphisms.

## Main definitions

* `TauCeti.Langlands.LHom.changeOfPinning`: the bijection given by pinned isomorphisms over
  equivalences of root data.
* `TauCeti.Langlands.LHom.outerCongr`: the bijection given by isomorphisms under which the outer
  actions correspond.

## Main results

* `TauCeti.Langlands.LHom.changeOfPinning_eq`: independence of the pinned isomorphisms.
* `TauCeti.Langlands.LHom.pointHom_changeOfPinning_apply` and
  `TauCeti.Langlands.LHom.pointHom_outerCongr_apply`: the point homomorphisms correspond under the
  isomorphisms of L-groups.
* `TauCeti.Langlands.LHom.outerCongr_eq`: the bijection depends only on the classes of the
  isomorphisms up to inner automorphisms.
* `TauCeti.Langlands.LHom.outerCongr_refl`, `TauCeti.Langlands.LHom.outerCongr_symm`,
  `TauCeti.Langlands.LHom.outerCongr_trans` and `TauCeti.Langlands.LHom.outerCongr_comp`:
  compatibility with identities, inverses and composition.
* `TauCeti.Langlands.LHom.outerCongr_refl_hom` and
  `TauCeti.Langlands.LHom.outerCongr_refl_cocycle_apply`: the formulas for two pinnings of the same
  groups.

## References

* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations
  and Galois representations*, arXiv:1009.0785v3, §2.1.
* A. Borel, *Automorphic L-functions*, §§2 and 15.1.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct WithConv TauCeti.SplitMaximalTorus
  TauCeti.SplitMaximalTorus.RootModel

open TauCeti.CommHopfAlgCat (outerAutCongr outerAutCongr_mk outerAutCongr_refl outerAutCongr_symm
  outerAutCongr_trans)

namespace TauCeti.Langlands

universe u

namespace LHom

section ChangeOfPinning

variable {ι₁ X₁ Y₁ ι₁' X₁' Y₁' ι₂ X₂ Y₂ ι₂' X₂' Y₂' : Type*} [AddCommGroup X₁] [AddCommGroup Y₁]
  [AddCommGroup X₁'] [AddCommGroup Y₁'] [AddCommGroup X₂] [AddCommGroup Y₂] [AddCommGroup X₂']
  [AddCommGroup Y₂'] {E : Type u} [CommRing E] [IsDomain E] [CharZero E] [TopologicalSpace E]
  {A A' B B' : _root_.CommHopfAlgCat.{u} E} [Algebra.FiniteType E A] [Algebra.Smooth E A]
  [Algebra.FiniteType E A'] [Algebra.Smooth E A'] [Algebra.FiniteType E B] [Algebra.Smooth E B]
  [Algebra.FiniteType E B'] [Algebra.Smooth E B'] {r s : ℕ} {p : Pinning E A r}
  {p' : Pinning E A' r} {q : Pinning E B s} {q' : Pinning E B' s} {W : Type*} [Group W]
  [TopologicalSpace W] {P₁ : RootDatum ι₁ X₁ Y₁} {P₁' : RootDatum ι₁' X₁' Y₁'}
  {P₂ : RootDatum ι₂ X₂ Y₂} {P₂' : RootDatum ι₂' X₂' Y₂'} {b₁ : P₁.Base} {b₁' : P₁'.Base}
  {b₂ : P₂.Base} {b₂' : P₂'.Base} {M : p.torus.RootModel p.borel b₁}
  {M' : p'.torus.RootModel p'.borel b₁'} {N : q.torus.RootModel q.borel b₂}
  {N' : q'.torus.RootModel q'.borel b₂'} {g₁ : P₁.Equiv P₁'} {g₂ : P₂.Equiv P₂'} {e : A ≅ A'}
  {d : B ≅ B'} {a₁ : W →* b₁.basedAut} {a₁' : W →* b₁'.basedAut} {a₂ : W →* b₂.basedAut}
  {a₂' : W →* b₂'.basedAut} (he : M.IsPinnedIso M' g₁ e) (L : M.PinnedAction a₁)
  (L' : M'.PinnedAction a₁') (ha₁ : ∀ w, (a₁' w : P₁'.Aut) = g₁.autCongr (a₁ w : P₁.Aut))
  (hd : N.IsPinnedIso N' g₂ d) (K : N.PinnedAction a₂) (K' : N'.PinnedAction a₂')
  (ha₂ : ∀ w, (a₂' w : P₂'.Aut) = g₂.autCongr (a₂ w : P₂.Aut))

/-- **Change of pinning for L-homomorphisms.** Let `G₁ ≅ G₁'` and `G₂ ≅ G₂'` be pinned isomorphisms
over equivalences of root data that intertwine the based actions of `W`. They give a bijection
between the L-homomorphisms from `G₁(E) ⋊ W` to `G₂(E) ⋊ W` and those from `G₁'(E) ⋊ W` to
`G₂'(E) ⋊ W`. -/
abbrev changeOfPinning :
    LHom L.coordinate K.coordinate ≃ LHom L'.coordinate K'.coordinate :=
  congr e (fun w ↦ he.coordinate_hom_comp L L' (ha₁ w)) d
    fun w ↦ hd.coordinate_hom_comp K K' (ha₂ w)

/-- **The bijection depends only on the equivalences of root data**, and not on the pinned
isomorphisms over them. -/
theorem changeOfPinning_eq {f : A ≅ A'} (hf : M.IsPinnedIso M' g₁ f) {c : B ≅ B'}
    (hc : N.IsPinnedIso N' g₂ c) :
    changeOfPinning he L L' ha₁ hd K K' ha₂ = changeOfPinning hf L L' ha₁ hc K K' ha₂ := by
  obtain rfl := he.eq hf
  obtain rfl := hd.eq hc
  rfl

/-- The point homomorphisms correspond under the changes of pinning for the two L-groups. -/
@[simp]
theorem pointHom_changeOfPinning_apply [IsTopologicalSemiring E]
    (φ : LHom L.coordinate K.coordinate) (x : LGroup L.coordinate E) :
    (changeOfPinning he L L' ha₁ hd K K' ha₂ φ).pointHom
        (LGroup.changeOfPinning E he L L' ha₁ x) =
      LGroup.changeOfPinning E hd K K' ha₂ (φ.pointHom x) :=
  (congrArg _ (SemidirectProduct.ext (by simp) (by simp))).trans <|
    (pointHom_congr_apply _ _ _ _ φ x).trans (SemidirectProduct.ext (by simp) (by simp))

end ChangeOfPinning

section OuterAction

variable {E : Type u} [Field E] [IsAlgClosed E] [CharZero E] [TopologicalSpace E]
  {A A' A'' B B' B'' C C' : _root_.CommHopfAlgCat.{u} E} [Algebra.FiniteType E A]
  [Algebra.Smooth E A] [Algebra.FiniteType E A'] [Algebra.Smooth E A'] [Algebra.FiniteType E A'']
  [Algebra.Smooth E A''] [Algebra.FiniteType E B] [Algebra.Smooth E B] [Algebra.FiniteType E B']
  [Algebra.Smooth E B'] [Algebra.FiniteType E B''] [Algebra.Smooth E B''] [Algebra.FiniteType E C]
  [Algebra.Smooth E C] [Algebra.FiniteType E C'] [Algebra.Smooth E C'] {r s t : ℕ}
  {P : Pinning E A r} {P' : Pinning E A' r} {P'' : Pinning E A'' r} {Q : Pinning E B s}
  {Q' : Pinning E B' s} {Q'' : Pinning E B'' s} {R : Pinning E C t} {R' : Pinning E C' t}
  {W : Type*} [Group W] [TopologicalSpace W] {σ : W →* Aut A} {σ' : W →* Aut A'}
  {σ'' : W →* Aut A''}
  {τ : W →* Aut B} {τ' : W →* Aut B'} {τ'' : W →* Aut B''} {υ : W →* Aut C} {υ' : W →* Aut C'}
  (hσ : ∀ w, σ w ∈ P.pinnedAut) (hσ' : ∀ w, σ' w ∈ P'.pinnedAut) (hσ'' : ∀ w, σ'' w ∈ P''.pinnedAut)
  (e : A ≅ A') (he : ∀ w, outerAutCongr e (QuotientGroup.mk (σ w)) = QuotientGroup.mk (σ' w))
  (e' : A' ≅ A'') (he' : ∀ w, outerAutCongr e' (QuotientGroup.mk (σ' w)) = QuotientGroup.mk (σ'' w))
  (hτ : ∀ w, τ w ∈ Q.pinnedAut) (hτ' : ∀ w, τ' w ∈ Q'.pinnedAut) (hτ'' : ∀ w, τ'' w ∈ Q''.pinnedAut)
  (d : B ≅ B') (hd : ∀ w, outerAutCongr d (QuotientGroup.mk (τ w)) = QuotientGroup.mk (τ' w))
  (d' : B' ≅ B'') (hd' : ∀ w, outerAutCongr d' (QuotientGroup.mk (τ' w)) = QuotientGroup.mk (τ'' w))
  (hυ : ∀ w, υ w ∈ R.pinnedAut) (hυ' : ∀ w, υ' w ∈ R'.pinnedAut) (c : C ≅ C')
  (hc : ∀ w, outerAutCongr c (QuotientGroup.mk (υ w)) = QuotientGroup.mk (υ' w))

/-- **L-homomorphisms depend only on the outer actions.** Let `W` act on the four groups by pinned
automorphisms, and let `e` and `d` be isomorphisms under which the outer actions on the two sources
and on the two targets correspond. The pinned representatives of `e` and `d` are equivariant, and
they give this bijection of L-homomorphisms. -/
abbrev outerCongr : LHom σ τ ≃ LHom σ' τ' :=
  congr (P.pinnedIso P' e) (fun w ↦ Pinning.hom_comp_pinnedIso_hom (hσ w) (hσ' w) (he w))
    (Q.pinnedIso Q' d) fun w ↦ Pinning.hom_comp_pinnedIso_hom (hτ w) (hτ' w) (hd w)

/-- **The bijection depends only on the classes of `e` and `d` up to inner automorphisms.** -/
theorem outerCongr_eq {e₂ : A ≅ A'} (h : ∃ g, e₂ = A.innerConjugationIso g ≪≫ e)
    (he₂ : ∀ w, outerAutCongr e₂ (QuotientGroup.mk (σ w)) = QuotientGroup.mk (σ' w))
    {d₂ : B ≅ B'} (k : ∃ g, d₂ = B.innerConjugationIso g ≪≫ d)
    (hd₂ : ∀ w, outerAutCongr d₂ (QuotientGroup.mk (τ w)) = QuotientGroup.mk (τ' w)) :
    outerCongr hσ hσ' e he hτ hτ' d hd = outerCongr hσ hσ' e₂ he₂ hτ hτ' d₂ hd₂ := by
  simp only [outerCongr, P.pinnedIso_eq_pinnedIso_iff.mpr h, Q.pinnedIso_eq_pinnedIso_iff.mpr k]

/-- For one pinning of each group, the identities give the identity. -/
theorem outerCongr_refl :
    outerCongr hσ hσ (.refl A) (fun w ↦ by rw [outerAutCongr_refl, MulEquiv.refl_apply])
      hτ hτ (.refl B) (fun w ↦ by rw [outerAutCongr_refl, MulEquiv.refl_apply]) =
      .refl (LHom σ τ) := by
  simp only [outerCongr, Pinning.pinnedIso_refl, congr_refl]

/-- **The bijections compose.** -/
theorem outerCongr_trans :
    (outerCongr hσ hσ' e he hτ hτ' d hd).trans (outerCongr hσ' hσ'' e' he' hτ' hτ'' d' hd') =
      outerCongr hσ hσ'' (e ≪≫ e')
        (fun w ↦ by rw [← outerAutCongr_trans, MulEquiv.trans_apply, he, he']) hτ hτ'' (d ≪≫ d')
        (fun w ↦ by rw [← outerAutCongr_trans, MulEquiv.trans_apply, hd, hd']) := by
  simp only [outerCongr, congr_trans, Pinning.pinnedIso_trans]

/-- The inverse is the bijection given by the inverses of `e` and `d`. -/
theorem outerCongr_symm :
    (outerCongr hσ hσ' e he hτ hτ' d hd).symm = outerCongr hσ' hσ e.symm
      (fun w ↦ by rw [← outerAutCongr_symm, MulEquiv.symm_apply_eq, he]) hτ' hτ d.symm
      (fun w ↦ by rw [← outerAutCongr_symm, MulEquiv.symm_apply_eq, hd]) := by
  simp only [outerCongr, congr_symm, Pinning.pinnedIso_symm]

/-- **The bijections are compatible with composition of L-homomorphisms.** -/
theorem outerCongr_comp [IsTopologicalSemiring E] (ψ : LHom τ υ) (φ : LHom σ τ) :
    outerCongr hσ hσ' e he hυ hυ' c hc (ψ.comp φ) =
      (outerCongr hτ hτ' d hd hυ hυ' c hc ψ).comp (outerCongr hσ hσ' e he hτ hτ' d hd φ) :=
  congr_comp ..

/-- The point homomorphisms correspond under the isomorphisms of the two L-groups. -/
@[simp]
theorem pointHom_outerCongr_apply [IsTopologicalSemiring E] (φ : LHom σ τ) (x : LGroup σ E) :
    (outerCongr hσ hσ' e he hτ hτ' d hd φ).pointHom (LGroup.outerCongr hσ hσ' e he E x) =
      LGroup.outerCongr hτ hτ' d hd E (φ.pointHom x) :=
  (congrArg _ (SemidirectProduct.ext (by simp) (by simp))).trans <|
    (pointHom_congr_apply _ _ _ _ φ x).trans (SemidirectProduct.ext (by simp) (by simp))

/-- **The change of pinning is the bijection given by the outer actions.** A pinned isomorphism over
an equivalence of root data is its own pinned representative. -/
theorem changeOfPinning_eq_outerCongr {ι₁ X₁ Y₁ ι₁' X₁' Y₁' ι₂ X₂ Y₂ ι₂' X₂' Y₂' : Type*}
    [AddCommGroup X₁] [AddCommGroup Y₁] [AddCommGroup X₁'] [AddCommGroup Y₁'] [AddCommGroup X₂]
    [AddCommGroup Y₂] [AddCommGroup X₂'] [AddCommGroup Y₂'] {P₁ : RootDatum ι₁ X₁ Y₁}
    {P₁' : RootDatum ι₁' X₁' Y₁'} {P₂ : RootDatum ι₂ X₂ Y₂} {P₂' : RootDatum ι₂' X₂' Y₂'}
    {b₁ : P₁.Base} {b₁' : P₁'.Base} {b₂ : P₂.Base} {b₂' : P₂'.Base}
    {M : P.torus.RootModel P.borel b₁} {M' : P'.torus.RootModel P'.borel b₁'}
    {N : Q.torus.RootModel Q.borel b₂} {N' : Q'.torus.RootModel Q'.borel b₂'}
    {g₁ : P₁.Equiv P₁'} {g₂ : P₂.Equiv P₂'} {a₁ : W →* b₁.basedAut} {a₁' : W →* b₁'.basedAut}
    {a₂ : W →* b₂.basedAut} {a₂' : W →* b₂'.basedAut} {e d} (he : M.IsPinnedIso M' g₁ e)
    (L : M.PinnedAction a₁) (L' : M'.PinnedAction a₁')
    (ha₁ : ∀ w, (a₁' w : P₁'.Aut) = g₁.autCongr (a₁ w : P₁.Aut)) (hd : N.IsPinnedIso N' g₂ d)
    (K : N.PinnedAction a₂) (K' : N'.PinnedAction a₂')
    (ha₂ : ∀ w, (a₂' w : P₂'.Aut) = g₂.autCongr (a₂ w : P₂.Aut)) :
    changeOfPinning he L L' ha₁ hd K K' ha₂ =
      outerCongr L.coordinate_mem_pinnedAut L'.coordinate_mem_pinnedAut e
        (fun w ↦ by rw [outerAutCongr_mk, he.conjAut_coordinate L L' (ha₁ w)])
        K.coordinate_mem_pinnedAut K'.coordinate_mem_pinnedAut d
        (fun w ↦ by rw [outerAutCongr_mk, hd.conjAut_coordinate K K' (ha₂ w)]) := by
  simp only [outerCongr, changeOfPinning,
    Pinning.pinnedIso_eq_self_iff.mpr ⟨_, isPinnedIso_iff.mp he⟩,
    Pinning.pinnedIso_eq_self_iff.mpr ⟨_, isPinnedIso_iff.mp hd⟩]

/-! ### Two pinnings of the same groups

Let the inner automorphisms of `x` and `y` carry the first pinnings of the source and of the target
to the second ones. Then the bijection replaces `(f, a)` by `(Int(y) ∘ f ∘ Int(x)⁻¹, y a y⁻¹)`. -/

section Conjugate

variable {P₂ : Pinning E A r} {Q₂ : Pinning E B s} {σ₂ : W →* Aut A} {τ₂ : W →* Aut B}
  (hσ₂ : ∀ w, σ₂ w ∈ P₂.pinnedAut) (hτ₂ : ∀ w, τ₂ w ∈ Q₂.pinnedAut)
  (k : ∀ w, outerAutCongr (Iso.refl A) (QuotientGroup.mk (σ w)) = QuotientGroup.mk (σ₂ w))
  (l : ∀ w, outerAutCongr (Iso.refl B) (QuotientGroup.mk (τ w)) = QuotientGroup.mk (τ₂ w))
  {x : WithConv (A →ₐ[E] E)} (hx : ∃ φ, P₂.comapOfIso (A.innerAut x).asIso = P.reindex φ)
  {y : WithConv (B →ₐ[E] E)} (hy : ∃ φ, Q₂.comapOfIso (B.innerAut y).asIso = Q.reindex φ)

include hy in
/-- For two pinnings of the same groups, the crossed cocycle is conjugated by the point `y` that
carries one pinning of the target to the other. -/
theorem outerCongr_refl_cocycle_apply (φ : LHom σ τ) (w : W) :
    (outerCongr hσ hσ₂ (.refl A) k hτ hτ₂ (.refl B) l φ).cocycle w = y * φ.cocycle w * y⁻¹ := by
  rw [congr_cocycle_apply, Pinning.pinnedIso_refl_eq_innerAut_iff.mpr hy,
    CommHopfAlgCat.innerAut_asIso, CommHopfAlgCat.mapDomain_innerConjugationIso_inv]
  simp

include hx hy in
/-- For two pinnings of the same groups, the homomorphism `f` of affine groups becomes
`Int(y) ∘ f ∘ Int(x)⁻¹ = Int(y f(x)⁻¹) ∘ f`, for the points `x` and `y` that carry one pinning of
the source and of the target to the other. -/
theorem outerCongr_refl_hom (φ : LHom σ τ) :
    (outerCongr hσ hσ₂ (.refl A) k hτ hτ₂ (.refl B) l φ).hom =
      (y * (BialgHom.mapDomain φ.hom.hom x)⁻¹) • φ.hom := by
  have hx' : φ.hom ≫ (A.innerConjugationIso x⁻¹).hom =
      (BialgHom.mapDomain φ.hom.hom x)⁻¹ • φ.hom := by
    rw [← map_inv, ← Category.comp_id (A.innerConjugationIso x⁻¹).hom,
      ← CommHopfAlgCat.smul_hom_def, CommHopfAlgCat.Hom.comp_smul, Category.comp_id]
  rw [congr_hom, Pinning.pinnedIso_refl_eq_innerAut_iff.mpr hx,
    Pinning.pinnedIso_refl_eq_innerAut_iff.mpr hy, CommHopfAlgCat.innerAut_asIso,
    CommHopfAlgCat.innerAut_asIso, hx', CommHopfAlgCat.innerConjugationIso_inv_point, Iso.symm_inv,
    ← CommHopfAlgCat.smul_hom_def, smul_smul]

end Conjugate

end OuterAction

end LHom

end TauCeti.Langlands
