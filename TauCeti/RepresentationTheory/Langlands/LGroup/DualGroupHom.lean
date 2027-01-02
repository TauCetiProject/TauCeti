/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Dual.Homomorphism
public import TauCeti.RepresentationTheory.Langlands.LGroup.PinnedHom
public import TauCeti.RepresentationTheory.Langlands.LGroup.Reductive

/-!
# Functoriality of the L-group in the reductive group

Let `G` and `G'` be reductive groups over a field `k` with absolute root data `D` and `D'`. Let
`G' → G` be a homomorphism over `k` which maps the torus of `D'` into that of `D` and matches the
roots, for example a central isogeny or a `z`-extension. The restriction of characters is a Galois
equivariant morphism `f` from the root datum of `D` to that of `D'`. It gives a homomorphism
`G^∨ → G'^∨` of dual groups (`TauCeti.AbsoluteRootData.dualGroupHom`), and this file constructs the
homomorphism of L-groups `^L G → ^L G'` over `W`, for every group `W` over the absolute Galois group
of `k`. The identity of the absolute Galois group gives the Galois forms, and the homomorphism from
the Weil group gives the Weil forms.

For fixed `D` and `D'`, the homomorphism of L-groups depends on `f` only up to the Weyl group of the
target, and `f` need not match the bases.

* If `f` is injective on weights, as for a surjective homomorphism `G' → G`, then the kernel of
  `^L G → ^L G'` is the group of homomorphisms `X_*(T) ⧸ X_*(T') → Aˣ`, for coefficients in `A`.
* If `X_*(T') → X_*(T)` is surjective, as for a `z`-extension `G' → G`, then `^L G → ^L G'` is
  injective.
* If `f` is injective on coweights, as for a homomorphism `G' → G` with finite kernel, then
  `^L G → ^L G'` is surjective for coefficients in an algebraically closed field.

## Main definitions

* `TauCeti.AbsoluteRootData.lGroupHom`: the homomorphism of L-groups.
* `TauCeti.AbsoluteRootData.lGroupHomKerEquiv`: its kernel.

## Main results

* `TauCeti.AbsoluteRootData.lGroupHom_inl_torusPoints`: the homomorphism on the dual tori.
* `TauCeti.AbsoluteRootData.lGroupHom_eq_lGroupHom`: two morphisms of root data which agree up to
  the Weyl group of the target give the same homomorphism.
* `TauCeti.AbsoluteRootData.lGroupHom_id` and
  `TauCeti.AbsoluteRootData.lGroupHom_comp_lGroupHom`: functoriality.
* `TauCeti.AbsoluteRootData.lGroupMap_lGroupHom` and
  `TauCeti.AbsoluteRootData.mapValue_lGroupHom`: naturality in `W` and in the coefficients.
* `TauCeti.AbsoluteRootData.continuous_lGroupHom`: continuity.
* `TauCeti.AbsoluteRootData.lGroupHom_injective` and
  `TauCeti.AbsoluteRootData.lGroupHom_surjective`: injectivity and surjectivity.

## References

* T. Kaletha, *Rigid inner forms of real and p-adic groups*, §§4.1 and 5.3.
* A. Borel, *Automorphic L-functions*, §§1–2.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.SplitMaximalTorus TauCeti.SplitMaximalTorus.RootModel

namespace TauCeti.AbsoluteRootData

universe u v

variable {k : Type v} [Field k] {G G' G'' : FiniteTypeCommHopfAlgCat.{v, v} k}
  {ι X Y ι' X' Y' ι'' X'' Y'' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] [AddCommGroup X''] [AddCommGroup Y'']
  {D : AbsoluteRootData G ι X Y} {D' : AbsoluteRootData G' ι' X' Y'}
  {D'' : AbsoluteRootData G'' ι'' X'' Y''}
  {K : Type u} [Field K] [CharZero K] {H H' H'' : _root_.CommHopfAlgCat.{u} K}
  [Algebra.FiniteType K H] [Algebra.Smooth K H] [Algebra.FiniteType K H'] [Algebra.Smooth K H']
  [Algebra.FiniteType K H''] [Algebra.Smooth K H''] {r r' r'' : ℕ} {p : Pinning K H r}
  {p' : Pinning K H' r'} {p'' : Pinning K H'' r''} (N : p.torus.RootModel p.borel D.base.flip)
  (N' : p'.torus.RootModel p'.borel D'.base.flip)
  (N'' : p''.torus.RootModel p''.borel D''.base.flip)
  {f : D.rootDatum.Hom D'.rootDatum} (hf : D.IsGaloisEquivariant D' f)
  {g : D'.rootDatum.Hom D''.rootDatum} (hg : D'.IsGaloisEquivariant D'' g)
  {W W' : Type*} [Group W] [Group W'] (q : W →* Field.absoluteGaloisGroup k)
  (A : Type*) [CommRing A] [Algebra K A]

/-- **The homomorphism of L-groups** `^L G → ^L G'` given by a Galois equivariant morphism from the
root datum of `G` to that of `G'`. It is the homomorphism of dual groups
`TauCeti.AbsoluteRootData.dualGroupHom` on the points of `G^∨` and the identity on `W`. -/
def lGroupHom : D.LGroup N q A →* D'.LGroup N' q A :=
  Langlands.LGroup.pinnedHom A (isPinnedHom_dualGroupHom N N' f) (D'.dualGroupAction N' q)
    (D.dualGroupAction N q) (hf.dualGaloisAction_toHom_comp_flip q)

/-- The homomorphism of L-groups is the one given by a pinned homomorphism over the flip of the
based morphism. -/
theorem lGroupHom_eq_pinnedHom {φ : H' ⟶ H} (hφ : N'.IsPinnedHom N (D.basedHom D' f).flip φ) :
    lGroupHom N N' hf q A = Langlands.LGroup.pinnedHom A hφ (D'.dualGroupAction N' q)
      (D.dualGroupAction N q) (hf.dualGaloisAction_toHom_comp_flip q) :=
  Langlands.LGroup.pinnedHom_eq ..

@[simp]
theorem lGroupHom_left (x : D.LGroup N q A) :
    (lGroupHom N N' hf q A x).left = BialgHom.mapDomain (dualGroupHom N N' f).hom x.left :=
  Langlands.LGroup.pinnedHom_left ..

/-- **The homomorphism of L-groups lies over `W`.** -/
@[simp]
theorem lGroupHom_right (x : D.LGroup N q A) : (lGroupHom N N' hf q A x).right = x.right :=
  Langlands.LGroup.pinnedHom_right ..

@[simp]
theorem lGroupHom_inl (x : WithConv (H →ₐ[K] A)) :
    lGroupHom N N' hf q A (inl x) = inl (BialgHom.mapDomain (dualGroupHom N N' f).hom x) :=
  Langlands.LGroup.pinnedHom_inl ..

/-- The homomorphism of L-groups preserves the section `W → G^∨(A) ⋊ W`. -/
@[simp]
theorem lGroupHom_inr (w : W) : lGroupHom N N' hf q A (inr w) = inr w :=
  Langlands.LGroup.pinnedHom_inr ..

/-- **The homomorphism of L-groups on the dual tori.** The point of a homomorphism `t : Y → Aˣ` on
the cocharacters goes to the point of its composite with `Y' → Y`, the map of cocharacters of the
based morphism. -/
@[simp↓]
theorem lGroupHom_inl_torusPoints (t : Multiplicative Y →* Aˣ) :
    lGroupHom N N' hf q A (inl (N.torusPoints t)) = inl (N'.torusPoints
      (t.comp (D.basedHom D' f).coweightMap.toAddMonoidHom.toMultiplicative)) := by
  rw [lGroupHom_eq_pinnedHom _ _ _ _ _ (isPinnedHom_dualGroupHom N N' f),
    Langlands.LGroup.pinnedHom_inl_torusPoints, RootPairing.Hom.flip_weightMap]

/-- **The homomorphism of L-groups depends on the morphism of root data only up to the Weyl
group** of the target. -/
theorem lGroupHom_eq_lGroupHom {f' : D.rootDatum.Hom D'.rootDatum}
    (hf' : D.IsGaloisEquivariant D' f') (h : ∃ w ∈ D'.rootDatum.weylGroup, w.toHom.comp f = f') :
    lGroupHom N N' hf q A = lGroupHom N N' hf' q A :=
  MonoidHom.ext fun x ↦ SemidirectProduct.ext
    (by rw [lGroupHom_left, lGroupHom_left, dualGroupHom_eq_dualGroupHom_iff.mpr h])
    (by rw [lGroupHom_right, lGroupHom_right])

/-- The homomorphism of L-groups does not change on composing the morphism of root data with the
Weyl group of the target. -/
theorem lGroupHom_weylGroup_comp {w : D'.rootDatum.Aut} (hw : w ∈ D'.rootDatum.weylGroup) :
    lGroupHom N N' ((isGaloisEquivariant_weylGroup_comp_iff hw).mpr hf) q A =
      lGroupHom N N' hf q A :=
  (lGroupHom_eq_lGroupHom N N' hf q A _ ⟨w, hw, rfl⟩).symm

/-- The identity of root data gives the identity of the L-group. -/
@[simp]
theorem lGroupHom_id : lGroupHom N N D.isGaloisEquivariant_id q A = .id _ :=
  MonoidHom.ext fun x ↦ SemidirectProduct.ext
    (by rw [lGroupHom_left, dualGroupHom_id]; simp) (lGroupHom_right ..)

/-- **The homomorphisms of L-groups compose.** -/
@[simp]
theorem lGroupHom_comp_lGroupHom :
    (lGroupHom N' N'' hg q A).comp (lGroupHom N N' hf q A) = lGroupHom N N'' (hg.comp hf) q A :=
  MonoidHom.ext fun x ↦ SemidirectProduct.ext
    (by simp [dualGroupHom_comp N N' N'', BialgHom.mapDomain_comp]) (by simp)

/-- **The homomorphisms of L-groups compose**, on elements. -/
@[simp]
theorem lGroupHom_lGroupHom (x : D.LGroup N q A) :
    lGroupHom N' N'' hg q A (lGroupHom N N' hf q A x) = lGroupHom N N'' (hg.comp hf) q A x :=
  DFunLike.congr_fun (lGroupHom_comp_lGroupHom N N' N'' hf hg q A) x

/-- **The homomorphism of L-groups is natural in `W`**, for example for the homomorphisms from the
Weil forms to the Galois forms. -/
theorem lGroupMap_lGroupHom {q : W →* Field.absoluteGaloisGroup k}
    {q' : W' →* Field.absoluteGaloisGroup k} (m : W' →* W) (hm : q.comp m = q')
    (x : D.LGroup N q' A) :
    D'.lGroupMap N' A m hm (lGroupHom N N' hf q' A x) =
      lGroupHom N N' hf q A (D.lGroupMap N A m hm x) :=
  SemidirectProduct.ext (by simp) (by simp)

/-- **The homomorphism of L-groups is natural in the coefficients.** -/
theorem mapValue_lGroupHom {A' : Type*} [CommRing A'] [Algebra K A'] (a : A →ₐ[K] A')
    (x : D.LGroup N q A) :
    Langlands.LGroup.mapValue _ a (lGroupHom N N' hf q A x) =
      lGroupHom N N' hf q A' (Langlands.LGroup.mapValue _ a x) :=
  Langlands.LGroup.mapValue_pinnedHom ..

/-- The homomorphism of L-groups is continuous. -/
@[fun_prop]
theorem continuous_lGroupHom [TopologicalSpace A] [TopologicalSpace W] :
    Continuous (lGroupHom N N' hf q A) :=
  Langlands.LGroup.continuous_pinnedHom ..

/-- **The homomorphism of L-groups is surjective** for coefficients in an algebraically closed
field, if `f` is injective on coweights, as for `G' → G` with finite kernel. -/
theorem lGroupHom_surjective (A : Type*) [Field A] [IsAlgClosed A] [Algebra K A]
    (hf' : Function.Injective f.coweightMap) : Function.Surjective (lGroupHom N N' hf q A) :=
  Langlands.LGroup.pinnedHom_surjective _ _ _ _ _ <| by
    rwa [RootPairing.Hom.flip_weightMap, coweightMap_basedHom_injective_iff]

variable (hf' : Function.Injective f.weightMap)

/-- **The kernel of the homomorphism of L-groups.** If `f` is injective on weights, as for a
surjective homomorphism `G' → G`, then the kernel of `^L G → ^L G'` is the group of homomorphisms
`Y ⧸ f Y' → Aˣ`, for the cocharacter lattices `Y` and `Y'` of the tori of `G` and `G'`. -/
def lGroupHomKerEquiv :
    (Multiplicative (Y ⧸ f.coweightMap.range) →* Aˣ) ≃* (lGroupHom N N' hf q A).ker :=
  ((AddEquiv.toMultiplicative (Submodule.quotEquivOfEq _ _
    (range_weightMap_flip_basedHom D D' f).symm).toAddEquiv).monoidHomCongrLeft.trans
      (Langlands.LGroup.pinnedHomKerEquiv A (isPinnedHom_dualGroupHom N N' f)
        (D'.dualGroupAction N' q) (D.dualGroupAction N q) (hf.dualGaloisAction_toHom_comp_flip q)
        (definingIdeal_le_kernelHopfIdeal_dualGroupHom N N' hf'))).trans
    (MulEquiv.subgroupCongr (by rw [lGroupHom]))

/-- The element of the kernel attached to `χ : Y ⧸ f Y' → Aˣ` is the point of the maximal torus of
the dual group given by `χ` on the classes of cocharacters. -/
@[simp]
theorem coe_lGroupHomKerEquiv_apply (χ : Multiplicative (Y ⧸ f.coweightMap.range) →* Aˣ) :
    (lGroupHomKerEquiv N N' hf q A hf' χ : D.LGroup N q A) =
      inl (N.torusPoints (χ.comp f.coweightMap.range.mkQ.toAddMonoidHom.toMultiplicative)) := by
  rw [lGroupHomKerEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    Langlands.LGroup.coe_pinnedHomKerEquiv_apply]
  -- `Submodule.quotEquivOfEq` and its inverse are the identity on representatives by definition.
  exact congrArg (fun t ↦ inl (N.torusPoints t)) (MonoidHom.ext fun _ ↦ rfl)

/-- An element of the kernel is the point of the maximal torus of the dual group given by the
homomorphism `Y ⧸ f Y' → Aˣ` attached to it. -/
@[simp]
theorem inl_torusPoints_lGroupHomKerEquiv_symm (x : (lGroupHom N N' hf q A).ker) :
    inl (N.torusPoints (((lGroupHomKerEquiv N N' hf q A hf').symm x).comp
      f.coweightMap.range.mkQ.toAddMonoidHom.toMultiplicative)) = (x : D.LGroup N q A) := by
  rw [← coe_lGroupHomKerEquiv_apply N N' hf q A hf', MulEquiv.apply_symm_apply]

/-- The parametrization of the kernel is natural in the coefficients. -/
theorem mapValue_lGroupHomKerEquiv {A' : Type*} [CommRing A'] [Algebra K A'] (a : A →ₐ[K] A')
    (χ : Multiplicative (Y ⧸ f.coweightMap.range) →* Aˣ) :
    Langlands.LGroup.mapValue _ a (lGroupHomKerEquiv N N' hf q A hf' χ : D.LGroup N q A) =
      lGroupHomKerEquiv N N' hf q A' hf' ((Units.map a.toMonoidHom).comp χ) := by
  rw [coe_lGroupHomKerEquiv_apply, coe_lGroupHomKerEquiv_apply, Langlands.LGroup.mapValue_inl,
    N.mapValue_torusPoints, MonoidHom.comp_assoc]

omit hf' in
/-- **The homomorphism of L-groups is injective** if the map of cocharacter lattices `Y' → Y` is
surjective. This holds for a surjective homomorphism `G' → G` whose kernel is a torus, for example
for a `z`-extension. -/
theorem lGroupHom_injective (hf' : Function.Surjective f.coweightMap) :
    Function.Injective (lGroupHom N N' hf q A) := by
  have : Subsingleton (Y ⧸ f.coweightMap.range) :=
    Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr hf')
  have : Subsingleton (lGroupHom N N' hf q A).ker :=
    (lGroupHomKerEquiv N N' hf q A
      (f.weightMap_injective_of_surjective_coweightMap hf')).symm.subsingleton
  exact (MonoidHom.ker_eq_bot_iff _).mp (Subgroup.eq_bot_of_subsingleton _)

end TauCeti.AbsoluteRootData
