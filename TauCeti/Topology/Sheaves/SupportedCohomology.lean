/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sets.Closeds
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Relative
public import TauCeti.Topology.Sheaves.Flasque.Basic
public import TauCeti.Topology.Sheaves.Stalks.Support
import Mathlib.Algebra.Category.Grp.FilteredColimits
import TauCeti.LinearAlgebra.Exact

/-!
# Sheaf cohomology with closed supports

Let `F` be a sheaf of abelian groups on a topological space `X`, let `W` be an open subset and
let `S` be a closed subset. The sections of `F` over `W` *supported in `S`* are those whose
restriction to `W ∖ S` vanishes; they form the subgroup `Γ_S(W, F)` of `F(W)`, and a morphism of
sheaves maps supported sections to supported sections.

The cohomology of `F` on `W` with supports in `S` is the relative cohomology
`H_Sⁿ(W, F) = Hⁿ(W, W ∖ S; F) = Extⁿ(ℤ_{W, W ∖ S}, F)` of the inclusion `W ∖ S ⟶ W`
(`CategoryTheory.Sheaf.relativeH'`), where `ℤ_{W, W ∖ S}` is the cokernel of the map of free
abelian sheaves `ℤ_{W ∖ S} ⟶ ℤ_W`. In degree zero it is `Γ_S(W, F)`, and the long exact sequence of
the pair is the support sequence

`⋯ ⟶ H_Sⁿ(W, F) ⟶ Hⁿ(W, F) ⟶ Hⁿ(W ∖ S, F) ⟶ H_Sⁿ⁺¹(W, F) ⟶ ⋯`

(`CategoryTheory.Sheaf.relativeH'.exact_toH'_cohomologyPresheaf_map`,
`relativeH'.exact_cohomologyPresheaf_map_δ` and `relativeH'.exact_δ_toH'`). Flasque sheaves have
no cohomology with supports in positive degrees; this is the acyclicity input for computing
cohomology with supports by flasque resolutions.

For closed subsets `Z ≤ S`, the triple `W ∖ S ⟶ W ∖ Z ⟶ W` gives the long exact sequence of
supports

`⋯ ⟶ H_Zⁿ(W, F) ⟶ H_Sⁿ(W, F) ⟶ H_Sⁿ(W ∖ Z, F) ⟶ H_Zⁿ⁺¹(W, F) ⟶ ⋯`,

whose first map enlarges the support and whose second map is restriction to `W ∖ Z`. When
`H_Zⁿ(W, F)` and `H_Zⁿ⁺¹(W, F)` vanish, restriction is an isomorphism
`H_Sⁿ(W, F) ≃+ H_Sⁿ(W ∖ Z, F)`.

For opens `W' ≤ W`, the inclusion of pairs `(W', W' ∖ S) ⟶ (W, W ∖ S)` induces restriction maps
`H_Sⁿ(W, F) ⟶ H_Sⁿ(W', F)`, which make `W ↦ H_Sⁿ(W, F)` a presheaf; sheafifying it gives the local
cohomology sheaves of `F` with supports in `S` (`TauCeti.Topology.Sheaves.LocalCohomology.Basic`).
On an open `W` disjoint from `S` the inclusion `W ∖ S ⟶ W` is an isomorphism, so `H_Sⁿ(W, F) = 0`.
*Excision* says that cohomology with supports in `S` only depends on a neighbourhood of `S`: if
`S ∩ W ⊆ W'`, restriction is an isomorphism `H_Sⁿ(W, F) ≃+ H_Sⁿ(W', F)`. The proof shows that the
map of relative free sheaves `ℤ_{W', W' ∖ S} ⟶ ℤ_{W, W ∖ S}` is already an isomorphism, by the
Yoneda criterion `TauCeti.CategoryTheory.FreeSheafSections.isIso_relativeCokernelMap_iff`: a section
over `W'` supported in `S` glues with zero on `W ∖ S` to a unique section over `W` supported in `S`.

## Main declarations

* `CategoryTheory.Sheaf.supportedSections F S W`: the sections `Γ_S(W, F)` of `F` over `W`
  supported in `S`;
* `CategoryTheory.Sheaf.supportedH F S W n`: the cohomology `H_Sⁿ(W, F)` of `F` on `W` with
  supports in `S`;
* `CategoryTheory.Sheaf.supportedHZeroEquiv`: `H_S⁰(W, F) ≃+ Γ_S(W, F)`;
* `CategoryTheory.Sheaf.subsingleton_supportedH_of_le_compl`: `H_Sⁿ(W, F) = 0` when `W` is disjoint
  from `S`;
* `CategoryTheory.Sheaf.relativeH'.subsingleton_succ_of_isFlasque`: a flasque sheaf has no relative
  cohomology in positive degrees for an inclusion of opens; in particular it has no cohomology with
  supports in positive degrees.
* `CategoryTheory.Sheaf.relativeH'.extClass_postcomp_bijective_of_isFlasque`: dimension
  shifting, the connecting maps `Hⁿ⁺¹(V, U; F₃) ⟶ Hⁿ⁺²(V, U; F₁)` of a short exact sequence
  `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` with `F₂` flasque are bijective;
* `CategoryTheory.Sheaf.supportedHRestrict`: the restriction map `H_Sⁿ(W, F) ⟶ H_Sⁿ(W', F)` for
  `W' ≤ W`, and `CategoryTheory.Sheaf.supportedHPresheaf F S n`, the presheaf `W ↦ H_Sⁿ(W, F)`;
* `CategoryTheory.Sheaf.relativeH'.mk₀_g_postcomp_bijective_of_isFlasque`: for such a sequence
  with `F₁` flasque, the maps `Hⁿ⁺¹(V, U; F₂) ⟶ Hⁿ⁺¹(V, U; F₃)` are bijective;
* `CategoryTheory.Sheaf.supportedHPresheafPostcomp`: the morphism of presheaves
  `H_Sᵐ(-, F) ⟶ H_Sᵏ(-, G)` given by the Yoneda product with a class in `Extⁿ(F, G)`, an
  isomorphism when the Yoneda products are bijective on every open
  (`CategoryTheory.Sheaf.isIso_supportedHPresheafPostcomp`);
* `CategoryTheory.Sheaf.supportedHPresheafδ`: the connecting morphism
  `H_Sⁿ(-, F₃) ⟶ H_Sⁿ⁺¹(-, F₁)` of presheaves attached to a short exact sequence
  `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0`, an isomorphism in positive degrees when `F₂` is flasque
  (`CategoryTheory.Sheaf.isIso_supportedHPresheafδ_succ`);
* `CategoryTheory.Sheaf.supportedHEquivOfSubset`: cohomology with supports in `S` on an open
  `W ⊆ S` is cohomology, `H_Sⁿ(W, F) ≃+ Hⁿ(W, F)`, for instance for `S = X`;
* `CategoryTheory.Sheaf.existsUnique_mem_supportedSections_map_eq`: excision for sections
  supported in `S`;
* `TopologicalSpace.Closeds.isIso_relativeCokernelMap_complInclusion`: excision for the
  relative free sheaves `ℤ_{W, W ∖ S}`;
* `CategoryTheory.Sheaf.supportedHExcisionEquiv`: excision `H_Sⁿ(W, F) ≃+ H_Sⁿ(W', F)` when
  `S ∩ W ⊆ W'`;
* `CategoryTheory.Sheaf.supportedHRestrictEquiv`: the restriction isomorphism when the
  adjacent cohomology groups supported in `Z` vanish.
* `CategoryTheory.Sheaf.supportedHPresheafMap`: enlargement of support on abelian presheaves,
  compatible with Yoneda postcomposition and forgetting support.
* `CategoryTheory.Sheaf.supportedHMap` and `CategoryTheory.Sheaf.supportedHδ`: for `Z ≤ S`, the map
  `H_Zⁿ(W, F) ⟶ H_Sⁿ(W, F)` and the connecting map `H_Sⁿ(W ∖ Z, F) ⟶ H_Zⁿ⁺¹(W, F)` of the long
  exact sequence of supports, whose exactness is
  `CategoryTheory.Sheaf.exact_supportedHMap_supportedHRestrict`,
  `CategoryTheory.Sheaf.exact_supportedHRestrict_supportedHδ` and
  `CategoryTheory.Sheaf.exact_supportedHδ_supportedHMap`.
* `CategoryTheory.Sheaf.subsingleton_supportedH_of_finite_filtration`: vanishing on the layers
  and at the endpoint implies vanishing for each stage of a finite closed filtration.

## References

* S. Bloch and A. Ogus, *Gersten’s conjecture and the homology of schemes*, Lemma (2.1.2).
* [Finite filtration vanishing](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Support/FiniteFiltrationVanishing.lean).

* A. Grothendieck, *Local cohomology*, Lecture Notes in Mathematics 41, §1.
* R. Hartshorne, *Algebraic Geometry*, Exercises III.2.3–2.4.
* M. Kashiwara and P. Schapira, *Sheaves on Manifolds*, §2.3 and §2.6.
-/

public section

open CategoryTheory Opposite TopologicalSpace TauCeti TauCeti.CategoryTheory

universe u

/-- The inclusion `W ∖ S ⟶ W` of the complement of a closed subset `S` in an open `W`. -/
abbrev TopologicalSpace.Closeds.complInclusion {X : TopCat.{u}} (S : Closeds X) (W : Opens X) :
    W ⊓ S.compl ⟶ W :=
  homOfLE inf_le_left

/-- The preimage of the complement `W ∖ S` of a closed subset `S` in an open `W` is the complement
of the preimage of `S` in the preimage of `W`. -/
lemma TopologicalSpace.Closeds.map_inf_compl {X Y : TopCat.{u}} (f : X ⟶ Y) (S : Closeds Y)
    (W : Opens Y) :
    (Opens.map f).obj (W ⊓ S.compl) = (Opens.map f).obj W ⊓ (S.preimage f.hom.continuous).compl :=
  (rfl)

namespace CategoryTheory

namespace Sheaf

open Abelian

variable {X : TopCat.{u}} (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})

noncomputable section

/-- The sections of `F` over `W` supported in the closed subset `S`, that is, whose restriction to
`W ∖ S` vanishes. -/
def supportedSections (S : Closeds X) (W : Opens X) : AddSubgroup (F.obj.obj (op W)) :=
  (F.obj.map (S.complInclusion W).op).hom.ker

@[simp]
lemma mem_supportedSections_iff {S : Closeds X} {W : Opens X} {s : F.obj.obj (op W)} :
    s ∈ F.supportedSections S W ↔ F.obj.map (S.complInclusion W).op s = 0 :=
  Iff.rfl

/-- A section is supported in `S` exactly when its support, the set of points at which its germ
is nonzero, lies in `S`. -/
lemma mem_supportedSections_iff_sectionSupport_subset {S : Closeds X} {W : Opens X}
    {s : F.obj.obj (op W)} : s ∈ F.supportedSections S W ↔
      TopCat.Presheaf.sectionSupport F.obj s ⊆ S :=
  TopCat.Presheaf.map_eq_zero_iff_sectionSupport_subset F S s

/-- A morphism of sheaves maps sections supported in `S` to sections supported in `S`. -/
lemma map_mem_supportedSections {F G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    (f : F ⟶ G) {S : Closeds X} {W : Opens X} {s : F.obj.obj (op W)}
    (hs : s ∈ F.supportedSections S W) : f.hom.app (op W) s ∈ G.supportedSections S W := by
  rw [mem_supportedSections_iff] at hs ⊢
  simp [← NatTrans.naturality_apply, hs]

/-- The restriction of a section supported in `S` to a smaller open is supported in `S`. -/
lemma map_mem_supportedSections_of_le {S : Closeds X} {W' W : Opens X} (h : W' ≤ W)
    {s : F.obj.obj (op W)} (hs : s ∈ F.supportedSections S W) :
    F.obj.map (homOfLE h).op s ∈ F.supportedSections S W' := by
  rw [mem_supportedSections_iff] at hs ⊢
  -- both composites are the inclusion `W' ∖ S ⟶ W`
  simpa [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp] using
    congr(F.obj.map (homOfLE (inf_le_inf_right S.compl h)).op $hs)

/-- The cohomology `H_Sⁿ(W, F)` of `F` on `W` with supports in the closed subset `S`: the relative
cohomology of the inclusion `W ∖ S ⟶ W`. -/
abbrev supportedH (S : Closeds X) (W : Opens X) (n : ℕ) : Type u :=
  F.relativeH' (S.complInclusion W) n

/-- Degree-zero cohomology with supports in `S` is the group of sections supported in `S`. -/
def supportedHZeroEquiv (S : Closeds X) (W : Opens X) :
    F.supportedH S W 0 ≃+ F.supportedSections S W :=
  (freeYonedaSheafSections _).relativeExtZeroEquiv F (S.complInclusion W)

@[simp]
lemma coe_supportedHZeroEquiv_apply (S : Closeds X) (W : Opens X) (x : F.supportedH S W 0) :
    (F.supportedHZeroEquiv S W x : F.obj.obj (op W)) =
      (freeYonedaSheafSections _).relativeExtZeroEquiv F (S.complInclusion W) x :=
  (rfl)

/-- The restriction map `H_Sⁿ(W, F) ⟶ H_Sⁿ(W', F)` of cohomology with supports in `S` to a smaller
open `W' ≤ W`, induced by the inclusion of pairs `(W', W' ∖ S) ⟶ (W, W ∖ S)`. -/
def supportedHRestrict (S : Closeds X) {W' W : Opens X} (h : W' ≤ W) (n : ℕ) :
    F.supportedH S W n →+ F.supportedH S W' n :=
  RelativeExt.map (freeYonedaSheafFunctor _) F (S.complInclusion W) (S.complInclusion W')
    (homOfLE (inf_le_inf_right S.compl h)) (homOfLE h) rfl n

/-- Restriction of cohomology with supports is the map of relative cohomology induced by the
inclusion of pairs `(W', W' ∖ S) ⟶ (W, W ∖ S)`. -/
lemma supportedHRestrict_apply (S : Closeds X) {W' W : Opens X} (h : W' ≤ W) {n : ℕ}
    (x : F.supportedH S W n) :
    F.supportedHRestrict S h n x =
      RelativeExt.map (freeYonedaSheafFunctor _) F (S.complInclusion W) (S.complInclusion W')
        (homOfLE (inf_le_inf_right S.compl h)) (homOfLE h) rfl n x :=
  (rfl)

@[simp]
lemma supportedHRestrict_self (S : Closeds X) (W : Opens X) {n : ℕ} (x : F.supportedH S W n) :
    F.supportedHRestrict S (le_refl W) n x = x :=
  -- `homOfLE` of a reflexivity proof is the identity of the thin category `Opens X`
  RelativeExt.map_id (freeYonedaSheafFunctor _) F (S.complInclusion W) x

@[simp]
lemma supportedHRestrict_supportedHRestrict (S : Closeds X) {W'' W' W : Opens X} (h' : W'' ≤ W')
    (h : W' ≤ W) {n : ℕ} (x : F.supportedH S W n) :
    F.supportedHRestrict S h' n (F.supportedHRestrict S h n x) =
      F.supportedHRestrict S (h'.trans h) n x :=
  RelativeExt.map_map (freeYonedaSheafFunctor _) F _ _ _ _ _ _ _ _ _ x

/-- Restriction of cohomology with supports commutes with the Yoneda product by an `Ext` class
between coefficient sheaves, such as the map induced by a morphism of sheaves or the connecting
class of a short exact sequence of sheaves. -/
lemma supportedHRestrict_comp {G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    (S : Closeds X) {W' W : Opens X} (h : W' ≤ W) {m n k : ℕ} (x : F.supportedH S W m)
    (α : Ext F G n) (hk : m + n = k) :
    G.supportedHRestrict S h k (x.comp α hk) = (F.supportedHRestrict S h m x).comp α hk :=
  RelativeExt.map_comp (freeYonedaSheafFunctor _) F _ _ _ _ _ x α hk

/-- Under `supportedHZeroEquiv`, restriction of degree-zero cohomology with supports is the
restriction of sections. -/
lemma coe_supportedHZeroEquiv_supportedHRestrict (S : Closeds X) {W' W : Opens X} (h : W' ≤ W)
    (x : F.supportedH S W 0) :
    (F.supportedHZeroEquiv S W' (F.supportedHRestrict S h 0 x) : F.obj.obj (op W')) =
      F.obj.map (homOfLE h).op (F.supportedHZeroEquiv S W x) :=
  (freeYonedaSheafSections _).coe_relativeExtZeroEquiv_map F _ _ _ _ _ x

/-- The presheaf `W ↦ H_Sⁿ(W, F)` of cohomology with supports in `S`, with the restriction maps
`CategoryTheory.Sheaf.supportedHRestrict`. -/
@[expose, simps map]
def supportedHPresheaf (S : Closeds X) (n : ℕ) : TopCat.Presheaf AddCommGrpCat.{u} X where
  obj W := AddCommGrpCat.of (F.supportedH S W.unop n)
  map f := AddCommGrpCat.ofHom (F.supportedHRestrict S (leOfHom f.unop) n)
  map_id W := by
    ext x
    exact F.supportedHRestrict_self S W.unop x
  map_comp f g := by
    ext x
    exact (F.supportedHRestrict_supportedHRestrict S _ _ x).symm

@[simp]
lemma supportedHPresheaf_obj (S : Closeds X) (n : ℕ) (W : (Opens X)ᵒᵖ) :
    (F.supportedHPresheaf S n).obj W = AddCommGrpCat.of (F.supportedH S W.unop n) :=
  (rfl)

/-- Cohomology with supports in `S` vanishes on an open `W` disjoint from `S`, where the inclusion
`W ∖ S ⟶ W` is an isomorphism. -/
theorem subsingleton_supportedH_of_le_compl (S : Closeds X) {W : Opens X} (hW : W ≤ S.compl)
    (n : ℕ) : Subsingleton (F.supportedH S W n) :=
  haveI : IsIso (S.complInclusion W) :=
    ⟨homOfLE (le_inf le_rfl hW), Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  RelativeExt.subsingleton_of_epi (freeYonedaSheafFunctor _) F _ n

/-- Cohomology with supports in `S` on an open `W` contained in `S` is cohomology: the map
`H_Sⁿ(W, F) ⟶ Hⁿ(W, F)` of the support sequence is bijective, since its third term is the
cohomology of the empty open `W ∖ S`. For `S = ⊤` this says `H_Xⁿ(W, F) ≃+ Hⁿ(W, F)`. -/
noncomputable def supportedHEquivOfSubset (S : Closeds X) {W : Opens X} (hW : (W : Set X) ⊆ S)
    (n : ℕ) : F.supportedH S W n ≃+ F.H' n W :=
  relativeH'.toH'AddEquiv F _
    -- `W ∖ S` is empty, so the empty sieve covers it: a point of `W ⊓ S.compl` lies in `W`,
    -- hence in `S`, and not in `S`.
    (isZero_freeYonedaSheaf_of_bot_mem _
      fun _ hx ↦ (hx.2 (hW hx.1)).elim) n

@[simp]
lemma supportedHEquivOfSubset_apply (S : Closeds X) {W : Opens X} (hW : (W : Set X) ⊆ S) {n : ℕ}
    (x : F.supportedH S W n) :
    F.supportedHEquivOfSubset S hW n x = relativeH'.toH' F (S.complInclusion W) n x :=
  relativeH'.toH'AddEquiv_apply _ _ _ x

/-- Excision for sections with supports: if `W' ≤ W` and `S ∩ W ⊆ W'` (that is,
`W ≤ W' ⊔ (X ∖ S)`), then every section over `W'` supported in `S` is the restriction of a unique
section over `W` supported in `S`, namely the one gluing it with zero on `W ∖ S`. -/
theorem existsUnique_mem_supportedSections_map_eq {S : Closeds X} {W' W : Opens X} (h : W' ≤ W)
    (hW : W ≤ W' ⊔ S.compl) {s : F.obj.obj (op W')} (hs : s ∈ F.supportedSections S W') :
    ∃! t : F.obj.obj (op W), t ∈ F.supportedSections S W ∧ F.obj.map (homOfLE h).op t = s := by
  -- restrictions of `s` to opens disjoint from `S` vanish
  have hzero (V : Opens X) (k : V ⟶ W') (hV : V ≤ S.compl) : F.obj.map k.op s = 0 := by
    rw [show k = homOfLE (le_inf k.le hV) ≫ S.complInclusion W' from Subsingleton.elim _ _, op_comp,
      Functor.map_comp, ConcreteCategory.comp_apply, (F.mem_supportedSections_iff).1 hs, map_zero]
  let U : Bool → Opens X := fun b ↦ cond b W' (W ⊓ S.compl)
  let sf : ∀ b, F.obj.obj (op (U b)) := fun b ↦ match b with
    | true => s
    | false => 0
  have hsf : TopCat.Presheaf.IsCompatible F.obj U sf := by
    rintro (_ | _) (_ | _)
    · simp [sf]
    · exact (map_zero _).trans (hzero _ _ (inf_le_left.trans inf_le_right)).symm
    · exact (hzero _ _ (inf_le_right.trans inf_le_right)).trans (map_zero _).symm
    · -- the two inclusions `W' ⊓ W' ⟶ W'` coincide in the thin category `Opens X`
      rfl
  have hcover : W ≤ iSup U := fun x hx ↦ by
    rcases Opens.mem_sup.1 (hW hx) with hx' | hx'
    exacts [Opens.mem_iSup.2 ⟨true, hx'⟩, Opens.mem_iSup.2 ⟨false, hx, hx'⟩]
  obtain ⟨t, ht, ht'⟩ := TopCat.Sheaf.existsUnique_gluing' F U W
    (fun b ↦ homOfLE (by cases b; exacts [inf_le_left, h])) hcover sf hsf
  refine ⟨t, ⟨ht false, ht true⟩, fun t' ⟨h₁, h₂⟩ ↦ ht' t' ?_⟩
  rintro (_ | _)
  exacts [h₁, h₂]

end

end Sheaf

end CategoryTheory

namespace TopologicalSpace.Closeds

/-- Excision for the relative free sheaves of closed supports: if `W' ≤ W` and `S ∩ W ⊆ W'` (that
is, `W ≤ W' ⊔ (X ∖ S)`), the map `ℤ_{W', W' ∖ S} ⟶ ℤ_{W, W ∖ S}` is an isomorphism. -/
theorem isIso_relativeCokernelMap_complInclusion {X : TopCat.{u}} (S : Closeds X)
    {W' W : Opens X} (h : W' ≤ W) (hW : W ≤ W' ⊔ S.compl) :
    IsIso (relativeCokernelMap (freeYonedaSheafFunctor (Opens.grothendieckTopology X))
      (S.complInclusion W') (S.complInclusion W)
      (homOfLE (inf_le_inf_right S.compl h)) (homOfLE h) rfl) :=
  ((freeYonedaSheafSections _).isIso_relativeCokernelMap_iff _ _ _ _ _).2 fun F _ hs ↦
    F.existsUnique_mem_supportedSections_map_eq h hW hs

end TopologicalSpace.Closeds

namespace CategoryTheory

namespace Sheaf

variable {X : TopCat.{u}} (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})

/-- Excision for cohomology with supports: if `W' ≤ W` and `S ∩ W ⊆ W'` (that is,
`W ≤ W' ⊔ (X ∖ S)`), restriction is an isomorphism `H_Sⁿ(W, F) ≃+ H_Sⁿ(W', F)`. -/
noncomputable def supportedHExcisionEquiv (S : Closeds X) {W' W : Opens X} (h : W' ≤ W)
    (hW : W ≤ W' ⊔ S.compl) (n : ℕ) : F.supportedH S W n ≃+ F.supportedH S W' n :=
  haveI := S.isIso_relativeCokernelMap_complInclusion h hW
  RelativeExt.mapAddEquiv (freeYonedaSheafFunctor _) F (S.complInclusion W) (S.complInclusion W')
    (homOfLE (inf_le_inf_right S.compl h)) (homOfLE h) rfl n

@[simp]
lemma supportedHExcisionEquiv_apply (S : Closeds X) {W' W : Opens X} (h : W' ≤ W)
    (hW : W ≤ W' ⊔ S.compl) {n : ℕ} (x : F.supportedH S W n) :
    F.supportedHExcisionEquiv S h hW n x = F.supportedHRestrict S h n x :=
  haveI := S.isIso_relativeCokernelMap_complInclusion h hW
  RelativeExt.mapAddEquiv_apply (freeYonedaSheafFunctor _) F _ _ _ _ _ x

section supportSequence

open Abelian

variable {Z S : Closeds X}

/-- For closed subsets `Z ≤ S`, the map `H_Zⁿ(W, F) ⟶ H_Sⁿ(W, F)` enlarging the support, induced
by the inclusion of pairs `(W, W ∖ S) ⟶ (W, W ∖ Z)`. -/
noncomputable def supportedHMap (hZS : Z ≤ S) (W : Opens X) (n : ℕ) :
    F.supportedH Z W n →+ F.supportedH S W n :=
  RelativeExt.map (freeYonedaSheafFunctor _) F (Z.complInclusion W) (S.complInclusion W)
    (homOfLE (inf_le_inf_left W ((Closeds.complOrderIso X).monotone hZS))) (𝟙 W) rfl n

/-- Enlargement of support commutes with the Yoneda product in the coefficients. -/
lemma supportedHMap_comp
    {G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    (hZS : Z ≤ S) (W : Opens X) {m n k : ℕ} (x : F.supportedH Z W m)
    (α : Ext F G n) (hk : m + n = k) :
    G.supportedHMap hZS W k (x.comp α hk) = (F.supportedHMap hZS W m x).comp α hk :=
  RelativeExt.map_comp (freeYonedaSheafFunctor _) F _ _ _ _ _ x α hk

/-- The map enlarging support is induced by the inclusion of the corresponding pairs. -/
lemma supportedHMap_apply (hZS : Z ≤ S) (W : Opens X) {n : ℕ} (x : F.supportedH Z W n) :
    F.supportedHMap hZS W n x =
      RelativeExt.map (freeYonedaSheafFunctor _) F (Z.complInclusion W) (S.complInclusion W)
        (homOfLE (inf_le_inf_left W ((Closeds.complOrderIso X).monotone hZS))) (𝟙 W) rfl n x :=
  (rfl)

/-- Enlarging support and then forgetting it gives the original ordinary cohomology class. -/
@[simp]
lemma toH'_supportedHMap (hZS : Z ≤ S) (W : Opens X) {n : ℕ} (x : F.supportedH Z W n) :
    relativeH'.toH' F (S.complInclusion W) n (F.supportedHMap hZS W n x) =
      relativeH'.toH' F (Z.complInclusion W) n x := by
  simpa only [supportedHMap_apply, CategoryTheory.Functor.map_id, op_id,
    AddCommGrpCat.id_apply] using
    (relativeH'.toH'_map F (Z.complInclusion W) (S.complInclusion W)
      (homOfLE (inf_le_inf_left W ((Closeds.complOrderIso X).monotone hZS))) (𝟙 W) rfl x)

@[simp]
lemma supportedHMap_self (Z : Closeds X) (W : Opens X) {n : ℕ} (x : F.supportedH Z W n) :
    F.supportedHMap (le_refl Z) W n x = x :=
  -- `homOfLE` of a reflexivity proof is the identity of the thin category `Opens X`
  RelativeExt.map_id (freeYonedaSheafFunctor _) F (Z.complInclusion W) x

@[simp]
lemma supportedHMap_supportedHMap {T : Closeds X} (hZS : Z ≤ S) (hST : S ≤ T) (W : Opens X)
    {n : ℕ} (x : F.supportedH Z W n) :
    F.supportedHMap hST W n (F.supportedHMap hZS W n x) = F.supportedHMap (hZS.trans hST) W n x :=
  RelativeExt.map_map (freeYonedaSheafFunctor _) F _ _ _ _ _ _ _ _ _ x

/-- Enlarging the support commutes with restriction to a smaller open `W' ≤ W`. -/
@[simp]
lemma supportedHRestrict_supportedHMap (hZS : Z ≤ S) {W' W : Opens X} (h : W' ≤ W) {n : ℕ}
    (x : F.supportedH Z W n) :
    F.supportedHRestrict S h n (F.supportedHMap hZS W n x) =
      F.supportedHMap hZS W' n (F.supportedHRestrict Z h n x) := by
  simp only [supportedHRestrict, supportedHMap, RelativeExt.map_map]
  -- both sides are induced by morphisms of pairs from `(W', W' ∖ S)` to `(W, W ∖ Z)`, which
  -- agree because `Opens X` is a thin category
  rfl

/-- For closed subsets `Z ≤ S`, enlargement of support defines a morphism of presheaves
`H_Zⁿ(-, G) ⟶ H_Sⁿ(-, G)` of abelian groups. -/
noncomputable def supportedHPresheafMap
    (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    {Z S : Closeds X} (hZS : Z ≤ S) (n : ℕ) :
    G.supportedHPresheaf Z n ⟶ G.supportedHPresheaf S n where
  app W := AddCommGrpCat.ofHom (G.supportedHMap hZS W.unop n)
  naturality W W' h := by
    ext x
    exact (G.supportedHRestrict_supportedHMap hZS (leOfHom h.unop) x).symm

/-- The component of the presheaf map is enlargement on cohomology. -/
@[simp]
lemma supportedHPresheafMap_app_apply
    (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    {Z S : Closeds X} (hZS : Z ≤ S) (n : ℕ) (W : (Opens X)ᵒᵖ)
    (x : G.supportedH Z W.unop n) :
    (G.supportedHPresheafMap hZS n).app W x = G.supportedHMap hZS W.unop n x :=
  (rfl)

/-- Enlarging support to itself is the identity on the presheaf. -/
@[simp]
lemma supportedHPresheafMap_refl
    (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (Z : Closeds X) (n : ℕ) :
    G.supportedHPresheafMap (le_refl Z) n = 𝟙 _ := by
  ext W x
  exact G.supportedHMap_self Z W.unop x

/-- Successive enlargements of support compose. -/
@[reassoc (attr := simp)]
lemma supportedHPresheafMap_comp
    (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    {Z S T : Closeds X} (hZS : Z ≤ S) (hST : S ≤ T) (n : ℕ) :
    G.supportedHPresheafMap hZS n ≫ G.supportedHPresheafMap hST n =
      G.supportedHPresheafMap (hZS.trans hST) n := by
  ext W x
  exact G.supportedHMap_supportedHMap hZS hST W.unop x

/-- Under `supportedHZeroEquiv`, enlarging the support in degree zero is the inclusion of
`Γ_Z(W, F)` in `Γ_S(W, F)`. -/
lemma coe_supportedHZeroEquiv_supportedHMap (hZS : Z ≤ S) (W : Opens X)
    (x : F.supportedH Z W 0) :
    (F.supportedHZeroEquiv S W (F.supportedHMap hZS W 0 x) : F.obj.obj (op W)) =
      F.supportedHZeroEquiv Z W x := by
  rw [coe_supportedHZeroEquiv_apply, supportedHMap, FreeSheafSections.coe_relativeExtZeroEquiv_map]
  simp

/-- The connecting map `H_Sⁿ(W ∖ Z, F) ⟶ H_Zⁿ⁺¹(W, F)` of the long exact sequence of supports: the
connecting map of the triple `(W ∖ Z) ∖ S ⟶ W ∖ Z ⟶ W`. -/
noncomputable def supportedHδ (Z S : Closeds X) (W : Opens X) {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) :
    F.supportedH S (W ⊓ Z.compl) n₀ →+ F.supportedH Z W n₁ :=
  RelativeExt.tripleδ (freeYonedaSheafFunctor _) F (S.complInclusion (W ⊓ Z.compl))
    (Z.complInclusion W) h

/-- The connecting map of the long exact sequence of supports is the connecting map
`Hⁿ(W ∖ Z, (W ∖ Z) ∖ S; F) ⟶ Hⁿ⁺¹(W, W ∖ Z; F)` of the triple `(W ∖ Z) ∖ S ⟶ W ∖ Z ⟶ W`. -/
lemma supportedHδ_apply (Z S : Closeds X) (W : Opens X) {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁)
    (x : F.supportedH S (W ⊓ Z.compl) n₀) :
    F.supportedHδ Z S W h x =
      RelativeExt.tripleδ (freeYonedaSheafFunctor _) F (S.complInclusion (W ⊓ Z.compl))
        (Z.complInclusion W) h x :=
  -- `supportedHδ` is defined as this connecting map
  (rfl)

/-- If `Z ≤ S`, the cohomology with supports `H_Sⁿ(W, F)` is the relative cohomology of the
triple's composite inclusion `(W ∖ Z) ∖ S ⟶ W`. -/
private noncomputable def supportedHTripleEquiv (hZS : Z ≤ S) (W : Opens X) (n : ℕ) :
    F.supportedH S W n ≃+ F.relativeH' (S.complInclusion (W ⊓ Z.compl) ≫ Z.complInclusion W) n :=
  -- since `S.compl ≤ Z.compl`, the opens `(W ∖ Z) ∖ S` and `W ∖ S` are equal
  haveI : IsIso (homOfLE (inf_le_inf_right S.compl inf_le_left) :
      W ⊓ Z.compl ⊓ S.compl ⟶ W ⊓ S.compl) :=
    homOfLE_isIso_of_eq _ (by rw [inf_assoc,
      inf_eq_right.2 (show S.compl ≤ Z.compl from (Closeds.complOrderIso X).monotone hZS)])
  RelativeExt.mapAddEquiv (freeYonedaSheafFunctor _) F (S.complInclusion W) _
    (homOfLE (inf_le_inf_right S.compl inf_le_left)) (𝟙 W) rfl n

/-- Enlarging the support is the first map of the long exact sequence of the triple. -/
private lemma map_triple_eq_supportedHMap (hZS : Z ≤ S) (W : Opens X) (n : ℕ) :
    (RelativeExt.map (freeYonedaSheafFunctor _) F (Z.complInclusion W)
        (S.complInclusion (W ⊓ Z.compl) ≫ Z.complInclusion W) (S.complInclusion (W ⊓ Z.compl))
        (𝟙 W) (by simp) n).comp (AddEquiv.refl _).toAddMonoidHom =
      (supportedHTripleEquiv F hZS W n).toAddMonoidHom.comp (F.supportedHMap hZS W n) := by
  ext x
  simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply,
    AddEquiv.refl_apply, supportedHTripleEquiv, RelativeExt.mapAddEquiv_apply, supportedHMap,
    RelativeExt.map_map]
  -- the two morphisms of pairs agree, because `Opens X` is a thin category
  rfl

/-- Restricting to `W ∖ Z` is the second map of the long exact sequence of the triple. -/
private lemma map_triple_comp_eq_supportedHRestrict (hZS : Z ≤ S) (W : Opens X) (n : ℕ) :
    (RelativeExt.map (freeYonedaSheafFunctor _) F
        (S.complInclusion (W ⊓ Z.compl) ≫ Z.complInclusion W) (S.complInclusion (W ⊓ Z.compl))
        (𝟙 _) (Z.complInclusion W) (by simp) n).comp
        (supportedHTripleEquiv F hZS W n).toAddMonoidHom =
      (AddEquiv.refl _).toAddMonoidHom.comp (F.supportedHRestrict S inf_le_left n) := by
  ext x
  simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply,
    AddEquiv.refl_apply, supportedHTripleEquiv, RelativeExt.mapAddEquiv_apply, supportedHRestrict,
    RelativeExt.map_map]
  -- the two morphisms of pairs agree, because `Opens X` is a thin category
  rfl

/-- The long exact sequence of supports `⋯ ⟶ H_Zⁿ(W, F) ⟶ H_Sⁿ(W, F) ⟶ H_Sⁿ(W ∖ Z, F) ⟶ ⋯` for
closed subsets `Z ≤ S` is exact at `H_Sⁿ(W, F)`: a class with supports in `S` comes from a class
with supports in `Z` exactly when it restricts to zero on `W ∖ Z`. -/
theorem exact_supportedHMap_supportedHRestrict (hZS : Z ≤ S) (W : Opens X) (n : ℕ) :
    Function.Exact (F.supportedHMap hZS W n)
      (F.supportedHRestrict S (inf_le_left : W ⊓ Z.compl ≤ W) n) :=
  Function.Exact.of_ladder_addEquiv_of_exact' (AddEquiv.refl _) (supportedHTripleEquiv F hZS W n)
    (AddEquiv.refl _) (map_triple_eq_supportedHMap F hZS W n)
    (map_triple_comp_eq_supportedHRestrict F hZS W n)
    (RelativeExt.exact_map_map (freeYonedaSheafFunctor _) F (S.complInclusion (W ⊓ Z.compl))
      (Z.complInclusion W) n)

/-- The long exact sequence of supports for closed subsets `Z ≤ S` is exact at
`H_Sⁿ(W ∖ Z, F)`: the kernel of the connecting map consists of the restrictions of classes on `W`
with supports in `S`. -/
theorem exact_supportedHRestrict_supportedHδ (hZS : Z ≤ S) (W : Opens X) {n₀ n₁ : ℕ}
    (h : 1 + n₀ = n₁) :
    Function.Exact (F.supportedHRestrict S (inf_le_left : W ⊓ Z.compl ≤ W) n₀)
      (F.supportedHδ Z S W h) :=
  Function.Exact.of_ladder_addEquiv_of_exact' (supportedHTripleEquiv F hZS W n₀) (AddEquiv.refl _)
    (AddEquiv.refl _) (map_triple_comp_eq_supportedHRestrict F hZS W n₀) rfl
    (RelativeExt.exact_map_tripleδ (freeYonedaSheafFunctor _) F (S.complInclusion (W ⊓ Z.compl))
      (Z.complInclusion W) h)

/-- The long exact sequence of supports for closed subsets `Z ≤ S` is exact at
`H_Zⁿ⁺¹(W, F)`: a class with supports in `Z` becomes zero with supports in `S` exactly when it
comes from `H_Sⁿ(W ∖ Z, F)` under the connecting map. -/
theorem exact_supportedHδ_supportedHMap (hZS : Z ≤ S) (W : Opens X) {n₀ n₁ : ℕ}
    (h : 1 + n₀ = n₁) :
    Function.Exact (F.supportedHδ Z S W h) (F.supportedHMap hZS W n₁) :=
  Function.Exact.of_ladder_addEquiv_of_exact' (AddEquiv.refl _) (AddEquiv.refl _)
    (supportedHTripleEquiv F hZS W n₁) rfl (map_triple_eq_supportedHMap F hZS W n₁)
    (RelativeExt.exact_tripleδ_map (freeYonedaSheafFunctor _) F (S.complInclusion (W ⊓ Z.compl))
      (Z.complInclusion W) h)

/-- Removing a closed subset `Z ≤ S` does not change cohomology supported in `S` when
cohomology supported in `Z` vanishes in degrees `n` and `n+1`. -/
theorem supportedHRestrict_bijective (hZS : Z ≤ S) (W : Opens X) (n : ℕ)
    [Subsingleton (F.supportedH Z W n)] [Subsingleton (F.supportedH Z W (1 + n))] :
    Function.Bijective (F.supportedHRestrict S (inf_le_left : W ⊓ Z.compl ≤ W) n) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    obtain ⟨z, hz⟩ := (F.exact_supportedHMap_supportedHRestrict hZS W n x).1 hx
    rw [Subsingleton.elim z 0, map_zero] at hz
    exact hz.symm
  · intro x
    exact (F.exact_supportedHRestrict_supportedHδ hZS W rfl x).1 (Subsingleton.elim _ _)

/-- The canonical restriction isomorphism after removing a closed subset with vanishing
cohomology in the two adjacent degrees. -/
noncomputable def supportedHRestrictEquiv (hZS : Z ≤ S) (W : Opens X) (n : ℕ)
    [Subsingleton (F.supportedH Z W n)] [Subsingleton (F.supportedH Z W (1 + n))] :
    F.supportedH S W n ≃+ F.supportedH S (W ⊓ Z.compl) n :=
  AddEquiv.ofBijective _ (F.supportedHRestrict_bijective hZS W n)

@[simp]
lemma supportedHRestrictEquiv_apply (hZS : Z ≤ S) (W : Opens X) (n : ℕ)
    [Subsingleton (F.supportedH Z W n)] [Subsingleton (F.supportedH Z W (1 + n))]
    (x : F.supportedH S W n) :
    F.supportedHRestrictEquiv hZS W n x = F.supportedHRestrict S inf_le_left n x :=
  (rfl)

/-- The restriction isomorphism commutes with restricting the ambient open. -/
lemma supportedHRestrictEquiv_restrict (hZS : Z ≤ S) {W' W : Opens X} (h : W' ≤ W) (n : ℕ)
    [Subsingleton (F.supportedH Z W n)] [Subsingleton (F.supportedH Z W (1 + n))]
    [Subsingleton (F.supportedH Z W' n)] [Subsingleton (F.supportedH Z W' (1 + n))]
    (x : F.supportedH S W n) :
    F.supportedHRestrictEquiv hZS W' n (F.supportedHRestrict S h n x) =
      F.supportedHRestrict S (inf_le_inf_right Z.compl h) n
        (F.supportedHRestrictEquiv hZS W n x) := by
  simp only [supportedHRestrictEquiv_apply, supportedHRestrict_supportedHRestrict]

/-- Unique extension across `Z` commutes with restriction of the ambient open. -/
lemma supportedHRestrictEquiv_symm_restrict (hZS : Z ≤ S) {W' W : Opens X} (h : W' ≤ W) (n : ℕ)
    [Subsingleton (F.supportedH Z W n)] [Subsingleton (F.supportedH Z W (1 + n))]
    [Subsingleton (F.supportedH Z W' n)] [Subsingleton (F.supportedH Z W' (1 + n))]
    (x : F.supportedH S (W ⊓ Z.compl) n) :
    F.supportedHRestrict S h n ((F.supportedHRestrictEquiv hZS W n).symm x) =
      (F.supportedHRestrictEquiv hZS W' n).symm
        (F.supportedHRestrict S (inf_le_inf_right Z.compl h) n x) := by
  apply (F.supportedHRestrictEquiv hZS W' n).injective
  rw [supportedHRestrictEquiv_restrict, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-- Vanishing for the smaller support and on its complement implies vanishing for the larger
support. -/
theorem subsingleton_supportedH_of_le (hZS : Z ≤ S) (W : Opens X) (n : ℕ)
    [Subsingleton (F.supportedH Z W n)]
    [Subsingleton (F.supportedH S (W ⊓ Z.compl) n)] :
    Subsingleton (F.supportedH S W n) :=
  TauCeti.subsingleton_of_exact (F.exact_supportedHMap_supportedHRestrict hZS W n)

/-- Let S 0 ≥ ⋯ ≥ S N be a finite decreasing filtration by closed subsets. If the supported
cohomology in degree n vanishes at the endpoint and on every successive open layer, it vanishes
with each support S k on W for k ≤ N. Compare Bloch–Ogus, Lemma (2.1.2). -/
theorem subsingleton_supportedH_of_finite_filtration
    (S : ℕ → Closeds X) (N : ℕ) (hS : ∀ k < N, S (k + 1) ≤ S k)
    (W : Opens X) (n : ℕ) (hN : Subsingleton (F.supportedH (S N) W n))
    (hlayer : ∀ k < N, Subsingleton (F.supportedH (S k) (W ⊓ (S (k + 1)).compl) n))
    (k : ℕ) (hk : k ≤ N) : Subsingleton (F.supportedH (S k) W n) := by
  induction hk using Nat.decreasingInduction with
  | self => exact hN
  | of_succ k hk ih =>
      have : Subsingleton (F.supportedH (S (k + 1)) W n) := ih
      have : Subsingleton (F.supportedH (S k) (W ⊓ (S (k + 1)).compl) n) := hlayer k hk
      exact F.subsingleton_supportedH_of_le (hS k hk) W n

/-- If the endpoint and successive open layers of a finite closed filtration have vanishing
supported cohomology in degrees `n` and `1 + n`, removing the next support at any stage induces
an isomorphism on cohomology in degree `n`. -/
noncomputable def supportedHRestrictEquivOfFiniteFiltration
    (S : ℕ → Closeds X) (N : ℕ) (hS : ∀ k < N, S (k + 1) ≤ S k) (W : Opens X) (n : ℕ)
    (hN : Subsingleton (F.supportedH (S N) W n) ∧ Subsingleton (F.supportedH (S N) W (1 + n)))
    (hlayer : ∀ k < N, Subsingleton (F.supportedH (S k) (W ⊓ (S (k + 1)).compl) n) ∧
      Subsingleton (F.supportedH (S k) (W ⊓ (S (k + 1)).compl) (1 + n)))
    (k : ℕ) (hk : k < N) :
    F.supportedH (S k) W n ≃+ F.supportedH (S k) (W ⊓ (S (k + 1)).compl) n := by
  letI : Subsingleton (F.supportedH (S (k + 1)) W n) :=
    F.subsingleton_supportedH_of_finite_filtration S N hS W n hN.1
      (fun i hi ↦ (hlayer i hi).1) (k + 1) (by omega)
  letI : Subsingleton (F.supportedH (S (k + 1)) W (1 + n)) :=
    F.subsingleton_supportedH_of_finite_filtration S N hS W (1 + n) hN.2
      (fun i hi ↦ (hlayer i hi).2) (k + 1) (by omega)
  exact F.supportedHRestrictEquiv (hS k hk) W n

@[simp]
lemma supportedHRestrictEquivOfFiniteFiltration_apply
    (S : ℕ → Closeds X) (N : ℕ) (hS : ∀ k < N, S (k + 1) ≤ S k) (W : Opens X) (n : ℕ)
    (hN : Subsingleton (F.supportedH (S N) W n) ∧ Subsingleton (F.supportedH (S N) W (1 + n)))
    (hlayer : ∀ k < N, Subsingleton (F.supportedH (S k) (W ⊓ (S (k + 1)).compl) n) ∧
      Subsingleton (F.supportedH (S k) (W ⊓ (S (k + 1)).compl) (1 + n)))
    (k : ℕ) (hk : k < N) (x : F.supportedH (S k) W n) :
    F.supportedHRestrictEquivOfFiniteFiltration S N hS W n hN hlayer k hk x =
      F.supportedHRestrict (S k) inf_le_left n x :=
  (rfl)

/-- Every class away from the next support has a unique extension to `W` under the
finite-filtration vanishing hypotheses. -/
theorem existsUnique_supportedH_restrict_of_finite_filtration
    (S : ℕ → Closeds X) (N : ℕ) (hS : ∀ k < N, S (k + 1) ≤ S k) (W : Opens X) (n : ℕ)
    (hN : Subsingleton (F.supportedH (S N) W n) ∧ Subsingleton (F.supportedH (S N) W (1 + n)))
    (hlayer : ∀ k < N, Subsingleton (F.supportedH (S k) (W ⊓ (S (k + 1)).compl) n) ∧
      Subsingleton (F.supportedH (S k) (W ⊓ (S (k + 1)).compl) (1 + n)))
    (k : ℕ) (hk : k < N) (x : F.supportedH (S k) (W ⊓ (S (k + 1)).compl) n) :
    ∃! y : F.supportedH (S k) W n, F.supportedHRestrict (S k) inf_le_left n y = x := by
  let e := F.supportedHRestrictEquivOfFiniteFiltration S N hS W n hN hlayer k hk
  have he (y : F.supportedH (S k) W n) : e y = F.supportedHRestrict (S k) inf_le_left n y := rfl
  refine ⟨e.symm x, ?_, fun y hy ↦ e.injective ?_⟩
  · change e (e.symm x) = x
    exact e.apply_symm_apply x
  · rw [he, hy, e.apply_symm_apply]


end supportSequence

end Sheaf

end CategoryTheory

namespace CategoryTheory

namespace Sheaf

namespace relativeH'

variable {X : TopCat.{u}} (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})

/-- A flasque sheaf has no relative cohomology in positive degrees for an inclusion of opens. In
particular, `H_Sⁿ⁺¹(W, F)` vanishes for a flasque sheaf `F`. -/
instance subsingleton_succ_of_isFlasque [TopCat.Presheaf.IsFlasque F.obj]
    {U V : Opens X} (i : U ⟶ V) (n : ℕ) : Subsingleton (F.relativeH' i (n + 1)) := by
  cases n with
  | zero =>
    refine subsingleton_one F i ?_ inferInstance
    rw [← AddCommGrpCat.epi_iff_surjective]
    infer_instance
  | succ n => exact subsingleton_add_two F i inferInstance inferInstance

/-- **Dimension shifting** for relative cohomology: if `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` is a short exact
sequence of sheaves with `F₂` flasque, the connecting map `Hⁿ⁺¹(V, U; F₃) ⟶ Hⁿ⁺²(V, U; F₁)` is
bijective. In particular this applies to cohomology with supports
`H_Sⁿ⁺¹(W, F₃) ⟶ H_Sⁿ⁺²(W, F₁)`. -/
theorem extClass_postcomp_bijective_of_isFlasque
    {T : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
    (hT : T.ShortExact) [TopCat.Presheaf.IsFlasque T.X₂.obj] {U V : Opens X} (i : U ⟶ V)
    (n : ℕ) :
    Function.Bijective (hT.extClass.postcomp _ (rfl : n + 1 + 1 = n + 2) :
      T.X₃.relativeH' i (n + 1) →+ T.X₁.relativeH' i (n + 2)) :=
  hT.extClass_postcomp_bijective _ rfl (subsingleton_succ_of_isFlasque T.X₂ i n)
    (subsingleton_succ_of_isFlasque T.X₂ i (n + 1))

/-- If `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` is a short exact sequence of sheaves with `F₁` flasque, the map
`Hⁿ⁺¹(V, U; F₂) ⟶ Hⁿ⁺¹(V, U; F₃)` induced by `F₂ ⟶ F₃` is bijective. -/
theorem mk₀_g_postcomp_bijective_of_isFlasque
    {T : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
    (hT : T.ShortExact) [TopCat.Presheaf.IsFlasque T.X₁.obj] {U V : Opens X} (i : U ⟶ V)
    (n : ℕ) :
    Function.Bijective ((Abelian.Ext.mk₀ T.g).postcomp _ (add_zero (n + 1)) :
      T.X₂.relativeH' i (n + 1) →+ T.X₃.relativeH' i (n + 1)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hT x hx
    rw [Subsingleton.elim z 0, Abelian.Ext.zero_comp]
  · exact Abelian.Ext.covariant_sequence_exact₃ _ hT x rfl (Subsingleton.elim _ _)

end relativeH'

section connecting

open Abelian

variable {X : TopCat.{u}} (S : Closeds X)
  {T : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}

/-- The morphism of presheaves `H_Sᵐ(-, F) ⟶ H_Sᵏ(-, G)` given by the Yoneda product with an `Ext`
class `α : Extⁿ(F, G)`, where `m + n = k`. For `α = Ext.mk₀ f` this is the map induced by a
morphism of sheaves `f : F ⟶ G`, and for the class of a short exact sequence it is the connecting
morphism `CategoryTheory.Sheaf.supportedHPresheafδ`. -/
noncomputable def supportedHPresheafPostcomp {F G : Sheaf (Opens.grothendieckTopology X)
    AddCommGrpCat.{u}} {m n k : ℕ} (α : Ext F G n) (hk : m + n = k) :
    F.supportedHPresheaf S m ⟶ G.supportedHPresheaf S k where
  app W := AddCommGrpCat.ofHom (α.postcomp _ hk)
  naturality W W' f := by
    ext x
    exact (F.supportedHRestrict_comp S (leOfHom f.unop) x α hk).symm

@[simp]
lemma supportedHPresheafPostcomp_app_apply {F G : Sheaf (Opens.grothendieckTopology X)
    AddCommGrpCat.{u}} {m n k : ℕ} (α : Ext F G n) (hk : m + n = k) (W : (Opens X)ᵒᵖ)
    (x : F.supportedH S W.unop m) :
    (supportedHPresheafPostcomp S α hk).app W x = x.comp α hk :=
  (rfl)

/-- Enlargement of support commutes with the Yoneda product in the coefficients. -/
@[reassoc]
lemma supportedHPresheafMap_supportedHPresheafPostcomp
    {F G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    {Z : Closeds X} (hZS : Z ≤ S) {m n k : ℕ} (α : Ext F G n) (hk : m + n = k) :
    F.supportedHPresheafMap hZS m ≫ supportedHPresheafPostcomp S α hk =
      supportedHPresheafPostcomp Z α hk ≫ G.supportedHPresheafMap hZS k := by
  ext W x
  exact (F.supportedHMap_comp hZS W.unop x α hk).symm

/-- The Yoneda product with the identity class `Ext.mk₀ (𝟙 F)` is the identity of
`H_Sⁿ(-, F)`. -/
@[simp]
lemma supportedHPresheafPostcomp_mk₀_id (F : Sheaf (Opens.grothendieckTopology X)
    AddCommGrpCat.{u}) (n : ℕ) :
    supportedHPresheafPostcomp S (Ext.mk₀ (𝟙 F)) (add_zero n) = 𝟙 _ := by
  ext W x
  exact Ext.comp_mk₀_id x

/-- Successive Yoneda products with `α : Extⁿ(F, G)` and `β : Extⁿ'(G, H)` agree with the
Yoneda product with `α.comp β : Extᵖ(F, H)`, where `n + n' = p`. -/
@[reassoc]
lemma supportedHPresheafPostcomp_comp {F G H : Sheaf (Opens.grothendieckTopology X)
    AddCommGrpCat.{u}} {m n n' k l p : ℕ} (α : Ext F G n) (β : Ext G H n') (hk : m + n = k)
    (hl : k + n' = l) (hp : n + n' = p) :
    supportedHPresheafPostcomp S α hk ≫ supportedHPresheafPostcomp S β hl =
      supportedHPresheafPostcomp S (α.comp β hp) (by lia) := by
  ext W x
  exact Ext.comp_assoc x α β hk hp (by lia)

/-- The connecting morphism `H_Sⁿ(-, F₃) ⟶ H_Sⁿ⁺¹(-, F₁)` of presheaves of cohomology with
supports attached to a short exact sequence `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` of sheaves. -/
noncomputable def supportedHPresheafδ (hT : T.ShortExact) (n : ℕ) :
    T.X₃.supportedHPresheaf S n ⟶ T.X₁.supportedHPresheaf S (n + 1) :=
  supportedHPresheafPostcomp S hT.extClass rfl

/-- The connecting morphism of presheaves is the Yoneda product with the class of the short exact
sequence. -/
@[simp]
lemma supportedHPresheafδ_app_apply (hT : T.ShortExact) (n : ℕ) (W : (Opens X)ᵒᵖ)
    (x : T.X₃.supportedH S W.unop n) :
    (supportedHPresheafδ S hT n).app W x = x.comp hT.extClass rfl :=
  (rfl)

/-- If the Yoneda products `H_Sᵐ(W, F) ⟶ H_Sᵏ(W, G)` with `α` are bijective for every open `W`,
then `CategoryTheory.Sheaf.supportedHPresheafPostcomp` is an isomorphism of presheaves. -/
theorem isIso_supportedHPresheafPostcomp {F G : Sheaf (Opens.grothendieckTopology X)
    AddCommGrpCat.{u}} {m n k : ℕ} (α : Ext F G n) (hk : m + n = k)
    (h : ∀ W : Opens X, Function.Bijective
      (α.postcomp _ hk : F.supportedH S W m →+ G.supportedH S W k)) :
    IsIso (supportedHPresheafPostcomp S α hk) := by
  have (W : (Opens X)ᵒᵖ) : IsIso ((supportedHPresheafPostcomp S α hk).app W) := by
    rw [ConcreteCategory.isIso_iff_bijective,
      funext (supportedHPresheafPostcomp_app_apply S α hk W)]
    exact h W.unop
  exact NatIso.isIso_of_isIso_app _

/-- An isomorphism of sheaves `f : F ⟶ G` induces an isomorphism of presheaves
`H_Sⁿ(-, F) ≅ H_Sⁿ(-, G)`. -/
instance isIso_supportedHPresheafPostcomp_mk₀ {F G : Sheaf (Opens.grothendieckTopology X)
    AddCommGrpCat.{u}} (f : F ⟶ G) [IsIso f] (n : ℕ) :
    IsIso (supportedHPresheafPostcomp S (Ext.mk₀ f) (add_zero n)) :=
  isIso_supportedHPresheafPostcomp S _ _ fun _ ↦
    Function.bijective_iff_has_inverse.2 ⟨(Ext.mk₀ (inv f)).postcomp _ (add_zero n),
      fun x ↦ by simp, fun x ↦ by simp⟩

/-- If `F₂` is flasque, the connecting morphism `H_Sᵃ⁺¹(-, F₃) ⟶ H_Sᵏ(-, F₁)`, for `k = a + 2`, is
an isomorphism of presheaves. -/
theorem isIso_supportedHPresheafPostcomp_extClass (hT : T.ShortExact)
    [TopCat.Presheaf.IsFlasque T.X₂.obj] {a k : ℕ} (hk : a + 1 + 1 = k) :
    IsIso (supportedHPresheafPostcomp S hT.extClass hk) :=
  isIso_supportedHPresheafPostcomp S _ _ fun W ↦ by
    subst hk
    exact relativeH'.extClass_postcomp_bijective_of_isFlasque hT _ a

/-- If `F₁` is flasque, the morphism `H_Sᵃ⁺¹(-, F₂) ⟶ H_Sᵃ⁺¹(-, F₃)` induced by `F₂ ⟶ F₃` is an
isomorphism of presheaves. -/
theorem isIso_supportedHPresheafPostcomp_mk₀_g (hT : T.ShortExact)
    [TopCat.Presheaf.IsFlasque T.X₁.obj] (a : ℕ) :
    IsIso (supportedHPresheafPostcomp S (Ext.mk₀ T.g) (add_zero (a + 1))) :=
  isIso_supportedHPresheafPostcomp S _ _ fun _ ↦
    relativeH'.mk₀_g_postcomp_bijective_of_isFlasque hT _ a

/-- If `F₂` is flasque, the connecting morphism `H_Sⁿ⁺¹(-, F₃) ⟶ H_Sⁿ⁺²(-, F₁)` is an
isomorphism of presheaves. -/
instance isIso_supportedHPresheafδ_succ (hT : T.ShortExact) [TopCat.Presheaf.IsFlasque T.X₂.obj]
    (n : ℕ) : IsIso (supportedHPresheafδ S hT (n + 1)) :=
  isIso_supportedHPresheafPostcomp_extClass S hT rfl

end connecting

end Sheaf

end CategoryTheory
