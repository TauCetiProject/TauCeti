/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Mackey.Irreducible

/-!
# Mackey intertwining spaces in conjugate-representation form

Let `H` and `K` be subgroups of a group `G`, `s ∈ G`, and let `A` and `B` be actions of `H` and of
`K`. The term of the Mackey formula attached to `s` is an intertwining space over the Mackey
subgroup `H ⊓ sKs⁻¹`. Tau Ceti reads that subgroup as the subgroup
`(H ⊓ sKs⁻¹).subgroupOf H` of `H`, and the conjugate `{}^s B` restricted to it as the single
restriction of `B` along `TauCeti.mackeyToH`, `y ↦ s⁻¹ y s`. That is the form in which the
Mackey decomposition and the intertwining-number formula produce it.

The form in which the Mackey criterion is usually stated (Serre, §7.4) reads the Mackey subgroup
as a subgroup of `G`, restricts `A` along its inclusion `TauCeti.mackeyToK` into `H`, and
restricts the conjugate `{}^s B` along its inclusion `TauCeti.mackeyToConjH` into `sKs⁻¹`. The two
readings differ by the isomorphism `(H ⊓ sKs⁻¹).subgroupOf H ≃* H ⊓ sKs⁻¹`, and restriction along
an isomorphism identifies the intertwining spaces. `Action.mackeyHomConjLinearEquiv` is that
identification; it does not change the underlying morphisms.

For finite-dimensional representations, the conjugate is `TauCeti.conjFDRep`, and Mackey
disjointness (`TauCeti.MackeyDisjoint`) becomes the vanishing of every intertwiner from
`Res_{H ⊓ sHs⁻¹} V` to `Res_{H ⊓ sHs⁻¹} ({}^s V)`
(`TauCeti.mackeyDisjoint_iff_forall_eq_zero_conjFDRep`).

## Main definitions

* `Action.mackeyHomConjLinearEquiv`: the linear isomorphism from the Mackey intertwining space to
  the intertwining space over `H ⊓ sKs⁻¹` from the restriction of `A` to the restriction of the
  conjugate of `B`.

## Main statements

* `TauCeti.finrank_hom_res_mackeyToH_eq_finrank_hom_conjFDRep`: the dimension of a term of the
  intertwining-number formula in conjugate-representation form.
* `TauCeti.mackeyDisjoint_iff_subsingleton_conjFDRep` and
  `TauCeti.mackeyDisjoint_iff_forall_eq_zero_conjFDRep`: Mackey disjointness in
  conjugate-representation form.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Chapter 7.4, Proposition 23.
-/

public section

open CategoryTheory TauCeti

namespace Action

universe u v w t

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {k : Type t} [Semiring k] [Linear k C]
  {G : Type w} [Group G] {H K : Subgroup G}

variable (k) in
/-- **The Mackey intertwining space in conjugate-representation form.** The intertwiners over
`(H ⊓ sKs⁻¹).subgroupOf H` from the restriction of `A` to the restriction of `B` along
`TauCeti.mackeyToH` are the intertwiners over the subgroup `H ⊓ sKs⁻¹` of `G` from the
restriction of `A` along `TauCeti.mackeyToK` to the restriction of the conjugate
`{}^s B = Res_{sKs⁻¹ ≃* K} B` along `TauCeti.mackeyToConjH`.

The underlying morphism is unchanged (`Action.mackeyHomConjLinearEquiv_apply_hom`). -/
noncomputable def mackeyHomConjLinearEquiv
    (A : Action C H) (B : Action C K) (s : G) :
    ((res C ((mackeySubgroup s K H).subgroupOf H).subtype).obj A ⟶
      (res C (mackeyToH s K H)).obj B) ≃ₗ[k]
    ((res C (mackeyToK s K H)).obj A ⟶
      (res C (mackeyToConjH s K H)).obj ((res C (conjSubgroupEquiv s K : _ →* _)).obj B)) :=
  let e := Subgroup.subgroupOfEquivOfLe (mackeySubgroup_le_right (s := s) (H := K) (K := H))
  let F := res C e.toMonoidHom
  letI : F.Full := full_res C e.toMonoidHom e.surjective
  -- The two Mackey homomorphisms out of `(H ⊓ sKs⁻¹).subgroupOf H` factor through `e`.
  have hA : (mackeyToK s K H).comp e.toMonoidHom =
      ((mackeySubgroup s K H).subgroupOf H).subtype := by
    ext y
    simp [e]
  have hB : ((conjSubgroupEquiv s K : _ →* _).comp (mackeyToConjH s K H)).comp
      e.toMonoidHom = mackeyToH s K H := by
    ext y
    simp [e]
  -- Restriction does not change the underlying objects, so both comparisons are identities. The
  -- compatibility is proved in term mode: the underlying objects agree only up to unfolding
  -- `Action.res`, which keeps `simp` and `rw` from rewriting `𝟙 _ ≫ _` and `_ ≫ 𝟙 _` here.
  let α : F.obj ((res C (mackeyToK s K H)).obj A) ≅
      (res C ((mackeySubgroup s K H).subgroupOf H).subtype).obj A :=
    mkIso (Iso.refl _) fun y ↦ (Category.comp_id _).trans <|
      (congrArg (fun x ↦ (A.ρ x).asHom) (DFunLike.congr_fun hA y)).trans (Category.id_comp _).symm
  let β : F.obj ((res C (mackeyToConjH s K H)).obj
        ((res C (conjSubgroupEquiv s K : _ →* _)).obj B)) ≅
      (res C (mackeyToH s K H)).obj B :=
    mkIso (Iso.refl _) fun y ↦ (Category.comp_id _).trans <|
      (congrArg (fun x ↦ (B.ρ x).asHom) (DFunLike.congr_fun hB y)).trans (Category.id_comp _).symm
  ((F.homLinearEquiv k _ _).trans (Linear.homCongr k α β)).symm

/-- The Mackey form of an intertwiner in conjugate-representation form has the same underlying
morphism. -/
@[simp]
theorem mackeyHomConjLinearEquiv_symm_apply_hom (A : Action C H) (B : Action C K) (s : G)
    (f : (res C (mackeyToK s K H)).obj A ⟶
      (res C (mackeyToConjH s K H)).obj ((res C (conjSubgroupEquiv s K : _ →* _)).obj B)) :
    (((mackeyHomConjLinearEquiv k A B s).symm f).hom : A.V ⟶ B.V) = f.hom := by
  rw [mackeyHomConjLinearEquiv, LinearEquiv.symm_symm, LinearEquiv.trans_apply,
    Functor.homLinearEquiv_apply, Linear.homCongr_apply]
  simp only [Action.comp_hom]
  -- As in the definition, the comparisons are identities only up to unfolding `Action.res`.
  exact (congrArg (· ≫ _) (Category.id_comp _)).trans (Category.comp_id _)

/-- The conjugate-representation form of a Mackey intertwiner has the same underlying morphism. -/
@[simp]
theorem mackeyHomConjLinearEquiv_apply_hom (A : Action C H) (B : Action C K) (s : G)
    (f : (res C ((mackeySubgroup s K H).subgroupOf H).subtype).obj A ⟶
      (res C (mackeyToH s K H)).obj B) :
    ((mackeyHomConjLinearEquiv k A B s f).hom : A.V ⟶ B.V) = f.hom := by
  conv_rhs => rw [← (mackeyHomConjLinearEquiv k A B s).symm_apply_apply f]
  rw [mackeyHomConjLinearEquiv_symm_apply_hom]

end Action

namespace TauCeti

universe u

variable {k G : Type u} [Group G] {H K : Subgroup G}

/-- **A term of the intertwining-number formula in conjugate-representation form.** The Mackey
intertwining space attached to `s` has the dimension of
`Hom_{H ⊓ sKs⁻¹}(Res A, Res ({}^s B))`, where `H ⊓ sKs⁻¹` is a subgroup of `G`, `A` is restricted
along its inclusion into `H` and the conjugate `{}^s B` along its inclusion into `sKs⁻¹`. -/
theorem finrank_hom_res_mackeyToH_eq_finrank_hom_conjFDRep [CommRing k] (A : FDRep k H)
    (B : FDRep k K) (s : G) :
    Module.finrank k (Subgroup.resFDRep ((mackeySubgroup s K H).subgroupOf H) A ⟶
        (Action.res (FGModuleCat k) (mackeyToH s K H)).obj B) =
      Module.finrank k ((Action.res (FGModuleCat k) (mackeyToK s K H)).obj A ⟶
        (Action.res (FGModuleCat k) (mackeyToConjH s K H)).obj (conjFDRep s B)) :=
  (Action.mackeyHomConjLinearEquiv k A B s).finrank_eq

variable [Field k]

/-- **Mackey disjointness in conjugate-representation form**, as a subsingleton: `V` is disjoint
from its conjugate at `s` exactly when there is at most one intertwiner over the subgroup
`H ⊓ sHs⁻¹` of `G` from the restriction of `V` to the restriction of the conjugate `{}^s V`. -/
theorem mackeyDisjoint_iff_subsingleton_conjFDRep (V : FDRep k H) (s : G) :
    MackeyDisjoint V s ↔
      Subsingleton ((Action.res (FGModuleCat k) (mackeyToK s H H)).obj V ⟶
        (Action.res (FGModuleCat k) (mackeyToConjH s H H)).obj (conjFDRep s V)) := by
  rw [mackeyDisjoint_iff_subsingleton]
  exact (Action.mackeyHomConjLinearEquiv k V V s).toEquiv.subsingleton_congr

/-- **Mackey disjointness in conjugate-representation form**: `V` is disjoint from its conjugate
at `s` exactly when every intertwiner over the subgroup `H ⊓ sHs⁻¹` of `G`, from the restriction
of `V` along the inclusion into `H` to the restriction of the conjugate `{}^s V` along the
inclusion into `sHs⁻¹`, is zero. -/
theorem mackeyDisjoint_iff_forall_eq_zero_conjFDRep (V : FDRep k H) (s : G) :
    MackeyDisjoint V s ↔
      ∀ φ : (Action.res (FGModuleCat k) (mackeyToK s H H)).obj V ⟶
        (Action.res (FGModuleCat k) (mackeyToConjH s H H)).obj (conjFDRep s V), φ = 0 := by
  rw [mackeyDisjoint_iff_subsingleton_conjFDRep, subsingleton_iff_forall_eq 0]

end TauCeti
