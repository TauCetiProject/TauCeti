/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import TauCeti.RepresentationTheory.Induction.Mackey.Basic
public import TauCeti.RepresentationTheory.Induction.Mackey.Homomorphism
public import TauCeti.RepresentationTheory.Rep.DirectSum.Basic
import TauCeti.RepresentationTheory.Induction.InnerConjugation

/-!
# The Mackey decomposition as an isomorphism of representations

Let `H` and `K` be subgroups of a group `G` and let `A` be a representation of `H` over a
commutative ring `k`.  Restricting the induced representation `Ind_H^G A` to `K` splits it as a
direct sum over the double cosets `K \ G / H`:

`Res_K (Ind_H^G A) ≅ ⨁_{KsH ∈ K \ G / H} Ind_{K ⊓ sHs⁻¹}^K (Res ({}^s A))`,

where `s` is the chosen representative `Quotient.out` of each double coset.  This file proves
that decomposition as a natural isomorphism in `Rep k K`, refining the character form
`TauCeti.character_resFDRep_indFDRep_mackey`.  No finiteness is assumed: Mathlib's induced
representation is compactly supported, so the decomposition holds for arbitrary `G`, `H` and `K`.

The summands are `Rep.mackeySummand`, which are Mathlib's `Rep.ind` of the restriction of
`A` along `TauCeti.mackeyToH : K ⊓ sHs⁻¹ → H, y ↦ s⁻¹ y s`; as for the finite-dimensional
`TauCeti.mackeySummand`, this is the restriction of the conjugate representation `{}^s A` to the
Mackey subgroup (`Rep.mackeySummand_eq_ind_res_conjRep`).

In Mathlib's convention `Ind_H^G A` is the space of coinvariants `(k[G] ⊗ A)_H`, with
`⟦h g ⊗ₜ h a⟧ = ⟦g ⊗ₜ a⟧` for `h ∈ H`, and `x ∈ G` acts by `⟦g ⊗ₜ a⟧ ↦ ⟦g x⁻¹ ⊗ₜ a⟧`.  The summand
of the representative `s` is included through `Rep.mackeyInclusion`.

The decomposition is the case of the inclusion `K → G` in the decomposition along a homomorphism,
`Rep.mackeyComapDecomposition`, and so is its naturality.

## Main definitions

* `Rep.mackeySummand`: the summand `Ind_{K ⊓ sHs⁻¹}^K (Res ({}^s A))` in `Rep k K`.
* `Rep.mackeySummandEquiv`: its identification with the summand of the decomposition along the
  inclusion of `K`, `Rep.mackeyComapSummand`, and `Rep.mackeySummandNatIso`, the same as a natural
  isomorphism.
* `Rep.mackeyInclusion`: its embedding into `Res_K (Ind_H^G A)`.
* `Rep.mackeyDirectSum`: the direct sum of the summands over `K \ G / H`, and
  `Rep.mackeySummandFunctor`, `Rep.mackeyDirectSumFunctor`, the same
  constructions as functors of `A`.
* `Rep.mackeyDecomposition`: **the Mackey decomposition**
  `Res_K (Ind_H^G A) ≅ ⨁_{KsH} Ind_{K ⊓ sHs⁻¹}^K (Res ({}^s A))`.
* `Rep.mackeyDecompositionNatIso`: the decomposition as a natural isomorphism of functors
  `Rep k H ⥤ Rep k K`.

## Main statements

* `Rep.mackeySummand_eq_ind_res_conjRep`: the summand is induced from the restriction of
  the conjugate representation `{}^s A`.
* `Rep.mackeyDecomposition_hom_hom_apply_mk` and
  `Rep.mackeyDecomposition_inv_hom_apply_lof`: the two directions of the decomposition on
  generators.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Section 7.3.
* C. W. Curtis, I. Reiner, *Methods of Representation Theory, Vol. I*, Section 10.
-/

public section

open CategoryTheory DirectSum Representation
open scoped Pointwise

namespace Rep

universe u v w

variable {k : Type u} {G : Type v} [CommRing k] [Group G] {H K : Subgroup G}

/-- The classical decidable equality on `K \ G / H`, used throughout this file: a double coset
quotient carries no canonical one, and `DirectSum.lof` and `DirectSum.linearMap_ext` need it. -/
noncomputable local instance decidableEqDoubleCosetQuotient :
    DecidableEq (DoubleCoset.Quotient (K : Set G) (H : Set G)) :=
  Classical.decEq _

section Summand

variable (H K) in
/-- **The Mackey summand** attached to `s : G`, as a representation of `K`: the representation
`A` of `H`, pulled back to the Mackey subgroup `K ⊓ sHs⁻¹` along `y ↦ s⁻¹ y s`, and induced up to
`K`.  This is `Ind_{K ⊓ sHs⁻¹}^K (Res ({}^s A))`
(`Rep.mackeySummand_eq_ind_res_conjRep`); `TauCeti.mackeySummand` is its
finite-dimensional counterpart. -/
noncomputable abbrev mackeySummand (s : G) (A : Rep.{w} k H) : Rep.{max u v w} k K :=
  ind ((TauCeti.mackeySubgroup s H K).subgroupOf K).subtype
    (res (TauCeti.mackeyToH s H K) A)

/-- The Mackey summand is the conjugate representation `{}^s A`, restricted along the inclusion
of the Mackey subgroup into `sHs⁻¹` and induced up to `K`.  The remaining restriction is along the
identification of `K ⊓ sHs⁻¹` with its copy inside `K`. -/
theorem mackeySummand_eq_ind_res_conjRep (s : G) (A : Rep.{w} k H) :
    mackeySummand H K s A =
      ind ((TauCeti.mackeySubgroup s H K).subgroupOf K).subtype
        (res (Subgroup.subgroupOfEquivOfLe
            (TauCeti.mackeySubgroup_le_right (s := s) (H := H) (K := K))).toMonoidHom
          (res (TauCeti.mackeyToConjH s H K) (TauCeti.conjRep s A))) := by
  have e : TauCeti.mackeyToH s H K =
      ((TauCeti.conjSubgroupEquiv s H).toMonoidHom.comp (TauCeti.mackeyToConjH s H K)).comp
        (Subgroup.subgroupOfEquivOfLe TauCeti.mackeySubgroup_le_right).toMonoidHom :=
    MonoidHom.ext fun y ↦ Subtype.ext (by simp)
  rw [← TauCeti.res_obj_eq_conjRep, mackeySummand, e]
  rfl

variable (H K) in
/-- The Mackey summand at `s` is the summand at `s` of the decomposition along the inclusion of
`K` (`Rep.mackeyComapSummand`), by `⟦u ⊗ₜ a⟧ ↦ ⟦u ⊗ₜ a⟧`: the two are induced from equal
subgroups (`MonoidHom.mackeyComap_subtype`). -/
noncomputable def mackeySummandEquiv (s : G) (A : Rep.{w} k H) :
    (mackeySummand H K s A).ρ.Equiv (mackeyComapSummand K.subtype s A).ρ :=
  indCongr (MulEquiv.subgroupCongr (MonoidHom.mackeyComap_subtype s H K).symm) (fun _ ↦ by simp)
    fun y ↦ congrArg A.ρ (Subtype.ext (by simp))

variable (K) in
/-- The embedding of the Mackey summand at `s` into `Res_K (Ind_H^G A)`,
`⟦u ⊗ₜ a⟧ ↦ ⟦s⁻¹ u ⊗ₜ a⟧` (`Rep.mackeyInclusion_hom_apply_mk`). It is `Rep.mackeyComapInclusion`
for the inclusion of `K`. -/
noncomputable def mackeyInclusion (s : G) (A : Rep.{w} k H) :
    mackeySummand H K s A ⟶ res K.subtype (ind H.subtype A) :=
  (mkIso (mackeySummandEquiv H K s A)).hom ≫ mackeyComapInclusion K.subtype s A

-- The evaluation lemmas on generators are tagged `simp↓`: `simp` unfolds `IndV.mk`, so it has to
-- apply them before it simplifies the argument.
/-- `Rep.mackeySummandEquiv` on generators: `⟦u ⊗ₜ a⟧ ↦ ⟦u ⊗ₜ a⟧`. -/
@[simp↓]
theorem mackeySummandEquiv_mk (s : G) (A : Rep.{w} k H) (u : K) (a : A) :
    mackeySummandEquiv H K s A (IndV.mk _ (A.ρ.comp (TauCeti.mackeyToH s H K)) u a) =
      IndV.mk _ (A.ρ.comp (K.subtype.mackeyComapToH s H)) u a :=
  indCongr_mk ..

/-- The inverse of `Rep.mackeySummandEquiv` on generators: `⟦u ⊗ₜ a⟧ ↦ ⟦u ⊗ₜ a⟧`. -/
@[simp↓]
theorem mackeySummandEquiv_symm_mk (s : G) (A : Rep.{w} k H) (u : K) (a : A) :
    (mackeySummandEquiv H K s A).symm
        (IndV.mk _ (A.ρ.comp (K.subtype.mackeyComapToH s H)) u a) =
      IndV.mk _ (A.ρ.comp (TauCeti.mackeyToH s H K)) u a :=
  indCongr_symm_mk ..

-- Not a simp lemma: `simp` rewrites `(mkIso _).hom` to `ofHom _`.
/-- `Rep.mackeySummandEquiv` identifies the embedding of the Mackey summand at `s` with the
inclusion of the summand at `s` of the decomposition along the inclusion of `K`. -/
@[reassoc]
theorem mkIso_mackeySummandEquiv_hom_mackeyComapInclusion (s : G) (A : Rep.{w} k H) :
    (mkIso (mackeySummandEquiv H K s A)).hom ≫ mackeyComapInclusion K.subtype s A =
      mackeyInclusion K s A := by
  rw [mackeyInclusion]

/-- The embedding of the Mackey summand on generators: `⟦u ⊗ₜ a⟧ ↦ ⟦s⁻¹ u ⊗ₜ a⟧`. -/
@[simp↓]
theorem mackeyInclusion_hom_apply_mk (s : G) (A : Rep.{w} k H) (u : K) (a : A) :
    (mackeyInclusion K s A).hom (IndV.mk _ _ u a) = IndV.mk H.subtype A.ρ (s⁻¹ * u) a := by
  rw [mackeyInclusion, hom_comp, IntertwiningMap.comp_apply, mkIso_hom_hom,
    Equiv.coe_toIntertwiningMap, mackeySummandEquiv_mk, mackeyComapInclusion_hom_apply_mk,
    Subgroup.subtype_apply]

variable (H K) in
/-- The direct sum of the Mackey summands over the double cosets `K \ G / H`, each built from the
chosen representative `Quotient.out`. -/
noncomputable abbrev mackeyDirectSum (A : Rep.{w} k H) : Rep.{max u v w} k K :=
  of (directSum fun D : DoubleCoset.Quotient (K : Set G) (H : Set G) ↦
    (mackeySummand H K D.out A).ρ)

variable (H K) in
/-- The Mackey summand at `s` as a functor of the representation of `H`: restriction along
`TauCeti.mackeyToH` followed by induction up to `K`. -/
noncomputable abbrev mackeySummandFunctor (s : G) : Rep.{w} k H ⥤ Rep.{max u v w} k K :=
  resFunctor (TauCeti.mackeyToH s H K) ⋙
    indFunctor k ((TauCeti.mackeySubgroup s H K).subgroupOf K).subtype

variable (H K) in
/-- `Rep.mackeySummandEquiv` as a natural isomorphism of functors of the representation of `H`. -/
noncomputable def mackeySummandNatIso (s : G) :
    mackeySummandFunctor.{u, v, w} (k := k) H K s ≅ mackeyComapSummandFunctor k H K.subtype s :=
  NatIso.ofComponents (fun A ↦ mkIso (mackeySummandEquiv H K s A)) fun f ↦
    indMap_comp_mkIso_indCongr_hom _ _ _ _ (resMap (TauCeti.mackeyToH s H K) f)
      (resMap (K.subtype.mackeyComapToH s H) f) fun a ↦ by
        rw [resMap_hom_apply, resMap_hom_apply]

/-- `Rep.mackeySummandEquiv` is natural in the representation of `H`. -/
theorem mackeySummandEquiv_map (s : G) {A B : Rep.{w} k H} (f : A ⟶ B)
    (x : mackeySummand H K s A) :
    mackeySummandEquiv H K s B (((mackeySummandFunctor H K s).map f).hom x) =
      ((mackeyComapSummandFunctor k H K.subtype s).map f).hom (mackeySummandEquiv H K s A x) :=
  -- The naturality square at `x`: a composite in `Rep` is evaluated by `Rep.hom_comp`, and the
  -- components are the maps underlying `mackeySummandEquiv`, both by definition.
  congr($((mackeySummandNatIso H K s).hom.naturality f).hom x)

/-- The components of `Rep.mackeySummandNatIso` are given by `Rep.mackeySummandEquiv`. -/
@[simp]
theorem mackeySummandNatIso_app (s : G) (A : Rep.{w} k H) :
    (mackeySummandNatIso H K s).app A = mkIso (mackeySummandEquiv H K s A) :=
  (rfl)

variable (H K) in
/-- The direct sum of the Mackey summands, as a functor of the representation of `H`: it sends `A`
to `Rep.mackeyDirectSum H K A` and on morphisms it applies `Rep.mackeySummandFunctor` in each
summand (`Rep.mackeyDirectSumFunctor_map_hom_lof`). -/
noncomputable abbrev mackeyDirectSumFunctor : Rep.{w} k H ⥤ Rep.{max u v w} k K :=
  directSumFunctor fun D : DoubleCoset.Quotient (K : Set G) (H : Set G) ↦
    mackeySummandFunctor H K D.out

/-- `Rep.mackeyDirectSumFunctor_map_hom_lof` for a family of elements of `G`. The family is generic,
so that elaboration does not have to see through `DoubleCoset.Quotient`. -/
private theorem directSumFunctor_mackeySummandFunctor_map_hom_lof {A B : Rep.{w} k H} (f : A ⟶ B)
    {ι : Type v} [DecidableEq ι] (r : ι → G) (i : ι) (u : K) (a : A) :
    ((directSumFunctor fun i ↦ mackeySummandFunctor H K (r i)).map f).hom
        (DirectSum.lof k ι (fun i ↦ (mackeySummand H K (r i) A : Type (max u v w))) i
          (IndV.mk _ (A.ρ.comp (TauCeti.mackeyToH (r i) H K)) u a)) =
      DirectSum.lof k ι (fun i ↦ (mackeySummand H K (r i) B : Type (max u v w))) i
        (IndV.mk _ (B.ρ.comp (TauCeti.mackeyToH (r i) H K)) u (f.hom a)) :=
  (directSumFunctor_map_hom_lof (fun i ↦ mackeySummandFunctor H K (r i)) f i _).trans
    (congrArg _ (indMap_hom_mk _ ((resFunctor (TauCeti.mackeyToH (r i) H K)).map f) u a))

/-- The direct sum of the Mackey summands acts summandwise on morphisms: on the generator
`⟦u ⊗ₜ a⟧` of the summand of `D` it is `⟦u ⊗ₜ f a⟧` in the summand of `D`. -/
@[simp↓]
theorem mackeyDirectSumFunctor_map_hom_lof {A B : Rep.{w} k H} (f : A ⟶ B)
    (D : DoubleCoset.Quotient (K : Set G) (H : Set G)) (u : K) (a : A) :
    ((mackeyDirectSumFunctor H K).map f).hom
        (DirectSum.lof k (DoubleCoset.Quotient (K : Set G) (H : Set G))
          (fun D ↦ (mackeySummand H K D.out A : Type (max u v w))) D
          (IndV.mk _ (A.ρ.comp (TauCeti.mackeyToH D.out H K)) u a)) =
      DirectSum.lof k (DoubleCoset.Quotient (K : Set G) (H : Set G))
        (fun D ↦ (mackeySummand H K D.out B : Type (max u v w))) D
        (IndV.mk _ (B.ρ.comp (TauCeti.mackeyToH D.out H K)) u (f.hom a)) :=
  directSumFunctor_mackeySummandFunctor_map_hom_lof f _ D u a

end Summand

section Decomposition

variable (A : Rep.{w} k H)

variable (H K) in
/-- The chosen representatives of the double cosets `K \ G / H` represent the double cosets of the
range of the inclusion of `K`. -/
private theorem bijective_mk_range_subtype_out :
    Function.Bijective fun D : DoubleCoset.Quotient (K : Set G) (H : Set G) ↦
      DoubleCoset.mk K.subtype.range H D.out := by
  rw [K.range_subtype]
  exact DoubleCoset.bijective_mk_out K H

/-- The direct sum of `Rep.mackeySummandNatIso` over a family of elements of `G`. The family is
generic, so that elaboration does not have to see through `DoubleCoset.Quotient`. -/
private noncomputable def directSumMackeySummandNatIso {ι : Type v} (r : ι → G) :
    directSumFunctor (fun i ↦ mackeySummandFunctor.{u, v, w} (k := k) H K (r i)) ≅
      mackeyComapDirectSumFunctor k H K.subtype r :=
  directSumFunctorCongr fun i ↦ mackeySummandNatIso H K (r i)

private theorem directSumMackeySummandNatIso_app_hom_hom_lof {ι : Type v} [DecidableEq ι]
    (r : ι → G) (i : ι) (x : mackeySummand H K (r i) A) :
    ((directSumMackeySummandNatIso r).app A).hom.hom
        (DirectSum.lof k ι (fun i ↦ (mackeySummand H K (r i) A : Type (max u v w))) i x) =
      DirectSum.lof k ι (fun i ↦ (mackeyComapSummand K.subtype (r i) A : Type (max u v w))) i
        (mackeySummandEquiv H K (r i) A x) := by
  refine (directSumFunctorCongr_hom_app_hom_lof (fun i ↦ mackeySummandNatIso H K (r i)) A i
    x).trans (congrArg _ ?_)
  rw [← Iso.app_hom, mackeySummandNatIso_app, mkIso_hom_hom, Equiv.coe_toIntertwiningMap]

/-- `Rep.mackeyDecomposition_inv_hom_apply_lof` for a family of representatives `r`, generic for the
same reason as `Rep.directSumMackeySummandNatIso`. -/
private theorem directSumMackeySummandNatIso_hom_comp_inv_hom_apply_lof {ι : Type v} [DecidableEq ι]
    {r : ι → G} (hr : Function.Bijective fun i ↦ DoubleCoset.mk K.subtype.range H (r i)) (i : ι)
    (u : K) (a : A) :
    (((directSumMackeySummandNatIso r).app A).hom ≫
        (mackeyComapDecomposition K.subtype hr A).inv).hom
        (DirectSum.lof k ι (fun i ↦ (mackeySummand H K (r i) A : Type (max u v w))) i
          (IndV.mk _ (A.ρ.comp (TauCeti.mackeyToH (r i) H K)) u a)) =
      IndV.mk H.subtype A.ρ ((r i)⁻¹ * u) a := by
  rw [hom_comp, IntertwiningMap.comp_apply, directSumMackeySummandNatIso_app_hom_hom_lof,
    mackeyComapDecomposition_inv_hom_apply_lof, mackeySummandEquiv_mk,
    mackeyComapInclusion_hom_apply_mk, Subgroup.subtype_apply]

/-- **The Mackey decomposition formula.**  For subgroups `H` and `K` of `G` and a representation
`A` of `H`, restricting the induced representation `Ind_H^G A` to `K` gives the direct sum, over
the double cosets `K \ G / H`, of the Mackey summands
`Ind_{K ⊓ sHs⁻¹}^K (Res ({}^s A))` at the chosen representatives `s`.

On generators, `⟦h s⁻¹ u ⊗ₜ a⟧ ↦ ⟦u ⊗ₜ h⁻¹ a⟧` in the summand of `KsH`
(`Rep.mackeyDecomposition_hom_hom_apply_mk`), and backwards `⟦u ⊗ₜ a⟧ ↦ ⟦s⁻¹ u ⊗ₜ a⟧`
(`Rep.mackeyDecomposition_inv_hom_apply_lof`).  It is natural in `A`
(`Rep.mackeyDecompositionNatIso`). -/
noncomputable def mackeyDecomposition :
    res K.subtype (ind H.subtype A) ≅ mackeyDirectSum H K A :=
  mackeyComapDecomposition K.subtype (bijective_mk_range_subtype_out H K) A ≪≫
    ((directSumMackeySummandNatIso _).app A).symm

/-- The inverse of the Mackey decomposition on generators: `⟦u ⊗ₜ a⟧ ↦ ⟦s⁻¹ u ⊗ₜ a⟧` from the
summand of the double coset `D`, where `s = D.out`.  It is `Rep.mackeyInclusion` on each
summand. -/
@[simp↓]
theorem mackeyDecomposition_inv_hom_apply_lof
    (D : DoubleCoset.Quotient (K : Set G) (H : Set G)) (u : K) (a : A) :
    (mackeyDecomposition A).inv.hom
        (DirectSum.lof k (DoubleCoset.Quotient (K : Set G) (H : Set G))
          (fun D ↦ (mackeySummand H K D.out A : Type (max u v w))) D
          (IndV.mk _ (A.ρ.comp (TauCeti.mackeyToH D.out H K)) u a)) =
      IndV.mk H.subtype A.ρ (D.out⁻¹ * u) a := by
  rw [mackeyDecomposition, Iso.trans_inv, Iso.symm_inv]
  exact directSumMackeySummandNatIso_hom_comp_inv_hom_apply_lof A
    (bijective_mk_range_subtype_out H K) D u a

/-- The Mackey decomposition on generators: `⟦h s⁻¹ u ⊗ₜ a⟧ ↦ ⟦u ⊗ₜ h⁻¹ a⟧` in the summand of the
double coset `D`, where `s = D.out`, `h ∈ H` and `u ∈ K`.  Every element of `G` can be written in
this form for a unique `D`. -/
@[simp↓]
theorem mackeyDecomposition_hom_hom_apply_mk (D : DoubleCoset.Quotient (K : Set G) (H : Set G))
    (h : H) (u : K) (a : A) :
    (mackeyDecomposition A).hom.hom (IndV.mk H.subtype A.ρ (h * D.out⁻¹ * u) a) =
      DirectSum.lof k (DoubleCoset.Quotient (K : Set G) (H : Set G))
        (fun D ↦ (mackeySummand H K D.out A : Type (max u v w))) D
        (IndV.mk _ (A.ρ.comp (TauCeti.mackeyToH D.out H K)) u (A.ρ h⁻¹ a)) := by
  have e : IndV.mk H.subtype A.ρ (h * D.out⁻¹ * u) a =
      IndV.mk H.subtype A.ρ (D.out⁻¹ * u) (A.ρ h⁻¹ a) := by
    rw [← IndV.mk_map_mul, Subgroup.subtype_apply, mul_assoc]
  exact (congrArg (mackeyDecomposition A).hom.hom
    (e.trans (mackeyDecomposition_inv_hom_apply_lof A D u _).symm)).trans
      congr($((mackeyDecomposition (K := K) A).inv_hom_id).hom _)

variable (H K) in
/-- **The Mackey decomposition, naturally in the representation**: the functor
`A ↦ Res_K (Ind_H^G A)` is naturally isomorphic to the direct sum of the Mackey summands. -/
noncomputable def mackeyDecompositionNatIso :
    indFunctor k H.subtype ⋙ resFunctor K.subtype ≅
      mackeyDirectSumFunctor H K :=
  mackeyComapDecompositionNatIso k K.subtype (bijective_mk_range_subtype_out H K) ≪≫
    (directSumMackeySummandNatIso _).symm

/-- The components of `Rep.mackeyDecompositionNatIso` are the Mackey decompositions. -/
@[simp]
theorem mackeyDecompositionNatIso_app (A : Rep.{w} k H) :
    (mackeyDecompositionNatIso H K).app A = mackeyDecomposition A := by
  rw [mackeyDecompositionNatIso, NatIso.trans_app, mackeyDecomposition]
  -- `rw` cannot rewrite the first factor: it does not see through `DoubleCoset.Quotient`.
  exact congrArg (· ≪≫ ((directSumMackeySummandNatIso _).app A).symm)
    (mackeyComapDecompositionNatIso_app K.subtype _ A)

end Decomposition

end Rep
