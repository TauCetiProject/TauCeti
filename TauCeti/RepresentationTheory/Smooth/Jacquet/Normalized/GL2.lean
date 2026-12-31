/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Jacquet.BigCell
public import TauCeti.RepresentationTheory.Smooth.Jacquet.Normalized.GeneralLinear
public import TauCeti.RepresentationTheory.Smooth.Twist.Res
import TauCeti.Algebra.Homology.Ext.Realization
import TauCeti.FieldTheory.Finite.Card
import TauCeti.NumberTheory.LocalField.ParabolicQuotient
import TauCeti.NumberTheory.LocalField.UpperUnitriangular
import TauCeti.RepresentationTheory.Smooth.Center.Ext

/-!
# The Jacquet module of a principal series of `GL₂`

Let `F` be a nonarchimedean local field with residue field of order `q`, and let `A` be a
commutative ring with a chosen unit `r` such that `r² = q`. Let `B = T N` be the upper triangular
subgroup of `GL₂(F)`, with `T` the diagonal matrices, and `w` the Weyl element. For a smooth
representation `W` of `T`, let `W^w` be the representation `t ↦ W(w t w⁻¹)`. This file proves the
restriction-induction lemma: there is an exact sequence

`0 → W^w → r_B(i_B W) → W → 0`,

natural in `W`, for the normalized induction functor `i_B` and the normalized Jacquet functor `r_B`.
The second map is the counit of normalized Frobenius reciprocity, the evaluation `[f] ↦ f 1`. The
first one sends `x` to the class of the function `f_{U,x}` supported on `B w U` with value `x` on
`w U`, for a fixed compact open subgroup `U` of `N` of pro-order invertible in `A`. Such subgroups
exist by
`TauCeti.exists_monotone_isOpen_isCompact_hasUnitProOrder_unitriangularSubgroup_eq_iSup`.

For a smooth character `χ` of `T` this is a sequence `0 → χ^w → r_B(i_B χ) → χ → 0`. It splits if
`χ t - χ (w t w⁻¹)` is a unit for some `t`, by the vanishing of `Ext` between the two characters.
Over a field this is the condition `χ^w ≠ χ`. The sequence need not split if `χ^w = χ`.

## Main definitions

* `TauCeti.SmoothRep.gl2NormalizedBigCellHom`: the natural transformation `W^w → r_B(i_B W)`.

## Main results

* `TauCeti.SmoothRep.shortExact_gl2NormalizedBigCellHom_counit`: the exact sequence for a smooth
  representation of `T`.
* `TauCeti.SmoothRep.finrank_normalizedJacquetFunctorGL_fin_two`: if `W` is free of rank `n`, then
  `r_B(i_B W)` has rank `2 n`.
* `TauCeti.SmoothRep.shortExact_gl2NormalizedBigCellHom_counit_smoothRep`: the exact sequence for a
  smooth character of `T`.
* `TauCeti.SmoothRep.nonempty_splitting_gl2NormalizedBigCellHom_counit_smoothRep_of_isUnit_sub`,
  `TauCeti.SmoothRep.nonempty_splitting_gl2NormalizedBigCellHom_counit_smoothRep_of_ne`: the
  splitting of this sequence for a regular character.
* `TauCeti.SmoothRep.nonempty_normalizedJacquetFunctorGL_fin_two_iso_biprod_of_isUnit_sub`,
  `TauCeti.SmoothRep.nonempty_normalizedJacquetFunctorGL_fin_two_iso_biprod_of_ne`: so the Jacquet
  module is the direct sum of the two characters.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for `GL(2)`*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §9.3 (Restriction-Induction Lemma).
* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Proposition 6.4.1.
-/

public section

open CategoryTheory Limits Matrix Representation ValuativeRel
open TauCeti.ContinuousMonoidHom (subgroupInclusion)

namespace TauCeti

namespace SmoothRep

universe u v w

variable {F : Type v} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : Type u} [CommRing A] {r : Aˣ}

section BigCell

variable {U : Subgroup (GL (Fin 2) F)} (hUN : U ≤ unitriangularSubgroup (id : Fin 2 → Fin 2) F)
  (ho : IsOpen (U.subgroupOf (unitriangularSubgroup (id : Fin 2 → Fin 2) F) :
    Set (unitriangularSubgroup (id : Fin 2 → Fin 2) F)))
  (hc : IsCompact (U : Set (GL (Fin 2) F))) (hU : HasUnitProOrder A U)
  (hr : (r : A) ^ 2 = Nat.card 𝓀[F])

/-- **The big cell in the Jacquet module of a normalized induced representation of `GL₂`**: the
natural transformation `W^w → r_B(i_B W)` that sends `x` to the class of the cell section `f_{U,x}`,
for a compact open subgroup `U` of the upper unitriangular matrices of invertible pro-order. Here
`W^w` is the restriction of `W` along `t ↦ w t w⁻¹`. -/
noncomputable def gl2NormalizedBigCellHom :
    resFunctor.{max v w} A (gl2WeylConj F) ⟶
      normalizedParabolicIndGL.{u, v, 0, w} A (id : Fin 2 → Fin 2) r ⋙
        normalizedJacquetFunctorGL A id r :=
  normalizedBigCellHom.{u, v, v, w} isBigCell_gl2WeylElement hUN ho hc hU
    (continuousLeviProjection id F) (subgroupInclusion leviSubgroup_le_blockTriangularGroup)
    (fun g ↦ (continuousLeviProjection_apply _).trans (leviProjection_inclusion g))
    (blockTriangularGroup_le_normalizer_unitriangularSubgroup F id)
    (one_lt_natCard_residueField (K := F) (R := ℕ))
    (fun p ↦ ⟨_, conjModulus_unitriangularSubgroup_eq_zpow p⟩) (gl2WeylConj F)
    gl2WeylElement_mul_eq_gl2WeylConj_mul hr conjModulus_gl2WeylConj

/-- The morphism `gl2NormalizedBigCellHom` sends `x` to the class of the cell section `f_{U,x}`. -/
theorem gl2NormalizedBigCellHom_app_hom_hom_apply
    (W : SmoothRep.{max v w} A (leviSubgroup (id : Fin 2 → Fin 2) F)) (x : W.obj) :
    ((gl2NormalizedBigCellHom.{u, v, w} hUN ho hc hU hr).app W).hom.hom x =
      Coinvariants.mk (((resBlockTriangular A (id : Fin 2 → Fin 2)).obj
        ((normalizedParabolicIndGL.{u, v, 0, w} A id r).obj W)).obj.ρ.comp
          ((unitriangularSubgroup (id : Fin 2 → Fin 2) F).subgroupOf
            (blockTriangularGroup F id)).subtype)
        (cellSection.{u, v, w} (X := (twist _ (Subgroup.isSmoothCharacter_modulusChar
          (blockTriangularGroup_le_normalizer_unitriangularSubgroup F id)
          (one_lt_natCard_residueField (K := F) (R := ℕ))
          (fun p ↦ ⟨_, conjModulus_unitriangularSubgroup_eq_zpow p⟩) r)).obj
            ((resFunctor A (continuousLeviProjection id F)).obj W))
          isBigCell_gl2WeylElement hUN ho hc x) :=
  normalizedBigCellHom_app_hom_hom_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W x

/-- The classes from the big cell are in the kernel of the counit of normalized Frobenius
reciprocity. -/
@[reassoc (attr := simp)]
theorem gl2NormalizedBigCellHom_app_comp_counit_app
    (W : SmoothRep.{max v w} A (leviSubgroup (id : Fin 2 → Fin 2) F)) :
    (gl2NormalizedBigCellHom.{u, v, w} hUN ho hc hU hr).app W ≫
      (normalizedJacquetAdjunctionGL.{u, v, 0, w} A id r).counit.app W = 0 := by
  rw [normalizedJacquetAdjunctionGL_def.{u, v, 0, w}]
  exact normalizedBigCellHom_app_comp_counit_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W

/-- **The restriction-induction lemma for `GL₂`.** For a smooth representation `W` of the diagonal
matrices `T`, the sequence `0 → W^w → r_B(i_B W) → W → 0` is exact. The first map sends `x` to the
class of the cell section `f_{U,x}`, and the second map is the counit of normalized Frobenius
reciprocity. -/
theorem shortExact_gl2NormalizedBigCellHom_counit
    (W : SmoothRep.{max v w} A (leviSubgroup (id : Fin 2 → Fin 2) F)) :
    (ShortComplex.mk _ _
      (gl2NormalizedBigCellHom_app_comp_counit_app.{u, v, w} hUN ho hc hU hr W)).ShortExact := by
  obtain ⟨K, hK, hNK, hKi⟩ :=
    exists_monotone_isOpen_isCompact_hasUnitProOrder_unitriangularSubgroup_eq_iSup (F := F)
      (id : Fin 2 → Fin 2) (FiniteField.isUnit_natCast_natCard_iff.1 (hr ▸ r.isUnit.pow 2))
  simp only [normalizedJacquetAdjunctionGL_def.{u, v, 0, w}]
  exact shortExact_normalizedBigCellHom_counit _ _ _ _ _ _ _ _ _ _ _ _ _ _ hK.directed_le hNK
    (fun i ↦ (hKi i).1) (fun i ↦ (hKi i).2.1) (fun i ↦ (hKi i).2.2) _ _ _ W

end BigCell

/-- Subgroups `U` as in `gl2NormalizedBigCellHom` exist. -/
private theorem exists_isOpen_isCompact_hasUnitProOrder (hr : (r : A) ^ 2 = Nat.card 𝓀[F]) :
    ∃ U ≤ unitriangularSubgroup (id : Fin 2 → Fin 2) F,
      IsOpen (U.subgroupOf (unitriangularSubgroup (id : Fin 2 → Fin 2) F) :
        Set (unitriangularSubgroup (id : Fin 2 → Fin 2) F)) ∧
      IsCompact (U : Set (GL (Fin 2) F)) ∧ HasUnitProOrder A U :=
  let ⟨K, _, hNK, hKi⟩ :=
    exists_monotone_isOpen_isCompact_hasUnitProOrder_unitriangularSubgroup_eq_iSup (F := F)
      (id : Fin 2 → Fin 2) (FiniteField.isUnit_natCast_natCard_iff.1 (hr ▸ r.isUnit.pow 2))
  ⟨K 0, hNK ▸ le_iSup K 0, hKi 0⟩

/-- If the module of `W` is projective, then the Jacquet module of `i_B W` is, as a module, the sum
of two copies of the module of `W`. -/
theorem nonempty_normalizedJacquetFunctorGL_fin_two_linearEquiv_prod
    (hr : (r : A) ^ 2 = Nat.card 𝓀[F])
    (W : SmoothRep.{max v w} A (leviSubgroup (id : Fin 2 → Fin 2) F)) [Module.Projective A W.obj] :
    Nonempty (((normalizedJacquetFunctorGL.{u, v, 0, max v w} A id r).obj
      ((normalizedParabolicIndGL.{u, v, 0, w} A (id : Fin 2 → Fin 2) r).obj W)).obj ≃ₗ[A]
        W.obj × W.obj) := by
  obtain ⟨U, hUN, ho, hc, hU⟩ := exists_isOpen_isCompact_hasUnitProOrder (F := F) hr
  have hS := shortExact_gl2NormalizedBigCellHom_counit.{u, v, w} hUN ho hc hU hr W
  let f := ((gl2NormalizedBigCellHom.{u, v, w} hUN ho hc hU hr).app W).hom.hom.toLinearMap
  let g := ((normalizedJacquetAdjunctionGL.{u, v, 0, w} A id r).counit.app W).hom.hom.toLinearMap
  have hex : Function.Exact f g := (exact_iff_function_exact _).1 hS.exact
  have hf : Function.Injective f := (mono_iff_injective _).1 hS.mono_f
  have hg : Function.Surjective g := (epi_iff_surjective _).1 hS.epi_g
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (P := W.obj) g LinearMap.id hg
  exact ⟨(hex.splitSurjectiveEquiv hf ⟨s, hs⟩).val⟩

/-- If `W` is free of finite rank `n` over a nontrivial ring, then the Jacquet module of `i_B W` has
rank `2 n`. -/
theorem finrank_normalizedJacquetFunctorGL_fin_two [Nontrivial A]
    (hr : (r : A) ^ 2 = Nat.card 𝓀[F])
    (W : SmoothRep.{max v w} A (leviSubgroup (id : Fin 2 → Fin 2) F)) [Module.Free A W.obj]
    [Module.Finite A W.obj] :
    Module.finrank A ((normalizedJacquetFunctorGL.{u, v, 0, max v w} A id r).obj
      ((normalizedParabolicIndGL.{u, v, 0, w} A (id : Fin 2 → Fin 2) r).obj W)).obj =
        2 * Module.finrank A W.obj := by
  obtain ⟨e⟩ := nonempty_normalizedJacquetFunctorGL_fin_two_linearEquiv_prod.{u, v, w} hr W
  rw [e.finrank_eq, Module.finrank_prod, two_mul]

section Characters

variable {A : Type max v w} [CommRing A] {r : Aˣ} {χ : leviSubgroup (id : Fin 2 → Fin 2) F →* Aˣ}

section Sequence

variable {U : Subgroup (GL (Fin 2) F)} (hUN : U ≤ unitriangularSubgroup (id : Fin 2 → Fin 2) F)
  (ho : IsOpen (U.subgroupOf (unitriangularSubgroup (id : Fin 2 → Fin 2) F) :
    Set (unitriangularSubgroup (id : Fin 2 → Fin 2) F)))
  (hc : IsCompact (U : Set (GL (Fin 2) F))) (hU : HasUnitProOrder A U)
  (hr : (r : A) ^ 2 = Nat.card 𝓀[F]) (hχ : IsSmoothCharacter χ)

/-- For a smooth character `χ`, the map `χ^w → r_B(i_B χ)` from the big cell is in the kernel of the
counit of normalized Frobenius reciprocity. -/
theorem resSmoothRepIso_inv_gl2NormalizedBigCellHom_app_comp_counit_app :
    ((hχ.resSmoothRepIso (gl2WeylConj F)).inv ≫
        (gl2NormalizedBigCellHom.{max v w, v, w} hUN ho hc hU hr).app hχ.smoothRep) ≫
      (normalizedJacquetAdjunctionGL.{max v w, v, 0, w} A id r).counit.app hχ.smoothRep = 0 := by
  rw [Category.assoc, gl2NormalizedBigCellHom_app_comp_counit_app, comp_zero]

/-- **The Jacquet module of a principal series of `GL₂`** is an extension of `χ` by its Weyl
conjugate `χ^w`: the sequence `0 → χ^w → r_B(i_B χ) → χ → 0` is exact. Its second map is the counit
of normalized Frobenius reciprocity. -/
theorem shortExact_gl2NormalizedBigCellHom_counit_smoothRep :
    (ShortComplex.mk _ _ (resSmoothRepIso_inv_gl2NormalizedBigCellHom_app_comp_counit_app.{v, w}
      hUN ho hc hU hr hχ)).ShortExact := by
  refine ShortComplex.shortExact_of_iso ?_
    (shortExact_gl2NormalizedBigCellHom_counit.{max v w, v, w} hUN ho hc hU hr hχ.smoothRep)
  exact ShortComplex.isoMk (hχ.resSmoothRepIso (gl2WeylConj F)) (Iso.refl _) (Iso.refl _)
    ((Iso.hom_inv_id_assoc _ _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- **The sequence of a regular principal series splits**: if `χ t - χ (w t w⁻¹)` is a unit of the
coefficient ring for some `t`, then the exact sequence `0 → χ^w → r_B(i_B χ) → χ → 0` splits. -/
theorem nonempty_splitting_gl2NormalizedBigCellHom_counit_smoothRep_of_isUnit_sub
    (t : leviSubgroup (id : Fin 2 → Fin 2) F) (ht : IsUnit ((χ t : A) - χ (gl2WeylConj F t))) :
    Nonempty (ShortComplex.mk _ _
      (resSmoothRepIso_inv_gl2NormalizedBigCellHom_app_comp_counit_app.{v, w}
        hUN ho hc hU hr hχ)).Splitting := by
  have hS := shortExact_gl2NormalizedBigCellHom_counit_smoothRep.{v, w} hUN ho hc hU hr hχ
  have : IsMulCommutative (leviSubgroup (id : Fin 2 → Fin 2) F) := by
    rw [leviSubgroup_eq_diagonalTorus_of_injective Function.injective_id]
    infer_instance
  let : CommGroup (leviSubgroup (id : Fin 2 → Fin 2) F) :=
    { (inferInstance : Group (leviSubgroup (id : Fin 2 → Fin 2) F)) with
      mul_comm := mul_comm' }
  let := HasExt.standard (SmoothRep.{max v w} A (leviSubgroup (id : Fin 2 → Fin 2) F))
  have h := hχ.subsingleton_ext_of_isUnit_sub (hχ.comp (gl2WeylConj F).continuous) t ht 1
  obtain ⟨s, hs⟩ := hS.extClass_eq_zero_iff_exists_section.1 (h.elim _ _)
  exact ⟨.ofExactOfSection _ hS.exact s hs hS.mono_f⟩

end Sequence

/-- The Jacquet module of the principal series of `χ` is `χ^w ⊕ χ` if `χ t - χ (w t w⁻¹)` is a unit
of the coefficient ring for some `t`. -/
theorem nonempty_normalizedJacquetFunctorGL_fin_two_iso_biprod_of_isUnit_sub
    (hr : (r : A) ^ 2 = Nat.card 𝓀[F]) (hχ : IsSmoothCharacter χ)
    (t : leviSubgroup (id : Fin 2 → Fin 2) F) (ht : IsUnit ((χ t : A) - χ (gl2WeylConj F t))) :
    Nonempty ((normalizedJacquetFunctorGL.{max v w, v, 0, max v w} A id r).obj
        ((normalizedParabolicIndGL.{max v w, v, 0, w} A (id : Fin 2 → Fin 2) r).obj hχ.smoothRep) ≅
      (hχ.comp (gl2WeylConj F).continuous).smoothRep ⊞ hχ.smoothRep) :=
  let ⟨_, hUN, ho, hc, hU⟩ := exists_isOpen_isCompact_hasUnitProOrder (F := F) hr
  let ⟨s⟩ := nonempty_splitting_gl2NormalizedBigCellHom_counit_smoothRep_of_isUnit_sub.{v, w}
    hUN ho hc hU hr hχ t ht
  ⟨s.isoBinaryBiproduct⟩

/-- Over a nontrivial ring, the Jacquet module of a principal series of `GL₂` has rank two. -/
theorem finrank_normalizedJacquetFunctorGL_fin_two_smoothRep [Nontrivial A]
    (hr : (r : A) ^ 2 = Nat.card 𝓀[F]) (hχ : IsSmoothCharacter χ) :
    Module.finrank A ((normalizedJacquetFunctorGL.{max v w, v, 0, max v w} A id r).obj
        ((normalizedParabolicIndGL.{max v w, v, 0, w} A (id : Fin 2 → Fin 2) r).obj
          hχ.smoothRep)).obj = 2 := by
  -- The module of `hχ.smoothRep` is `A`.
  have : Module.Free A hχ.smoothRep.obj := inferInstanceAs (Module.Free A A)
  have : Module.Finite A hχ.smoothRep.obj := inferInstanceAs (Module.Finite A A)
  exact (finrank_normalizedJacquetFunctorGL_fin_two.{max v w, v, w} hr hχ.smoothRep).trans
    (congrArg (2 * ·) (Module.finrank_self A))

variable {k : Type max v w} [Field k] {r : kˣ} {χ : leviSubgroup (id : Fin 2 → Fin 2) F →* kˣ}

private theorem exists_isUnit_sub_of_ne (hne : χ.comp (gl2WeylConj F : _ →* _) ≠ χ) :
    ∃ t, IsUnit ((χ t : k) - χ (gl2WeylConj F t)) :=
  let ⟨t, ht⟩ := DFunLike.ne_iff.1 hne
  ⟨t, isUnit_iff_ne_zero.2 <| sub_ne_zero.2 fun h ↦ ht (Units.ext h).symm⟩

/-- **Regular principal series.** Over a field, the exact sequence `0 → χ^w → r_B(i_B χ) → χ → 0`
splits if `χ^w ≠ χ`. -/
theorem nonempty_splitting_gl2NormalizedBigCellHom_counit_smoothRep_of_ne
    {U : Subgroup (GL (Fin 2) F)} (hUN : U ≤ unitriangularSubgroup (id : Fin 2 → Fin 2) F)
    (ho : IsOpen (U.subgroupOf (unitriangularSubgroup (id : Fin 2 → Fin 2) F) :
      Set (unitriangularSubgroup (id : Fin 2 → Fin 2) F)))
    (hc : IsCompact (U : Set (GL (Fin 2) F))) (hU : HasUnitProOrder k U)
    (hr : (r : k) ^ 2 = Nat.card 𝓀[F]) (hχ : IsSmoothCharacter χ)
    (hne : χ.comp (gl2WeylConj F : _ →* _) ≠ χ) :
    Nonempty (ShortComplex.mk _ _
      (resSmoothRepIso_inv_gl2NormalizedBigCellHom_app_comp_counit_app.{v, w}
        hUN ho hc hU hr hχ)).Splitting :=
  let ⟨t, ht⟩ := exists_isUnit_sub_of_ne hne
  nonempty_splitting_gl2NormalizedBigCellHom_counit_smoothRep_of_isUnit_sub.{v, w}
    hUN ho hc hU hr hχ t ht

/-- Over a field, the Jacquet module of the principal series of `χ` is `χ^w ⊕ χ` if `χ^w ≠ χ`. -/
theorem nonempty_normalizedJacquetFunctorGL_fin_two_iso_biprod_of_ne
    (hr : (r : k) ^ 2 = Nat.card 𝓀[F]) (hχ : IsSmoothCharacter χ)
    (hne : χ.comp (gl2WeylConj F : _ →* _) ≠ χ) :
    Nonempty ((normalizedJacquetFunctorGL.{max v w, v, 0, max v w} k id r).obj
        ((normalizedParabolicIndGL.{max v w, v, 0, w} k (id : Fin 2 → Fin 2) r).obj hχ.smoothRep) ≅
      (hχ.comp (gl2WeylConj F).continuous).smoothRep ⊞ hχ.smoothRep) :=
  let ⟨t, ht⟩ := exists_isUnit_sub_of_ne hne
  nonempty_normalizedJacquetFunctorGL_fin_two_iso_biprod_of_isUnit_sub.{v, w} hr hχ t ht

end Characters

end SmoothRep

end TauCeti
