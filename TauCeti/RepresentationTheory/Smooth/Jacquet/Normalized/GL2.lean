/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Jacquet.Normalized.GeneralLinear
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.BigCell
import TauCeti.Algebra.Homology.Ext.Realization
import TauCeti.FieldTheory.Finite.Card
import TauCeti.LinearAlgebra.Exact
import TauCeti.NumberTheory.LocalField.ParabolicQuotient
import TauCeti.NumberTheory.LocalField.UpperUnitriangular
import TauCeti.RepresentationTheory.Smooth.Center.Ext
import TauCeti.RepresentationTheory.Smooth.Jacquet.BigCell
import TauCeti.RepresentationTheory.Smooth.Twist.Res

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
first one comes from the functions supported on the open big cell `B w N`.

For a smooth character `χ` of `T` this is a sequence `0 → χ^w → r_B(i_B χ) → χ → 0`. It splits if
`χ t - χ (w t w⁻¹)` is a unit for some `t`, by the vanishing of `Ext` between the two characters.
Over a field this is the condition `χ^w ≠ χ`. The sequence need not split if `χ^w = χ`.

## Main results

* `TauCeti.SmoothRep.exists_shortExact_normalizedJacquetFunctorGL_fin_two`: the exact sequence for
  a smooth representation of `T`.
* `TauCeti.SmoothRep.exists_shortExact_normalizedJacquetFunctorGL_smoothRep`: the exact sequence for
  a smooth character of `T`.
* `TauCeti.SmoothRep.exists_splitting_normalizedJacquetFunctorGL_smoothRep_of_isUnit_sub`,
  `TauCeti.SmoothRep.exists_splitting_normalizedJacquetFunctorGL_smoothRep_of_ne`: the splitting of
  this sequence for a regular character.
* `TauCeti.SmoothRep.nonempty_normalizedJacquetFunctorGL_iso_biprod_of_isUnit_sub`,
  `TauCeti.SmoothRep.nonempty_normalizedJacquetFunctorGL_iso_biprod_of_ne`: so the Jacquet module is
  the direct sum of the two characters.
* `TauCeti.SmoothRep.finrank_normalizedJacquetFunctorGL_smoothRep`: over a field, the Jacquet module
  of a principal series has dimension two.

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

/-- **The restriction-induction lemma for `GL₂`.** For a smooth representation `W` of the diagonal
matrices `T`, there is an exact sequence `0 → W^w → r_B(i_B W) → W → 0`, natural in `W`. Here
`W^w` is the restriction of `W` along `t ↦ w t w⁻¹`, and the second map is the counit of normalized
Frobenius reciprocity. -/
theorem exists_shortExact_normalizedJacquetFunctorGL_fin_two (hr : (r : A) ^ 2 = Nat.card 𝓀[F]) :
    ∃ (f : resFunctor.{max v w} A (gl2WeylConj F) ⟶
        normalizedParabolicIndGL.{u, v, 0, w} A (id : Fin 2 → Fin 2) r ⋙
          normalizedJacquetFunctorGL A id r)
      (hf : ∀ W, f.app W ≫ (normalizedJacquetAdjunctionGL.{u, v, 0, w} A id r).counit.app W = 0),
      ∀ W, (ShortComplex.mk _ _ (hf W)).ShortExact := by
  obtain ⟨K, hK, hNK, hKi⟩ :=
    exists_monotone_isOpen_isCompact_hasUnitProOrder_unitriangularSubgroup_eq_iSup (F := F)
      (id : Fin 2 → Fin 2) (FiniteField.isUnit_natCast_natCard_iff.1 (hr ▸ r.isUnit.pow 2))
  have hN : (unitriangularSubgroup (id : Fin 2 → Fin 2) F).subgroupOf (blockTriangularGroup F id) =
      (continuousLeviProjection (id : Fin 2 → Fin 2) F : blockTriangularGroup F (id : Fin 2 → Fin 2)
        →* leviSubgroup (id : Fin 2 → Fin 2) F).ker := by
    rw [toMonoidHom_continuousLeviProjection, ker_leviProjection]
  have hc (W : SmoothRep.{max v w} A (leviSubgroup (id : Fin 2 → Fin 2) F)) :
      (normalizedJacquetAdjunctionGL.{u, v, 0, w} A id r).counit.app W =
        (normalizedJacquetAdjunction.{u, v, v, w} A (continuousLeviProjection id F)
          (subgroupInclusion leviSubgroup_le_blockTriangularGroup)
          (fun g ↦ (continuousLeviProjection_apply _).trans (leviProjection_inclusion g)) hN
          (blockTriangularGroup_le_normalizer_unitriangularSubgroup F id)
          (fun _ hp ↦ conjModulus_unitriangularSubgroup_eq_one_of_mem hp)
          (one_lt_natCard_residueField (K := F) (R := ℕ))
          (fun p ↦ ⟨_, conjModulus_unitriangularSubgroup_eq_zpow p⟩) r).counit.app W := by
    rw [normalizedJacquetAdjunctionGL_def.{u, v, 0, w}]
  refine ⟨normalizedBigCellHom.{u, v, v, w} (A := A) (r := r) isBigCell_gl2WeylElement
      (hNK ▸ le_iSup K 0) (hKi 0).1 (hKi 0).2.1 (hKi 0).2.2 (continuousLeviProjection id F)
      (subgroupInclusion leviSubgroup_le_blockTriangularGroup)
      (fun g ↦ (continuousLeviProjection_apply _).trans (leviProjection_inclusion g))
      (blockTriangularGroup_le_normalizer_unitriangularSubgroup F id)
      (one_lt_natCard_residueField (K := F) (R := ℕ))
      (fun p ↦ ⟨_, conjModulus_unitriangularSubgroup_eq_zpow p⟩) (gl2WeylConj F)
      gl2WeylElement_mul_eq_gl2WeylConj_mul hr conjModulus_gl2WeylConj, fun W ↦ ?_, fun W ↦ ?_⟩
  · rw [hc]
    exact normalizedBigCellHom_app_comp_counit_app _ _ _ _ _ _ _ _ _ _ _ _ _ hN _ _ _ W
  · simp only [hc]
    exact shortExact_normalizedBigCellHom_counit _ _ _ _ _ _ _ _ _ _ _ _ _ hN hK.directed_le hNK
      (fun i ↦ (hKi i).1) (fun i ↦ (hKi i).2.1) (fun i ↦ (hKi i).2.2) _ _ _ W

section Characters

variable {A : Type max v w} [CommRing A] {r : Aˣ} {χ : leviSubgroup (id : Fin 2 → Fin 2) F →* Aˣ}

/-- **The Jacquet module of a principal series of `GL₂`** is an extension of `χ` by its Weyl
conjugate `χ^w`: there is an exact sequence `0 → χ^w → r_B(i_B χ) → χ → 0`, whose second map is the
counit of normalized Frobenius reciprocity. -/
theorem exists_shortExact_normalizedJacquetFunctorGL_smoothRep (hr : (r : A) ^ 2 = Nat.card 𝓀[F])
    (hχ : IsSmoothCharacter χ) :
    ∃ (f : (hχ.comp (gl2WeylConj F).continuous).smoothRep ⟶
        (normalizedJacquetFunctorGL.{max v w, v, 0, max v w} A id r).obj
          ((normalizedParabolicIndGL.{max v w, v, 0, w} A (id : Fin 2 → Fin 2) r).obj hχ.smoothRep))
      (hf : f ≫ (normalizedJacquetAdjunctionGL.{max v w, v, 0, w} A id r).counit.app
        hχ.smoothRep = 0), (ShortComplex.mk f _ hf).ShortExact := by
  obtain ⟨f, hf, hS⟩ := exists_shortExact_normalizedJacquetFunctorGL_fin_two.{max v w, v, w} hr
  let e := hχ.resSmoothRepIso (gl2WeylConj F)
  have h₀ : (e.inv ≫ f.app hχ.smoothRep) ≫
      (normalizedJacquetAdjunctionGL.{max v w, v, 0, w} A id r).counit.app hχ.smoothRep = 0 := by
    rw [Category.assoc, hf, comp_zero]
  refine ⟨_, h₀, ShortComplex.shortExact_of_iso ?_ (hS hχ.smoothRep)⟩
  exact ShortComplex.isoMk e (Iso.refl _) (Iso.refl _)
    ((e.hom_inv_id_assoc _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- **The sequence of a regular principal series splits**: if `χ t - χ (w t w⁻¹)` is a unit of the
coefficient ring for some `t`, there is a split exact sequence `0 → χ^w → r_B(i_B χ) → χ → 0`, whose
second map is the counit of normalized Frobenius reciprocity. -/
theorem exists_splitting_normalizedJacquetFunctorGL_smoothRep_of_isUnit_sub
    (hr : (r : A) ^ 2 = Nat.card 𝓀[F]) (hχ : IsSmoothCharacter χ)
    (t : leviSubgroup (id : Fin 2 → Fin 2) F) (ht : IsUnit ((χ t : A) - χ (gl2WeylConj F t))) :
    ∃ (f : (hχ.comp (gl2WeylConj F).continuous).smoothRep ⟶
        (normalizedJacquetFunctorGL.{max v w, v, 0, max v w} A id r).obj
          ((normalizedParabolicIndGL.{max v w, v, 0, w} A (id : Fin 2 → Fin 2) r).obj hχ.smoothRep))
      (hf : f ≫ (normalizedJacquetAdjunctionGL.{max v w, v, 0, w} A id r).counit.app
        hχ.smoothRep = 0), Nonempty (ShortComplex.mk f _ hf).Splitting := by
  obtain ⟨f, hf, hS⟩ := exists_shortExact_normalizedJacquetFunctorGL_smoothRep.{v, w} hr hχ
  have : IsMulCommutative (leviSubgroup (id : Fin 2 → Fin 2) F) := by
    rw [leviSubgroup_eq_diagonalTorus_of_injective Function.injective_id]
    infer_instance
  let : CommGroup (leviSubgroup (id : Fin 2 → Fin 2) F) :=
    { (inferInstance : Group (leviSubgroup (id : Fin 2 → Fin 2) F)) with
      mul_comm := mul_comm' }
  let := HasExt.standard (SmoothRep.{max v w} A (leviSubgroup (id : Fin 2 → Fin 2) F))
  have : Subsingleton (Abelian.Ext (ShortComplex.mk f _ hf).X₃ (ShortComplex.mk f _ hf).X₁ 1) :=
    hχ.subsingleton_ext_of_isUnit_sub (hχ.comp (gl2WeylConj F).continuous) t ht 1
  obtain ⟨s, hs⟩ := hS.extClass_eq_zero_iff_exists_section.1 (Subsingleton.elim _ _)
  exact ⟨f, hf, ⟨.ofExactOfSection _ hS.exact s hs hS.mono_f⟩⟩

/-- The Jacquet module of the principal series of `χ` is `χ^w ⊕ χ` if `χ t - χ (w t w⁻¹)` is a unit
of the coefficient ring for some `t`. -/
theorem nonempty_normalizedJacquetFunctorGL_iso_biprod_of_isUnit_sub
    (hr : (r : A) ^ 2 = Nat.card 𝓀[F]) (hχ : IsSmoothCharacter χ)
    (t : leviSubgroup (id : Fin 2 → Fin 2) F) (ht : IsUnit ((χ t : A) - χ (gl2WeylConj F t))) :
    Nonempty ((normalizedJacquetFunctorGL.{max v w, v, 0, max v w} A id r).obj
        ((normalizedParabolicIndGL.{max v w, v, 0, w} A (id : Fin 2 → Fin 2) r).obj hχ.smoothRep) ≅
      (hχ.comp (gl2WeylConj F).continuous).smoothRep ⊞ hχ.smoothRep) :=
  let ⟨_, _, ⟨s⟩⟩ :=
    exists_splitting_normalizedJacquetFunctorGL_smoothRep_of_isUnit_sub.{v, w} hr hχ t ht
  ⟨s.isoBinaryBiproduct⟩

variable {k : Type max v w} [Field k] {r : kˣ} {χ : leviSubgroup (id : Fin 2 → Fin 2) F →* kˣ}

private theorem exists_isUnit_sub_of_ne (hne : χ.comp (gl2WeylConj F : _ →* _) ≠ χ) :
    ∃ t, IsUnit ((χ t : k) - χ (gl2WeylConj F t)) :=
  let ⟨t, ht⟩ := DFunLike.ne_iff.1 hne
  ⟨t, isUnit_iff_ne_zero.2 <| sub_ne_zero.2 fun h ↦ ht (Units.ext h).symm⟩

/-- **Regular principal series.** Over a field, there is a split exact sequence
`0 → χ^w → r_B(i_B χ) → χ → 0`, whose second map is the counit of normalized Frobenius reciprocity,
if `χ^w ≠ χ`. -/
theorem exists_splitting_normalizedJacquetFunctorGL_smoothRep_of_ne
    (hr : (r : k) ^ 2 = Nat.card 𝓀[F]) (hχ : IsSmoothCharacter χ)
    (hne : χ.comp (gl2WeylConj F : _ →* _) ≠ χ) :
    ∃ (f : (hχ.comp (gl2WeylConj F).continuous).smoothRep ⟶
        (normalizedJacquetFunctorGL.{max v w, v, 0, max v w} k id r).obj
          ((normalizedParabolicIndGL.{max v w, v, 0, w} k (id : Fin 2 → Fin 2) r).obj hχ.smoothRep))
      (hf : f ≫ (normalizedJacquetAdjunctionGL.{max v w, v, 0, w} k id r).counit.app
        hχ.smoothRep = 0), Nonempty (ShortComplex.mk f _ hf).Splitting :=
  let ⟨t, ht⟩ := exists_isUnit_sub_of_ne hne
  exists_splitting_normalizedJacquetFunctorGL_smoothRep_of_isUnit_sub.{v, w} hr hχ t ht

/-- Over a field, the Jacquet module of the principal series of `χ` is `χ^w ⊕ χ` if `χ^w ≠ χ`. -/
theorem nonempty_normalizedJacquetFunctorGL_iso_biprod_of_ne (hr : (r : k) ^ 2 = Nat.card 𝓀[F])
    (hχ : IsSmoothCharacter χ) (hne : χ.comp (gl2WeylConj F : _ →* _) ≠ χ) :
    Nonempty ((normalizedJacquetFunctorGL.{max v w, v, 0, max v w} k id r).obj
        ((normalizedParabolicIndGL.{max v w, v, 0, w} k (id : Fin 2 → Fin 2) r).obj hχ.smoothRep) ≅
      (hχ.comp (gl2WeylConj F).continuous).smoothRep ⊞ hχ.smoothRep) :=
  let ⟨t, ht⟩ := exists_isUnit_sub_of_ne hne
  nonempty_normalizedJacquetFunctorGL_iso_biprod_of_isUnit_sub.{v, w} hr hχ t ht

/-- Over a field, the Jacquet module of a principal series of `GL₂` has dimension two. -/
theorem finrank_normalizedJacquetFunctorGL_smoothRep (hr : (r : k) ^ 2 = Nat.card 𝓀[F])
    (hχ : IsSmoothCharacter χ) :
    Module.finrank k ((normalizedJacquetFunctorGL.{max v w, v, 0, max v w} k id r).obj
        ((normalizedParabolicIndGL.{max v w, v, 0, w} k (id : Fin 2 → Fin 2) r).obj
          hχ.smoothRep)).obj = 2 := by
  obtain ⟨f, hf₀, hS⟩ := exists_shortExact_normalizedJacquetFunctorGL_smoothRep.{v, w} hr hχ
  have hex := (exact_iff_function_exact _).1 hS.exact
  have hf := (mono_iff_injective _).1 hS.mono_f
  have hg := (epi_iff_surjective _).1 hS.epi_g
  -- The third term is the value of the identity functor at the line of `χ`.
  have : Module.Finite k ((𝟭 (SmoothRep k _)).obj hχ.smoothRep).obj :=
    inferInstanceAs (Module.Finite k k)
  have h := Function.Exact.finrank_eq_finrank_range_add_finrank_range (k := k)
    (f := f.hom.hom.toLinearMap)
    (g := ((normalizedJacquetAdjunctionGL.{max v w, v, 0, w} k id r).counit.app
      hχ.smoothRep).hom.hom.toLinearMap) hex
  rw [LinearMap.finrank_range_of_inj hf, LinearMap.range_eq_top.2 hg, finrank_top] at h
  exact h.trans (congrArg₂ (· + ·) (Module.finrank_self k) (Module.finrank_self k))

end Characters

end SmoothRep

end TauCeti
