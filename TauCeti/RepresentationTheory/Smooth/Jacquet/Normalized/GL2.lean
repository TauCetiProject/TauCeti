/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Jacquet.BigCell
public import TauCeti.RepresentationTheory.Smooth.Jacquet.Normalized.GeneralLinear
import TauCeti.FieldTheory.Finite.Card
import TauCeti.NumberTheory.LocalField.ParabolicQuotient
import TauCeti.NumberTheory.LocalField.UpperUnitriangular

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
`w U`, for a fixed compact open subgroup `U` of `N`. Such subgroups exist by
`TauCeti.exists_le_unitriangularSubgroup_isOpen_isCompact_hasUnitProOrder`.

For a smooth character `χ` of `T` this is a sequence `0 → χ^w → r_B(i_B χ) → χ → 0`. It splits if
`χ t - χ (w t w⁻¹)` is a unit for some `t`, by the vanishing of `Ext` between the two characters.
Over a field this is the condition `χ^w ≠ χ`. The sequence need not split if `χ^w = χ`.

## Main definitions

* `TauCeti.SmoothRep.gl2NormalizedBigCellHom`: the natural transformation `W^w → r_B(i_B W)`.

## Main results

* `TauCeti.SmoothRep.shortExact_gl2NormalizedBigCellHom_counit`: the exact sequence for a smooth
  representation of `T`.
* `nonempty_normalizedJacquetFunctorGL_normalizedParabolicIndGL_fin_two_linearEquiv_prod`, in the
  namespace `TauCeti.SmoothRep`: the module of `r_B(i_B W)` is `W × W` if `q` is a unit in `A`, for
  every unit `r`.
* `TauCeti.SmoothRep.finrank_normalizedJacquetFunctorGL_normalizedParabolicIndGL_fin_two`: if `W` is
  free over a nontrivial ring in which `q` is a unit, then the rank of `r_B(i_B W)` is twice the
  rank of `W`.
* `TauCeti.SmoothRep.nontrivial_normalizedParabolicIndGL_fin_two_smoothRep`: the principal series of
  a smooth character of `T` is not zero.
* `TauCeti.SmoothRep.shortExact_gl2NormalizedBigCellHom_counit_smoothRep`: the exact sequence for a
  smooth character of `T`.
* `TauCeti.SmoothRep.nonempty_splitting_gl2NormalizedBigCellHom_counit_smoothRep_of_isUnit_sub`,
  `TauCeti.SmoothRep.nonempty_splitting_gl2NormalizedBigCellHom_counit_smoothRep_of_ne`: the
  splitting of this sequence for a regular character.
* `nonempty_normalizedJacquetFunctorGL_normalizedParabolicIndGL_fin_two_iso_biprod_of_isUnit_sub`,
  `nonempty_normalizedJacquetFunctorGL_normalizedParabolicIndGL_fin_two_iso_biprod_of_ne`, in the
  namespace `TauCeti.SmoothRep`: so the Jacquet module is the direct sum of the two characters.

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

/-- The upper unitriangular matrices in `GL₂(F)` are a directed union of compact open subgroups of
pro-order invertible in `A`, if `q` is a unit in `A`. -/
private theorem exists_exhaustion (hq : IsUnit (Nat.card 𝓀[F] : A)) :
    ∃ K : ℕ → Subgroup (GL (Fin 2) F), Directed (· ≤ ·) K ∧
      unitriangularSubgroup (id : Fin 2 → Fin 2) F = ⨆ i, K i ∧
      (∀ i, IsOpen ((K i).subgroupOf (unitriangularSubgroup (id : Fin 2 → Fin 2) F) :
        Set (unitriangularSubgroup (id : Fin 2 → Fin 2) F))) ∧
      (∀ i, IsCompact (K i : Set (GL (Fin 2) F))) ∧ ∀ i, HasUnitProOrder A (K i) :=
  let ⟨K, hK, hNK, hKi⟩ :=
    exists_monotone_isOpen_isCompact_hasUnitProOrder_unitriangularSubgroup_eq_iSup (F := F)
      (id : Fin 2 → Fin 2) (FiniteField.isUnit_natCast_natCard_iff.1 hq)
  ⟨K, hK.directed_le, hNK, fun i ↦ (hKi i).1, fun i ↦ (hKi i).2.1, fun i ↦ (hKi i).2.2⟩

section BigCell

variable {U : Subgroup (GL (Fin 2) F)} (hUN : U ≤ unitriangularSubgroup (id : Fin 2 → Fin 2) F)
  (ho : IsOpen (U.subgroupOf (unitriangularSubgroup (id : Fin 2 → Fin 2) F) :
    Set (unitriangularSubgroup (id : Fin 2 → Fin 2) F)))
  (hc : IsCompact (U : Set (GL (Fin 2) F))) (hr : (r : A) ^ 2 = Nat.card 𝓀[F])

/-- **The big cell in the Jacquet module of a normalized induced representation of `GL₂`**: the
natural transformation `W^w → r_B(i_B W)` that sends `x` to the class of the cell section `f_{U,x}`,
for a compact open subgroup `U` of the upper unitriangular matrices. Here `W^w` is the restriction
of `W` along `t ↦ w t w⁻¹`. -/
noncomputable def gl2NormalizedBigCellHom :
    resFunctor.{max v w} A (gl2WeylConj F) ⟶
      normalizedParabolicIndGL.{u, v, 0, w} A (id : Fin 2 → Fin 2) r ⋙
        normalizedJacquetFunctorGL A id r :=
  normalizedBigCellHom.{u, v, v, w} hasOpenBigCell_gl2WeylElement hUN ho hc
    (continuousLeviProjection id F) (subgroupInclusion leviSubgroup_le_blockTriangularGroup)
    (fun g ↦ (continuousLeviProjection_apply _).trans (leviProjection_inclusion g))
    (blockTriangularGroup_le_normalizer_unitriangularSubgroup F id)
    (one_lt_natCard_residueField (K := F) (R := ℕ))
    (fun p ↦ ⟨_, conjModulus_unitriangularSubgroup_eq_zpow p⟩) (gl2WeylConj F)
    gl2WeylElement_mul_eq_gl2WeylConj_mul hr conjModulus_gl2WeylConj

/-- The morphism `gl2NormalizedBigCellHom` is `normalizedBigCellHom` for the open big cell of `GL₂`,
the Levi projection and the inclusion of the diagonal matrices. -/
theorem gl2NormalizedBigCellHom_def :
    gl2NormalizedBigCellHom.{u, v, w} hUN ho hc hr =
      normalizedBigCellHom.{u, v, v, w} hasOpenBigCell_gl2WeylElement hUN ho hc
        (continuousLeviProjection id F) (subgroupInclusion leviSubgroup_le_blockTriangularGroup)
        (fun g ↦ (continuousLeviProjection_apply _).trans (leviProjection_inclusion g))
        (blockTriangularGroup_le_normalizer_unitriangularSubgroup F id)
        (one_lt_natCard_residueField (K := F) (R := ℕ))
        (fun p ↦ ⟨_, conjModulus_unitriangularSubgroup_eq_zpow p⟩) (gl2WeylConj F)
        gl2WeylElement_mul_eq_gl2WeylConj_mul hr conjModulus_gl2WeylConj :=
  (rfl)

/-- The morphism `gl2NormalizedBigCellHom` sends `x` to the class of the cell section `f_{U,x}`. -/
theorem gl2NormalizedBigCellHom_app_hom_hom_apply
    (W : SmoothRep.{max v w} A (leviSubgroup (id : Fin 2 → Fin 2) F)) (x : W.obj) :
    ((gl2NormalizedBigCellHom.{u, v, w} hUN ho hc hr).app W).hom.hom x =
      Coinvariants.mk (((resBlockTriangular A (id : Fin 2 → Fin 2)).obj
        ((normalizedParabolicIndGL.{u, v, 0, w} A id r).obj W)).obj.ρ.comp
          ((unitriangularSubgroup (id : Fin 2 → Fin 2) F).subgroupOf
            (blockTriangularGroup F id)).subtype)
        (cellSection.{u, v, w} (X := (twist _ (Subgroup.isSmoothCharacter_modulusChar
          (blockTriangularGroup_le_normalizer_unitriangularSubgroup F id)
          (one_lt_natCard_residueField (K := F) (R := ℕ))
          (fun p ↦ ⟨_, conjModulus_unitriangularSubgroup_eq_zpow p⟩) r)).obj
            ((resFunctor A (continuousLeviProjection id F)).obj W))
          hasOpenBigCell_gl2WeylElement hUN ho hc x) := by
  rw [gl2NormalizedBigCellHom_def]
  exact normalizedBigCellHom_app_hom_hom_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ W x

/-- The classes from the big cell are in the kernel of the counit of normalized Frobenius
reciprocity. -/
@[reassoc (attr := simp)]
theorem gl2NormalizedBigCellHom_app_comp_counit_app
    (W : SmoothRep.{max v w} A (leviSubgroup (id : Fin 2 → Fin 2) F)) :
    (gl2NormalizedBigCellHom.{u, v, w} hUN ho hc hr).app W ≫
      (normalizedJacquetAdjunctionGL.{u, v, 0, w} A id r).counit.app W = 0 := by
  rw [gl2NormalizedBigCellHom_def, normalizedJacquetAdjunctionGL_def.{u, v, 0, w}]
  exact normalizedBigCellHom_app_comp_counit_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W

/-- **The restriction-induction lemma for `GL₂`.** For a smooth representation `W` of the diagonal
matrices `T`, the sequence `0 → W^w → r_B(i_B W) → W → 0` is exact. The first map sends `x` to the
class of the cell section `f_{U,x}`, and the second map is the counit of normalized Frobenius
reciprocity. -/
theorem shortExact_gl2NormalizedBigCellHom_counit
    (W : SmoothRep.{max v w} A (leviSubgroup (id : Fin 2 → Fin 2) F)) :
    (ShortComplex.mk _ _
      (gl2NormalizedBigCellHom_app_comp_counit_app.{u, v, w} hUN ho hc hr W)).ShortExact := by
  obtain ⟨K, hK, hNK, hKo, hKc, hKA⟩ := exists_exhaustion (hr ▸ r.isUnit.pow 2)
  simp only [gl2NormalizedBigCellHom_def, normalizedJacquetAdjunctionGL_def.{u, v, 0, w}]
  exact shortExact_normalizedBigCellHom_counit _ _ _ _ _ _ _ _ _ _ _ _ _ hK hNK hKo hKc hKA _ _ _
    W

end BigCell

/-- The Jacquet module of `i_B W` is, as a module, the sum of two copies of the module of `W`, if
`q` is a unit in `A`. The unit `r` in the normalization is arbitrary. -/
theorem nonempty_normalizedJacquetFunctorGL_normalizedParabolicIndGL_fin_two_linearEquiv_prod
    (hq : IsUnit (Nat.card 𝓀[F] : A))
    (W : SmoothRep.{max v w} A (leviSubgroup (id : Fin 2 → Fin 2) F)) :
    Nonempty (((normalizedJacquetFunctorGL.{u, v, 0, max v w} A id r).obj
      ((normalizedParabolicIndGL.{u, v, 0, w} A (id : Fin 2 → Fin 2) r).obj W)).obj ≃ₗ[A]
        W.obj × W.obj) := by
  obtain ⟨K, hK, hNK, hKo, hKc, hKA⟩ := exists_exhaustion hq
  exact
    nonempty_normalizedJacquetFunctor_normalizedParabolicInd_linearEquiv_prod_of_hasOpenBigCell.{u,
      v, v, w} hasOpenBigCell_gl2WeylElement _ _ _ _ _ hK hNK hKo hKc hKA
        (by rw [toMonoidHom_continuousLeviProjection, ker_leviProjection]) W

/-- If `W` is free over a nontrivial ring in which `q` is a unit, then the rank of the Jacquet
module of `i_B W` is twice the rank of `W`. -/
theorem finrank_normalizedJacquetFunctorGL_normalizedParabolicIndGL_fin_two [Nontrivial A]
    (hq : IsUnit (Nat.card 𝓀[F] : A))
    (W : SmoothRep.{max v w} A (leviSubgroup (id : Fin 2 → Fin 2) F)) [Module.Free A W.obj] :
    Module.finrank A ((normalizedJacquetFunctorGL.{u, v, 0, max v w} A id r).obj
      ((normalizedParabolicIndGL.{u, v, 0, w} A (id : Fin 2 → Fin 2) r).obj W)).obj =
        2 * Module.finrank A W.obj := by
  obtain ⟨K, hK, hNK, hKo, hKc, hKA⟩ := exists_exhaustion hq
  exact finrank_normalizedJacquetFunctor_normalizedParabolicInd_of_hasOpenBigCell.{u, v, v, w}
    hasOpenBigCell_gl2WeylElement _ _ _ _ _ hK hNK hKo hKc hKA
      (by rw [toMonoidHom_continuousLeviProjection, ker_leviProjection]) W

section Characters

variable {A : Type max v w} [CommRing A] {r : Aˣ} {χ : leviSubgroup (id : Fin 2 → Fin 2) F →* Aˣ}

section Sequence

variable {U : Subgroup (GL (Fin 2) F)} (hUN : U ≤ unitriangularSubgroup (id : Fin 2 → Fin 2) F)
  (ho : IsOpen (U.subgroupOf (unitriangularSubgroup (id : Fin 2 → Fin 2) F) :
    Set (unitriangularSubgroup (id : Fin 2 → Fin 2) F)))
  (hc : IsCompact (U : Set (GL (Fin 2) F))) (hr : (r : A) ^ 2 = Nat.card 𝓀[F])
  (hχ : IsSmoothCharacter χ)

/-- For a smooth character `χ`, the map `χ^w → r_B(i_B χ)` from the big cell is in the kernel of the
counit of normalized Frobenius reciprocity. -/
theorem resSmoothRepIso_inv_gl2NormalizedBigCellHom_app_comp_counit_app :
    ((hχ.resSmoothRepIso (gl2WeylConj F)).inv ≫
        (gl2NormalizedBigCellHom.{max v w, v, w} hUN ho hc hr).app hχ.smoothRep) ≫
      (normalizedJacquetAdjunctionGL.{max v w, v, 0, w} A id r).counit.app hχ.smoothRep = 0 := by
  rw [Category.assoc, gl2NormalizedBigCellHom_app_comp_counit_app, comp_zero]

/-- **The Jacquet module of a principal series of `GL₂`** is an extension of `χ` by its Weyl
conjugate `χ^w`: the sequence `0 → χ^w → r_B(i_B χ) → χ → 0` is exact. Its second map is the counit
of normalized Frobenius reciprocity. -/
theorem shortExact_gl2NormalizedBigCellHom_counit_smoothRep :
    (ShortComplex.mk _ _ (resSmoothRepIso_inv_gl2NormalizedBigCellHom_app_comp_counit_app.{v, w}
      hUN ho hc hr hχ)).ShortExact := by
  obtain ⟨K, hK, hNK, hKo, hKc, hKA⟩ := exists_exhaustion (hr ▸ r.isUnit.pow 2)
  simp only [gl2NormalizedBigCellHom_def, normalizedJacquetAdjunctionGL_def.{max v w, v, 0, w}]
  exact shortExact_normalizedBigCellHom_counit_smoothRep _ _ _ _ _ _ _ _ _ _ _ _ _ hK hNK hKo
    hKc _ _ _ hχ hKA

/-- **The sequence of a regular principal series splits**: if `χ t - χ (w t w⁻¹)` is a unit of the
coefficient ring for some `t`, then the exact sequence `0 → χ^w → r_B(i_B χ) → χ → 0` splits. -/
theorem nonempty_splitting_gl2NormalizedBigCellHom_counit_smoothRep_of_isUnit_sub
    (t : leviSubgroup (id : Fin 2 → Fin 2) F) (ht : IsUnit ((χ t : A) - χ (gl2WeylConj F t))) :
    Nonempty (ShortComplex.mk _ _
      (resSmoothRepIso_inv_gl2NormalizedBigCellHom_app_comp_counit_app.{v, w}
        hUN ho hc hr hχ)).Splitting := by
  obtain ⟨K, hK, hNK, hKo, hKc, hKA⟩ := exists_exhaustion (hr ▸ r.isUnit.pow 2)
  have := isMulCommutative_leviSubgroup_of_injective (Function.injective_id (α := Fin 2)) F
  simp only [gl2NormalizedBigCellHom_def, normalizedJacquetAdjunctionGL_def.{max v w, v, 0, w}]
  exact nonempty_splitting_normalizedBigCellHom_counit_smoothRep_of_isUnit_sub _ _ _ _ _ _ _ _ _ _
    _ _ _ hK hNK hKo hKc _ _ _ hχ hKA
      (Subgroup.mem_center_iff.2 fun s ↦ mul_comm' s t) ht

end Sequence

/-- The Jacquet module of the principal series of `χ` is `χ^w ⊕ χ` if `χ t - χ (w t w⁻¹)` is a unit
of the coefficient ring for some `t`. -/
theorem
    nonempty_normalizedJacquetFunctorGL_normalizedParabolicIndGL_fin_two_iso_biprod_of_isUnit_sub
    (hr : (r : A) ^ 2 = Nat.card 𝓀[F]) (hχ : IsSmoothCharacter χ)
    (t : leviSubgroup (id : Fin 2 → Fin 2) F) (ht : IsUnit ((χ t : A) - χ (gl2WeylConj F t))) :
    Nonempty ((normalizedJacquetFunctorGL.{max v w, v, 0, max v w} A id r).obj
        ((normalizedParabolicIndGL.{max v w, v, 0, w} A (id : Fin 2 → Fin 2) r).obj hχ.smoothRep) ≅
      (hχ.comp (gl2WeylConj F).continuous).smoothRep ⊞ hχ.smoothRep) :=
  let ⟨_, hUN, ho, hc, _⟩ :=
    exists_le_unitriangularSubgroup_isOpen_isCompact_hasUnitProOrder (F := F) (id : Fin 2 → Fin 2)
      (FiniteField.isUnit_natCast_natCard_iff.1 (hr ▸ r.isUnit.pow 2))
  let ⟨s⟩ := nonempty_splitting_gl2NormalizedBigCellHom_counit_smoothRep_of_isUnit_sub.{v, w}
    hUN ho hc hr hχ t ht
  ⟨s.isoBinaryBiproduct⟩

/-- Over a nontrivial ring in which `q` is a unit, the Jacquet module of a principal series of `GL₂`
has rank two. -/
theorem finrank_normalizedJacquetFunctorGL_normalizedParabolicIndGL_fin_two_smoothRep [Nontrivial A]
    (hq : IsUnit (Nat.card 𝓀[F] : A)) (hχ : IsSmoothCharacter χ) :
    Module.finrank A ((normalizedJacquetFunctorGL.{max v w, v, 0, max v w} A id r).obj
        ((normalizedParabolicIndGL.{max v w, v, 0, w} A (id : Fin 2 → Fin 2) r).obj
          hχ.smoothRep)).obj = 2 := by
  -- The module of `hχ.smoothRep` is `A`.
  have : Module.Free A hχ.smoothRep.obj := inferInstanceAs (Module.Free A A)
  exact (finrank_normalizedJacquetFunctorGL_normalizedParabolicIndGL_fin_two.{max v w, v, w} hq
    hχ.smoothRep).trans (congrArg (2 * ·) (Module.finrank_self A))

/-- Over a nontrivial ring in which `q` is a unit, a principal series of `GL₂` is not zero, since
its Jacquet module has rank two. -/
theorem nontrivial_normalizedParabolicIndGL_fin_two_smoothRep [Nontrivial A]
    (hq : IsUnit (Nat.card 𝓀[F] : A)) (hχ : IsSmoothCharacter χ) :
    Nontrivial ((normalizedParabolicIndGL.{max v w, v, 0, w} A (id : Fin 2 → Fin 2) r).obj
      hχ.smoothRep).obj := by
  have := Module.nontrivial_of_finrank_pos (R := A) <| two_pos.trans_eq
    (finrank_normalizedJacquetFunctorGL_normalizedParabolicIndGL_fin_two_smoothRep.{v, w}
      (r := r) hq hχ).symm
  -- The Jacquet module is a module of coinvariants, hence a quotient of the representation.
  exact @Function.Surjective.nontrivial _ _ this _ (Coinvariants.mk_surjective
    ((((resBlockTriangular A (id : Fin 2 → Fin 2)).obj
      ((normalizedParabolicIndGL.{max v w, v, 0, w} A id r).obj hχ.smoothRep)).obj.ρ.comp
        ((unitriangularSubgroup (id : Fin 2 → Fin 2) F).subgroupOf
          (blockTriangularGroup F id)).subtype)))

variable {k : Type max v w} [Field k] {r : kˣ} {χ : leviSubgroup (id : Fin 2 → Fin 2) F →* kˣ}

/-- **Regular principal series.** Over a field, the exact sequence `0 → χ^w → r_B(i_B χ) → χ → 0`
splits if `χ^w ≠ χ`. -/
theorem nonempty_splitting_gl2NormalizedBigCellHom_counit_smoothRep_of_ne
    {U : Subgroup (GL (Fin 2) F)} (hUN : U ≤ unitriangularSubgroup (id : Fin 2 → Fin 2) F)
    (ho : IsOpen (U.subgroupOf (unitriangularSubgroup (id : Fin 2 → Fin 2) F) :
      Set (unitriangularSubgroup (id : Fin 2 → Fin 2) F)))
    (hc : IsCompact (U : Set (GL (Fin 2) F))) (hr : (r : k) ^ 2 = Nat.card 𝓀[F])
    (hχ : IsSmoothCharacter χ) (hne : χ.comp (gl2WeylConj F : _ →* _) ≠ χ) :
    Nonempty (ShortComplex.mk _ _
      (resSmoothRepIso_inv_gl2NormalizedBigCellHom_app_comp_counit_app.{v, w}
        hUN ho hc hr hχ)).Splitting := by
  obtain ⟨K, hK, hNK, hKo, hKc, hKA⟩ := exists_exhaustion (hr ▸ r.isUnit.pow 2)
  have := isMulCommutative_leviSubgroup_of_injective (Function.injective_id (α := Fin 2)) F
  simp only [gl2NormalizedBigCellHom_def, normalizedJacquetAdjunctionGL_def.{max v w, v, 0, w}]
  exact nonempty_splitting_normalizedBigCellHom_counit_smoothRep_of_ne _ _ _ _ _ _ _ _ _ _ _ _ _
    hK hNK hKo hKc _ _ _ hKA hχ hne

/-- Over a field, the Jacquet module of the principal series of `χ` is `χ^w ⊕ χ` if `χ^w ≠ χ`. -/
theorem nonempty_normalizedJacquetFunctorGL_normalizedParabolicIndGL_fin_two_iso_biprod_of_ne
    (hr : (r : k) ^ 2 = Nat.card 𝓀[F]) (hχ : IsSmoothCharacter χ)
    (hne : χ.comp (gl2WeylConj F : _ →* _) ≠ χ) :
    Nonempty ((normalizedJacquetFunctorGL.{max v w, v, 0, max v w} k id r).obj
        ((normalizedParabolicIndGL.{max v w, v, 0, w} k (id : Fin 2 → Fin 2) r).obj hχ.smoothRep) ≅
      (hχ.comp (gl2WeylConj F).continuous).smoothRep ⊞ hχ.smoothRep) :=
  let ⟨_, hUN, ho, hc, _⟩ :=
    exists_le_unitriangularSubgroup_isOpen_isCompact_hasUnitProOrder (F := F) (id : Fin 2 → Fin 2)
      (FiniteField.isUnit_natCast_natCard_iff.1 (hr ▸ r.isUnit.pow 2))
  let ⟨s⟩ := nonempty_splitting_gl2NormalizedBigCellHom_counit_smoothRep_of_ne.{v, w}
    hUN ho hc hr hχ hne
  ⟨s.isoBinaryBiproduct⟩

end Characters

end SmoothRep

end TauCeti
