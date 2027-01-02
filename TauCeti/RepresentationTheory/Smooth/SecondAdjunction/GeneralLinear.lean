/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Induction.Normalized.GeneralLinear
public import TauCeti.RepresentationTheory.Smooth.Jacquet.Normalized.GeneralLinear
public import TauCeti.RepresentationTheory.Smooth.SecondAdjunction.Unit
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.OppositeCell
import TauCeti.FieldTheory.Finite.Card
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
import TauCeti.NumberTheory.LocalField.UpperUnitriangular

/-!
# The unit of the second adjunction for `GL_n`

Let `F` be a nonarchimedean local field with residue field of order `q`, and let `b` rank the
indices of the matrices in `GL m F`. Let `M` be the Levi subgroup of block diagonal matrices, `P`
the standard parabolic subgroup of block upper triangular matrices and `P'` the opposite parabolic
subgroup of block lower triangular matrices, with unipotent radical `N'`. This file specialises the
unit of the second adjunction (`TauCeti.SmoothRep.secondAdjunctionUnit`) to `P` and `P'`. It is a
natural transformation

`η : 𝟭 ⟶ i_P ⋙ r_{P'}`

on the smooth representations of `M`, over every commutative ring with a unit `r` such that
`r ^ 2 = q`. It depends only on a Haar measure on `N'`.

## Main definitions

* `TauCeti.SmoothRep.oppositeNormalizedJacquetFunctorGL A b r`: the normalized Jacquet functor
  `r_{P'}`, with values in the smooth representations of `M`.
* `TauCeti.SmoothRep.secondAdjunctionUnitGL`: the unit `η`.

## Main results

* `TauCeti.SmoothRep.secondAdjunctionUnitGL_app_hom_hom_integral`: `η` sends `∫ t dμ` to the class
  of the function in `i_P W` supported in `P N'` with restriction `t` to `N'`.
* `TauCeti.SmoothRep.mono_secondAdjunctionUnitGL_app`,
  `TauCeti.SmoothRep.exists_secondAdjunctionUnitGL_app_hom_hom_eq_iff`: `η` is injective on every
  smooth representation, and its image consists of the classes of the functions supported in `P N'`.
  For `GL₂` and a smooth character `χ` of the diagonal matrices, this identifies `χ` with a
  subrepresentation of the Jacquet module of the principal series of `χ`.
* `TauCeti.SmoothRep.isIso_secondAdjunctionUnitGL_app`: `η` is an isomorphism for `P = GL m F`.
* `TauCeti.SmoothRep.not_epi_secondAdjunctionUnitGL_app`,
  `TauCeti.SmoothRep.not_epi_secondAdjunctionUnitGL_app_id`: `η` is not an isomorphism on nonzero
  representations if `P` is a proper parabolic subgroup conjugate to `P'`, for instance the subgroup
  of upper triangular matrices in `GL_n(F)` for `n ≥ 2`.

## References

* J. Bernstein, *Second adjointness for representations of reductive `p`-adic groups* (1987),
  unpublished notes, §0.1 and §6.
* J. N. Bernstein, *Representations of `p`-adic groups* (lectures at Harvard University, written by
  K. E. Rumelhart, 1992), Chapter III, §3.1.
-/

public section

open CategoryTheory Function LocallyConstant Matrix OrderDual Representation ValuativeRel
open TauCeti.ContinuousMonoidHom (subgroupInclusion)

namespace TauCeti.SmoothRep

universe u v v' w

variable {A : Type u} [CommRing A] {m : Type v'} [Fintype m] [DecidableEq m] {α : Type*}
  [LinearOrder α] {F : Type v} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {b : m → α}

variable (A b) in
/-- **The normalized Jacquet functor for `GL m F` and the opposite parabolic subgroup** of block
lower triangular matrices for the ranking `b`, with values in the smooth representations of the Levi
subgroup of `b`. The functor `normalizedJacquetFunctorGL A (toDual ∘ b) r` takes values in the
representations of the Levi subgroup of `toDual ∘ b`, which is the same subgroup of `GL m F`. -/
noncomputable abbrev oppositeNormalizedJacquetFunctorGL (r : Aˣ) :
    SmoothRep.{w} A (GL m F) ⥤ SmoothRep.{w} A (leviSubgroup b F) :=
  resBlockTriangular A (toDual ∘ b) ⋙
    normalizedJacquetFunctor A (subgroupInclusion (leviSubgroup_le_blockTriangularGroup_toDual b F))
      (blockTriangularGroup_le_normalizer_unitriangularSubgroup F (toDual ∘ b))
      (one_lt_natCard_residueField (K := F) (R := ℕ))
      (fun p ↦ ⟨_, conjModulus_unitriangularSubgroup_eq_zpow p⟩) r

variable (μ : HaarMeasureWithValues A (unitriangularSubgroup (toDual ∘ b) F))
  {U₀ : CompactOpenSubgroup (unitriangularSubgroup (toDual ∘ b) F)}
  (hμ : IsUnit (μ (U₀.toOpenSubgroup.toCompactOpens U₀.isCompact)))
  {r : Aˣ} (hr : (r : A) ^ 2 = Nat.card 𝓀[F])

/-- **The unit of the second adjunction for `GL m F`**, from the identity to normalized parabolic
induction from the block upper triangular matrices followed by the normalized Jacquet functor for
the block lower triangular matrices. The Haar measure `μ` on the block lower unitriangular matrices
is invertible on some compact open subgroup. -/
noncomputable def secondAdjunctionUnitGL :
    𝟭 (SmoothRep.{max v v' w} A (leviSubgroup b F)) ⟶
      normalizedParabolicIndGL.{u, v, v', w} A b r ⋙
        oppositeNormalizedJacquetFunctorGL.{u, v, v', max v v' w} A b r :=
  secondAdjunctionUnit.{u, max v v', max v v', w}
    (fun _ ↦ exists_compactOpenSubgroup_unitriangularSubgroup_hasUnitProOrder_subset (toDual ∘ b)
      (FiniteField.isUnit_natCast_natCard_iff.1 (hr ▸ r.isUnit.pow 2))) μ hμ
    (isOpenEmbedding_blockTriangularGroup_mul_unitriangularSubgroup_toDual b F)
    (continuousLeviProjection b F)
    (subgroupInclusion (leviSubgroup_le_blockTriangularGroup_toDual b F))
    (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup) (fun _ ↦ rfl)
    (fun g ↦ (continuousLeviProjection_apply _).trans (leviProjection_inclusion g))
    (blockTriangularGroup_le_normalizer_unitriangularSubgroup F b)
    (blockTriangularGroup_le_normalizer_unitriangularSubgroup F (toDual ∘ b))
    (unitriangularSubgroup_le_blockTriangularGroup _)
    (one_lt_natCard_residueField (K := F) (R := ℕ))
    (fun p ↦ ⟨_, conjModulus_unitriangularSubgroup_eq_zpow p⟩)
    (fun p ↦ ⟨_, conjModulus_unitriangularSubgroup_eq_zpow p⟩)
    (fun _ ↦ conjModulus_unitriangularSubgroup_toDual_mul rfl) hr

/-- **The characterisation of the unit for `GL m F`.** Let `f` be a vector of `i_P W` that vanishes
outside the cell `P N'`, and let its restriction `t` to `N'` have compact support. Then the unit
sends `∫ t dμ` to the class of `f`. -/
theorem secondAdjunctionUnitGL_app_hom_hom_integral
    (W : SmoothRep.{max v v' w} A (leviSubgroup b F))
    {f : ((normalizedParabolicIndGL.{u, v, v', w} A b r).obj W).obj}
    (hf : ∀ g, (∀ (p : blockTriangularGroup F b) (n : unitriangularSubgroup (toDual ∘ b) F),
      (p : GL m F) * n ≠ g) → f.val.val g = 0)
    (t : compactlySupported A (unitriangularSubgroup (toDual ∘ b) F) W.obj)
    (ht : ∀ n : unitriangularSubgroup (toDual ∘ b) F, f.val.val n = t.val n) :
    ((secondAdjunctionUnitGL.{u, v, v', w} μ hμ hr).app W).hom.hom (μ.integral t) =
      Coinvariants.mk (((resBlockTriangular A (toDual ∘ b)).obj
        ((normalizedParabolicIndGL.{u, v, v', w} A b r).obj W)).obj.ρ.comp
          ((unitriangularSubgroup (toDual ∘ b) F).subgroupOf
            (blockTriangularGroup F (toDual ∘ b))).subtype) f :=
  secondAdjunctionUnit_app_hom_hom_integral.{u, max v v', max v v', w} _ μ hμ _ _ _ _ _ _ _ _ _
    _ _ _ _ hr W hf t ht

/-- **The image of the unit for `GL m F`** consists of the classes of the vectors of `i_P W` that
vanish outside the cell `P N'` and have compact support modulo `P`. -/
theorem exists_secondAdjunctionUnitGL_app_hom_hom_eq_iff
    (W : SmoothRep.{max v v' w} A (leviSubgroup b F))
    {y : Coinvariants (((resBlockTriangular A (toDual ∘ b)).obj
        ((normalizedParabolicIndGL.{u, v, v', w} A b r).obj W)).obj.ρ.comp
          ((unitriangularSubgroup (toDual ∘ b) F).subgroupOf
            (blockTriangularGroup F (toDual ∘ b))).subtype)} :
    (∃ x, ((secondAdjunctionUnitGL.{u, v, v', w} μ hμ hr).app W).hom.hom x = y) ↔
      ∃ f : ((normalizedParabolicIndGL.{u, v, v', w} A b r).obj W).obj,
        (∀ g, (∀ (p : blockTriangularGroup F b) (n : unitriangularSubgroup (toDual ∘ b) F),
          (p : GL m F) * n ≠ g) → f.val.val g = 0) ∧
            IsCompact (coindSupport f.val) ∧
      Coinvariants.mk (((resBlockTriangular A (toDual ∘ b)).obj
        ((normalizedParabolicIndGL.{u, v, v', w} A b r).obj W)).obj.ρ.comp
          ((unitriangularSubgroup (toDual ∘ b) F).subgroupOf
            (blockTriangularGroup F (toDual ∘ b))).subtype) f = y :=
  exists_secondAdjunctionUnit_app_hom_hom_eq_iff.{u, max v v', max v v', w} _ μ hμ _ _ _ _ _ _ _ _ _
    _ _ _ _ hr W

/-- **The unit for `GL m F` is injective** on every smooth representation of the Levi subgroup. -/
theorem mono_secondAdjunctionUnitGL_app (W : SmoothRep.{max v v' w} A (leviSubgroup b F)) :
    Mono ((secondAdjunctionUnitGL.{u, v, v', w} μ hμ hr).app W) :=
  mono_secondAdjunctionUnit_app.{u, max v v', max v v', w} _ μ hμ _ _ _ _ _ _ _ _ _
    _ _ _ _ hr W

/-- The unit for `GL m F` is an isomorphism if `b` is constant, so that `P = GL m F`. -/
theorem isIso_secondAdjunctionUnitGL_app (hb : ∀ i j, b i = b j)
    (W : SmoothRep.{max v v' w} A (leviSubgroup b F)) :
    IsIso ((secondAdjunctionUnitGL.{u, v, v', w} μ hμ hr).app W) := by
  have hP : blockTriangularGroup F b = ⊤ := (Subgroup.eq_top_iff' _).2 fun g ↦
    mem_blockTriangularGroup_iff.2 fun i j hij ↦ absurd (hb j i) hij.ne
  exact isIso_secondAdjunctionUnit_app.{u, max v v', max v v', w} _ μ hμ _ _ _ _ _ _ _ _ _
    _ _ _ _ hr hP W

/-- **The unit for `GL m F` is not surjective** on nonzero representations if `P` is a proper
parabolic subgroup and some permutation `σ` of the indices reverses the order of the blocks, so that
`P` is conjugate to the opposite parabolic subgroup. -/
theorem not_epi_secondAdjunctionUnitGL_app {σ : Equiv.Perm m}
    (hσ : ∀ i j, b i ≤ b j → b (σ j) ≤ b (σ i)) (hb : ∃ i j, b i < b j)
    (W : SmoothRep.{max v v' w} A (leviSubgroup b F)) [Nontrivial W.obj] :
    ¬ Epi ((secondAdjunctionUnitGL.{u, v, v', w} μ hμ hr).app W) := by
  have : Nontrivial (unitriangularSubgroup (toDual ∘ b) F) :=
    (Subgroup.nontrivial_iff_ne_bot _).2 <| unitriangularSubgroup_ne_bot_iff.2 <|
      let ⟨i, j, hij⟩ := hb; ⟨j, i, toDual_lt_toDual.2 hij⟩
  refine not_epi_secondAdjunctionUnit_app.{u, max v v', max v v', w} _ μ hμ _ _ _ _ _ _ _ _ _
    _ _ _ _ hr (w := (permutationGL σ)⁻¹) (fun n ↦ ?_) W
  have hn : (permutationGL σ)⁻¹ * (n : GL m F) * ((permutationGL σ)⁻¹)⁻¹ ∈
      unitriangularSubgroup b F := by
    rw [inv_inv, mem_unitriangularSubgroup, blockUnitriangular_iff_forall_le]
    intro i j hij
    rw [coe_permutationGL_inv_mul_mul_permutationGL_apply]
    rw [blockUnitriangular_iff_forall_le.1 ((mem_unitriangularSubgroup _).1 n.property) _ _
      (toDual_le_toDual.2 (hσ j i hij))]
    simp only [Matrix.one_apply, σ.injective.eq_iff]
  exact ⟨⟨_, unitriangularSubgroup_le_blockTriangularGroup _ hn⟩, rfl,
    (continuousLeviProjection_eq_one_iff _).2 hn,
    conjModulus_unitriangularSubgroup_eq_one_of_mem (b' := b) hn⟩

/-- **The unit is not surjective for the upper triangular matrices** in `GL_n(F)`, for `n ≥ 2` and
every nonzero representation of the diagonal matrices. -/
theorem not_epi_secondAdjunctionUnitGL_app_id {n : ℕ} (hn : 1 < n)
    (μ : HaarMeasureWithValues A (unitriangularSubgroup (toDual ∘ (id : Fin n → Fin n)) F))
    {U₀ : CompactOpenSubgroup (unitriangularSubgroup (toDual ∘ (id : Fin n → Fin n)) F)}
    (hμ : IsUnit (μ (U₀.toOpenSubgroup.toCompactOpens U₀.isCompact)))
    (W : SmoothRep.{max v w} A (leviSubgroup (id : Fin n → Fin n) F)) [Nontrivial W.obj] :
    ¬ Epi ((secondAdjunctionUnitGL.{u, v, 0, w} μ hμ hr).app W) :=
  not_epi_secondAdjunctionUnitGL_app.{u, v, 0, w} μ hμ hr (σ := Fin.revPerm)
    (fun _ _ hij ↦ Fin.rev_le_rev.2 hij) ⟨⟨0, by omega⟩, ⟨1, hn⟩, Nat.zero_lt_one⟩ W

end TauCeti.SmoothRep
