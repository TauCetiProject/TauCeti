/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Concatenation.Basic
public import TauCeti.RingTheory.Idempotents.Corner.Commuting
public import TauCeti.RingTheory.Morita.Corner.Induction
public import TauCeti.RingTheory.Morita.Corner.Restriction

/-!
# Last-colour restriction and induction

The last-strand idempotent selects sequences ending in a given colour. Its corner map defines
restriction and induction on modules over the strand-count quiver Hecke algebras.
-/

public section

noncomputable section

open CategoryTheory MulOpposite
open scoped TensorProduct Pointwise

universe u₁ u₂ v

namespace TauCeti.KLR.QuiverHeckeAlgebra

open BraidGroup Equiv Equiv.Perm

variable {I : Type u₁} {k : Type u₂} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k}

/-! ### The last-strand idempotents and the first-block map -/

section LastColor

variable (P) (n : ℕ)

/-- The idempotent `e(n, i)` of `Rₙ₊₁` selecting the colour sequences whose last colour is `i`:
the one-strand idempotent `e(i)` placed on the last strand. -/
def lastColorIdempotent (i : I) : QuiverHeckeAlgebra P (n + 1) :=
  blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ i)

/-- Unfolds `lastColorIdempotent` to the placement of `e(i)` on the last strand. -/
theorem lastColorIdempotent_def (i : I) :
    lastColorIdempotent P n i = blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ i) := (rfl)

/-- Cutting a sequence idempotent on the left keeps exactly sequences ending in `i`. -/
@[simp]
theorem lastColorIdempotent_mul_e (i : I) (s : Fin (n + 1) → I) :
    lastColorIdempotent P n i * e s = if s (Fin.last n) = i then e s else 0 := by
  simp only [lastColorIdempotent_def, blockMap_e_mul_e,
    oneStrand_seq_eq_const_iff s n (by omega) i, Fin.last]

/-- Cutting a sequence idempotent on the right keeps exactly sequences ending in `i`. -/
@[simp]
theorem e_mul_lastColorIdempotent (i : I) (s : Fin (n + 1) → I) :
    e s * lastColorIdempotent P n i = if s (Fin.last n) = i then e s else 0 := by
  simp only [lastColorIdempotent_def, e_mul_blockMap_e,
    oneStrand_seq_eq_const_iff s n (by omega) i, Fin.last]

/-- Last-colour idempotents are pairwise orthogonal. -/
@[simp]
theorem lastColorIdempotent_mul_lastColorIdempotent (i j : I) :
    lastColorIdempotent P n i * lastColorIdempotent P n j =
      if i = j then lastColorIdempotent P n i else 0 := by
  have h : (fun _ : Fin 1 ↦ i) = (fun _ ↦ j) ↔ i = j :=
    Function.const_inj
  by_cases hij : i = j <;>
    simp [lastColorIdempotent_def, ← map_mul, e_mul_e, h, hij]

/-- The last-colour idempotents sum to the unit. -/
theorem sum_lastColorIdempotent : ∑ i, lastColorIdempotent P n i = 1 := by
  apply eq_of_forall_mul_e_eq
  intro s
  simp [Finset.sum_mul, lastColorIdempotent_mul_e]

/-- The last-strand idempotent `e(n, i)` is idempotent. -/
theorem isIdempotentElem_lastColorIdempotent (i : I) :
    IsIdempotentElem (lastColorIdempotent P n i) :=
  (isIdempotentElem_e P 1 _).map _

variable {P n}

/-- The placement of `Rₙ` on the first `n` strands commutes with the last-strand idempotents. -/
theorem commute_blockMap_lastColorIdempotent (z : QuiverHeckeAlgebra P n) (i : I) :
    Commute (blockMap P 0 n (n + 1) (by omega) z) (lastColorIdempotent P n i) :=
  commute_blockMap _ _ (by omega) z _

/-- The idempotent `e(n, i) ⊗ e(j)` of `Rₙ₊₂`, as a product of one-strand idempotents on the last
two strands. -/
theorem concat_lastColorIdempotent_tmul_e (i j : I) :
    concat P (n + 1) 1 (lastColorIdempotent P n i ⊗ₜ[k] e fun _ ↦ j) =
      blockMap P n 1 (n + 1 + 1) (by omega) (e fun _ ↦ i) *
        blockMap P (n + 1) 1 (n + 1 + 1) (by omega) (e fun _ ↦ j) := by
  rw [concat_tmul, lastColorIdempotent_def, blockMap_blockMap]
  simp only [Nat.zero_add]

/-- Cutting `ψₙ` by the last-strand idempotents of colours `i` above and `j` below leaves `ψₙ`
followed by the idempotent `e(n, i) ⊗ e(j)` reading `i` on strand `n` and `j` on strand `n + 1`. -/
theorem lastColorIdempotent_mul_psi_mul_lastColorIdempotent (i j : I) :
    lastColorIdempotent P (n + 1) i * psi (P := P) (n := n + 1 + 1) ⟨n, by omega⟩ *
        lastColorIdempotent P (n + 1) j =
      psi (P := P) (n := n + 1 + 1) ⟨n, by omega⟩ *
        concat P (n + 1) 1 (lastColorIdempotent P n i ⊗ₜ[k] e fun _ ↦ j) := by
  rw [concat_lastColorIdempotent_tmul_e, lastColorIdempotent_def, lastColorIdempotent_def,
    blockMap_e_mul_psi_of_swap ⟨n, by omega⟩ (by omega) (by omega) (Equiv.swap_apply_left _ _),
    mul_assoc]

/-- Cutting a sequence idempotent by `e(n, i) ⊗ e(j)` keeps it exactly when the sequence reads
`i` and `j` on the last two strands. -/
@[simp↓]
theorem concat_lastColorIdempotent_tmul_e_mul_e (i j : I) (s : Fin (n + 1 + 1) → I) :
    concat P (n + 1) 1 (lastColorIdempotent P n i ⊗ₜ[k] e fun _ ↦ j) * e s =
      if s ⟨n, by omega⟩ = i ∧ s ⟨n + 1, by omega⟩ = j then e s else 0 := by
  rw [concat_lastColorIdempotent_tmul_e, mul_assoc]
  simp only [blockMap_e_mul_e, oneStrand_seq_eq_const_iff s n (by omega) i,
    oneStrand_seq_eq_const_iff s (n + 1) (by omega) j, mul_ite, mul_zero, ite_and]
  split_ifs <;> rfl

/-- Placing `e(n, j)` on the first `n + 1` strands of `Rₙ₊₂` reads `j` on strand `n`. -/
@[simp]
theorem blockMap_lastColorIdempotent (j : I) :
    blockMap P 0 (n + 1) (n + 1 + 1) (by omega) (lastColorIdempotent P n j) =
      blockMap P n 1 (n + 1 + 1) (by omega) (e fun _ ↦ j) := by
  rw [lastColorIdempotent_def, blockMap_blockMap]
  simp only [Nat.zero_add]

variable (P n)

/-- The unital algebra map `Rₙ → e(n, i) Rₙ₊₁ e(n, i)` placing `Rₙ` on the first `n` strands and
cutting by the last-strand idempotent `e(n, i)`. Restriction and induction along it are the
functors `Eᵢ` and `Fᵢ` on all colour sequences. -/
def lastColorMap (i : I) :
    QuiverHeckeAlgebra P n →ₐ[k] (isIdempotentElem_lastColorIdempotent P n i).Corner :=
  (isIdempotentElem_lastColorIdempotent P n i).algHomMul _
    (fun z ↦ commute_blockMap_lastColorIdempotent z i)

/-- `lastColorMap` places `z` on the first `n` strands and multiplies by `e(n, i)`. -/
@[simp]
theorem val_lastColorMap_apply (i : I) (z : QuiverHeckeAlgebra P n) :
    (lastColorMap P n i z).val = blockMap P 0 n (n + 1) (by omega) z * lastColorIdempotent P n i :=
  IsIdempotentElem.val_algHomMul_apply _ _ _ z

/-- **Restriction to the last colour `i`**, `M ↦ e(n, i)M`, from `Rₙ₊₁`-modules to `Rₙ`-modules,
`Rₙ` acting on the first `n` strands. This is the functor `Eᵢ` on all colour sequences, without
grading shift. -/
def colorRestrictionFunctor (i : I) :
    ModuleCat.{v} (QuiverHeckeAlgebra P (n + 1)) ⥤ ModuleCat.{v} (QuiverHeckeAlgebra P n) :=
  (isIdempotentElem_lastColorIdempotent P n i).cornerFunctor ⋙
    ModuleCat.restrictScalars (lastColorMap P n i).toRingHom

/-- Unfolds `colorRestrictionFunctor` to the corner functor followed by restriction of scalars. -/
theorem colorRestrictionFunctor_def (i : I) :
    colorRestrictionFunctor.{u₁, u₂, v} P n i =
      (isIdempotentElem_lastColorIdempotent P n i).cornerFunctor ⋙
        ModuleCat.restrictScalars (lastColorMap P n i).toRingHom :=
  (rfl)

instance (i : I) : (colorRestrictionFunctor.{u₁, u₂, v} P n i).Additive := by
  rw [colorRestrictionFunctor_def]
  infer_instance

/-- The induced module `Rₙ₊₁ e(n, i) ⊗_{Rₙ} M`, with its left `Rₙ₊₁`-action. -/
abbrev colorInductionModule (i : I) (M : ModuleCat.{v} (QuiverHeckeAlgebra P n)) :
    ModuleCat.{max u₁ u₂ v} (QuiverHeckeAlgebra P (n + 1)) :=
  ModuleCat.of _ (IsIdempotentElem.Induction (isIdempotentElem_lastColorIdempotent P n i)
    (lastColorMap P n i).toRingHom M)

/-- **Induction with last colour `i`**, `N ↦ Rₙ₊₁ e(n, i) ⊗_{Rₙ} N`, from `Rₙ`-modules to
`Rₙ₊₁`-modules. This is the functor `Fᵢ` on all colour sequences. -/
abbrev colorInductionFunctor (i : I) :
    ModuleCat.{v} (QuiverHeckeAlgebra P n) ⥤
      ModuleCat.{max u₁ u₂ v} (QuiverHeckeAlgebra P (n + 1)) :=
  IsIdempotentElem.Induction.functor (isIdempotentElem_lastColorIdempotent P n i)
    (lastColorMap P n i).toRingHom

end LastColor


variable {n : ℕ} {i : I}

section Restriction

variable (P n i) (M : ModuleCat.{v} (QuiverHeckeAlgebra P (n + 1)))

/-- The additive inclusion of `e(n, i)M` into `M`. -/
def colorRestrictionInclusion : (colorRestrictionFunctor P n i).obj M →+ M :=
  IsIdempotentElem.CornerRestriction.inclusion (isIdempotentElem_lastColorIdempotent P n i)
    (lastColorMap P n i).toRingHom M

/-- Elements of `e(n, i)M` are determined by their image in `M`. -/
theorem colorRestrictionInclusion_injective :
    Function.Injective (colorRestrictionInclusion P n i M) :=
  IsIdempotentElem.CornerRestriction.inclusion_injective _ _ _

variable {P n i M}

/-- Two elements of `e(n, i)M` with the same image in `M` are equal. -/
@[ext]
theorem colorRestriction_ext {x y : (colorRestrictionFunctor P n i).obj M}
    (h : colorRestrictionInclusion P n i M x = colorRestrictionInclusion P n i M y) : x = y :=
  IsIdempotentElem.CornerRestriction.ext h

/-- The element of `e(n, i)M` given by a vector of `M` fixed by `e(n, i)`. -/
def colorRestrictionMk (x : M) (hx : lastColorIdempotent P n i • x = x) :
    (colorRestrictionFunctor P n i).obj M :=
  IsIdempotentElem.CornerRestriction.mk x hx

/-- The inclusion of a constructed element of `e(n, i)M` is the original vector. -/
@[simp]
theorem colorRestrictionInclusion_colorRestrictionMk (x : M)
    (hx : lastColorIdempotent P n i • x = x) :
    colorRestrictionInclusion P n i M (colorRestrictionMk x hx) = x :=
  IsIdempotentElem.CornerRestriction.inclusion_mk x hx

/-- Projection onto the last-colour piece, given by the action of its idempotent. -/
def colorRestrictionProj : M →+ (colorRestrictionFunctor P n i).obj M :=
  IsIdempotentElem.CornerRestriction.proj

/-- Including the last-colour projection gives the action of the last-colour idempotent. -/
@[simp]
theorem colorRestrictionInclusion_colorRestrictionProj (x : M) :
    colorRestrictionInclusion P n i M (colorRestrictionProj x) =
      lastColorIdempotent P n i • x :=
  IsIdempotentElem.CornerRestriction.inclusion_proj x

/-- The vectors of `e(n, i)M` are fixed by `e(n, i)`. -/
@[simp]
theorem lastColorIdempotent_smul_colorRestrictionInclusion
    (x : (colorRestrictionFunctor P n i).obj M) :
    lastColorIdempotent P n i • colorRestrictionInclusion P n i M x =
      colorRestrictionInclusion P n i M x :=
  IsIdempotentElem.CornerRestriction.smul_inclusion x

/-- Projecting the inclusion of a last-colour vector returns that vector. -/
@[simp]
theorem colorRestrictionProj_colorRestrictionInclusion
    (x : (colorRestrictionFunctor P n i).obj M) :
    colorRestrictionProj (colorRestrictionInclusion P n i M x) = x :=
  IsIdempotentElem.CornerRestriction.proj_inclusion x

/-- `Rₙ` acts on `e(n, i)M` through its placement on the first `n` strands. -/
@[simp]
theorem colorRestrictionInclusion_smul (a : QuiverHeckeAlgebra P n)
    (x : (colorRestrictionFunctor P n i).obj M) :
    colorRestrictionInclusion P n i M (a • x) =
      blockMap P 0 n (n + 1) (by omega) a • colorRestrictionInclusion P n i M x := by
  have h : colorRestrictionInclusion P n i M (a • x) =
      (lastColorMap P n i a).val • colorRestrictionInclusion P n i M x :=
    IsIdempotentElem.CornerRestriction.inclusion_smul a x
  rw [h, val_lastColorMap_apply, mul_smul, lastColorIdempotent_smul_colorRestrictionInclusion]

/-- Projection onto the last-colour piece respects the action on the first `n` strands. -/
theorem colorRestrictionProj_blockMap_smul (a : QuiverHeckeAlgebra P n) (x : M) :
    colorRestrictionProj (P := P) (i := i) (blockMap P 0 n (n + 1) (by omega) a • x) =
      a • colorRestrictionProj x := by
  apply colorRestriction_ext
  rw [colorRestrictionInclusion_colorRestrictionProj, colorRestrictionInclusion_smul,
    colorRestrictionInclusion_colorRestrictionProj, smul_smul, smul_smul,
    (commute_blockMap_lastColorIdempotent a i).eq]

/-- Restriction to the last colour acts on homomorphisms by restricting them. -/
@[simp]
theorem colorRestrictionInclusion_map {N : ModuleCat.{v} (QuiverHeckeAlgebra P (n + 1))}
    (f : M ⟶ N) (x : (colorRestrictionFunctor P n i).obj M) :
    colorRestrictionInclusion P n i N ((colorRestrictionFunctor P n i).map f x) =
      f (colorRestrictionInclusion P n i M x) :=
  IsIdempotentElem.CornerRestriction.inclusion_map f x

end Restriction

section Adjunction

variable (P n i)

/-- Last-colour induction is left adjoint to last-colour restriction. -/
noncomputable def colorInductionAdjunction :
    colorInductionFunctor.{u₁, u₂, max u₁ u₂ v} P n i ⊣
      colorRestrictionFunctor.{u₁, u₂, max u₁ u₂ v} P n i :=
  IsIdempotentElem.Induction.adjunction (isIdempotentElem_lastColorIdempotent P n i)
    (lastColorMap P n i).toRingHom

variable {P n i} {N : ModuleCat.{max u₁ u₂ v} (QuiverHeckeAlgebra P n)}
  {M : ModuleCat.{max u₁ u₂ v} (QuiverHeckeAlgebra P (n + 1))}

/-- Frobenius reciprocity evaluates a map on the tensor with left factor `1`. -/
theorem colorRestrictionInclusion_colorInductionAdjunction_homEquiv_apply
    (f : (colorInductionFunctor P n i).obj N ⟶ M) (x : N) :
    colorRestrictionInclusion P n i M ((colorInductionAdjunction P n i).homEquiv N M f x) =
      f (IsIdempotentElem.Induction.tmul (isIdempotentElem_lastColorIdempotent P n i)
        (lastColorMap P n i).toRingHom 1 x) :=
  (IsIdempotentElem.CornerRestriction.inclusion_apply _ _ _ _).trans
    (IsIdempotentElem.Induction.coe_adjunction_homEquiv_apply
      (isIdempotentElem_lastColorIdempotent P n i) (lastColorMap P n i).toRingHom f x)

/-- The inverse of Frobenius reciprocity extends a map by the left algebra action. -/
theorem colorInductionAdjunction_homEquiv_symm_apply_tmul
    (g : N ⟶ (colorRestrictionFunctor P n i).obj M)
    (b : QuiverHeckeAlgebra P (n + 1)) (x : N) :
    ((colorInductionAdjunction P n i).homEquiv N M).symm g
        (IsIdempotentElem.Induction.tmul (isIdempotentElem_lastColorIdempotent P n i)
          (lastColorMap P n i).toRingHom b x) = b • colorRestrictionInclusion P n i M (g x) :=
  (IsIdempotentElem.Induction.adjunction_homEquiv_symm_apply_tmul
    (isIdempotentElem_lastColorIdempotent P n i) (lastColorMap P n i).toRingHom g b x).trans
      (congrArg (b • ·) (IsIdempotentElem.CornerRestriction.inclusion_apply _ _ _ _).symm)

end Adjunction

end TauCeti.KLR.QuiverHeckeAlgebra
