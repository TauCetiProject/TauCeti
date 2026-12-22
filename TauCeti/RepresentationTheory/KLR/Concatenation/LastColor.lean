/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Concatenation.Basic
public import TauCeti.RingTheory.Idempotents.Corner.Commuting
public import TauCeti.RingTheory.Morita.Corner.Induction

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
  have h : (fun r : Fin 1 ↦ s ⟨n + r, by omega⟩) = (fun _ ↦ i) ↔ s (Fin.last n) = i :=
    ⟨fun h ↦ by simpa [Fin.last] using congrFun h 0, fun h ↦ funext fun r ↦ by
      rw [Fin.fin_one_eq_zero r]; simpa [Fin.last] using h⟩
  simp only [lastColorIdempotent_def, blockMap_e_mul_e, h]

/-- Cutting a sequence idempotent on the right keeps exactly sequences ending in `i`. -/
@[simp]
theorem e_mul_lastColorIdempotent (i : I) (s : Fin (n + 1) → I) :
    e s * lastColorIdempotent P n i = if s (Fin.last n) = i then e s else 0 := by
  have h : (fun r : Fin 1 ↦ s ⟨n + r, by omega⟩) = (fun _ ↦ i) ↔ s (Fin.last n) = i :=
    ⟨fun h ↦ by simpa [Fin.last] using congrFun h 0, fun h ↦ funext fun r ↦ by
      rw [Fin.fin_one_eq_zero r]; simpa [Fin.last] using h⟩
  simp only [lastColorIdempotent_def, e_mul_blockMap_e, h]

/-- The last-strand idempotent `e(n, i)` is idempotent. -/
theorem isIdempotentElem_lastColorIdempotent (i : I) :
    IsIdempotentElem (lastColorIdempotent P n i) :=
  (isIdempotentElem_e P 1 _).map _

variable {P n}

/-- The placement of `Rₙ` on the first `n` strands commutes with the last-strand idempotents. -/
theorem commute_blockMap_lastColorIdempotent (z : QuiverHeckeAlgebra P n) (i : I) :
    Commute (blockMap P 0 n (n + 1) (by omega) z) (lastColorIdempotent P n i) :=
  commute_blockMap _ _ (by omega) z _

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
def colorRestrictionInclusion : (colorRestrictionFunctor P n i).obj M →+ M where
  toFun x := x.val
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Elements of `e(n, i)M` are determined by their image in `M`. -/
theorem colorRestrictionInclusion_injective :
    Function.Injective (colorRestrictionInclusion P n i M) :=
  Subtype.val_injective

variable {P n i M}

/-- Two elements of `e(n, i)M` with the same image in `M` are equal. -/
@[ext]
theorem colorRestriction_ext {x y : (colorRestrictionFunctor P n i).obj M}
    (h : colorRestrictionInclusion P n i M x = colorRestrictionInclusion P n i M y) : x = y :=
  colorRestrictionInclusion_injective P n i M h

/-- The element of `e(n, i)M` given by a vector of `M` fixed by `e(n, i)`. -/
def colorRestrictionMk (x : M) (hx : lastColorIdempotent P n i • x = x) :
    (colorRestrictionFunctor P n i).obj M :=
  -- Restricting scalars keeps the carrier, which is the piece `e(n, i) • M` of the corner functor.
  ⟨x, (isIdempotentElem_lastColorIdempotent P n i).mem_smul_top_iff_smul_eq_self.mpr hx⟩

/-- The inclusion of a constructed element of `e(n, i)M` is the original vector. -/
@[simp]
theorem colorRestrictionInclusion_colorRestrictionMk (x : M)
    (hx : lastColorIdempotent P n i • x = x) :
    colorRestrictionInclusion P n i M (colorRestrictionMk x hx) = x :=
  (rfl)

/-- The vectors of `e(n, i)M` are fixed by `e(n, i)`. -/
@[simp]
theorem lastColorIdempotent_smul_colorRestrictionInclusion
    (x : (colorRestrictionFunctor P n i).obj M) :
    lastColorIdempotent P n i • colorRestrictionInclusion P n i M x =
      colorRestrictionInclusion P n i M x :=
  -- The carrier of `e(n, i)M` is the piece `e(n, i) • M`.
  (isIdempotentElem_lastColorIdempotent P n i).smul_eq_self_of_mem_smul_top x.property

/-- `Rₙ` acts on `e(n, i)M` through its placement on the first `n` strands. -/
@[simp]
theorem colorRestrictionInclusion_smul (a : QuiverHeckeAlgebra P n)
    (x : (colorRestrictionFunctor P n i).obj M) :
    colorRestrictionInclusion P n i M (a • x) =
      blockMap P 0 n (n + 1) (by omega) a • colorRestrictionInclusion P n i M x := by
  -- `Rₙ` acts on `e(n, i)M` through the corner ring, by restriction of scalars.
  have h : colorRestrictionInclusion P n i M (a • x) =
      (lastColorMap P n i a).val • colorRestrictionInclusion P n i M x := by
    exact (congrArg Subtype.val
      (ModuleCat.restrictScalars.smul_def (lastColorMap P n i).toRingHom a x)).trans
        (IsIdempotentElem.Corner.coe_smul _ _ x)
  rw [h, val_lastColorMap_apply, mul_smul, lastColorIdempotent_smul_colorRestrictionInclusion]

/-- Restriction to the last colour acts on homomorphisms by restricting them. -/
@[simp]
theorem colorRestrictionInclusion_map {N : ModuleCat.{v} (QuiverHeckeAlgebra P (n + 1))}
    (f : M ⟶ N) (x : (colorRestrictionFunctor P n i).obj M) :
    colorRestrictionInclusion P n i N ((colorRestrictionFunctor P n i).map f x) =
      f (colorRestrictionInclusion P n i M x) :=
  IsIdempotentElem.coe_cornerFunctor_map_hom_apply (isIdempotentElem_lastColorIdempotent P n i) _ x

end Restriction

end TauCeti.KLR.QuiverHeckeAlgebra
