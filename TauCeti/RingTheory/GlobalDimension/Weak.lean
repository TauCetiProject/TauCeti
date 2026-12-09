/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.GlobalDimension.Weak
public import TauCeti.RingTheory.Flat.Balanced.Dimension
public import TauCeti.RingTheory.GlobalDimension

/-!
# Weak global dimension of a ring

Let `A` be a ring that is small in a universe `v`. Its weak global dimension
`TauCeti.weakGlobalDimension A : WithBot ℕ∞` is the supremum of the flat dimensions
`TauCeti.flatDimension M` of the left `A`-modules `M` in `ModuleCat.{v} A`. It is at most `n`
exactly when `Tor_{n+1}^A(N, M)` vanishes for every right module `N` and every left module `M`
(`TauCeti.weakGlobalDimension_le_iff_forall_isZero_balancedTor`), at most `0` exactly when every
left module is flat (`TauCeti.weakGlobalDimension_le_zero_iff`), and `⊥` exactly when `A` is the
zero ring (`TauCeti.weakGlobalDimension_eq_bot_iff`).

Left `A`-modules in `v` are the modules over the small model in `v` of the one-object category
`SingleObj Aᵐᵒᵖ` (`TauCeti.moduleCatEquivModCatSmallModel`), and the flat dimension is preserved
by this equivalence (`TauCeti.flatDimension_eq_smallModel`). Hence the weak global dimension of `A`
is the weak global dimension of that category (`TauCeti.weakGlobalDimension_eq_smallModel`, and
`TauCeti.weakGlobalDimension_eq_singleObj` for modules in the universe of `A`), and the main
results are deduced from the theory over preadditive categories:

* `TauCeti.weakGlobalDimension_mulOpposite`: **the weak global dimension makes no distinction
  between left and right modules**, `wgldim Aᵐᵒᵖ = wgldim A`. The small model of
  `SingleObj Aᵐᵒᵖᵐᵒᵖ` is equivalent to the opposite of the small model of `SingleObj Aᵐᵒᵖ`
  (through `CategoryTheory.SingleObj.mulOppositeEquiv`), so this is the invariance of the weak
  global dimension of a preadditive category under passing to the opposite category
  (`TauCeti.ModCat.weakGlobalDimension_op`) and under additive equivalences
  (`CategoryTheory.Equivalence.weakGlobalDimension_eq`).
* `TauCeti.weakGlobalDimension_le_tfae`: the weak global dimension is at most `n` iff every
  cyclic right module `A ⧸ I`, with `I` a finitely generated right ideal, has flat dimension
  `≤ n`, iff every finitely presented right module has flat dimension `≤ n`. This uses the `Tor`
  test for the flat dimension of right modules
  (`TauCeti.hasFlatDimensionLE_iff_forall_isZero_balancedTor_obj`).
* `TauCeti.weakGlobalDimension_le_globalDimension` and
  `TauCeti.weakGlobalDimension_le_globalDimension_mulOpposite`: the weak global dimension is
  bounded by both the left and the right global dimension.
* `TauCeti.weakGlobalDimension_le_zero_of_isSemisimpleRing` and
  `TauCeti.weakGlobalDimension_eq_zero_of_isSemisimpleRing`: a semisimple ring has weak global
  dimension at most `0`, and exactly `0` when it is nonzero.

## References

* M. Auslander, *On the dimension of modules and algebras (III)*, Nagoya Math. J. 9 (1955),
  67–77, §2, p. 70, for the weak global dimension of a ring through `Tor` and its left-right
  symmetry.
* T. Y. Lam, *Lectures on modules and rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  §5D: Theorem (5.58), p. 184, for the bound by the left and right global dimensions, Example
  (5.62a), p. 185, for weak global dimension `0`, Theorem (5.63), p. 185, for the left-right
  symmetry, and Theorem (5.69), p. 187, for the test on cyclic right modules.
-/

public section

noncomputable section

open CategoryTheory Limits

open scoped SmallModel

universe t v u

namespace TauCeti

section

variable (A : Type u) [Ring A] [Small.{v} A]

/-- The weak global dimension of a ring `A`: the supremum of the flat dimensions of the left
`A`-modules in `ModuleCat.{v} A`. -/
def weakGlobalDimension : WithBot ℕ∞ :=
  ⨆ M : ModuleCat.{v} A, flatDimension M

/-- The weak global dimension is the supremum of the flat dimensions of the left modules. -/
theorem weakGlobalDimension_def :
    weakGlobalDimension.{v} A = ⨆ M : ModuleCat.{v} A, flatDimension M :=
  (rfl)

variable {A} in
/-- The flat dimension of each left module is bounded by the weak global dimension. -/
theorem flatDimension_le_weakGlobalDimension (M : ModuleCat.{v} A) :
    flatDimension M ≤ weakGlobalDimension.{v} A :=
  le_iSup (fun M : ModuleCat.{v} A ↦ flatDimension M) M

/-- The weak global dimension of a ring is the weak global dimension of the small model of the
one-object category `SingleObj Aᵐᵒᵖ`. -/
theorem weakGlobalDimension_eq_smallModel :
    weakGlobalDimension.{v} A = ModCat.weakGlobalDimension (SmallModel.{v} (SingleObj Aᵐᵒᵖ)) := by
  let E := moduleCatEquivModCatSmallModel.{v} A
  refine le_antisymm (iSup_le fun M ↦ ?_) ((ModCat.weakGlobalDimension_le_iff _ _).2 fun F ↦ ?_)
  · rw [flatDimension_eq_smallModel]
    exact ModCat.flatDimension_le_weakGlobalDimension _
  · have h := ModCat.flatDimension_eq_of_iso (E.counitIso.app F)
    rw [Functor.comp_obj, ← flatDimension_eq_smallModel, Functor.id_obj] at h
    exact h ▸ flatDimension_le_weakGlobalDimension _

/-- The weak global dimension is at most `d` iff every left module has flat dimension at
most `d`. -/
theorem weakGlobalDimension_le_iff (d : WithBot ℕ∞) :
    weakGlobalDimension.{v} A ≤ d ↔ ∀ M : ModuleCat.{v} A, flatDimension M ≤ d :=
  iSup_le_iff

/-- The weak global dimension is at most `n` iff every left module has flat dimension `≤ n`. -/
theorem weakGlobalDimension_le_iff_hasFlatDimensionLE (n : ℕ) :
    weakGlobalDimension.{v} A ≤ n ↔ ∀ M : ModuleCat.{v} A, HasFlatDimensionLE M n := by
  simp only [weakGlobalDimension_le_iff, flatDimension_le_iff]

/-- The weak global dimension is at most `n` iff `Tor_{n+1}^A(N, M)` vanishes for every right
module `N` and every left module `M`. -/
theorem weakGlobalDimension_le_iff_forall_isZero_balancedTor (R : Type t) [CommRing R]
    [Algebra R A] (n : ℕ) :
    weakGlobalDimension.{v} A ≤ n ↔
      ∀ (N : ModuleCat.{v} Aᵐᵒᵖ) (M : ModuleCat.{v} A),
        IsZero (((BalancedTor R A (n + 1)).obj N).obj M) := by
  simp only [weakGlobalDimension_le_iff_hasFlatDimensionLE, hasFlatDimensionLE_iff R]
  exact forall_comm

/-- The weak global dimension is at most `0` iff every left module is flat. -/
theorem weakGlobalDimension_le_zero_iff :
    weakGlobalDimension.{v} A ≤ 0 ↔ ∀ M : ModuleCat.{v} A, Module.BalancedFlat A M := by
  simp only [weakGlobalDimension_le_iff, flatDimension_le_zero_iff]

/-- The weak global dimension is `⊥` exactly for the zero ring. -/
@[simp]
theorem weakGlobalDimension_eq_bot_iff : weakGlobalDimension.{v} A = ⊥ ↔ Subsingleton A := by
  simp only [weakGlobalDimension, iSup_eq_bot, flatDimension_eq_bot_iff,
    ModuleCat.isZero_iff_subsingleton]
  exact ⟨fun h ↦ (equivShrink.{v} A).subsingleton_congr.mpr (h (ModuleCat.of A (Shrink.{v} A))),
    fun _ M ↦ Module.subsingleton A M⟩

/-- **The weak global dimension of a ring makes no distinction between left and right modules**:
`A` and `Aᵐᵒᵖ` have the same weak global dimension. -/
@[simp]
theorem weakGlobalDimension_mulOpposite :
    weakGlobalDimension.{v} Aᵐᵒᵖ = weakGlobalDimension.{v} A := by
  -- The small model of `SingleObj Aᵐᵒᵖᵐᵒᵖ` is equivalent to the opposite of that of
  -- `SingleObj Aᵐᵒᵖ`.
  let e : SmallModel.{v} (SingleObj Aᵐᵒᵖᵐᵒᵖ) ≌ (SmallModel.{v} (SingleObj Aᵐᵒᵖ))ᵒᵖ :=
    (equivSmallModel.{v} _).symm.trans
      ((SingleObj.mulOppositeEquiv Aᵐᵒᵖ).trans (equivSmallModel.{v} _).op)
  have : e.functor.Additive :=
    inferInstanceAs ((equivSmallModel.{v} _).symm.functor ⋙
      (SingleObj.mulOppositeEquiv Aᵐᵒᵖ).functor ⋙ (equivSmallModel.{v} _).functor.op).Additive
  rw [weakGlobalDimension_eq_smallModel, weakGlobalDimension_eq_smallModel,
    e.weakGlobalDimension_eq, ModCat.weakGlobalDimension_op]

/-- Tests for the weak global dimension on right modules:
1. the weak global dimension of `A` is at most `n`;
2. every cyclic right module `A ⧸ I`, with `I` a finitely generated right ideal, has flat
   dimension `≤ n`;
3. every finitely presented right module has flat dimension `≤ n`. -/
theorem weakGlobalDimension_le_tfae (n : ℕ) :
    List.TFAE
      [weakGlobalDimension.{v} A ≤ n,
        ∀ I : Submodule Aᵐᵒᵖ A, I.FG →
          HasFlatDimensionLE (ModuleCat.of Aᵐᵒᵖ (Shrink.{v} (A ⧸ I))) n,
        ∀ N : ModuleCat.{v} Aᵐᵒᵖ, Module.FinitePresentation Aᵐᵒᵖ N → HasFlatDimensionLE N n] := by
  tfae_have 1 → 3 := fun h N _ ↦ by
    rw [← weakGlobalDimension_mulOpposite, weakGlobalDimension_le_iff_hasFlatDimensionLE] at h
    exact h N
  tfae_have 3 → 2 := fun h I hI ↦ h _ <|
    have : Module.FinitePresentation Aᵐᵒᵖ A := .of_equiv (MulOpposite.opLinearEquiv Aᵐᵒᵖ).symm
    have : Module.FinitePresentation Aᵐᵒᵖ (A ⧸ I) :=
      Module.finitePresentation_of_surjective I.mkQ I.mkQ_surjective (by rwa [Submodule.ker_mkQ])
    .of_equiv (Shrink.linearEquiv.{v} Aᵐᵒᵖ (A ⧸ I)).symm
  tfae_have 2 → 1 := fun h ↦ (weakGlobalDimension_le_iff_hasFlatDimensionLE A n).2 fun M ↦
    ⟨fun i hi I hI ↦ by
      -- The cyclic right module `A ⧸ I` has flat dimension `≤ i - 1`, so `Tor_i(A ⧸ I, M) = 0`.
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      have := h I hI
      have : HasFlatDimensionLE (ModuleCat.of Aᵐᵒᵖ (Shrink.{v} (A ⧸ I))) k :=
        hasFlatDimensionLT_of_ge _ (n + 1) (k + 1) hi
      exact (hasFlatDimensionLE_iff_forall_isZero_balancedTor_obj ℤ _ k).1 this M⟩
  tfae_finish

/-- The weak global dimension is bounded by the (left) global dimension. -/
theorem weakGlobalDimension_le_globalDimension :
    weakGlobalDimension.{v} A ≤ globalDimension.{v} A :=
  (weakGlobalDimension_le_iff A _).2 fun M ↦ (flatDimension_le_projectiveDimension M).trans
    (Abelian.projectiveDimension_le_globalDimension M)

/-- The weak global dimension is bounded by the right global dimension. -/
theorem weakGlobalDimension_le_globalDimension_mulOpposite :
    weakGlobalDimension.{v} A ≤ globalDimension.{v} Aᵐᵒᵖ :=
  weakGlobalDimension_mulOpposite A ▸ weakGlobalDimension_le_globalDimension Aᵐᵒᵖ

/-- The weak global dimension of a semisimple ring is at most `0`. -/
theorem weakGlobalDimension_le_zero_of_isSemisimpleRing [IsSemisimpleRing A] :
    weakGlobalDimension.{v} A ≤ 0 :=
  (weakGlobalDimension_le_iff A _).2 fun M ↦
    have := Module.projective_of_isSemisimpleRing A M
    (flatDimension_le_projectiveDimension M).trans (Projective.projectiveDimension_le_zero M)

/-- A nonzero semisimple ring, for instance a field or a division ring, has weak global dimension
zero. -/
theorem weakGlobalDimension_eq_zero_of_isSemisimpleRing [IsSemisimpleRing A] [Nontrivial A] :
    weakGlobalDimension.{v} A = 0 := by
  refine le_antisymm (weakGlobalDimension_le_zero_of_isSemisimpleRing A) ?_
  have hA : ¬ IsZero (ModuleCat.of A (Shrink.{v} A)) := by
    rw [ModuleCat.isZero_iff_subsingleton, ← (equivShrink.{v} A).subsingleton_congr]
    exact not_subsingleton A
  have h₀ := (flatDimension_ge_iff (ModuleCat.of A (Shrink.{v} A)) 0).2
    (by rwa [hasFlatDimensionLT_zero_iff_isZero])
  rw [Nat.cast_zero] at h₀
  exact h₀.trans (flatDimension_le_weakGlobalDimension _)

end

/-- For modules in the universe of the ring, the weak global dimension of `A` is the weak global
dimension of the one-object category `SingleObj Aᵐᵒᵖ`. -/
theorem weakGlobalDimension_eq_singleObj (A : Type u) [Ring A] :
    weakGlobalDimension.{u} A = ModCat.weakGlobalDimension (SingleObj Aᵐᵒᵖ) := by
  rw [weakGlobalDimension_eq_smallModel,
    (equivSmallModel.{u} (SingleObj Aᵐᵒᵖ)).weakGlobalDimension_eq]

end TauCeti
