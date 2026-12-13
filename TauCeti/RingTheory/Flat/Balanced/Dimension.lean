/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Shrink
public import TauCeti.Algebra.Homology.BalancedTor.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Dimension
public import TauCeti.RingTheory.Flat.Balanced.Basic

import Mathlib.Algebra.Category.ModuleCat.Projective
import TauCeti.Algebra.Category.ModuleCat.FinitePresentation.Presentable
import TauCeti.Algebra.Category.ModuleCat.Noetherian
import TauCeti.Algebra.Homology.Ext.Equivalence
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Tor
import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.DimensionShift
import TauCeti.CategoryTheory.Subobject.Equivalence
import TauCeti.RingTheory.Flat.Balanced.SingleObj
import TauCeti.RingTheory.Flat.Balanced.Tor

/-!
# Flat dimension of modules over a ring

Let `A` be a ring and `M` a left `A`-module in a universe `v` in which `A` is small. The module
`M` has flat dimension `< n` (`TauCeti.HasFlatDimensionLT M n`) if `Tor_i^A(A ⧸ I, M)` vanishes
for every `i ≥ n` and every finitely generated right ideal `I`, the quotient `A ⧸ I` being shrunk
to the universe `v`. Its flat dimension `TauCeti.flatDimension M : WithBot ℕ∞` is the infimum of
the `d` such that `M` has flat dimension `< i` for all `i > d`, following Mathlib's
`CategoryTheory.projectiveDimension`. The flat dimension is `⊥` exactly on zero modules
(`TauCeti.flatDimension_eq_bot_iff`) and `≤ 0` exactly on flat modules
(`TauCeti.flatDimension_le_zero_iff`).

Left and right `A`-modules in `v` are modules over the small model in `v` of the one-object
category `SingleObj Aᵐᵒᵖ` (`TauCeti.moduleCatEquivModCatSmallModel` and
`TauCeti.moduleCatMulOppositeEquivModCatSmallModelOp`), and `Tor` over `A` vanishes exactly when
`Tor` over the small model does (`TauCeti.isZero_balancedTor_obj_obj_iff_smallModel`). Under these
equivalences both notions agree with the flat dimension of modules over a preadditive category
(`TauCeti.hasFlatDimensionLT_iff_smallModel` and `TauCeti.flatDimension_eq_smallModel`), and the
rest is deduced from that theory:

* `TauCeti.hasFlatDimensionLE_tfae`: for `n : ℕ`, `M` has flat dimension `≤ n` iff
  `Tor_i^A(N, M) = 0` for every right module `N` and every `i > n`, iff `Tor_{n+1}^A(N, M) = 0` for
  every right module `N`, iff `M` has a flat resolution of length `≤ n`, iff the `n`-th syzygy of
  every, equivalently some, projective resolution of `M` is flat;
* `TauCeti.flatDimension_le_projectiveDimension`: the flat dimension is at most the projective
  dimension;
* `TauCeti.flatDimension_eq_projectiveDimension_of_projectiveResolution`: **the `FP_∞` lemma**,
  a module with a projective resolution by finitely generated modules has equal flat and
  projective dimensions; this needs no Noetherian hypothesis. In particular, over a left
  Noetherian ring a finitely generated module has equal flat and projective dimensions
  (`TauCeti.flatDimension_eq_projectiveDimension_of_finite`);
* `TauCeti.hasFlatDimensionLE_iff_forall_isZero_balancedTor_obj`: a right module `N` has flat
  dimension `≤ n` iff `Tor_{n+1}^A(N, M) = 0` for every left module `M`, since the flat dimension
  of `N` is that of the corresponding covariant module over the small model
  (`TauCeti.flatDimension_mulOpposite_eq_smallModelOp`).

The vanishing of `BalancedTor R A` does not depend on the ground ring `R`, so the `Tor`
characterizations hold for every commutative ring `R` over which `A` is an algebra. The
character-module formula `fd(M) = id(M⁺)` is in `TauCeti.RingTheory.Flat.Balanced.Dual`.

## References

* T. Y. Lam, *Lectures on modules and rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  §5D: Definition (5.55), p. 183, for the flat dimension, and Theorem (5.59), p. 184, for
  `fd(M) = pd(M)` for a finitely generated right module `M` over a right Noetherian ring, proved
  through a resolution by finitely generated projectives.
* H. Cartan and S. Eilenberg, *Homological algebra*, Princeton University Press, 1956, Chapter VI,
  Exercise 3, p. 122, for the weak (flat) dimension of a module through `Tor`, its bound by the
  projective dimension, and its equality with the projective dimension for a finitely generated
  module over a left Noetherian ring (Exercise 3 (b), from Proposition 5.3 and the Remark following
  it, pp. 120–121, which only use a projective resolution by finitely generated modules).
-/

public section

noncomputable section

open CategoryTheory Limits ZeroObject

open scoped SmallModel

universe t v u

namespace TauCeti

variable {A : Type u} [Ring A] [Small.{v} A]

/-- A left module `M` has flat dimension `< n` if `Tor_i^A(A ⧸ I, M)` vanishes for every `i ≥ n`
and every finitely generated right ideal `I`. -/
class HasFlatDimensionLT (M : ModuleCat.{v} A) (n : ℕ) : Prop where
  isZero_balancedTor_quotient ⦃i : ℕ⦄ (hi : n ≤ i) ⦃I : Submodule Aᵐᵒᵖ A⦄ (hI : I.FG) :
    IsZero (((BalancedTor ℤ A i).obj (ModuleCat.of Aᵐᵒᵖ (Shrink.{v} (A ⧸ I)))).obj M)

/-- A left module `M` has flat dimension `≤ n` if it has flat dimension `< n + 1`. -/
abbrev HasFlatDimensionLE (M : ModuleCat.{v} A) (n : ℕ) : Prop :=
  HasFlatDimensionLT M (n + 1)

/-- Having flat dimension `< n` is preserved when `n` increases. -/
theorem hasFlatDimensionLT_of_ge (M : ModuleCat.{v} A) (n m : ℕ) (h : n ≤ m)
    [HasFlatDimensionLT M n] : HasFlatDimensionLT M m where
  isZero_balancedTor_quotient _ hi _ hI :=
    HasFlatDimensionLT.isZero_balancedTor_quotient (h.trans hi) hI

instance (M : ModuleCat.{v} A) (n k : ℕ) [HasFlatDimensionLT M n] :
    HasFlatDimensionLT M (n + k) :=
  hasFlatDimensionLT_of_ge M n _ (Nat.le_add_right n k)

instance (M : ModuleCat.{v} A) (n k : ℕ) [HasFlatDimensionLT M n] :
    HasFlatDimensionLT M (k + n) :=
  hasFlatDimensionLT_of_ge M n _ (Nat.le_add_left n k)

instance (M : ModuleCat.{v} A) (n : ℕ) [HasFlatDimensionLT M n] : HasFlatDimensionLT M n.succ :=
  hasFlatDimensionLT_of_ge M n _ (Nat.le_succ n)

/-- Having flat dimension `< n` is invariant under isomorphism. -/
theorem hasFlatDimensionLT_of_iso {M M' : ModuleCat.{v} A} (e : M ≅ M') (n : ℕ)
    [HasFlatDimensionLT M n] : HasFlatDimensionLT M' n where
  isZero_balancedTor_quotient _ hi _ hI :=
    (HasFlatDimensionLT.isZero_balancedTor_quotient hi hI).of_iso
      (((BalancedTor ℤ A _).obj _).mapIso e).symm

/-- A left module has flat dimension `< n` exactly when the corresponding module over the small
model of `SingleObj Aᵐᵒᵖ` does. -/
theorem hasFlatDimensionLT_iff_smallModel (M : ModuleCat.{v} A) (n : ℕ) :
    HasFlatDimensionLT M n ↔
      ((moduleCatEquivModCatSmallModel A).functor.obj M).HasFlatDimensionLT n := by
  let E := moduleCatEquivModCatSmallModel.{v} A
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun i hi I _ ↦
    (isZero_balancedTor_obj_obj_iff_smallModel ℤ A i _ M).mpr
      (ModCat.HasFlatDimensionLT.isZero_tor hi _)⟩⟩
  cases n with
  | zero =>
    -- `Tor₀^A(A ⧸ 0, M) ≅ M` vanishes.
    have hM := (isZero_balancedTor_zero_obj_iff ℤ A ((Shrink.linearEquiv.{v} Aᵐᵒᵖ _).trans
      (Submodule.quotEquivOfEqBot ⊥ rfl)) M).mp
        (h.isZero_balancedTor_quotient le_rfl Submodule.fg_bot)
    exact (ModCat.hasFlatDimensionLT_zero_iff_isZero _).mpr (E.functor.map_isZero hM)
  | succ n =>
    refine (ModCat.hasFlatDimensionLE_iff_forall_isZero_tor _ n).mpr fun G ↦ ?_
    let P := CategoryTheory.projectiveResolution (E.functor.obj M)
    let K := P.complex.opcycles n
    -- The `n`-th syzygy of `P` passes the cyclic `Tor₁` test over `A`, hence is flat.
    have : ((E.inverse ⋙ E.functor).obj K).Flat := by
      refine (balancedFlat_iff_flat_smallModel _).mp
        (Module.balancedFlat_of_isZero_balancedTor_one_shrink_quotient ℤ fun I hI ↦ ?_)
      refine (isZero_balancedTor_obj_obj_iff_smallModel ℤ A 1 _ _).mpr
        (((P.isZero_tor_succ_iff_isZero_tor_one_opcycles _ n).mp ?_).of_iso
          (((ModCat.tor 1).obj _).mapIso (E.counitIso.app K)))
      exact (isZero_balancedTor_obj_obj_iff_smallModel ℤ A (n + 1) _ M).mp
        (h.isZero_balancedTor_quotient le_rfl hI)
    have : K.Flat := ModCat.Flat.of_iso (E.counitIso.app K)
    exact (P.isZero_tor_succ_iff_isZero_tor_one_opcycles G n).mpr (ModCat.Flat.isZero_tor_one G)

/-- A module has flat dimension `< 0` exactly when it is zero. -/
@[simp]
theorem hasFlatDimensionLT_zero_iff_isZero (M : ModuleCat.{v} A) :
    HasFlatDimensionLT M 0 ↔ IsZero M := by
  rw [hasFlatDimensionLT_iff_smallModel, ModCat.hasFlatDimensionLT_zero_iff_isZero]
  exact ⟨IsZero.of_full_of_faithful_of_isZero _ M,
    (moduleCatEquivModCatSmallModel A).functor.map_isZero⟩

/-- A zero module has flat dimension `< 0`. -/
theorem hasFlatDimensionLT_zero_of_isZero {M : ModuleCat.{v} A} (hM : IsZero M) :
    HasFlatDimensionLT M 0 :=
  (hasFlatDimensionLT_zero_iff_isZero M).mpr hM

instance : HasFlatDimensionLT (0 : ModuleCat.{v} A) 0 :=
  hasFlatDimensionLT_zero_of_isZero (isZero_zero _)

variable (R : Type t) [CommRing R] [Algebra R A]

/-- `Tor_i^A(-, M)` vanishes on every right module exactly when `Tor_i(-, M)` vanishes on every
right module over the small model of `SingleObj Aᵐᵒᵖ`. -/
private theorem forall_isZero_balancedTor_iff (i : ℕ) (M : ModuleCat.{v} A) :
    (∀ N : ModuleCat.{v} Aᵐᵒᵖ, IsZero (((BalancedTor R A i).obj N).obj M)) ↔
      ∀ G, IsZero (((ModCat.tor i).obj G).obj ((moduleCatEquivModCatSmallModel A).functor.obj M)) :=
  let E := moduleCatMulOppositeEquivModCatSmallModelOp.{v} A
  ⟨fun h G ↦ ((isZero_balancedTor_obj_obj_iff_smallModel R A i _ M).mp (h (E.inverse.obj G))).of_iso
    (((ModCat.tor i).mapIso (E.counitIso.app G)).app _).symm,
    fun h N ↦ (isZero_balancedTor_obj_obj_iff_smallModel R A i N M).mpr (h _)⟩

/-- A left module `M` has flat dimension `< n` exactly when `Tor_i^A(N, M)` vanishes for every
right module `N` and every `i ≥ n`. -/
theorem hasFlatDimensionLT_iff (M : ModuleCat.{v} A) (n : ℕ) :
    HasFlatDimensionLT M n ↔
      ∀ i, n ≤ i → ∀ N : ModuleCat.{v} Aᵐᵒᵖ, IsZero (((BalancedTor R A i).obj N).obj M) := by
  rw [hasFlatDimensionLT_iff_smallModel, ModCat.hasFlatDimensionLT_iff]
  exact forall₂_congr fun i _ ↦ (forall_isZero_balancedTor_iff R i M).symm

/-- If `M` has flat dimension `< n`, then `Tor_i^A(N, M)` vanishes for every right module `N` and
every `i ≥ n`. -/
theorem HasFlatDimensionLT.isZero_balancedTor {M : ModuleCat.{v} A} {n : ℕ}
    [HasFlatDimensionLT M n] {i : ℕ} (hi : n ≤ i) (N : ModuleCat.{v} Aᵐᵒᵖ) :
    IsZero (((BalancedTor R A i).obj N).obj M) :=
  (hasFlatDimensionLT_iff R M n).mp ‹_› i hi N

/-- A left module `M` has flat dimension `≤ n` exactly when `Tor_{n+1}^A(N, M)` vanishes for every
right module `N`. -/
theorem hasFlatDimensionLE_iff (M : ModuleCat.{v} A) (n : ℕ) :
    HasFlatDimensionLE M n ↔
      ∀ N : ModuleCat.{v} Aᵐᵒᵖ, IsZero (((BalancedTor R A (n + 1)).obj N).obj M) :=
  (hasFlatDimensionLT_iff_smallModel M (n + 1)).trans
    ((ModCat.hasFlatDimensionLE_iff_forall_isZero_tor _ n).trans
      (forall_isZero_balancedTor_iff R (n + 1) M).symm)

/-- The flat dimension of a left `A`-module `M`, the infimum of the `d : WithBot ℕ∞` such that `M`
has flat dimension `< i` for every natural number `i > d`. -/
def flatDimension (M : ModuleCat.{v} A) : WithBot ℕ∞ :=
  sInf {d : WithBot ℕ∞ | ∀ i : ℕ, d < i → HasFlatDimensionLT M i}

/-- The flat dimension of `M` unfolded: the infimum of the `d` such that `M` has flat dimension
`< i` for every natural number `i > d`. -/
theorem flatDimension_def (M : ModuleCat.{v} A) :
    flatDimension M = sInf {d : WithBot ℕ∞ | ∀ i : ℕ, d < i → HasFlatDimensionLT M i} :=
  (rfl)

/-- The flat dimension of a left module equals that of the corresponding module over the small
model of `SingleObj Aᵐᵒᵖ`. -/
theorem flatDimension_eq_smallModel (M : ModuleCat.{v} A) :
    flatDimension M = ((moduleCatEquivModCatSmallModel A).functor.obj M).flatDimension := by
  simp only [flatDimension_def, ModCat.flatDimension_def, hasFlatDimensionLT_iff_smallModel]

/-- The flat dimension of `M` is `< n` exactly when `M` has flat dimension `< n`. -/
theorem flatDimension_lt_iff {M : ModuleCat.{v} A} {n : ℕ} :
    flatDimension M < n ↔ HasFlatDimensionLT M n := by
  rw [flatDimension_eq_smallModel, ModCat.flatDimension_lt_iff, hasFlatDimensionLT_iff_smallModel]

/-- The flat dimension of `M` is `≤ n` exactly when `M` has flat dimension `≤ n`. -/
theorem flatDimension_le_iff (M : ModuleCat.{v} A) (n : ℕ) :
    flatDimension M ≤ n ↔ HasFlatDimensionLE M n := by
  rw [flatDimension_eq_smallModel, ModCat.flatDimension_le_iff]
  exact (hasFlatDimensionLT_iff_smallModel M (n + 1)).symm

/-- The flat dimension of `M` is `≥ n` exactly when `M` does not have flat dimension `< n`. -/
theorem flatDimension_ge_iff (M : ModuleCat.{v} A) (n : ℕ) :
    n ≤ flatDimension M ↔ ¬ HasFlatDimensionLT M n := by
  rw [flatDimension_eq_smallModel, ModCat.flatDimension_ge_iff, hasFlatDimensionLT_iff_smallModel]

/-- The flat dimension of a module is finite exactly when the module has flat dimension `≤ n` for
some natural number `n`. -/
theorem flatDimension_ne_top_iff (M : ModuleCat.{v} A) :
    flatDimension M ≠ ⊤ ↔ ∃ n, HasFlatDimensionLE M n := by
  rw [flatDimension_eq_smallModel, ModCat.flatDimension_ne_top_iff]
  exact exists_congr fun n ↦ (hasFlatDimensionLT_iff_smallModel M (n + 1)).symm

/-- Isomorphic modules have the same flat dimension. -/
theorem flatDimension_eq_of_iso {M M' : ModuleCat.{v} A} (e : M ≅ M') :
    flatDimension M = flatDimension M' := by
  rw [flatDimension_eq_smallModel, flatDimension_eq_smallModel,
    ModCat.flatDimension_eq_of_iso ((moduleCatEquivModCatSmallModel A).functor.mapIso e)]

/-- The flat dimension of a module is `⊥` exactly when the module is zero. -/
@[simp]
theorem flatDimension_eq_bot_iff (M : ModuleCat.{v} A) : flatDimension M = ⊥ ↔ IsZero M := by
  rw [flatDimension_eq_smallModel, ModCat.flatDimension_eq_bot_iff]
  exact ⟨IsZero.of_full_of_faithful_of_isZero _ M,
    (moduleCatEquivModCatSmallModel A).functor.map_isZero⟩

/-- A module has flat dimension `≤ 0` exactly when it is flat. -/
@[simp]
theorem hasFlatDimensionLE_zero_iff (M : ModuleCat.{v} A) :
    HasFlatDimensionLE M 0 ↔ Module.BalancedFlat A M :=
  ((hasFlatDimensionLT_iff_smallModel M 1).trans
    (ModCat.flat_iff_hasFlatDimensionLE_zero _).symm).trans
      (balancedFlat_iff_flat_smallModel M).symm

/-- A flat module has flat dimension `≤ 0`. -/
instance (M : ModuleCat.{v} A) [Module.BalancedFlat A M] : HasFlatDimensionLT M 1 :=
  (hasFlatDimensionLE_zero_iff M).mpr ‹_›

/-- A module of flat dimension `≤ 0` is flat. -/
instance (priority := low) (M : ModuleCat.{v} A) [HasFlatDimensionLT M 1] :
    Module.BalancedFlat A M :=
  (hasFlatDimensionLE_zero_iff M).mp ‹_›

/-- A module has flat dimension `≤ 0` exactly when it is flat. -/
@[simp]
theorem flatDimension_le_zero_iff (M : ModuleCat.{v} A) :
    flatDimension M ≤ 0 ↔ Module.BalancedFlat A M := by
  rw [← hasFlatDimensionLE_zero_iff, ← flatDimension_le_iff, Nat.cast_zero]

/-- A module has flat dimension zero exactly when it is flat and nonzero. -/
@[simp]
theorem flatDimension_eq_zero_iff (M : ModuleCat.{v} A) :
    flatDimension M = 0 ↔ Module.BalancedFlat A M ∧ ¬ IsZero M := by
  rw [flatDimension_eq_smallModel, ModCat.flatDimension_eq_zero_iff,
    ← balancedFlat_iff_flat_smallModel]
  exact and_congr_right' ⟨mt (moduleCatEquivModCatSmallModel A).functor.map_isZero,
    mt (IsZero.of_full_of_faithful_of_isZero _ M)⟩

/-- A module of projective dimension `< n` has flat dimension `< n`. -/
theorem hasFlatDimensionLT_of_hasProjectiveDimensionLT (M : ModuleCat.{v} A) (n : ℕ)
    [HasProjectiveDimensionLT M n] : HasFlatDimensionLT M n := by
  have := ((moduleCatEquivModCatSmallModel A).hasProjectiveDimensionLT_functor_obj_iff M n).mpr ‹_›
  exact (hasFlatDimensionLT_iff_smallModel M n).mpr
    (ModCat.hasFlatDimensionLT_of_hasProjectiveDimensionLT _ n)

/-- The flat dimension of a module is at most its projective dimension. -/
theorem flatDimension_le_projectiveDimension (M : ModuleCat.{v} A) :
    flatDimension M ≤ projectiveDimension M := by
  rw [flatDimension_eq_smallModel]
  exact (ModCat.flatDimension_le_projectiveDimension _).trans_eq
    ((moduleCatEquivModCatSmallModel A).projectiveDimension_functor_obj M)

/-- `Tor`, flat resolution and syzygy characterizations of flat dimension `≤ n`:
1. `M` has flat dimension `≤ n`;
2. `Tor_i^A(N, M) = 0` for every right module `N` and every `i > n`;
3. `Tor_{n+1}^A(N, M) = 0` for every right module `N`;
4. `M` has a flat resolution of length `≤ n`;
5. the `n`-th syzygy of every projective resolution of `M` is flat;
6. the `n`-th syzygy of some projective resolution of `M` is flat. -/
theorem hasFlatDimensionLE_tfae (M : ModuleCat.{v} A) (n : ℕ) :
    List.TFAE
      [HasFlatDimensionLE M n,
        ∀ (N : ModuleCat.{v} Aᵐᵒᵖ) (i : ℕ), n < i → IsZero (((BalancedTor R A i).obj N).obj M),
        ∀ N : ModuleCat.{v} Aᵐᵒᵖ, IsZero (((BalancedTor R A (n + 1)).obj N).obj M),
        ∃ (K : ChainComplex (ModuleCat.{v} A) ℕ) (π : K ⟶ (ChainComplex.single₀ _).obj M),
          QuasiIso π ∧ (∀ i, Module.BalancedFlat A (K.X i)) ∧ ∀ i, n < i → IsZero (K.X i),
        ∀ P : ProjectiveResolution M, Module.BalancedFlat A (P.complex.opcycles n),
        ∃ P : ProjectiveResolution M, Module.BalancedFlat A (P.complex.opcycles n)] := by
  let E := moduleCatEquivModCatSmallModel.{v} A
  have h := ModCat.hasFlatDimensionLE_tfae (E.functor.obj M) n
  have hM := hasFlatDimensionLT_iff_smallModel M (n + 1)
  have h₁₄ := h.out 1 4
  have h₁₅ := h.out 1 5
  have h₆₁ := h.out 6 1
  tfae_have 1 ↔ 2 := (hasFlatDimensionLT_iff R M (n + 1)).trans
    ⟨fun h N i hi ↦ h i hi N, fun h i hi N ↦ h N i hi⟩
  tfae_have 1 ↔ 3 := hasFlatDimensionLE_iff R M n
  tfae_have 1 → 5 := fun hn P ↦ (balancedFlat_opcycles_iff_smallModel P.complex n).mpr
    (h₁₅.mp (hM.mp hn) (E.functor.mapProjectiveResolution P))
  tfae_have 5 → 6 := fun h ↦ ⟨_, h (CategoryTheory.projectiveResolution M)⟩
  tfae_have 6 → 1 := fun ⟨P, hP⟩ ↦ hM.mpr (h₆₁.mp
    ⟨E.functor.mapProjectiveResolution P, (balancedFlat_opcycles_iff_smallModel P.complex n).mp hP⟩)
  tfae_have 4 → 1 := fun ⟨K, π, _, hflat, hzero⟩ ↦ by
    -- Transport the flat resolution along `moduleCatEquivModCatSmallModel`.
    refine hM.mpr (h₁₄.mpr ⟨(E.functor.mapHomologicalComplex _).obj K,
      (E.functor.mapHomologicalComplex _).map π ≫
        (HomologicalComplex.singleMapHomologicalComplex E.functor _ 0).hom.app M,
      inferInstance, fun i ↦ ?_, fun i hi ↦ E.functor.map_isZero (hzero i hi)⟩)
    exact (balancedFlat_iff_flat_smallModel _).mp (hflat i)
  tfae_have 1 → 4 := fun hn ↦ by
    obtain ⟨K, π, _, hflat, hzero⟩ := h₁₄.mp (hM.mp hn)
    -- Transport the flat resolution back along the inverse of `moduleCatEquivModCatSmallModel`.
    refine ⟨(E.inverse.mapHomologicalComplex _).obj K,
      (E.inverse.mapHomologicalComplex _).map π ≫
        (HomologicalComplex.singleMapHomologicalComplex E.inverse _ 0).hom.app _ ≫
          (ChainComplex.single₀ _).map (E.unitIso.inv.app M),
      inferInstance, fun i ↦ ?_, fun i hi ↦ E.inverse.map_isZero (hzero i hi)⟩
    have := hflat i
    -- The counit goes from `(E.inverse ⋙ E.functor).obj (K.X i)` to `(𝟭 _).obj (K.X i)`, which is
    -- `K.X i` by `Functor.id_obj`; naming the source `K.X i` lets its flatness be found.
    exact (balancedFlat_iff_flat_smallModel _).mpr
      (ModCat.Flat.of_iso (F := K.X i) (E.counitIso.app _).symm)
  tfae_finish

/-- The terms of a projective resolution by finitely generated left modules correspond to finitely
generated projective modules over the small model of `SingleObj Aᵐᵒᵖ`. -/
private theorem proj_mapProjectiveResolution_complex_X {M : ModuleCat.{v} A}
    (P : ProjectiveResolution M) (hP : ∀ i, Module.Finite A (P.complex.X i)) (i : ℕ) :
    ModCat.proj _
      (((moduleCatEquivModCatSmallModel A).functor.mapProjectiveResolution P).complex.X i) :=
  (ModuleCat.proj_moduleCatEquivModCatSmallModel_functor_obj_iff _).2
    ⟨(P.complex.X i).projective_of_module_projective, hP i⟩

/-- **The `FP_∞` lemma**, degreewise: if every term of a projective resolution `P` of `M` is a
finitely generated module, then `M` has flat dimension `< n` exactly when it has projective
dimension `< n`. -/
theorem hasFlatDimensionLT_iff_hasProjectiveDimensionLT_of_projectiveResolution
    {M : ModuleCat.{v} A} (P : ProjectiveResolution M) (hP : ∀ i, Module.Finite A (P.complex.X i))
    (n : ℕ) : HasFlatDimensionLT M n ↔ HasProjectiveDimensionLT M n := by
  let E := moduleCatEquivModCatSmallModel.{v} A
  rw [hasFlatDimensionLT_iff_smallModel, ← E.hasProjectiveDimensionLT_functor_obj_iff M n]
  exact ModCat.hasFlatDimensionLT_iff_hasProjectiveDimensionLT_of_projectiveResolution
    (E.functor.mapProjectiveResolution P) (proj_mapProjectiveResolution_complex_X P hP) n

/-- **The `FP_∞` lemma**: a module admitting a projective resolution by finitely generated modules
has equal flat and projective dimensions. -/
theorem flatDimension_eq_projectiveDimension_of_projectiveResolution (M : ModuleCat.{v} A)
    (P : ProjectiveResolution M) (hP : ∀ i, Module.Finite A (P.complex.X i)) :
    flatDimension M = projectiveDimension M := by
  let E := moduleCatEquivModCatSmallModel.{v} A
  rw [flatDimension_eq_smallModel, ← E.projectiveDimension_functor_obj M]
  exact ModCat.flatDimension_eq_projectiveDimension_of_projectiveResolution _
    (E.functor.mapProjectiveResolution P) (proj_mapProjectiveResolution_complex_X P hP)

/-- Over a left Noetherian ring, a finitely generated left module has equal flat and projective
dimensions. -/
theorem flatDimension_eq_projectiveDimension_of_finite [IsNoetherianRing A] (M : ModuleCat.{v} A)
    [Module.Finite A M] : flatDimension M = projectiveDimension M := by
  let E := moduleCatEquivModCatSmallModel.{v} A
  rw [flatDimension_eq_smallModel, ← E.projectiveDimension_functor_obj M]
  have : IsNoetherianObject (E.functor.obj M) :=
    (E.isNoetherianObject_functor_obj_iff M).2
      ((ModuleCat.isNoetherianObject_iff M).2 inferInstance)
  exact ModCat.flatDimension_eq_projectiveDimension_of_isFinitelyGeneratedFunctor _
    (ModCat.isFinitelyGeneratedFunctor_of_isNoetherianObject _)

/-- The flat dimension of a right module equals that of the corresponding right module over the
small model of `SingleObj Aᵐᵒᵖ`. -/
theorem flatDimension_mulOpposite_eq_smallModelOp (N : ModuleCat.{v} Aᵐᵒᵖ) :
    flatDimension N =
      ((moduleCatMulOppositeEquivModCatSmallModelOp A).functor.obj N).flatDimension := by
  let E₁ := moduleCatEquivModCatSmallModel.{v} Aᵐᵒᵖ
  let E₂ := moduleCatMulOppositeEquivModCatSmallModelOp.{v} A
  -- Pass from the left `Aᵐᵒᵖ`-module model to the right `A`-module model, preserving flatness.
  let E := E₁.symm.trans E₂
  have hE (F : ModCat.{v} (SmallModel.{v} (SingleObj Aᵐᵒᵖᵐᵒᵖ))) :
      (E.functor.obj F).Flat ↔ F.Flat :=
    (balancedFlat_mulOpposite_iff_flat_smallModelOp _).symm.trans
      ((balancedFlat_iff_flat_smallModel _).trans (ModCat.flat_iff_of_iso (E₁.counitIso.app F)))
  rw [flatDimension_eq_smallModel, ← E.flatDimension_functor_obj hE]
  exact ModCat.flatDimension_eq_of_iso (E₂.functor.mapIso (E₁.unitIso.app N).symm)

/-- A right module `N` has flat dimension `≤ n` exactly when `Tor_{n+1}^A(N, M)` vanishes for
every left module `M`. -/
theorem hasFlatDimensionLE_iff_forall_isZero_balancedTor_obj (N : ModuleCat.{v} Aᵐᵒᵖ) (n : ℕ) :
    HasFlatDimensionLE N n ↔
      ∀ M : ModuleCat.{v} A, IsZero (((BalancedTor R A (n + 1)).obj N).obj M) := by
  let E := moduleCatEquivModCatSmallModel.{v} A
  rw [← flatDimension_le_iff, flatDimension_mulOpposite_eq_smallModelOp,
    ModCat.flatDimension_le_iff, ModCat.hasFlatDimensionLE_iff_forall_isZero_tor_obj]
  refine ⟨fun h M ↦ (isZero_balancedTor_obj_obj_iff_smallModel R A (n + 1) N M).2 (h _),
    fun h F ↦ ?_⟩
  exact ((isZero_balancedTor_obj_obj_iff_smallModel R A (n + 1) N (E.inverse.obj F)).1
    (h _)).of_iso (((ModCat.tor (n + 1)).obj _).mapIso (E.counitIso.app F)).symm

end TauCeti
