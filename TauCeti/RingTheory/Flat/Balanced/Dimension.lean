/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Injective.Dimension
public import TauCeti.Algebra.Homology.BalancedTor.Basic
public import TauCeti.Algebra.Module.CharacterModule.MulOpposite
public import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Dimension
public import TauCeti.RingTheory.Flat.Balanced.Basic

import Mathlib.Algebra.Category.Grp.Zero
import TauCeti.Algebra.Category.ModuleCat.CharacterModule
import TauCeti.Algebra.Homology.Ext.Equivalence
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Dual
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Tor
import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.DimensionShift
import TauCeti.LinearAlgebra.TensorProduct.Balanced.SingleObj
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Unit
import TauCeti.RingTheory.Flat.Balanced.Lambek
import TauCeti.RingTheory.Flat.Balanced.SingleObj
import TauCeti.RingTheory.Flat.Balanced.Tor

/-!
# Flat dimension of modules over a ring

Let `A` be a ring and `M` a left `A`-module. The module `M` has flat dimension `< n`
(`TauCeti.HasFlatDimensionLT M n`) if `Tor_i^A(A ⧸ I, M)` vanishes for every `i ≥ n` and every
finitely generated right ideal `I`, and its flat dimension `TauCeti.flatDimension M : WithBot ℕ∞`
is the infimum of the `d` such that `M` has flat dimension `< i` for all `i > d`, following
Mathlib's `CategoryTheory.projectiveDimension`. The flat dimension is `⊥` exactly on zero modules
(`TauCeti.flatDimension_eq_bot_iff`) and `≤ 0` exactly on flat modules
(`TauCeti.flatDimension_le_zero_iff`).

Under the equivalence `TauCeti.moduleCatEquivModCat` between left `A`-modules and modules over the
one-object category `SingleObj Aᵐᵒᵖ`, both notions agree with the flat dimension of modules over a
preadditive category (`TauCeti.hasFlatDimensionLT_iff_singleObj` and
`TauCeti.flatDimension_eq_singleObj`), and the rest is deduced from that theory:

* `TauCeti.hasFlatDimensionLE_tfae`: for `n : ℕ`, `M` has flat dimension `≤ n` iff
  `Tor_i^A(N, M) = 0` for every right module `N` and every `i > n`, iff `Tor_{n+1}^A(N, M) = 0` for
  every right module `N`, iff `M` has a flat resolution of length `≤ n`, iff the `n`-th syzygy of
  every, equivalently some, projective resolution of `M` is flat;
* `TauCeti.flatDimension_le_projectiveDimension`: the flat dimension is at most the projective
  dimension;
* `TauCeti.flatDimension_eq_injectiveDimension_characterModule`: the flat dimension of `M` is the
  injective dimension of its character module `M⁺ = Hom_ℤ(M, ℚ ⧸ ℤ)` as a right `A`-module.

The vanishing of `BalancedTor R A` does not depend on the ground ring `R`, so the `Tor`
characterizations hold for every commutative ring `R` over which `A` is an algebra.

Modules live in the universe of `A`, as in `TauCeti.Module.balancedFlat_tfae`: this is the
universe in which modules over `SingleObj Aᵐᵒᵖ` have a flat dimension.

## References

* T. Y. Lam, *Lectures on modules and rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  §5D: Definition (5.55), p. 183, for the flat dimension, and (5.57), p. 184, for
  `fd(M) = id(M⁺)`.
* H. Cartan and S. Eilenberg, *Homological algebra*, Princeton University Press, 1956, Chapter VI,
  Exercise 3, p. 122, for the weak (flat) dimension of a module through `Tor` and its bound by the
  projective dimension.
-/

public section

noncomputable section

open CategoryTheory Limits CharacterModule

universe t u

namespace TauCeti

variable {A : Type u} [Ring A]

/-- A left module `M` over `A` has flat dimension `< n` if `Tor_i^A(A ⧸ I, M)` vanishes for every
`i ≥ n` and every finitely generated right ideal `I`. -/
class HasFlatDimensionLT (M : ModuleCat.{u} A) (n : ℕ) : Prop where
  isZero_balancedTor_quotient ⦃i : ℕ⦄ (hi : n ≤ i) ⦃I : Submodule Aᵐᵒᵖ A⦄ (hI : I.FG) :
    IsZero (((BalancedTor ℤ A i).obj (ModuleCat.of Aᵐᵒᵖ (A ⧸ I))).obj M)

/-- A left module `M` has flat dimension `≤ n` if it has flat dimension `< n + 1`. -/
abbrev HasFlatDimensionLE (M : ModuleCat.{u} A) (n : ℕ) : Prop :=
  HasFlatDimensionLT M (n + 1)

/-- A left module `M` is zero as soon as `Tor₀^A(A ⧸ 0, M) ≅ A ⊗_A M` vanishes. -/
private theorem isZero_of_isZero_balancedTor_zero_quotient_bot (M : ModuleCat.{u} A)
    (h : IsZero (((BalancedTor ℤ A 0).obj
      (ModuleCat.of Aᵐᵒᵖ (A ⧸ (⊥ : Submodule Aᵐᵒᵖ A)))).obj M)) :
    IsZero M := by
  let N := ModuleCat.of Aᵐᵒᵖ (A ⧸ (⊥ : Submodule Aᵐᵒᵖ A))
  have hT := (((isZero_balancedTor_obj_obj_iff ℤ A 0 N M).mp h).of_iso
    (((asIso (ModCat.fromTorZero (C := SingleObj Aᵐᵒᵖ))).app _).app _).symm).of_iso
      (ModuleCat.tensorObjSingleObjIso N M).symm
  have : Subsingleton (BalancedTensorProduct ℤ A N M) := AddCommGrpCat.subsingleton_of_isZero hT
  -- The regular right module `A ≅ A ⧸ 0` is a unit for the balanced tensor product.
  let e : N ≃ₗ[Aᵐᵒᵖ] A := Submodule.quotEquivOfEqBot ⊥ rfl
  have hm (m : M) : m = 0 := by
    have h₀ : BalancedTensorProduct.tmul ℤ A (e.symm 1) m = 0 := Subsingleton.elim _ _
    simpa using congrArg (fun z ↦ BalancedTensorProduct.lid ℤ A M
      (BalancedTensorProduct.rTensor ℤ M e.toLinearMap z)) h₀
  have : Subsingleton M := ⟨fun m₁ m₂ ↦ (hm m₁).trans (hm m₂).symm⟩
  exact ModuleCat.isZero_of_subsingleton M

/-- A left module has flat dimension `< n` exactly when the corresponding module over the
one-object category `SingleObj Aᵐᵒᵖ` does. -/
theorem hasFlatDimensionLT_iff_singleObj (M : ModuleCat.{u} A) (n : ℕ) :
    HasFlatDimensionLT M n ↔ ((moduleCatEquivModCat A).functor.obj M).HasFlatDimensionLT n := by
  let E := moduleCatEquivModCat.{u} A
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun i hi I _ ↦ (isZero_balancedTor_obj_obj_iff ℤ A i _ M).mpr
    (ModCat.HasFlatDimensionLT.isZero_tor hi _)⟩⟩
  cases n with
  | zero =>
    exact (ModCat.hasFlatDimensionLT_zero_iff_isZero _).mpr (E.functor.map_isZero
      (isZero_of_isZero_balancedTor_zero_quotient_bot M
        (h.isZero_balancedTor_quotient le_rfl Submodule.fg_bot)))
  | succ n =>
    refine (ModCat.hasFlatDimensionLE_iff_forall_isZero_tor _ n).mpr fun G ↦ ?_
    let P := CategoryTheory.projectiveResolution (E.functor.obj M)
    let K := P.complex.opcycles n
    -- The `n`-th syzygy of `P` passes the cyclic `Tor₁` test over `A`, hence is flat.
    have : ((E.inverse ⋙ E.functor).obj K).Flat := by
      refine Module.balancedFlat_iff_flat_singleObj.mp
        (Module.balancedFlat_of_isZero_balancedTor_one_quotient ℤ fun I hI ↦ ?_)
      refine (isZero_balancedTor_obj_obj_iff ℤ A 1 _ _).mpr
        (((P.isZero_tor_succ_iff_isZero_tor_one_opcycles _ n).mp ?_).of_iso
          (((ModCat.tor 1).obj _).mapIso (E.counitIso.app K)))
      exact (isZero_balancedTor_obj_obj_iff ℤ A (n + 1) _ M).mp
        (h.isZero_balancedTor_quotient le_rfl hI)
    have : K.Flat := ModCat.Flat.of_iso (E.counitIso.app K)
    exact (P.isZero_tor_succ_iff_isZero_tor_one_opcycles G n).mpr (ModCat.Flat.isZero_tor_one G)

/-- Having flat dimension `< n` is preserved when `n` increases. -/
theorem hasFlatDimensionLT_of_ge (M : ModuleCat.{u} A) (n m : ℕ) (h : n ≤ m)
    [HasFlatDimensionLT M n] : HasFlatDimensionLT M m where
  isZero_balancedTor_quotient _ hi _ hI :=
    HasFlatDimensionLT.isZero_balancedTor_quotient (h.trans hi) hI

variable (R : Type t) [CommRing R] [Algebra R A]

/-- A left module `M` has flat dimension `< n` exactly when `Tor_i^A(N, M)` vanishes for every
right module `N` and every `i ≥ n`. -/
theorem hasFlatDimensionLT_iff (M : ModuleCat.{u} A) (n : ℕ) :
    HasFlatDimensionLT M n ↔
      ∀ i, n ≤ i → ∀ N : ModuleCat.{u} Aᵐᵒᵖ, IsZero (((BalancedTor R A i).obj N).obj M) := by
  let E := moduleCatMulOppositeEquivModCatOp.{u} A
  rw [hasFlatDimensionLT_iff_singleObj, ModCat.hasFlatDimensionLT_iff]
  refine forall₂_congr fun i _ ↦
    ⟨fun h N ↦ (isZero_balancedTor_obj_obj_iff R A i N M).mpr (h _), fun h G ↦ ?_⟩
  exact ((isZero_balancedTor_obj_obj_iff R A i _ M).mp (h (E.inverse.obj G))).of_iso
    (((ModCat.tor i).mapIso (E.counitIso.app G)).app _).symm

/-- If `M` has flat dimension `< n`, then `Tor_i^A(N, M)` vanishes for every right module `N` and
every `i ≥ n`. -/
theorem HasFlatDimensionLT.isZero_balancedTor {M : ModuleCat.{u} A} {n : ℕ}
    [HasFlatDimensionLT M n] {i : ℕ} (hi : n ≤ i) (N : ModuleCat.{u} Aᵐᵒᵖ) :
    IsZero (((BalancedTor R A i).obj N).obj M) :=
  (hasFlatDimensionLT_iff R M n).mp ‹_› i hi N

/-- A left module `M` has flat dimension `≤ n` exactly when `Tor_{n+1}^A(N, M)` vanishes for every
right module `N`. -/
theorem hasFlatDimensionLE_iff (M : ModuleCat.{u} A) (n : ℕ) :
    HasFlatDimensionLE M n ↔
      ∀ N : ModuleCat.{u} Aᵐᵒᵖ, IsZero (((BalancedTor R A (n + 1)).obj N).obj M) := by
  let E := moduleCatMulOppositeEquivModCatOp.{u} A
  refine (hasFlatDimensionLT_iff_singleObj M (n + 1)).trans
    ((ModCat.hasFlatDimensionLE_iff_forall_isZero_tor _ n).trans
      ⟨fun h N ↦ (isZero_balancedTor_obj_obj_iff R A _ N M).mpr (h _), fun h G ↦ ?_⟩)
  exact ((isZero_balancedTor_obj_obj_iff R A _ _ M).mp (h (E.inverse.obj G))).of_iso
    (((ModCat.tor _).mapIso (E.counitIso.app G)).app _).symm

/-- The flat dimension of a left `A`-module `M`, the infimum of the `d : WithBot ℕ∞` such that `M`
has flat dimension `< i` for every natural number `i > d`. -/
def flatDimension (M : ModuleCat.{u} A) : WithBot ℕ∞ :=
  sInf {d : WithBot ℕ∞ | ∀ i : ℕ, d < i → HasFlatDimensionLT M i}

/-- The flat dimension of a left module equals that of the corresponding module over the
one-object category `SingleObj Aᵐᵒᵖ`. -/
theorem flatDimension_eq_singleObj (M : ModuleCat.{u} A) :
    flatDimension M = ((moduleCatEquivModCat A).functor.obj M).flatDimension := by
  simp only [flatDimension, ModCat.flatDimension_def, hasFlatDimensionLT_iff_singleObj]

/-- The flat dimension of `M` is `< n` exactly when `M` has flat dimension `< n`. -/
theorem flatDimension_lt_iff {M : ModuleCat.{u} A} {n : ℕ} :
    flatDimension M < n ↔ HasFlatDimensionLT M n := by
  rw [flatDimension_eq_singleObj, ModCat.flatDimension_lt_iff, hasFlatDimensionLT_iff_singleObj]

/-- The flat dimension of `M` is `≤ n` exactly when `M` has flat dimension `≤ n`. -/
theorem flatDimension_le_iff (M : ModuleCat.{u} A) (n : ℕ) :
    flatDimension M ≤ n ↔ HasFlatDimensionLE M n := by
  rw [flatDimension_eq_singleObj, ModCat.flatDimension_le_iff]
  exact (hasFlatDimensionLT_iff_singleObj M (n + 1)).symm

/-- The flat dimension of `M` is `≥ n` exactly when `M` does not have flat dimension `< n`. -/
theorem flatDimension_ge_iff (M : ModuleCat.{u} A) (n : ℕ) :
    n ≤ flatDimension M ↔ ¬ HasFlatDimensionLT M n := by
  rw [flatDimension_eq_singleObj, ModCat.flatDimension_ge_iff, hasFlatDimensionLT_iff_singleObj]

/-- Isomorphic modules have the same flat dimension. -/
theorem flatDimension_eq_of_iso {M M' : ModuleCat.{u} A} (e : M ≅ M') :
    flatDimension M = flatDimension M' := by
  rw [flatDimension_eq_singleObj, flatDimension_eq_singleObj,
    ModCat.flatDimension_eq_of_iso ((moduleCatEquivModCat A).functor.mapIso e)]

/-- A module has flat dimension `< 0` exactly when it is zero. -/
theorem hasFlatDimensionLT_zero_iff_isZero (M : ModuleCat.{u} A) :
    HasFlatDimensionLT M 0 ↔ IsZero M := by
  rw [hasFlatDimensionLT_iff_singleObj, ModCat.hasFlatDimensionLT_zero_iff_isZero]
  exact ⟨IsZero.of_full_of_faithful_of_isZero _ M, (moduleCatEquivModCat A).functor.map_isZero⟩

/-- The flat dimension of a module is `⊥` exactly when the module is zero. -/
theorem flatDimension_eq_bot_iff (M : ModuleCat.{u} A) : flatDimension M = ⊥ ↔ IsZero M := by
  rw [flatDimension_eq_singleObj, ModCat.flatDimension_eq_bot_iff]
  exact ⟨IsZero.of_full_of_faithful_of_isZero _ M, (moduleCatEquivModCat A).functor.map_isZero⟩

/-- A module is flat exactly when it has flat dimension `≤ 0`. -/
theorem balancedFlat_iff_hasFlatDimensionLE_zero (M : ModuleCat.{u} A) :
    Module.BalancedFlat A M ↔ HasFlatDimensionLE M 0 :=
  Module.balancedFlat_iff_flat_singleObj.trans
    ((ModCat.flat_iff_hasFlatDimensionLE_zero _).trans (hasFlatDimensionLT_iff_singleObj M 1).symm)

instance (M : ModuleCat.{u} A) [Module.BalancedFlat A M] : HasFlatDimensionLT M 1 :=
  (balancedFlat_iff_hasFlatDimensionLE_zero M).mp ‹_›

/-- A module of flat dimension `≤ 0` is flat. -/
instance (priority := low) (M : ModuleCat.{u} A) [HasFlatDimensionLT M 1] :
    Module.BalancedFlat A M :=
  (balancedFlat_iff_hasFlatDimensionLE_zero M).mpr ‹_›

/-- A module has flat dimension `≤ 0` exactly when it is flat. -/
theorem flatDimension_le_zero_iff (M : ModuleCat.{u} A) :
    flatDimension M ≤ 0 ↔ Module.BalancedFlat A M := by
  rw [balancedFlat_iff_hasFlatDimensionLE_zero, ← flatDimension_le_iff, Nat.cast_zero]

/-- A module has flat dimension zero exactly when it is flat and nonzero. -/
theorem flatDimension_eq_zero_iff (M : ModuleCat.{u} A) :
    flatDimension M = 0 ↔ Module.BalancedFlat A M ∧ ¬ IsZero M := by
  rw [flatDimension_eq_singleObj, ModCat.flatDimension_eq_zero_iff,
    ← Module.balancedFlat_iff_flat_singleObj]
  exact and_congr_right' ⟨mt (moduleCatEquivModCat A).functor.map_isZero,
    mt (IsZero.of_full_of_faithful_of_isZero _ M)⟩

/-- A module of projective dimension `< n` has flat dimension `< n`. -/
theorem hasFlatDimensionLT_of_hasProjectiveDimensionLT (M : ModuleCat.{u} A) (n : ℕ)
    [HasProjectiveDimensionLT M n] : HasFlatDimensionLT M n := by
  have := ((moduleCatEquivModCat A).hasProjectiveDimensionLT_functor_obj_iff M n).mpr ‹_›
  exact (hasFlatDimensionLT_iff_singleObj M n).mpr
    (ModCat.hasFlatDimensionLT_of_hasProjectiveDimensionLT _ n)

/-- The flat dimension of a module is at most its projective dimension. -/
theorem flatDimension_le_projectiveDimension (M : ModuleCat.{u} A) :
    flatDimension M ≤ projectiveDimension M := by
  rw [flatDimension_eq_singleObj]
  exact (ModCat.flatDimension_le_projectiveDimension _).trans_eq
    ((moduleCatEquivModCat A).projectiveDimension_functor_obj M)

/-- The flat dimension of a left module `M` is the injective dimension of its character module
`M⁺ = Hom_ℤ(M, ℚ ⧸ ℤ)` as a right module. -/
theorem flatDimension_eq_injectiveDimension_characterModule (M : ModuleCat.{u} A) :
    flatDimension M = injectiveDimension (ModuleCat.of Aᵐᵒᵖ (CharacterModule M)) := by
  rw [flatDimension_eq_singleObj, ModCat.flatDimension_eq_injectiveDimension_dual ℤ _
    ModuleCat.isCoseparator_uliftAddCircle, injectiveDimension_eq_of_iso
    (ModuleCat.dualSingleObjIso M)]
  exact (moduleCatMulOppositeEquivModCatOp.{u} A).injectiveDimension_functor_obj _

/-- The `n`-th syzygy of a chain complex of left modules is flat exactly when the `n`-th syzygy of
the corresponding complex of modules over `SingleObj Aᵐᵒᵖ` is flat. -/
private theorem balancedFlat_opcycles_iff (K : ChainComplex (ModuleCat.{u} A) ℕ) (n : ℕ) :
    Module.BalancedFlat A (K.opcycles n) ↔
      ((((moduleCatEquivModCat A).functor.mapHomologicalComplex _).obj K).opcycles n).Flat := by
  let e : (((moduleCatEquivModCat.{u} A).functor.mapHomologicalComplex _).obj K).opcycles n ≅
      (moduleCatEquivModCat A).functor.obj (K.opcycles n) :=
    (K.sc n).mapOpcyclesIso (moduleCatEquivModCat A).functor
  exact Module.balancedFlat_iff_flat_singleObj.trans ⟨fun _ ↦ ModCat.Flat.of_iso e.symm,
    fun _ ↦ ModCat.Flat.of_iso e⟩

/-- `Tor`, flat resolution and syzygy characterizations of flat dimension `≤ n`:
1. `M` has flat dimension `≤ n`;
2. `Tor_i^A(N, M) = 0` for every right module `N` and every `i > n`;
3. `Tor_{n+1}^A(N, M) = 0` for every right module `N`;
4. `M` has a flat resolution of length `≤ n`;
5. the `n`-th syzygy of every projective resolution of `M` is flat;
6. the `n`-th syzygy of some projective resolution of `M` is flat. -/
theorem hasFlatDimensionLE_tfae (M : ModuleCat.{u} A) (n : ℕ) :
    List.TFAE
      [HasFlatDimensionLE M n,
        ∀ (N : ModuleCat.{u} Aᵐᵒᵖ) (i : ℕ), n < i → IsZero (((BalancedTor R A i).obj N).obj M),
        ∀ N : ModuleCat.{u} Aᵐᵒᵖ, IsZero (((BalancedTor R A (n + 1)).obj N).obj M),
        ∃ (K : ChainComplex (ModuleCat.{u} A) ℕ) (π : K ⟶ (ChainComplex.single₀ _).obj M),
          QuasiIso π ∧ (∀ i, Module.BalancedFlat A (K.X i)) ∧ ∀ i, n < i → IsZero (K.X i),
        ∀ P : ProjectiveResolution M, Module.BalancedFlat A (P.complex.opcycles n),
        ∃ P : ProjectiveResolution M, Module.BalancedFlat A (P.complex.opcycles n)] := by
  let E := moduleCatEquivModCat.{u} A
  have h := ModCat.hasFlatDimensionLE_tfae (E.functor.obj M) n
  have hM := hasFlatDimensionLT_iff_singleObj M (n + 1)
  have h₁₄ := h.out 1 4
  have h₁₅ := h.out 1 5
  have h₆₁ := h.out 6 1
  tfae_have 1 ↔ 2 := (hasFlatDimensionLT_iff R M (n + 1)).trans
    ⟨fun h N i hi ↦ h i hi N, fun h i hi N ↦ h N i hi⟩
  tfae_have 1 ↔ 3 := hasFlatDimensionLE_iff R M n
  tfae_have 1 → 5 := fun hn P ↦ (balancedFlat_opcycles_iff P.complex n).mpr
    (h₁₅.mp (hM.mp hn) (E.functor.mapProjectiveResolution P))
  tfae_have 5 → 6 := fun h ↦ ⟨_, h (CategoryTheory.projectiveResolution M)⟩
  tfae_have 6 → 1 := fun ⟨P, hP⟩ ↦ hM.mpr (h₆₁.mp
    ⟨E.functor.mapProjectiveResolution P, (balancedFlat_opcycles_iff P.complex n).mp hP⟩)
  tfae_have 4 → 1 := fun ⟨K, π, _, hflat, hzero⟩ ↦ by
    -- Transport the flat resolution along `moduleCatEquivModCat`.
    refine hM.mpr (h₁₄.mpr ⟨(E.functor.mapHomologicalComplex _).obj K,
      (E.functor.mapHomologicalComplex _).map π ≫
        (HomologicalComplex.singleMapHomologicalComplex E.functor _ 0).hom.app M,
      inferInstance, fun i ↦ ?_, fun i hi ↦ E.functor.map_isZero (hzero i hi)⟩)
    exact Module.balancedFlat_iff_flat_singleObj.mp (hflat i)
  tfae_have 1 → 4 := fun hn ↦ by
    obtain ⟨K, π, _, hflat, hzero⟩ := h₁₄.mp (hM.mp hn)
    -- Transport the flat resolution back along the inverse of `moduleCatEquivModCat`.
    refine ⟨(E.inverse.mapHomologicalComplex _).obj K,
      (E.inverse.mapHomologicalComplex _).map π ≫
        (HomologicalComplex.singleMapHomologicalComplex E.inverse _ 0).hom.app _ ≫
          (ChainComplex.single₀ _).map (E.unitIso.inv.app M),
      inferInstance, fun i ↦ ?_, fun i hi ↦ E.inverse.map_isZero (hzero i hi)⟩
    have : ((𝟭 (ModCat.{u} (SingleObj Aᵐᵒᵖ))).obj (K.X i)).Flat := hflat i
    have : ((E.inverse ⋙ E.functor).obj (K.X i)).Flat := ModCat.Flat.of_iso (E.counitIso.app _).symm
    exact Module.balancedFlat_iff_flat_singleObj.mpr this
  tfae_finish

end TauCeti
