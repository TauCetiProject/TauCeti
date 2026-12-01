/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.RingTheory.CyclicCohomology.Normalized.Antisymmetrization
public import TauCeti.RingTheory.CyclicCohomology.Normalized.Chains
import Mathlib.Algebra.Module.ULift
import Mathlib.Data.Fintype.Perm
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Derivation

/-!
# The Hochschild–Kostant–Rosenberg projection

For a commutative algebra the map `a₀ ⊗ ⋯ ⊗ aₙ ↦ a₀ • (da₁ ∧ ⋯ ∧ daₙ)` is defined on
normalized Hochschild chains and vanishes on boundaries. The derivation sends the unit to
zero, so the map kills degenerate tensors. On each interior face, the Leibniz rule gives
terms that cancel with the neighbouring faces. This gives a chain map to forms with zero
differential and a linear map on Hochschild homology. The projection of the antisymmetrized
chain of `a₀, a₁, …, aₙ` is `n! • a₀ da₁ ∧ ⋯ ∧ daₙ`.

## References

* V. Ginzburg, *Lectures on noncommutative geometry*, arXiv:math/0506603, §9.2.
-/

public section

open Function
open scoped KaehlerDifferential

noncomputable section

namespace TauCeti.normalizedHochschildChains

universe u v

variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A]

private def differentialWedge (n : ℕ) :
    (Fin n → A) →ₘₗ[R] ⋀[A]^n (Ω[A⁄R]) :=
  ((exteriorPower.ιMulti A n).toMultilinearMap.restrictScalars R).compLinearMap
    fun _ ↦ (KaehlerDifferential.D R A).toLinearMap

private theorem differentialWedge_apply (n : ℕ) (a : Fin n → A) :
    differentialWedge R A n a =
      exteriorPower.ιMulti A n (fun i ↦ KaehlerDifferential.D R A (a i)) := rfl

private def hkrMultilinear (n : ℕ) :
    (Fin (n + 1) → A) →ₘₗ[R] ⋀[A]^n (Ω[A⁄R]) :=
  LinearMap.uncurryLeft
    { toFun := fun a ↦ a • differentialWedge R A n
      map_add' a b := add_smul a b _
      map_smul' r a := by
        ext v
        simp only [smul_apply, RingHom.id_apply]
        exact smul_assoc r a _ }

private theorem hkrMultilinear_apply (n : ℕ) (a : Fin (n + 1) → A) :
    hkrMultilinear R A n a =
      a 0 • exteriorPower.ιMulti A n (fun i ↦ KaehlerDifferential.D R A (a i.succ)) := by
  simp only [hkrMultilinear, LinearMap.uncurryLeft_apply, LinearMap.coe_mk,
    AddHom.coe_mk, smul_apply, differentialWedge_apply, Fin.tail]

private theorem hkrMultilinear_mem_normalized (n : ℕ) :
    hkrMultilinear R A n ∈ normalizedHochschildCochains R A (⋀[A]^n (Ω[A⁄R])) n := by
  rw [mem_normalizedHochschildCochains_iff]
  intro a i hi hai
  obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hi
  have hzero : exteriorPower.ιMulti A n
      (fun i ↦ KaehlerDifferential.D R A (a i.succ)) = 0 :=
    (exteriorPower.ιMulti A n).toMultilinearMap.map_coord_zero j
      (by rw [hai, Derivation.map_one_eq_zero])
  rw [hkrMultilinear_apply, hzero, smul_zero]

/-- The Hochschild–Kostant–Rosenberg projection to exterior powers of Kähler differentials. -/
def hkrProjection (n : ℕ) : normalizedHochschildChains R A n →ₗ[R] ⋀[A]^n (Ω[A⁄R]) :=
  lift ⟨hkrMultilinear R A n, hkrMultilinear_mem_normalized R A n⟩

/-- The HKR projection takes a tensor to the first entry times the wedge of the subsequent
differentials. -/
@[simp]
theorem hkrProjection_tensor (n : ℕ) (a : Fin (n + 1) → A) :
    hkrProjection R A n (tensor R A n a) =
      a 0 • exteriorPower.ιMulti A n (fun i ↦ KaehlerDifferential.D R A (a i.succ)) := by
  rw [hkrProjection, lift_tensor]
  exact hkrMultilinear_apply R A n a

/-- The HKR projection of `c ⊗ a_σ(1) ⊗ ⋯ ⊗ a_σ(n)` is `sgn σ • c da₁ ∧ ⋯ ∧ daₙ`. -/
theorem hkrProjection_tensor_cons_comp_perm (n : ℕ) (c : A) (a : Fin n → A)
    (σ : Equiv.Perm (Fin n)) :
    hkrProjection R A n (tensor R A n (Fin.cons c (a ∘ σ))) =
      (Equiv.Perm.sign σ : ℤ) •
        c • exteriorPower.ιMulti A n (fun i ↦ KaehlerDifferential.D R A (a i)) := by
  rw [hkrProjection_tensor]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [← Function.comp_def (KaehlerDifferential.D R A) (a ∘ σ), ← Function.comp_assoc,
    AlternatingMap.map_perm]
  simp [smul_comm (Equiv.Perm.sign σ : ℤ) c, Units.smul_def, Function.comp_def]


/-- In degree zero the HKR projection is the canonical identification with the algebra. -/
theorem hkrProjection_zeroEquiv (x : normalizedHochschildChains R A 0) :
    exteriorPower.zeroEquiv A (Ω[A⁄R]) (hkrProjection R A 0 x) = zeroEquiv R A x := by
  have h : ((exteriorPower.zeroEquiv A (Ω[A⁄R])).toLinearMap.restrictScalars R) ∘ₗ
      hkrProjection R A 0 = (zeroEquiv R A).toLinearMap := by
    apply hom_ext
    intro a
    simp [zeroEquiv_tensor]
  exact LinearMap.congr_fun h x

/-- In degree one the tensor formula is the coefficient times the Kähler differential. -/
theorem hkrProjection_oneEquiv_tensor (a : Fin 2 → A) :
    exteriorPower.oneEquiv A (Ω[A⁄R]) (hkrProjection R A 1 (tensor R A 1 a)) =
      a 0 • KaehlerDifferential.D R A (a 1) := by
  simp


private def hkrDeleted (n : ℕ) (a : Fin (n + 2) → A) (j : Fin (n + 1)) :
    ⋀[A]^n (Ω[A⁄R]) :=
  (a 0 * a j.succ) •
    exteriorPower.ιMulti A n (KaehlerDifferential.D R A ∘ j.removeNth (Fin.tail a))

private theorem hkrProjection_firstFace (n : ℕ) (a : Fin (n + 2) → A) :
    hkrProjection R A n (tensor R A n (hochschildFace 0 a)) = hkrDeleted R A n a 0 := by
  rw [← Fin.castSucc_zero, hochschildFace_castSucc, Fin.castSucc_zero]
  conv_lhs => rw [← Fin.cons_self_tail a]
  rw [Fin.contractNth_zero_cons, hkrProjection_tensor]
  simp only [Fin.cons_zero, Fin.cons_succ, hkrDeleted, Fin.removeNth_zero]
  rfl

private theorem hkrProjection_lastFace (n : ℕ) (a : Fin (n + 2) → A) :
    hkrProjection R A n (tensor R A n (hochschildFace (Fin.last (n + 1)) a)) =
      hkrDeleted R A n a (Fin.last n) := by
  rw [hochschildFace_last, hkrProjection_tensor, hkrDeleted]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.succ_last, Fin.removeNth_last,
    mul_comm (a (Fin.last (n + 1)))]
  rfl

private theorem hkrProjection_innerFace (n : ℕ) (a : Fin (n + 2) → A) (j : Fin n) :
    hkrProjection R A n (tensor R A n (hochschildFace j.succ.castSucc a)) =
      hkrDeleted R A n a j.castSucc + hkrDeleted R A n a j.succ := by
  rw [hochschildFace_castSucc, ← Fin.succ_castSucc]
  conv_lhs => rw [← Fin.cons_self_tail a]
  rw [Fin.contractNth_succ_cons, hkrProjection_tensor]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have hw := congrArg (fun w ↦ a 0 • w)
    ((KaehlerDifferential.D R A).ιMulti_comp_contractNth n j (Fin.tail a))
  simpa only [Function.comp_def, hkrDeleted, smul_add, smul_smul, Fin.tail, Fin.succ_castSucc]
    using hw

/-- The HKR projection vanishes on normalized Hochschild boundaries. -/
theorem hkrProjection_comp_b (n : ℕ) : hkrProjection R A n ∘ₗ b R A n = 0 := by
  apply hom_ext
  intro a
  rw [LinearMap.comp_apply, LinearMap.zero_apply, b_tensor, map_sum]
  simp only [map_zsmul]
  exact Fin.sum_neg_one_pow_eq_zero
    (fun i ↦ hkrProjection R A n (tensor R A n (hochschildFace i a)))
    (hkrDeleted R A n a) (hkrProjection_firstFace R A n a)
    (hkrProjection_innerFace R A n a) (hkrProjection_lastFace R A n a)


open CategoryTheory CategoryTheory.Limits

/-- Exterior powers of Kähler differentials as a zero-differential complex. A universe lift
places its terms in the same module category as the normalized chains. -/
def hkrTargetComplex : ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of R (ULift.{u} (⋀[A]^n (Ω[A⁄R])))) (fun _ ↦ 0)
    fun _ ↦ by simp

/-- Every differential in the target complex of the HKR projection is zero. -/
@[simp]
theorem hkrTargetComplex_d (i j : ℕ) : (hkrTargetComplex R A).d i j = 0 := by
  by_cases h : i = j + 1
  · subst i
    simp [hkrTargetComplex]
    rfl
  · exact (hkrTargetComplex R A).shape _ _ (fun hr ↦ h hr.symm)

/-- Identify a term of the zero-differential complex with the lifted space of forms. -/
def hkrTargetComplexXIso (n : ℕ) :
    (hkrTargetComplex R A).X n ≅ ModuleCat.of R (ULift.{u} (⋀[A]^n (Ω[A⁄R]))) := Iso.refl _

private def hkrComponent (n : ℕ) : (chainComplex R A).X n ⟶ (hkrTargetComplex R A).X n :=
  (chainComplexXIso R A n).hom ≫
    ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ hkrProjection R A n) ≫
      (hkrTargetComplexXIso R A n).inv

private theorem hkrProjection_d (n : ℕ) :
    (chainComplex R A).d (n + 1) n ≫ hkrComponent R A n = 0 := by
  rw [hkrComponent, ← Category.assoc, chainComplex_d, Category.assoc]
  have hb : ModuleCat.ofHom (b R A n) ≫
      ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ hkrProjection R A n) =
        (0 : ModuleCat.of R (normalizedHochschildChains R A (n + 1)) ⟶
          ModuleCat.of R (ULift.{u} (⋀[A]^n (Ω[A⁄R])))) := by
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_zero,
      LinearMap.comp_assoc, hkrProjection_comp_b, LinearMap.comp_zero]
  rw [← Category.assoc (ModuleCat.ofHom (b R A n)), hb, zero_comp, comp_zero]

/-- The HKR projections assemble to a chain map to differential forms with zero differential. -/
def hkrProjectionChainMap : chainComplex R A ⟶ hkrTargetComplex R A :=
  ChainComplex.ofHom (hkrComponent R A) fun n ↦ by
    rw [hkrTargetComplex_d, comp_zero, hkrProjection_d]

/-- In each degree, the chain map acts by the HKR projection after identifying its terms. -/
theorem hkrProjectionChainMap_f (n : ℕ) (x : (chainComplex R A).X n) :
    ((hkrTargetComplexXIso R A n).hom ((hkrProjectionChainMap R A).f n x)).down =
      hkrProjection R A n ((chainComplexXIso R A n).hom x) := by
  simp [hkrProjectionChainMap, ChainComplex.ofHom, hkrComponent]

private theorem toCycles_comp_hkrComponent (n : ℕ) :
    ((chainComplex R A).sc n).toCycles ≫ (chainComplex R A).iCycles n ≫
      hkrComponent R A n = 0 := by
  rw [← Category.assoc, HomologicalComplex.iCycles, ShortComplex.toCycles_i]
  rw [HomologicalComplex.shortComplexFunctor_obj_f]
  have h (i : ℕ) : (chainComplex R A).d i n ≫ hkrComponent R A n = 0 := by
    by_cases hi : i = n + 1
    · subst i
      exact hkrProjection_d R A n
    · rw [(chainComplex R A).shape _ _ (fun h ↦ hi h.symm), zero_comp]
  exact h _

private def hkrHomologyProjectionLifted (n : ℕ) :
    (chainComplex R A).homology n ⟶ (hkrTargetComplex R A).X n :=
  ((chainComplex R A).sc n).descHomology ((chainComplex R A).iCycles n ≫ hkrComponent R A n)
    (toCycles_comp_hkrComponent R A n)

/-- The projection induced by HKR on normalized Hochschild homology. -/
def hkrHomologyProjection (n : ℕ) :
    (chainComplex R A).homology n →ₗ[R] ⋀[A]^n (Ω[A⁄R]) :=
  ULift.moduleEquiv.toLinearMap ∘ₗ (hkrTargetComplexXIso R A n).hom.hom ∘ₗ
    (hkrHomologyProjectionLifted R A n).hom

/-- A cycle maps under the homology projection to its image under the chain projection. -/
@[simp]
theorem hkrHomologyProjection_homologyπ (n : ℕ) (z : (chainComplex R A).cycles n) :
    hkrHomologyProjection R A n ((chainComplex R A).homologyπ n z) =
      hkrProjection R A n ((chainComplexXIso R A n).hom ((chainComplex R A).iCycles n z)) := by
  have h : (chainComplex R A).homologyπ n ≫ hkrHomologyProjectionLifted R A n =
      (chainComplex R A).iCycles n ≫ hkrComponent R A n :=
    ShortComplex.π_descHomology _ _ _
  exact congrArg (fun w ↦ ((hkrTargetComplexXIso R A n).hom w).down)
    (ConcreteCategory.congr_hom h z)

/-- The HKR projection of an antisymmetrized chain is `n!` times the corresponding form:
`π_n (∑_σ sgn σ • a₀ ⊗ a_σ(1) ⊗ ⋯ ⊗ a_σ(n)) = n! • a₀ da₁ ∧ ⋯ ∧ daₙ`. -/
@[simp]
theorem hkrProjection_antisymmetrizedChain (n : ℕ) (a₀ : A) (a : Fin n → A) :
    hkrProjection R A n (antisymmetrizedChain R A n a₀ a) =
      n.factorial • (a₀ • exteriorPower.ιMulti A n (fun i ↦ KaehlerDifferential.D R A (a i))) := by
  have hterm (σ : Equiv.Perm (Fin n)) :
      hkrProjection R A n (σ.sign • tensor R A n (Fin.cons a₀ (a ∘ σ))) =
        a₀ • exteriorPower.ιMulti A n (fun i ↦ KaehlerDifferential.D R A (a i)) := by
    rw [Units.smul_def, map_zsmul, hkrProjection_tensor_cons_comp_perm, smul_smul,
      Int.units_coe_mul_self, one_smul]
  rw [antisymmetrizedChain_apply, map_sum, Finset.sum_congr rfl fun σ _ ↦ hterm σ,
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- On homology the HKR projection of an antisymmetrized class is `n!` times the form. -/
@[simp]
theorem hkrHomologyProjection_antisymmetrizedClass (n : ℕ) (a₀ : A) (a : Fin n → A) :
    hkrHomologyProjection R A n (antisymmetrizedClass R A n a₀ a) =
      n.factorial • (a₀ • exteriorPower.ιMulti A n (fun i ↦ KaehlerDifferential.D R A (a i))) := by
  rw [antisymmetrizedClass_apply, hkrHomologyProjection_homologyπ,
    iCycles_antisymmetrizedCycle, hkrProjection_antisymmetrizedChain]

end TauCeti.normalizedHochschildChains
