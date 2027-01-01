/-
Copyright (c) 2027 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.RingTheory.Derivation.PCurvature.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.RingTheory.Connection.BaseChange.Horizontal
import TauCeti.RingTheory.Connection.Horizontal
import TauCeti.RingTheory.Connection.Localization
import TauCeti.RingTheory.Derivation.FormallyEtale
import TauCeti.RingTheory.Derivation.PCurvature.BaseChange
import TauCeti.RingTheory.Etale.PrincipalLocalization
import TauCeti.RingTheory.Flat.Integral
import TauCeti.RingTheory.Jacobson.Int
import TauCeti.RingTheory.Kaehler.ChangeOfBase
import TauCeti.RingTheory.Localization.FiniteAlgebra

/-!
# Vanishing of p-curvature from finite étale triviality

A finite étale trivialization of the generic connection implies vanishing of p-curvature
on every fibre of positive characteristic over a suitable principal open of the base.

This is the proved direction of the Grothendieck–Katz p-curvature conjecture. See Katz
(1972, 1982) and Bostan, Caruso and Roques (2024). We use the horizontal spanning test
and faithfully flat descent over rings, together with a finite model of the cover. Compare the
scheme-theoretic result `BundleConnection.IsTrivialOn.zeroPCurvatures` by the anonymous
constantterm/gln authors (Apache License 2.0), lines 122–137, for the descent step.
https://github.com/constantterm/gln/blob/2e2c0bf/PCurvature/GrothendieckKatz/Cover/Converse.lean
-/

public section

open TensorProduct
open scoped KaehlerDifferential

attribute [local instance] Algebra.TensorProduct.rightAlgebra

namespace TauCeti.ModuleConnection

section Specialization

variable {S A C T M : Type*}
  [CommRing S] [CommRing A] [CommRing C] [CommRing T]
  [Algebra S A] [Algebra S C] [Algebra A C] [IsScalarTower S A C] [Algebra S T]
  [AddCommGroup M] [Module A M]

private theorem pCurvature_eq_zero_of_finite_model
    (c : ModuleConnection (KaehlerDifferential.D S A) M) {d e : S}
    [Module.Finite A C] (hinj : Function.Injective (algebraMap A C))
    (het : Algebra.Etale A (Localization.Away (algebraMap S C d)))
    (hhor : ∀ m : C ⊗[A] M, (algebraMap S C e) • m ∈ Submodule.span C
      {x : C ⊗[A] M | c.baseChange (KaehlerDifferential.D S C)
        ((KaehlerDifferential.map S S A C).liftBaseChange C)
        (fun a ↦ by simp) x = 0})
    (hf : IsUnit (algebraMap S T (d * e)))
    (p : ℕ) [ExpChar (T ⊗[S] A) p] (D : Derivation T (T ⊗[S] A) (T ⊗[S] A)) :
    (c.baseChange (KaehlerDifferential.D T (T ⊗[S] A))
      ((KaehlerDifferential.map S T A (T ⊗[S] A)).liftBaseChange (T ⊗[S] A))
      (fun a ↦ by simp)).pCurvature p D = 0 := by
  let a := algebraMap S A d
  -- The polynomial presentation makes the tensor-product algebra instances agree.
  let Af := AdjoinRoot (Polynomial.C a * Polynomial.X - 1)
  have : IsLocalization.Away a Af := IsLocalization.adjoin_inv a
  let Cf := Af ⊗[A] C
  have : IsLocalization.Away (algebraMap S C d) Cf := by
    rw [IsScalarTower.algebraMap_apply S A C]
    infer_instance
  have : Algebra.Etale A (Localization.Away (algebraMap S C d)) := het
  have : Algebra.Etale A Cf := Algebra.Etale.of_equiv
    ((IsLocalization.algEquiv (.powers (algebraMap S C d))
      (Localization.Away (algebraMap S C d)) Cf).restrictScalars A)
  have : Algebra.Etale A Af := Algebra.Etale.of_isLocalizationAway a
  have : Algebra.Etale Af Cf := Algebra.Etale.of_restrictScalars A Af Cf
  have : Module.FaithfullyFlat Af Cf := by
    apply Module.FaithfullyFlat.of_isIntegral_of_injective Af Cf
    have hj := Module.Flat.lTensor_preserves_injective_linearMap (M := Af)
      (Algebra.linearMap A C) hinj
    intro x y hxy
    have hh : x ⊗ₜ[A] (1 : A) = y ⊗ₜ[A] (1 : A) := hj (by
      simp only [LinearMap.lTensor_tmul, Algebra.linearMap_apply, map_one]
      exact hxy)
    simpa using congrArg (TensorProduct.rid A Af) hh
  -- The fibre factors through the principal open carrying the finite étale model.
  let Ak := T ⊗[S] A
  have hprod : IsUnit (algebraMap S T d * algebraMap S T e) := by
    simpa only [map_mul] using hf
  have hd : IsUnit (algebraMap S T d) := by
    exact isUnit_of_mul_isUnit_left hprod
  have he : IsUnit (algebraMap S T e) := by
    exact isUnit_of_mul_isUnit_right hprod
  have hda : IsUnit (algebraMap A Ak a) := by
    dsimp only [a]
    rw [← IsScalarTower.algebraMap_apply S A Ak, IsScalarTower.algebraMap_apply S T Ak]
    exact hd.map (algebraMap T Ak)
  let ι : Af →+* Ak := IsLocalization.Away.lift (S := Af) a hda
  let _ : Algebra Af Ak := ι.toAlgebra
  have : IsScalarTower A Af Ak := IsScalarTower.of_algebraMap_eq fun x ↦
    (IsLocalization.Away.lift_eq a hda x).symm
  -- Extension of the finite étale model gives a faithfully flat cover of the fibre.
  let Bk := Ak ⊗[Af] Cf
  have : Algebra.Etale Ak Bk := inferInstance
  have : Module.FaithfullyFlat Ak Bk := inferInstance
  let _ : SMulCommClass Af A Ak :=
    ⟨fun a b x ↦ by simp only [Algebra.smul_def, mul_left_comm]⟩
  let _ : SMulCommClass Af S Ak :=
    ⟨fun a b x ↦ by simp only [Algebra.smul_def, mul_left_comm]⟩
  let _ : SMulCommClass Af T Ak :=
    ⟨fun a b x ↦ by simp only [Algebra.smul_def, mul_left_comm]⟩
  let aAlgebra := Algebra.TensorProduct.leftAlgebra (R := Af) (S := A) (A := Ak) (B := Cf)
  let _ := aAlgebra
  let sAlgebra := Algebra.TensorProduct.leftAlgebra (R := Af) (S := S) (A := Ak) (B := Cf)
  let _ := sAlgebra
  let cCf := Algebra.TensorProduct.rightAlgebra (R := A) (A := Af) (B := C)
  let cfBk := Algebra.TensorProduct.rightAlgebra (R := Af) (A := Ak) (B := Cf)
  let _ := cCf
  let _ := cfBk
  let intoCf := @algebraMap C Cf _ _ cCf
  let rightMap := @algebraMap Cf Bk _ _ cfBk
  have hcCf (x : A) : intoCf (algebraMap A C x) =
      algebraMap Af Cf (algebraMap A Af x) :=
    (IsScalarTower.algebraMap_apply A C Cf x).symm.trans
      (IsScalarTower.algebraMap_apply A Af Cf x)
  have hcBk (x : Af) : algebraMap Af Bk x = rightMap (algebraMap Af Cf x) :=
    IsScalarTower.algebraMap_apply Af Cf Bk x
  have haBk (x : Af) : algebraMap Af Bk x = algebraMap Ak Bk (algebraMap Af Ak x) :=
    IsScalarTower.algebraMap_apply Af Ak Bk x
  let cAlgebra := Algebra.restrictScalars C Cf Bk
  let _ := cAlgebra
  let tAlgebra := Algebra.TensorProduct.leftAlgebra (R := Af) (S := T) (A := Ak) (B := Cf)
  let _ := tAlgebra
  have : IsScalarTower A Ak Bk := inferInstance
  have : IsScalarTower S A Bk := inferInstance
  have : IsScalarTower T Ak Bk := inferInstance
  have : IsScalarTower S Ak Bk := inferInstance
  have : IsScalarTower S T Bk := inferInstance
  have hCmap (x : C) : @algebraMap C Bk _ _ cAlgebra x = rightMap (intoCf x) := rfl
  have haAlgebra (x : A) :
      @algebraMap A Bk _ _ aAlgebra x = algebraMap Ak Bk (algebraMap A Ak x) :=
    IsScalarTower.algebraMap_apply A Ak Bk x
  have hcA (x : A) :
      @algebraMap A Bk _ _ aAlgebra x = @algebraMap C Bk _ _ cAlgebra (algebraMap A C x) := by
    rw [haAlgebra, hCmap, hcCf, IsScalarTower.algebraMap_apply A Af Ak, ← hcBk, haBk]
  have : IsScalarTower A C Bk := IsScalarTower.of_algebraMap_eq hcA
  have : IsScalarTower S C Bk := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply S A Bk, IsScalarTower.algebraMap_apply S A C,
      ← IsScalarTower.algebraMap_apply A C Bk]
  have hce : IsUnit (@algebraMap C Bk _ _ cAlgebra (algebraMap S C e)) := by
    rw [IsScalarTower.algebraMap_apply S A C, ← hcA,
      ← IsScalarTower.algebraMap_apply S A Bk, IsScalarTower.algebraMap_apply S T Bk]
    exact he.map (algebraMap T Bk)
  -- Compare the two iterated pullbacks via the connection pulled back directly.
  let cC := c.baseChange (KaehlerDifferential.D S C)
    ((KaehlerDifferential.map S S A C).liftBaseChange C) (fun a ↦ by simp)
  have hC := cC.span_horizontal_eq_top_baseChange_of_isUnit (KaehlerDifferential.D T Bk)
    ((KaehlerDifferential.map S T C Bk).liftBaseChange Bk) (fun a ↦ by simp) hce hhor
  have hB := (c.isHorizontal_cancelBaseChange_symm_kaehler
    (S := S) (B := C) (T := T) (C := Bk)).symm.span_horizontal_eq_top_of_surjective
      (AlgebraTensorModule.cancelBaseChange A C Bk Bk M).surjective hC
  have hAk := (c.isHorizontal_cancelBaseChange_symm_kaehler
    (S := T) (B := Ak) (T := T) (C := Bk)).span_horizontal_eq_top_of_surjective
      (AlgebraTensorModule.cancelBaseChange A Ak Bk Bk M).symm.surjective hB
  have : ExpChar Bk p :=
    expChar_of_injective_algebraMap (FaithfulSMul.algebraMap_injective Ak Bk) p
  let cAk := c.baseChange (KaehlerDifferential.D T Ak)
    ((KaehlerDifferential.map S T A Ak).liftBaseChange Ak) (fun a ↦ by simp)
  let DB := ((Algebra.linearMap Ak Bk).compDer D).extendOfFormallyEtale Bk
  exact (cAk.pCurvature_baseChange_eq_zero_iff (S := T) (B := Bk) p D DB
    (fun a ↦ by simp [DB])).mp (pCurvature_eq_zero_of_span_eq_top _ p DB hAk)

end Specialization

section Model

universe uS

variable {S : Type uS} {A F B M : Type*}
  [CommRing S] [IsDomain S]
  [CommRing A] [Algebra S A] [Algebra.FiniteType S A] [Module.Flat S A]
  [Field F] [Algebra S F] [IsFractionRing S F]
  [CommRing B] [Algebra A B] [Algebra F B] [Algebra S B]
  [IsScalarTower S A B] [IsScalarTower S F B]
  [Algebra (F ⊗[S] A) B] [IsScalarTower A (F ⊗[S] A) B]
  [Algebra.Etale (F ⊗[S] A) B] [Module.Finite (F ⊗[S] A) B]
  [Module.FaithfullyFlat (F ⊗[S] A) B]
  [AddCommGroup M] [Module A M] [Module.Finite A M]

section Descent

variable [IsNoetherianRing S]

private theorem exists_finite_subalgebra_of_trivialization
    (c : ModuleConnection (KaehlerDifferential.D S A) M)
    (h : Submodule.span B
      {x : B ⊗[A] M | c.baseChange (KaehlerDifferential.D F B)
        ((KaehlerDifferential.map S F A B).liftBaseChange B) (fun a ↦ by simp) x = 0} = ⊤) :
    ∃ (C : Subalgebra A B) (d e : S), d ≠ 0 ∧ e ≠ 0 ∧ Module.Finite A C ∧
      Function.Injective (algebraMap A C) ∧ Algebra.Etale A
        (Localization.Away (algebraMap S C d)) ∧
      ∀ m : C ⊗[A] M, (algebraMap S C e) • m ∈ Submodule.span C
        {x : C ⊗[A] M | c.baseChange (KaehlerDifferential.D S C)
          ((KaehlerDifferential.map S S A C).liftBaseChange C)
          (fun a ↦ by simp) x = 0} := by
  -- First choose a finite model of the generic cover inside B.
  let U := nonZeroDivisors S
  let V := Algebra.algebraMapSubmonoid A U
  have : IsLocalization V (F ⊗[S] A) := by
    dsimp [V, U]
    infer_instance
  obtain ⟨C, hfinite, hC⟩ := IsLocalization.exists_finite_subalgebra
    (K := F ⊗[S] A) (B := B) V
  have hW : Algebra.algebraMapSubmonoid C V = Algebra.algebraMapSubmonoid C U := by
    simp only [V, Algebra.algebraMapSubmonoid_map_map]
  have : IsLocalization (Algebra.algebraMapSubmonoid C U) B := hW ▸ hC
  have : Algebra.FormallyEtale A (F ⊗[S] A) := .of_isLocalization V
  have : Algebra.FormallyEtale A B := .comp A (F ⊗[S] A) B
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing S A
  have : Algebra.FinitePresentation A C := Algebra.FinitePresentation.of_finiteType.mp
    (show Algebra.FiniteType A C from inferInstance)
  obtain ⟨⟨_, ⟨d, hd, rfl⟩⟩, het⟩ :=
    Algebra.exists_etale_away_of_formallyEtale_of_isLocalization A C B
      (Algebra.algebraMapSubmonoid C U)
  have hinjA : Function.Injective (algebraMap A (F ⊗[S] A)) := by
    apply IsLocalization.injective (M := V)
    rintro a ⟨s, hs, rfl⟩
    refine mem_nonZeroDivisors_iff_right.mpr fun x hx ↦ ?_
    have hzero : s • x = 0 := by simpa [Algebra.smul_def, mul_comm] using hx
    exact (smul_eq_zero.mp hzero).resolve_left (nonZeroDivisors.ne_zero hs)
  have hinj : Function.Injective (algebraMap A C) := by
    intro x y heq
    have hab := congrArg (algebraMap C B) heq
    rw [← IsScalarTower.algebraMap_apply A C B, ← IsScalarTower.algebraMap_apply A C B,
      IsScalarTower.algebraMap_apply A (F ⊗[S] A) B,
      IsScalarTower.algebraMap_apply A (F ⊗[S] A) B] at hab
    exact hinjA (FaithfulSMul.algebraMap_injective (F ⊗[S] A) B hab)
  let cC := c.baseChange (KaehlerDifferential.D S C)
    ((KaehlerDifferential.map S S A C).liftBaseChange C) (fun a ↦ by simp)
  -- Localize the pulled-back connection on C to clear the horizontal denominators.
  have : Algebra.FormallyEtale S F := .of_isLocalization U
  have : Algebra.FormallyEtale C B :=
    .of_isLocalization (Algebra.algebraMapSubmonoid C U)
  let φ := LinearEquiv.ofBijective ((KaehlerDifferential.map S F C B).liftBaseChange B)
    (KaehlerDifferential.bijective_liftBaseChange_map_of_formallyEtale S F C B)
  have hφ (a : C) : φ.toLinearMap ((1 : B) ⊗ₜ[C] KaehlerDifferential.D S C a) =
      KaehlerDifferential.D F B (algebraMap C B a) := by simp [φ]
  have hsp := (c.isHorizontal_cancelBaseChange_symm_kaehler
    (S := S) (B := C) (T := F) (C := B)).span_horizontal_eq_top_of_surjective
      (AlgebraTensorModule.cancelBaseChange A C B B M).symm.surjective h
  have hU (s : C) (hs : s ∈ Algebra.algebraMapSubmonoid C U) :
      KaehlerDifferential.D S C s = 0 := by
    obtain ⟨a, _, rfl⟩ := hs
    simp
  have hφmap : φ.toLinearMap = (KaehlerDifferential.map S F C B).liftBaseChange B := by
    apply LinearMap.ext
    intro x
    simp [φ]
  have hconn : cC.baseChange (KaehlerDifferential.D F B) φ.toLinearMap hφ =
      cC.baseChange (KaehlerDifferential.D F B)
        ((KaehlerDifferential.map S F C B).liftBaseChange B) (fun a ↦ by simp) := by
    let compatible (g : B ⊗[C] Ω[C⁄S] →ₗ[B] Ω[B⁄F]) :=
      ∀ a : C, g ((1 : B) ⊗ₜ[C] KaehlerDifferential.D S C a) =
        KaehlerDifferential.D F B (algebraMap C B a)
    let pull (g : Subtype compatible) :=
      cC.baseChange (KaehlerDifferential.D F B) g.val g.property
    let lhs : Subtype compatible := ⟨φ.toLinearMap, hφ⟩
    let rhs : Subtype compatible :=
      ⟨(KaehlerDifferential.map S F C B).liftBaseChange B, fun a ↦ by simp⟩
    have hh : lhs = rhs := Subtype.ext (show lhs.val = rhs.val from hφmap)
    exact congrArg pull hh
  obtain ⟨⟨_, ⟨e, he, rfl⟩⟩, hhor⟩ := cC.exists_smul_mem_span_of_baseChange_span_eq_top
    (KaehlerDifferential.D F B) φ hφ _ hU (by simpa only [hconn, cC] using hsp)
  exact ⟨C, d, e, nonZeroDivisors.ne_zero hd, nonZeroDivisors.ne_zero he,
    hfinite, hinj, het, hhor⟩

/-- If the generic connection is spanned by horizontal sections after a finite étale
faithfully flat pullback, one nonzero scalar suffices to obtain vanishing p-curvature
on every fibre where that scalar is invertible. -/
theorem exists_pCurvature_eq_zero_of_finiteEtale_trivialization
    (c : ModuleConnection (KaehlerDifferential.D S A) M)
    (h : Submodule.span B
      {x : B ⊗[A] M | c.baseChange (KaehlerDifferential.D F B)
        ((KaehlerDifferential.map S F A B).liftBaseChange B) (fun a ↦ by simp) x = 0} = ⊤) :
    ∃ f : S, f ≠ 0 ∧
      ∀ (T : Type*) [CommRing T] [Algebra S T], IsUnit (algebraMap S T f) →
        ∀ (p : ℕ) [ExpChar (T ⊗[S] A) p] (D : Derivation T (T ⊗[S] A) (T ⊗[S] A)),
          (c.baseChange (KaehlerDifferential.D T (T ⊗[S] A))
            ((KaehlerDifferential.map S T A (T ⊗[S] A)).liftBaseChange (T ⊗[S] A))
            (fun a ↦ by simp)).pCurvature p D = 0 := by
  obtain ⟨C, d, e, hd, he, hfinite, hinj, het, hhor⟩ :=
    exists_finite_subalgebra_of_trivialization c h
  refine ⟨d * e, mul_ne_zero hd he, fun T _ _ hT p _ D ↦ ?_⟩
  exact pCurvature_eq_zero_of_finite_model c hinj het hhor hT p D

end Descent

variable [Algebra.FiniteType ℤ S]

/-- A finite étale horizontal trivialization of the generic connection gives zero
p-curvature at every maximal residue fibre over a principal open of the base.
For a nonzero fibre, the characteristic comes from its maximal residue field. -/
theorem exists_pCurvature_eq_zero_at_maximal_of_finiteEtale_trivialization
    (c : ModuleConnection (KaehlerDifferential.D S A) M)
    (h : Submodule.span B
      {x : B ⊗[A] M | c.baseChange (KaehlerDifferential.D F B)
        ((KaehlerDifferential.map S F A B).liftBaseChange B) (fun a ↦ by simp) x = 0} = ⊤) :
    let vanishes (T : Type uS) [CommRing T] [Algebra S T] (p : ℕ) :=
      ∀ [ExpChar (T ⊗[S] A) p] (D : Derivation T (T ⊗[S] A) (T ⊗[S] A)),
        (c.baseChange (KaehlerDifferential.D T (T ⊗[S] A))
          ((KaehlerDifferential.map S T A (T ⊗[S] A)).liftBaseChange (T ⊗[S] A))
          (fun a ↦ by simp)).pCurvature p D = 0
    ∃ f : S, f ≠ 0 ∧ ∀ (m : Ideal (Localization.Away f)) [m.IsMaximal],
      let k := Localization.Away f ⧸ m
      ∃ p : ℕ, p.Prime ∧ CharP k p ∧ vanishes k p := by
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  obtain ⟨f, hf, hall⟩ := exists_pCurvature_eq_zero_of_finiteEtale_trivialization c h
  refine ⟨f, hf, fun m _ ↦ ?_⟩
  let Sf := Localization.Away f
  let k := Sf ⧸ m
  have : Algebra.FinitePresentation S Sf := IsLocalization.Away.finitePresentation f
  have : Algebra.FiniteType ℤ Sf :=
    Algebra.FiniteType.trans (show Algebra.FiniteType ℤ S from inferInstance)
      (show Algebra.FiniteType S Sf from inferInstance)
  obtain ⟨p, hp, hc⟩ := m.exists_prime_charP_quotient_of_isMaximal_of_finiteType_int
  refine ⟨p, hp, hc, ?_⟩
  intro _ D
  have hun : IsUnit (algebraMap S k f) := by
    rw [IsScalarTower.algebraMap_apply S Sf k]
    exact (IsLocalization.Away.algebraMap_isUnit f).map (algebraMap Sf k)
  exact hall k hun p D

end Model

end TauCeti.ModuleConnection
