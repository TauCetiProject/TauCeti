/-
Copyright (c) 2027 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Flat.TorsionFree
public import TauCeti.RingTheory.Derivation.PCurvature.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.RingTheory.Connection.BaseChange.Horizontal
import TauCeti.RingTheory.Connection.Horizontal
import TauCeti.RingTheory.Connection.Localization
import TauCeti.RingTheory.Derivation.FormallyEtale
import TauCeti.RingTheory.Derivation.PCurvature.BaseChange
import TauCeti.RingTheory.Etale.Localization
import TauCeti.RingTheory.Jacobson.Int
import TauCeti.RingTheory.Kaehler.UnramifiedBase

/-!
# Vanishing of p-curvature from finite étale triviality

A finite étale trivialization of the generic connection implies vanishing of p-curvature
on every fibre of positive characteristic over a suitable principal open of the base.

This is the proved direction of the Grothendieck–Katz p-curvature conjecture. See Katz
(1972, 1982) and Bostan, Caruso and Roques (2024). We use the horizontal spanning test
and faithfully flat descent over rings, together with a finite étale model of the cover
over a principal open. Compare the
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
    [Algebra (Localization.Away (algebraMap S A d)) C]
    [IsScalarTower A (Localization.Away (algebraMap S A d)) C]
    [Module.Finite (Localization.Away (algebraMap S A d)) C]
    [Algebra.Etale (Localization.Away (algebraMap S A d)) C]
    (hinj : Function.Injective (algebraMap (Localization.Away (algebraMap S A d)) C))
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
  let Af := Localization.Away a
  have : Module.FaithfullyFlat Af C := by
    have : FaithfulSMul Af C := (faithfulSMul_iff_algebraMap_injective Af C).mpr hinj
    exact .of_comap_surjective (Algebra.IsIntegral.comap_surjective Af C)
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
  let Bk := Ak ⊗[Af] C
  have : Algebra.Etale Ak Bk := inferInstance
  have : Module.FaithfullyFlat Ak Bk := inferInstance
  let _ := Algebra.TensorProduct.leftAlgebra (R := Af) (S := A) (A := Ak) (B := C)
  let _ := Algebra.TensorProduct.leftAlgebra (R := Af) (S := S) (A := Ak) (B := C)
  let _ := Algebra.TensorProduct.leftAlgebra (R := Af) (S := T) (A := Ak) (B := C)
  have hcA (x : A) : algebraMap A Bk x = algebraMap C Bk (algebraMap A C x) := by
    calc
      algebraMap A Bk x = algebraMap Af Bk (algebraMap A Af x) := by
        simp only [← IsScalarTower.algebraMap_apply]
      _ = algebraMap C Bk (algebraMap A C x) := by
        simpa only [← IsScalarTower.algebraMap_apply] using
          IsScalarTower.algebraMap_apply Af C Bk (algebraMap A Af x)
  have : IsScalarTower A C Bk := IsScalarTower.of_algebraMap_eq hcA
  have : IsScalarTower S C Bk := IsScalarTower.of_algebraMap_eq fun x ↦
    (IsScalarTower.algebraMap_apply S A Bk x).trans (by
      simpa only [← IsScalarTower.algebraMap_apply S A C] using hcA (algebraMap S A x))
  have hce : IsUnit (algebraMap C Bk (algebraMap S C e)) := by
    simpa only [← IsScalarTower.algebraMap_apply] using he.map (algebraMap T Bk)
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

universe uS uA

variable {S : Type uS} {A : Type uA} {F B M : Type*}
  [CommRing S]
  [CommRing A] [Algebra S A] [Module.IsTorsionFree S A]
  [Field F] [Algebra S F] [IsFractionRing S F]
  [CommRing B] [Algebra A B] [Algebra F B] [Algebra S B]
  [IsScalarTower S A B] [IsScalarTower S F B]
  [Algebra (F ⊗[S] A) B] [IsScalarTower A (F ⊗[S] A) B]
  [Algebra.Etale (F ⊗[S] A) B] [Module.Finite (F ⊗[S] A) B]
  [Module.FaithfullyFlat (F ⊗[S] A) B]
  [AddCommGroup M] [Module A M] [Module.Finite A M]

section Descent

omit [Module.IsTorsionFree S A] [IsFractionRing S F] [Algebra A B] [Algebra F B]
  [Algebra S B] [IsScalarTower S A B] [IsScalarTower S F B]
  [IsScalarTower A (F ⊗[S] A) B] [Module.FaithfullyFlat (F ⊗[S] A) B] in
private theorem exists_finite_etale_localization_model_of_generic_cover
    {K : Type uA} [CommRing K] [Algebra A K] [Algebra K (F ⊗[S] A)] [Algebra K B]
    [IsScalarTower K (F ⊗[S] A) B] (V : Submonoid A) [IsLocalization V K]
    (e : K ≃ₐ[K] (F ⊗[S] A)) :
    ∃ v : V, ∃ (C : Type uA) (_ : CommRing C) (_ : Algebra (Localization.Away (v : A)) C),
      Algebra.Etale (Localization.Away (v : A)) C ∧
      Module.Finite (Localization.Away (v : A)) C ∧
      letI := (IsLocalization.Away.lift (S := Localization.Away (v : A)) (v : A)
        (IsLocalization.map_units K v)).toAlgebra
      Nonempty (B ≃ₐ[K] K ⊗[Localization.Away (v : A)] C) := by
  have : Algebra.Etale K (F ⊗[S] A) := .of_equiv e
  have : Algebra.Etale K B := .comp K (F ⊗[S] A) B
  have : Module.Finite K (F ⊗[S] A) :=
    .of_surjective e.toLinearMap e.surjective
  have : Module.Finite K B := .trans (F ⊗[S] A) B
  exact TauCeti.Algebra.exists_etale_finite_algEquiv_tensorProduct_localizationAway B V

private theorem model_algebraMap_away_injective {K : Type*} [CommRing K] [Algebra A K]
    (eK : K ≃ₐ[A] (F ⊗[S] A)) (a : A)
    [Algebra (Localization.Away a) K] [IsScalarTower A (Localization.Away a) K] :
    Function.Injective (algebraMap (Localization.Away a) K) := by
  have hTensor : Function.Injective (TensorProduct.mk S F A 1) :=
    Module.IsTorsionFree.mk_one_injective_of_isFractionRing F
  have hAK : Function.Injective (algebraMap A K) := by
    intro x y hxy
    apply hTensor
    -- The right tensor inclusion x ↦ 1 ⊗ₜ x is the A-algebra map.
    change algebraMap A (F ⊗[S] A) x = algebraMap A (F ⊗[S] A) y
    simpa only [eK.commutes] using congrArg eK hxy
  apply IsLocalization.injective_of_map_algebraMap_zero (M := .powers a)
  intro x hx
  rw [← IsScalarTower.algebraMap_apply A (Localization.Away a) K] at hx
  rw [hAK (hx.trans (map_zero (algebraMap A K)).symm), map_zero]

private theorem exists_finite_etale_model_of_trivialization
    (c : ModuleConnection (KaehlerDifferential.D S A) M)
    (h : Submodule.span B
      {x : B ⊗[A] M | c.baseChange (KaehlerDifferential.D F B)
        ((KaehlerDifferential.map S F A B).liftBaseChange B) (fun a ↦ by simp) x = 0} = ⊤) :
    ∃ d e : S, d ≠ 0 ∧ e ≠ 0 ∧
      ∃ (C : Type uA) (_ : CommRing C) (_ : Algebra A C) (_ : Algebra S C)
        (_ : IsScalarTower S A C) (_ : Algebra (Localization.Away (algebraMap S A d)) C)
        (_ : IsScalarTower A (Localization.Away (algebraMap S A d)) C),
        Module.Finite (Localization.Away (algebraMap S A d)) C ∧
        Algebra.Etale (Localization.Away (algebraMap S A d)) C ∧
        Function.Injective (algebraMap (Localization.Away (algebraMap S A d)) C) ∧
        ∀ m : C ⊗[A] M, (algebraMap S C e) • m ∈ Submodule.span C
          {x : C ⊗[A] M | c.baseChange (KaehlerDifferential.D S C)
            ((KaehlerDifferential.map S S A C).liftBaseChange C)
            (fun a ↦ by simp) x = 0} := by
  -- Present the generic fibre as a localization in the universe of A.
  have : IsDomain S := (IsFractionRing.isDomain_iff_isField (R := S) (K := F)).2
    (Field.toIsField F)
  let U := nonZeroDivisors S
  let V := Algebra.algebraMapSubmonoid A U
  let K := Localization V
  have : IsLocalization V (F ⊗[S] A) := by dsimp [V, U]; infer_instance
  let eK := IsLocalization.algEquiv V K (F ⊗[S] A)
  let _ : Algebra K (F ⊗[S] A) := eK.toRingEquiv.toRingHom.toAlgebra
  let _ : Algebra K B := Algebra.compHom B eK.toRingEquiv.toRingHom
  have : IsScalarTower K (F ⊗[S] A) B := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A K B := .of_algebraMap_eq fun x ↦ by
    rw [Algebra.compHom_algebraMap_eq, RingHom.comp_apply]
    exact (eK.commutes x).symm ▸ IsScalarTower.algebraMap_apply A (F ⊗[S] A) B x
  -- Spread the finite étale cover to one principal open.
  obtain ⟨⟨_, d, hd, rfl⟩, C, _, _, hEt, hFin, ⟨eB⟩⟩ :=
    exists_finite_etale_localization_model_of_generic_cover (B := B) V
      (AlgEquiv.ofCommutes eK.toRingEquiv fun _ ↦ rfl)
  let a := algebraMap S A d
  let Af := Localization.Away a
  let v : V := ⟨a, d, hd, rfl⟩
  let _ : Algebra Af K :=
    (IsLocalization.Away.lift (S := Af) a (IsLocalization.map_units K v)).toAlgebra
  have : IsScalarTower A Af K := .of_algebraMap_eq fun x ↦
    (IsLocalization.Away.lift_eq a (IsLocalization.map_units K v) x).symm
  let _ : Algebra A C := Algebra.compHom C (algebraMap A Af)
  let _ : Algebra S C := Algebra.compHom C (algebraMap S A)
  have : IsScalarTower A Af C := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower S A C := .of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra C B := (eB.symm.toRingEquiv.toRingHom.comp
    (algebraMap C (K ⊗[Af] C))).toAlgebra
  have hCB (x : C) : eB (algebraMap C B x) = algebraMap C (K ⊗[Af] C) x :=
    eB.apply_symm_apply _
  have : IsScalarTower A C B := .of_algebraMap_eq fun x ↦ eB.injective (by
    calc
      eB (algebraMap A B x) = algebraMap K _ (algebraMap A K x) := by
        rw [IsScalarTower.algebraMap_apply A K B, eB.commutes]
      _ = algebraMap Af _ (algebraMap A Af x) := by
        simp only [← IsScalarTower.algebraMap_apply]
      _ = eB (algebraMap C B (algebraMap A C x)) := by
        rw [hCB]
        simpa only [← IsScalarTower.algebraMap_apply] using
          IsScalarTower.algebraMap_apply Af C (K ⊗[Af] C) (algebraMap A Af x))
  have : IsScalarTower S C B := .of_algebraMap_eq fun x ↦ by
    simpa only [← IsScalarTower.algebraMap_apply S A B, ← IsScalarTower.algebraMap_apply S A C]
      using IsScalarTower.algebraMap_apply A C B (algebraMap S A x)
  -- Injectivity descends from the faithfully flat cover of the generic fibre.
  have hAfK := model_algebraMap_away_injective eK a
  have hinjKB : Function.Injective (algebraMap K B) :=
    (FaithfulSMul.algebraMap_injective (F ⊗[S] A) B).comp eK.injective
  have hinj : Function.Injective (algebraMap Af C) := by
    intro x y heq
    have hmap (z : Af) : algebraMap C (K ⊗[Af] C) (algebraMap Af C z) =
        algebraMap K (K ⊗[Af] C) (algebraMap Af K z) :=
      (IsScalarTower.algebraMap_apply Af C (K ⊗[Af] C) z).symm.trans
        (IsScalarTower.algebraMap_apply Af K (K ⊗[Af] C) z)
    have h := congrArg (fun z : C ↦ algebraMap C (K ⊗[Af] C) z) heq
    simp only [hmap] at h
    exact hAfK (hinjKB (eB.injective (by simpa only [eB.commutes] using h)))
  -- Transport the localization at the generic denominators to the cover.
  have : IsLocalization (Algebra.algebraMapSubmonoid Af V) K :=
    IsLocalization.isLocalization_of_submonoid_le Af K (.powers a) V
      (Submonoid.powers_le.mpr v.property)
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid C U) (K ⊗[Af] C) := by
    have hloc₀ : IsLocalization (Algebra.algebraMapSubmonoid C
        (Algebra.algebraMapSubmonoid Af V)) (K ⊗[Af] C) := inferInstance
    rwa [Algebra.algebraMapSubmonoid_map_map, Algebra.algebraMapSubmonoid_map_map] at hloc₀
  have : IsLocalization (Algebra.algebraMapSubmonoid C U) B :=
    IsLocalization.isLocalization_of_algEquiv _
      (AlgEquiv.ofCommutes eB.symm.toRingEquiv fun _ ↦ rfl)
  let cC := c.baseChange (KaehlerDifferential.D S C)
    ((KaehlerDifferential.map S S A C).liftBaseChange C) (fun a ↦ by simp)
  -- Localize the pulled-back connection on C to clear the horizontal denominators.
  have : Algebra.FormallyEtale S F := .of_isLocalization U
  have : Algebra.FormallyEtale C B :=
    .of_isLocalization (Algebra.algebraMapSubmonoid C U)
  let φ := LinearEquiv.ofBijective ((KaehlerDifferential.map S F C B).liftBaseChange B)
    (KaehlerDifferential.liftBaseChange_map_bijective_of_formallyEtale S F C B)
  have hφ (a : C) : φ.toLinearMap ((1 : B) ⊗ₜ[C] KaehlerDifferential.D S C a) =
      KaehlerDifferential.D F B (algebraMap C B a) := by simp [φ]
  have hsp := (c.isHorizontal_cancelBaseChange_symm_kaehler
    (S := S) (B := C) (T := F) (C := B)).span_horizontal_eq_top_of_surjective
      (AlgebraTensorModule.cancelBaseChange A C B B M).symm.surjective h
  have hU (s : C) (hs : s ∈ Algebra.algebraMapSubmonoid C U) :
      KaehlerDifferential.D S C s = 0 := by
    obtain ⟨a, _, rfl⟩ := hs
    simp
  -- The linear equivalence has the original base-change map as its linear map.
  change Submodule.span B
    {x | cC.baseChange (KaehlerDifferential.D F B) φ.toLinearMap hφ x = 0} = ⊤ at hsp
  obtain ⟨⟨_, ⟨e, he, rfl⟩⟩, hhor⟩ := cC.exists_smul_mem_span_of_baseChange_span_eq_top
    (KaehlerDifferential.D F B) φ hφ _ hU hsp
  exact ⟨d, e, nonZeroDivisors.ne_zero hd, nonZeroDivisors.ne_zero he,
    C, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, hFin, hEt, hinj, hhor⟩

/-- Let `M` be finite over a torsion-free `S`-algebra `A` and let `F` be the fraction
field of `S`. Suppose that a finite étale faithfully flat cover of `F ⊗[S] A`, with compatible
scalar towers, makes horizontal sections span the pulled-back connection. Then there is a
nonzero scalar of `S` such that p-curvature vanishes along every derivation of any fibre of
exponential characteristic `p` where that scalar is invertible. -/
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
  obtain ⟨d, e, hd, he, C, _, _, _, _, _, _, hFin, hEt, hinj, hhor⟩ :=
    exists_finite_etale_model_of_trivialization c h
  have : IsDomain S := (IsFractionRing.isDomain_iff_isField (R := S) (K := F)).2
    (Field.toIsField F)
  refine ⟨d * e, mul_ne_zero hd he, fun T _ _ hT p _ D ↦ ?_⟩
  exact pCurvature_eq_zero_of_finite_model c hinj hhor hT p D

end Descent

variable [Algebra.FiniteType ℤ S]

/-- Let a finite module with connection be defined over a torsion-free algebra over
a finite-type ℤ-algebra. Suppose that a finite étale faithfully flat cover over the
base ring's fraction field makes horizontal sections span the pulled-back module.
There is a principal open on which each maximal residue field is finite of prime
characteristic. Every nonzero fibre has that exponential characteristic and
vanishing p-curvature for every derivation. -/
theorem exists_pCurvature_eq_zero_at_maximal_of_finiteEtale_trivialization
    (c : ModuleConnection (KaehlerDifferential.D S A) M)
    (h : Submodule.span B
      {x : B ⊗[A] M | c.baseChange (KaehlerDifferential.D F B)
        ((KaehlerDifferential.map S F A B).liftBaseChange B) (fun a ↦ by simp) x = 0} = ⊤) :
    ∃ f : S, f ≠ 0 ∧ ∀ (m : Ideal (Localization.Away f)) [m.IsMaximal],
      -- Elaborate with the ring projections and inline the aliases in the theorem type.
      let +zeta k := Localization.Away f ⧸ m
      letI +zeta : CommSemiring k := (inferInstance : CommRing k).toCommSemiring
      let +zeta Ak := k ⊗[S] A
      letI +zeta : CommSemiring Ak := (inferInstance : CommRing Ak).toCommSemiring
      letI +zeta : AddCommMonoid Ak := (inferInstance : AddCommGroup Ak).toAddCommMonoid
      Finite k ∧ ∃ p : ℕ, p.Prime ∧ CharP k p ∧
        ∀ [Nontrivial Ak], ExpChar Ak p ∧
          ∀ [ExpChar Ak p] (D : Derivation k Ak Ak),
            pCurvature (R := k) (A := Ak) (M := Ak ⊗[A] M)
              (c.baseChange (S := k) (B := Ak) (Ω' := Ω[Ak⁄k]) (KaehlerDifferential.D k Ak)
                (by exact LinearMap.liftBaseChange Ak (KaehlerDifferential.map S k A Ak))
                (fun a ↦ by simp)) p D = 0 := by
  obtain ⟨f, hf, hall⟩ := exists_pCurvature_eq_zero_of_finiteEtale_trivialization c h
  refine ⟨f, hf, fun m _ ↦ ?_⟩
  let Sf := Localization.Away f
  let k := Sf ⧸ m
  have : Algebra.FinitePresentation S Sf := IsLocalization.Away.finitePresentation f
  have : Algebra.FiniteType ℤ Sf :=
    Algebra.FiniteType.trans (show Algebra.FiniteType ℤ S from inferInstance)
      (show Algebra.FiniteType S Sf from inferInstance)
  obtain ⟨p, hp, hc⟩ := m.exists_prime_charP_quotient_of_isMaximal_of_finiteType_int
  refine ⟨m.finite_quotient_of_isMaximal_of_finiteType_int, p, hp, hc, ?_⟩
  intro _
  let := Ideal.Quotient.field m
  have : ExpChar k p := .prime hp
  have hexp : ExpChar (k ⊗[S] A) p :=
    expChar_of_injective_algebraMap (algebraMap k (k ⊗[S] A)).injective p
  refine ⟨hexp, ?_⟩
  intro _ D
  have hun : IsUnit (algebraMap S k f) := by
    rw [IsScalarTower.algebraMap_apply S Sf k]
    exact (IsLocalization.Away.algebraMap_isUnit f).map (algebraMap Sf k)
  exact hall k hun p D

end Model

end TauCeti.ModuleConnection
