/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.Unramified.Finite
import TauCeti.RingTheory.Kaehler.FormallyEtale
import TauCeti.RingTheory.MvPolynomial.OrderAt

/-!
# Infinitesimal lifting criterion for étale coordinates

For a commutative ring `k`, a `k`-algebra `R`, and `x : ι → R`, we characterize formal étaleness
and étaleness of `MvPolynomial.aeval (R := k) x : k[X_i] →+* R` via unique square-zero lifting with
prescribed lifts of `x i` (`RingHom.FormallyEtale.existsUnique_algHom_aeval`,
`TauCeti.formallyEtale_aeval_iff`, `TauCeti.etale_aeval_iff`), together with uniqueness modulo
nilpotent kernels (`RingHom.FormallyUnramified.algHom_ext_aeval`) and scalar-shift invariance
(`RingHom.FormallyEtale.aeval_add_algebraMap`, `RingHom.Etale.aeval_add_algebraMap`). For trivial
square-zero extensions `A ⊕ M → A`, the lift with prescribed second components at the coordinates
is `RingHom.FormallyEtale.existsUnique_algHom_trivSqZeroExt_aeval`.

Coordinates `x` of `R` and `y` of `S` give coordinates `xᵢ ⊗ 1`, `1 ⊗ yⱼ` of `R ⊗[k] S`, formally
étale, finitely presented or étale if `x` and `y` are (`RingHom.FormallyEtale.aeval_sumElim_tmul`,
`RingHom.FinitePresentation.aeval_sumElim_tmul`, `RingHom.Etale.aeval_sumElim_tmul`). Finitely many
étale coordinates make `R` finitely presented (`RingHom.Etale.finitePresentation_of_aeval`). For
formally unramified coordinates of a finite type algebra, a map out of `R ⊗[k] R` equalizes the two
inclusions exactly when it sends a fixed element to a unit and kills every `xᵢ ⊗ 1 - 1 ⊗ xᵢ`
(`RingHom.FormallyUnramified.exists_comp_includeLeft_eq_iff`).

## Attribution

Adapted from `New.Variety.etale_polyEval_iff`, `New.Variety.EtaleChart.lift_unique`, and
`New.Variety.EtaleChart.etale_polyEval_coordinate_add_ite` in
`grh/src/Lib/General/Geometry/EtaleCharts.lean` of grh-lean
(commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized to arbitrary `ι`, nilpotent kernels, `[Algebra.FinitePresentation k R]`, and arbitrary
scalar shifts.

The results on tensor products and on the diagonal are adapted from
`New.Variety.EtaleChart.prod` and `New.Variety.EtaleChart.exists_eq_iff_coordinate_eq` in
`src/Lib/General/Geometry/EtaleCharts.lean` of `leanprover-community/riemann-hypothesis` at commit
`bc0e48a9c6` (Apache 2.0, Copyright 2026 Anthropic, PBC), stated for arbitrary coordinate families.
-/

public section

universe u v w v' w'

open MvPolynomial RingHom
open scoped TensorProduct

section Coordinates

variable {k : Type u} [CommRing k] {R : Type v} [CommRing R] [Algebra k R]
  {ι : Type w} {x : ι → R}

/-- Upgrade a `k`-algebra map `u : R →ₐ[k] B` sending `x i ↦ algebraMap (MvPolynomial ι k) B (X i)`
to an `MvPolynomial ι k`-algebra map when `R` carries the `aeval x` algebra structure. -/
private def liftToMvPolynomial {B : Type*} [CommRing B] [Algebra k B]
    [Algebra (MvPolynomial ι k) B] [IsScalarTower k (MvPolynomial ι k) B]
    (u : R →ₐ[k] B) (hu : ∀ i, u (x i) = algebraMap (MvPolynomial ι k) B (X i)) :
    letI : Algebra (MvPolynomial ι k) R := (aeval (R := k) x).toRingHom.toAlgebra
    R →ₐ[MvPolynomial ι k] B :=
  letI : Algebra (MvPolynomial ι k) R := (aeval (R := k) x).toRingHom.toAlgebra
  { u.toRingHom with
    commutes' := fun p ↦ by
      rw [algebraMap_toAlgebra]
      exact AlgHom.congr_fun
        (MvPolynomial.algHom_ext (f := u.comp (aeval (R := k) x))
          (g := IsScalarTower.toAlgHom k (MvPolynomial ι k) B) fun i ↦ by simp [hu i]) p }

private theorem liftToMvPolynomial_apply {B : Type*} [CommRing B] [Algebra k B]
    [Algebra (MvPolynomial ι k) B] [IsScalarTower k (MvPolynomial ι k) B]
    (u : R →ₐ[k] B) (hu : ∀ i, u (x i) = algebraMap (MvPolynomial ι k) B (X i)) (r : R) :
    liftToMvPolynomial (x := x) u hu r = u r :=
  rfl

/-- If `MvPolynomial.aeval x` is formally unramified, two `k`-algebra maps `R →ₐ[k] B` agreeing
modulo a nilpotent kernel and on every `x i` are equal. -/
theorem RingHom.FormallyUnramified.algHom_ext_aeval
    (hx : (aeval (R := k) x).toRingHom.FormallyUnramified)
    {A B : Type*} [Ring A] [CommRing B] [Algebra k A] [Algebra k B]
    {π : B →ₐ[k] A} (hπ_nil : IsNilpotent (ker π.toRingHom))
    {s t : R →ₐ[k] B} (h_comp : π.comp s = π.comp t)
    (h_coord : ∀ i : ι, s (x i) = t (x i)) : s = t := by
  algebraize [(aeval (R := k) x).toRingHom, (aeval (R := k) fun i ↦ t (x i)).toRingHom]
  have : Algebra.FormallyUnramified (MvPolynomial ι k) R := formallyUnramified_algebraMap.1 hx
  let s' : R →ₐ[MvPolynomial ι k] B := liftToMvPolynomial s fun i ↦ by
    simpa [algebraMap_toAlgebra] using h_coord i
  let t' : R →ₐ[MvPolynomial ι k] B := liftToMvPolynomial t fun i ↦ by
    simp [algebraMap_toAlgebra]
  have heq : s' = t' := Algebra.FormallyUnramified.ext' π.toRingHom hπ_nil s' t' fun r ↦ by
    simpa [s', t', liftToMvPolynomial_apply] using AlgHom.congr_fun h_comp r
  exact AlgHom.ext fun r ↦ by
    simpa [s', t', liftToMvPolynomial_apply] using AlgHom.congr_fun heq r

/-- If `MvPolynomial.aeval x` is formally étale, every `k`-algebra map `R →ₐ[k] A` lifts uniquely
along any surjection `B →ₐ[k] A` with nilpotent kernel once lifts of `x i` are prescribed. -/
theorem RingHom.FormallyEtale.existsUnique_algHom_aeval
    (hx : (aeval (R := k) x).toRingHom.FormallyEtale)
    {A B : Type*} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    {π : B →ₐ[k] A} (hπ_surj : Function.Surjective π) (hπ_nil : IsNilpotent (ker π.toRingHom))
    (ζ : R →ₐ[k] A) (b : ι → B) (hb : ∀ i : ι, π (b i) = ζ (x i)) :
    ∃! s : R →ₐ[k] B, π.comp s = ζ ∧ ∀ i : ι, s (x i) = b i := by
  algebraize [(aeval (R := k) x).toRingHom, (aeval (R := k) b).toRingHom,
    (aeval (R := k) fun i ↦ π (b i)).toRingHom]
  have : Algebra.FormallyEtale (MvPolynomial ι k) R := formallyEtale_algebraMap.1 hx
  let π' : B →ₐ[MvPolynomial ι k] A :=
    liftToMvPolynomial (x := b) π fun i ↦ by simp [algebraMap_toAlgebra]
  let ζ' : R →ₐ[MvPolynomial ι k] A :=
    liftToMvPolynomial ζ fun i ↦ by simpa [algebraMap_toAlgebra] using (hb i).symm
  let s := Algebra.FormallySmooth.liftOfSurjective ζ' π' hπ_surj hπ_nil
  have hs_comp : π.comp (s.restrictScalars k) = ζ := AlgHom.ext fun r ↦ by
    simpa [π', ζ', liftToMvPolynomial_apply] using
      Algebra.FormallySmooth.liftOfSurjective_apply ζ' π' hπ_surj hπ_nil r
  have hs_coord (i : ι) : s.restrictScalars k (x i) = b i := by
    simpa [algebraMap_toAlgebra] using s.commutes (X i)
  refine ⟨s.restrictScalars k, ⟨hs_comp, hs_coord⟩, fun t ⟨ht_comp, ht_coord⟩ ↦
    RingHom.FormallyUnramified.algHom_ext_aeval (formallyUnramified_algebraMap.2 inferInstance)
      hπ_nil (ht_comp.trans hs_comp.symm) fun i ↦ (ht_coord i).trans (hs_coord i).symm⟩

/-- **Lifting to a trivial square-zero extension.** If `MvPolynomial.aeval x` is formally étale,
every `k`-algebra map `ζ : R →ₐ[k] A` has exactly one lift `s : R →ₐ[k] A ⊕ M` along the
projection with prescribed second components `s (x i) = (ζ (x i), v i)`. -/
theorem RingHom.FormallyEtale.existsUnique_algHom_trivSqZeroExt_aeval
    (hx : (aeval (R := k) x).toRingHom.FormallyEtale)
    {A M : Type*} [CommRing A] [Algebra k A] [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M]
    [IsCentralScalar A M] [Module k M] [IsScalarTower k A M] (ζ : R →ₐ[k] A) (v : ι → M) :
    ∃! s : R →ₐ[k] TrivSqZeroExt A M, (TrivSqZeroExt.fstHom k A M).comp s = ζ ∧
      ∀ i, s (x i) = TrivSqZeroExt.inl (ζ (x i)) + TrivSqZeroExt.inr (v i) := by
  have hker : ker (TrivSqZeroExt.fstHom k A M).toRingHom = TrivSqZeroExt.kerIdeal A M := by
    ext y
    simp [TrivSqZeroExt.kerIdeal]
  exact hx.existsUnique_algHom_aeval (fun a ↦ ⟨.inl a, TrivSqZeroExt.fst_inl M a⟩)
    ⟨2, hker ▸ TrivSqZeroExt.kerIdeal_sq A M⟩ ζ _ fun i ↦ by simp

/-- `MvPolynomial.aeval x` is formally étale iff every `k`-algebra map lifts uniquely along
square-zero extensions with prescribed lifts of `x i`. -/
theorem TauCeti.formallyEtale_aeval_iff :
    (aeval (R := k) x).toRingHom.FormallyEtale ↔
      ∀ ⦃A B : Type (max u v w)⦄ [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
        (π : B →ₐ[k] A), Function.Surjective π → ker π.toRingHom ^ 2 = ⊥ →
        ∀ (ζ : R →ₐ[k] A) (b : ι → B), (∀ i : ι, π (b i) = ζ (x i)) →
          ∃! s : R →ₐ[k] B, π.comp s = ζ ∧ ∀ i : ι, s (x i) = b i := by
  refine ⟨fun hx _ _ _ _ _ _ _ hsurj hsq ζ b hb ↦
    hx.existsUnique_algHom_aeval hsurj ⟨2, hsq⟩ ζ b hb, fun h_lift ↦ ?_⟩
  algebraize [(aeval (R := k) x).toRingHom]
  suffices Algebra.FormallyEtale (MvPolynomial ι k) R from formallyEtale_algebraMap.2 this
  rw [Algebra.FormallyEtale.iff_comp_bijective]
  intro B _ _ I hI; rw [Function.bijective_iff_existsUnique]; intro ζ
  algebraize [(algebraMap (MvPolynomial ι k) B).comp C]
  have hsq : ker (Ideal.Quotient.mkₐ k I).toRingHom ^ 2 = ⊥ := by simp [hI]
  have hvar (i : ι) : Ideal.Quotient.mkₐ k I (algebraMap (MvPolynomial ι k) B (X i)) = ζ (x i) := by
    simpa [algebraMap_toAlgebra] using (ζ.commutes (X i)).symm
  obtain ⟨s, ⟨hs, hsx⟩, huniq⟩ := h_lift (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
    hsq (ζ.restrictScalars k) (fun i ↦ algebraMap (MvPolynomial ι k) B (X i)) hvar
  let s' : R →ₐ[MvPolynomial ι k] B := liftToMvPolynomial s hsx
  have hs'_rest : s'.restrictScalars k = s := AlgHom.ext (liftToMvPolynomial_apply s hsx)
  refine ⟨s', AlgHom.ext fun r ↦ by
      simpa [s', liftToMvPolynomial_apply] using AlgHom.congr_fun hs r,
    fun t ht ↦ ?_⟩
  have ht_rest : t.restrictScalars k = s := huniq (t.restrictScalars k)
    ⟨AlgHom.ext fun r ↦ by simpa using AlgHom.congr_fun ht r, fun i ↦ by
      simpa [algebraMap_toAlgebra] using t.commutes (X i)⟩
  exact AlgHom.restrictScalars_injective k (ht_rest.trans hs'_rest.symm)

/-- For a finitely presented `k`-algebra `R`, `MvPolynomial.aeval x` is étale iff every
`k`-algebra map lifts uniquely along square-zero extensions with prescribed lifts of `x i`. -/
theorem TauCeti.etale_aeval_iff [Algebra.FinitePresentation k R] :
    (aeval (R := k) x).toRingHom.Etale ↔
      ∀ ⦃A B : Type (max u v w)⦄ [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
        (π : B →ₐ[k] A), Function.Surjective π → ker π.toRingHom ^ 2 = ⊥ →
        ∀ (ζ : R →ₐ[k] A) (b : ι → B), (∀ i : ι, π (b i) = ζ (x i)) →
          ∃! s : R →ₐ[k] B, π.comp s = ζ ∧ ∀ i : ι, s (x i) = b i := by
  algebraize [(aeval (R := k) x).toRingHom]
  rw [← TauCeti.formallyEtale_aeval_iff]
  refine ⟨fun hx ↦ formallyEtale_algebraMap.2 (etale_algebraMap.1 hx).formallyEtale, fun hx ↦ ?_⟩
  have : Algebra.FormallyEtale (MvPolynomial ι k) R := formallyEtale_algebraMap.1 hx
  have := Module.Basis.finitePresentation_mvPolynomial <|
    ((KaehlerDifferential.mvPolynomialBasis k ι).baseChange R).map
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (MvPolynomial ι k) R)
  exact etale_algebraMap.2 ⟨inferInstance, inferInstance⟩

/-- Shifting formally étale coordinates `x : ι → R` by scalars `c : ι → k` yields formally étale
coordinates. -/
theorem RingHom.FormallyEtale.aeval_add_algebraMap
    (hx : (aeval (R := k) x).toRingHom.FormallyEtale) (c : ι → k) :
    (aeval (R := k) fun i ↦ x i + algebraMap k R (c i)).toRingHom.FormallyEtale := by
  rw [← aeval_comp_taylor]
  have hbij : Function.Bijective (taylor c).toRingHom :=
    coe_taylorEquiv c ▸ (taylorEquiv c).bijective
  -- `RingHom.FormallyEtale f` is by definition `Algebra.FormallyEtale` for `f.toAlgebra`, so we
  -- pass that instance explicitly. Here `algebraize` cannot be used: `MvPolynomial ι k` is already
  -- an algebra over itself via `Algebra.id`, which `algebraMap` would pick up instead.
  have he : (taylor c).toRingHom.FormallyEtale :=
    @Algebra.Etale.formallyEtale _ _ _ _ (taylor c).toRingHom.toAlgebra
      (RingHom.Etale.of_bijective hbij)
  exact he.comp hx

/-- Shifting étale coordinates `x : ι → R` by scalars `c : ι → k` yields étale coordinates. -/
theorem RingHom.Etale.aeval_add_algebraMap
    (hx : (aeval (R := k) x).toRingHom.Etale) (c : ι → k) :
    (aeval (R := k) fun i ↦ x i + algebraMap k R (c i)).toRingHom.Etale := by
  rw [← aeval_comp_taylor]
  have hbij : Function.Bijective (taylor c).toRingHom :=
    coe_taylorEquiv c ▸ (taylorEquiv c).bijective
  rw [etale_iff_formallyUnramified_and_smooth] at hx ⊢
  exact ⟨(RingHom.Etale.of_bijective hbij).formallyUnramified.comp hx.1,
    (RingHom.Smooth.of_bijective hbij).comp hx.2⟩

end Coordinates

section Products

variable {k : Type u} [CommRing k] {R : Type v} [CommRing R] [Algebra k R]
  {ι : Type w} {x : ι → R}

/-- A `k`-algebra with finitely many étale coordinates is finitely presented over `k`. -/
theorem RingHom.Etale.finitePresentation_of_aeval [_root_.Finite ι]
    (hx : (aeval (R := k) x).toRingHom.Etale) : Algebra.FinitePresentation k R := by
  algebraize [(aeval (R := k) x).toRingHom]
  have : Algebra.FinitePresentation (MvPolynomial ι k) R :=
    (etale_algebraMap.1 hx).finitePresentation
  exact Algebra.FinitePresentation.trans k (MvPolynomial ι k) R

variable {S : Type v'} [CommRing S] [Algebra k S] {κ : Type w'} {y : κ → S}

/-- If `x` and `y` are formally étale coordinates of `R` and `S`, then the `xᵢ ⊗ 1` followed by the
`1 ⊗ yⱼ` are formally étale coordinates of `R ⊗[k] S`. -/
theorem RingHom.FormallyEtale.aeval_sumElim_tmul
    (hx : (aeval (R := k) x).toRingHom.FormallyEtale)
    (hy : (aeval (R := k) y).toRingHom.FormallyEtale) :
    (aeval (R := k) (Sum.elim (fun i ↦ x i ⊗ₜ[k] (1 : S)) fun j ↦ (1 : R) ⊗ₜ[k] y j)).toRingHom
      |>.FormallyEtale := by
  refine TauCeti.formallyEtale_aeval_iff.2 fun A B _ _ _ _ π hπ hsq ζ v hv ↦ ?_
  -- Lift the restrictions of `ζ` to `R` and `S` separately, then take their product.
  obtain ⟨sa, ⟨hsa, hsa'⟩, hsa_uniq⟩ := hx.existsUnique_algHom_aeval hπ ⟨2, hsq⟩
    (ζ.comp Algebra.TensorProduct.includeLeft) (fun i ↦ v (.inl i)) fun i ↦ by
      simpa using hv (.inl i)
  obtain ⟨sb, ⟨hsb, hsb'⟩, hsb_uniq⟩ := hy.existsUnique_algHom_aeval hπ ⟨2, hsq⟩
    (ζ.comp Algebra.TensorProduct.includeRight) (fun j ↦ v (.inr j)) fun j ↦ by
      simpa using hv (.inr j)
  refine ⟨Algebra.TensorProduct.productMap sa sb, ⟨?_, ?_⟩, fun t ⟨ht, ht'⟩ ↦ ?_⟩
  · refine Algebra.TensorProduct.ext' fun r s ↦ ?_
    have h1 := AlgHom.congr_fun hsa r
    have h2 := AlgHom.congr_fun hsb s
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply] at h1 h2
    rw [AlgHom.comp_apply, Algebra.TensorProduct.productMap_apply_tmul, map_mul, h1, h2, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  · rintro (i | j)
    · simpa using hsa' i
    · simpa using hsb' j
  · refine Algebra.TensorProduct.ext ?_ ?_
    · rw [Algebra.TensorProduct.productMap_left]
      exact hsa_uniq _ ⟨by rw [← AlgHom.comp_assoc, ht], fun i ↦ by simpa using ht' (.inl i)⟩
    · have h := hsb_uniq (t.comp Algebra.TensorProduct.includeRight) ⟨?_, fun j ↦ ?_⟩
      · ext s
        simpa using AlgHom.congr_fun h s
      · ext s
        simpa using AlgHom.congr_fun ht (1 ⊗ₜ s)
      · simpa using ht' (.inr j)

/-- A presentation of `R` over `k[X_i]`, for `aeval x` finitely presented, as a map of
`k`-algebras. -/
private theorem exists_presentation_aeval
    (hx : (aeval (R := k) x).toRingHom.FinitePresentation) :
    ∃ (n : ℕ) (f : MvPolynomial (Fin n) (MvPolynomial ι k) →ₐ[k] R),
      Function.Surjective f ∧ (ker f.toRingHom).FG ∧ ∀ i, f (C (X i)) = x i := by
  algebraize [(aeval (R := k) x).toRingHom]
  obtain ⟨n, f, hf, hf'⟩ := Algebra.FinitePresentation.out (R := MvPolynomial ι k) (A := R)
  exact ⟨n, f.restrictScalars k, hf, hf', fun i ↦ (f.commutes (X i)).trans (aeval_X x i)⟩

/-- If the maps from the polynomial rings given by `x : ι → R` and `y : κ → S` are finitely
presented, then so is the one given by the `xᵢ ⊗ 1` followed by the `1 ⊗ yⱼ` in `R ⊗[k] S`. -/
theorem RingHom.FinitePresentation.aeval_sumElim_tmul
    (hx : (aeval (R := k) x).toRingHom.FinitePresentation)
    (hy : (aeval (R := k) y).toRingHom.FinitePresentation) :
    (aeval (R := k) (Sum.elim (fun i ↦ x i ⊗ₜ[k] (1 : S)) fun j ↦ (1 : R) ⊗ₜ[k] y j)).toRingHom
      |>.FinitePresentation := by
  -- Tensor a presentation of `R` over `k[X_i]` with a presentation of `S` over `k[Y_j]`.
  obtain ⟨n, f, hf, hf', hfx⟩ := exists_presentation_aeval hx
  obtain ⟨m, g, hg, hg', hgy⟩ := exists_presentation_aeval hy
  let F := Algebra.TensorProduct.map f g
  have hF : RingHom.FinitePresentation (B := R ⊗[k] S)
      (A := MvPolynomial (Fin n) (MvPolynomial ι k) ⊗[k] MvPolynomial (Fin m) (MvPolynomial κ k))
      F.toRingHom := by
    refine .of_surjective _ (TensorProduct.map_surjective hf hg) ?_
    exact Algebra.TensorProduct.map_ker f g hf hg ▸
      Submodule.FG.sup (Ideal.FG.map hf' _) (Ideal.FG.map hg' _)
  let e : MvPolynomial (Fin n ⊕ Fin m) (MvPolynomial (ι ⊕ κ) k) ≃ₐ[k]
      MvPolynomial (Fin n) (MvPolynomial ι k) ⊗[k] MvPolynomial (Fin m) (MvPolynomial κ k) :=
    (sumAlgEquiv k _ _).symm.trans <| (renameEquiv k (Equiv.sumSumSumComm _ _ _ _)).trans <|
      (tensorEquivSum k _ _ k).symm.trans <|
        Algebra.TensorProduct.congr (sumAlgEquiv k _ _) (sumAlgEquiv k _ _)
  have hz : aeval (R := k) (Sum.elim (fun i ↦ x i ⊗ₜ[k] (1 : S)) fun j ↦ (1 : R) ⊗ₜ[k] y j) =
      (F.comp e.toAlgHom).comp (IsScalarTower.toAlgHom k (MvPolynomial (ι ⊕ κ) k) _) := by
    refine MvPolynomial.algHom_ext ?_
    rintro (i | j)
    · have h : (tensorEquivSum k (Fin n ⊕ ι) (Fin m ⊕ κ) k).symm (X (.inl (.inr i))) =
          X (.inr i) ⊗ₜ 1 := (AlgEquiv.symm_apply_eq _).2 (by simp)
      simp [F, e, algebraMap_eq, h, hfx]
    · have h : (tensorEquivSum k (Fin n ⊕ ι) (Fin m ⊕ κ) k).symm (X (.inr (.inr j))) =
          1 ⊗ₜ X (.inr j) := (AlgEquiv.symm_apply_eq _).2 (by simp)
      simp [F, e, algebraMap_eq, h, hgy]
  rw [hz]
  exact (hF.comp (.of_bijective e.bijective)).comp (finitePresentation_algebraMap.2 inferInstance)

/-- If `x` and `y` are étale coordinates of `R` and `S`, then the `xᵢ ⊗ 1` followed by the `1 ⊗ yⱼ`
are étale coordinates of `R ⊗[k] S`. -/
theorem RingHom.Etale.aeval_sumElim_tmul
    (hx : (aeval (R := k) x).toRingHom.Etale) (hy : (aeval (R := k) y).toRingHom.Etale) :
    (aeval (R := k) (Sum.elim (fun i ↦ x i ⊗ₜ[k] (1 : S)) fun j ↦ (1 : R) ⊗ₜ[k] y j)).toRingHom
      |>.Etale := by
  have h := RingHom.FormallyEtale.aeval_sumElim_tmul hx.formallyEtale hy.formallyEtale
  have h' := RingHom.FinitePresentation.aeval_sumElim_tmul hx.finitePresentation
    hy.finitePresentation
  algebraize [(aeval (R := k)
    (Sum.elim (fun i ↦ x i ⊗ₜ[k] (1 : S)) fun j ↦ (1 : R) ⊗ₜ[k] y j)).toRingHom]
  exact etale_algebraMap.2 ⟨formallyEtale_algebraMap.1 h, finitePresentation_algebraMap.1 h'⟩

end Products

section Diagonal

variable {k : Type u} [CommRing k] {R : Type v} [CommRing R] [Algebra k R]
  {ι : Type w} {x : ι → R}

/-- If `x` are formally unramified coordinates of a finite type `k`-algebra `R`, there is
`e ∈ R ⊗[k] R` such that a `k`-algebra map `χ` out of `R ⊗[k] R` equalizes the two inclusions
`R → R ⊗[k] R` exactly when `χ e` is a unit and `χ` kills `xᵢ ⊗ 1 - 1 ⊗ xᵢ` for every `i`. -/
theorem RingHom.FormallyUnramified.exists_comp_includeLeft_eq_iff [Algebra.FiniteType k R]
    (hx : (aeval (R := k) x).toRingHom.FormallyUnramified) :
    ∃ e : R ⊗[k] R, ∀ {C : Type w'} [CommRing C] [Algebra k C] (χ : R ⊗[k] R →ₐ[k] C),
      χ.comp Algebra.TensorProduct.includeLeft = χ.comp Algebra.TensorProduct.includeRight ↔
        IsUnit (χ e) ∧ ∀ i, χ (x i ⊗ₜ 1 - 1 ⊗ₜ x i) = 0 := by
  algebraize [(aeval (R := k) x).toRingHom]
  have : Algebra.FormallyUnramified (MvPolynomial ι k) R := formallyUnramified_algebraMap.1 hx
  have : Algebra.FiniteType (MvPolynomial ι k) R :=
    .of_restrictScalars_finiteType k (MvPolynomial ι k) R
  -- `R` is unramified over the polynomial ring of its coordinates, and `e` lifts the element
  -- `Algebra.FormallyUnramified.elem` of `R ⊗ R` over that polynomial ring.
  obtain ⟨T, hT⟩ := TensorProduct.exists_finset
    (Algebra.FormallyUnramified.elem (MvPolynomial ι k) R)
  refine ⟨∑ j ∈ T, j.1 ⊗ₜ[k] j.2, fun {C} _ _ χ ↦ ?_⟩
  set p := χ.comp Algebra.TensorProduct.includeLeft with hp
  set q := χ.comp (Algebra.TensorProduct.includeRight (R := k) (A := R)) with hq
  have htmul (r s : R) : χ (r ⊗ₜ s) = p r * q s := by
    rw [hp, hq, AlgHom.comp_apply, AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul]
  have hsum : χ (∑ j ∈ T, j.1 ⊗ₜ[k] j.2) = ∑ j ∈ T, p j.1 * q j.2 := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ htmul _ _
  have hcoord : (∀ i, χ (x i ⊗ₜ 1 - 1 ⊗ₜ x i) = 0) ↔ ∀ i, p (x i) = q (x i) := by
    simp only [map_sub, htmul, map_one, mul_one, one_mul, sub_eq_zero]
  rw [hsum, hcoord]
  constructor
  · intro h
    refine ⟨?_, fun i ↦ by rw [h]⟩
    -- For `p = q` the sum is the image under `p` of the product of `elem`, which is `1`.
    have h1 : ∑ j ∈ T, p j.1 * q j.2 = p (Algebra.TensorProduct.lmul' (MvPolynomial ι k)
        (Algebra.FormallyUnramified.elem (MvPolynomial ι k) R)) := by
      rw [hT, map_sum, map_sum, ← h]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Algebra.TensorProduct.lmul'_apply_tmul, map_mul]
    rw [h1, Algebra.FormallyUnramified.lmul_elem, map_one]
    exact isUnit_one
  · rintro ⟨hu, hc⟩
    -- Equal coordinates make `p` and `q` maps of algebras over the polynomial ring, and the
    -- equalizer idempotent of these maps is the unit `∑ j ∈ T, p j.1 * q j.2`, so it is `1`.
    let : Algebra (MvPolynomial ι k) C := (aeval (R := k) fun i ↦ p (x i)).toRingHom.toAlgebra
    let p' : R →ₐ[MvPolynomial ι k] C :=
      { p.toRingHom with commutes' := fun f ↦ MvPolynomial.comp_aeval_apply _ p f }
    let q' : R →ₐ[MvPolynomial ι k] C :=
      { q.toRingHom with
        commutes' := fun f ↦ (MvPolynomial.comp_aeval_apply _ q f).trans
          (congrArg (MvPolynomial.aeval · f) (funext fun i ↦ (hc i).symm)) }
    have he : Algebra.FormallyUnramified.equalizerIdempotent p' q' = ∑ j ∈ T, p j.1 * q j.2 := by
      rw [Algebra.FormallyUnramified.equalizerIdempotent, hT, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Algebra.TensorProduct.productMap_apply_tmul _ _ _ _
    have h1 := (IsIdempotentElem.iff_eq_one_of_isUnit (he ▸ hu)).1
      (Algebra.FormallyUnramified.isIdempotentElem_equalizerIdempotent p' q')
    have h2 := Algebra.FormallyUnramified.equalizerIdempotent_eq_one_iff.1 h1
    exact AlgHom.ext fun s ↦ congrArg (· s) h2

end Diagonal
