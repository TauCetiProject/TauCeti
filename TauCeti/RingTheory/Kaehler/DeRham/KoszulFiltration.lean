/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.DeRham.Basic
import Mathlib.RingTheory.Kaehler.TensorProduct

/-!
# The Koszul filtration on exterior algebras and algebraic de Rham complexes

For a commutative ring `R`, an `R`-module `M`, and an `R`-submodule `N ≤ M`, the **Koszul
filtration** on `ExteriorAlgebra R M` is the decreasing filtration `K^p` of `R`-submodules defined
recursively by `K^0 = ⊤` and `K^{p+1} = (span R (ι R '' N)) * K^p`.

Because `ExteriorAlgebra R M` satisfies the graded commutation law
`x * ι R v = ι R v * involute x`, each `K^p` is a two-sided `R`-submodule (ideal) of
`ExteriorAlgebra R M`, closed under `CliffordAlgebra.involute`, and satisfies
`K^p * K^q = K^{p + q}`.

For a tower of commutative rings `k → R → S`, taking `M = Ω[S⁄k]` and
`N = (KaehlerDifferential.mapBaseChange k R S).range` yields the **de Rham Koszul filtration**
`deRhamKoszulFiltration k R S p` on `ExteriorAlgebra S Ω[S⁄k]`. We prove that it is stable under
the exterior differential `extDeriv k S` (hence a decreasing filtration by DG-ideals), and that
`deRhamKoszulFiltration k R S 1` is contained in the kernel of the canonical restriction
`ExteriorAlgebra S Ω[S⁄k] →ₐ[S] ExteriorAlgebra S Ω[S⁄R]`.

## Main definitions

* `ExteriorAlgebra.koszulFiltration`: the decreasing Koszul filtration
  `ℕ → Submodule R (ExteriorAlgebra R M)` associated to `N : Submodule R M`.
* `TauCeti.KaehlerDeRham.koszulFiltration`: the Koszul filtration on `ExteriorAlgebra S Ω[S⁄k]`
  induced by `KaehlerDifferential.mapBaseChange k R S` for a tower `k → R → S`.

## Main results

* `ExteriorAlgebra.mul_ι_eq_ι_mul_involute`: `x * ι R v = ι R v * involute x`.
* `ExteriorAlgebra.koszulFiltration_antitone`: `p ≤ q → K^q ≤ K^p`.
* `ExteriorAlgebra.koszulFiltration_mul`: `K^p * K^q = K^{p + q}`.
* `ExteriorAlgebra.mul_mem_koszulFiltration_left`,
  `ExteriorAlgebra.mul_mem_koszulFiltration_right`: two-sided ideal property.
* `ExteriorAlgebra.involute_mem_koszulFiltration`: `involute` preserves `K^p`.
* `TauCeti.KaehlerDeRham.extDeriv_mem_koszulFiltration`: `extDeriv k S` preserves the de Rham
  Koszul filtration `K^p Ω^•_{S/k}`.
* `TauCeti.KaehlerDeRham.map_eq_zero_of_mem_koszulFiltration_one`: `K^1 Ω^•_{S/k}` maps to `0`
  under `ExteriorAlgebra.map (KaehlerDifferential.map k R S S)`.
-/

public section

open CliffordAlgebra TensorProduct
open scoped KaehlerDifferential

namespace ExteriorAlgebra

section General

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Graded commutation with a degree-one generator in `ExteriorAlgebra R M`:
`x * ι R v = ι R v * involute x`. -/
theorem mul_ι_eq_ι_mul_involute (x : ExteriorAlgebra R M) (v : M) :
    x * ExteriorAlgebra.ι R v =
      ExteriorAlgebra.ι R v * involute (Q := (0 : QuadraticForm R M)) x := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    have h : involute (Q := (0 : QuadraticForm R M)) (algebraMap R (ExteriorAlgebra R M) r) =
        algebraMap R (ExteriorAlgebra R M) r := involute.commutes r
    rw [h, Algebra.commutes]
  | ι m =>
    have hinv : involute (Q := (0 : QuadraticForm R M)) (ExteriorAlgebra.ι R m) =
        -ExteriorAlgebra.ι R m := involute_ι m
    have hadd : (ExteriorAlgebra.ι R m + ExteriorAlgebra.ι R v) *
        (ExteriorAlgebra.ι R m + ExteriorAlgebra.ι R v) = 0 := by
      rw [← map_add]
      exact ExteriorAlgebra.ι_sq_zero (m + v)
    have hmul : ExteriorAlgebra.ι R v * ExteriorAlgebra.ι R m +
        ExteriorAlgebra.ι R m * ExteriorAlgebra.ι R v = 0 := by
      simpa only [add_mul, mul_add, ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] using hadd
    rw [hinv, mul_neg]
    exact eq_neg_of_add_eq_zero_right hmul
  | mul a b iha ihb =>
    rw [mul_assoc, ihb, ← mul_assoc, iha, mul_assoc, map_mul]
  | add a b iha ihb =>
    rw [add_mul, iha, ihb, map_add, mul_add]

/-- The decreasing Koszul filtration `K^p` on `ExteriorAlgebra R M` associated to a submodule
`N : Submodule R M`, defined recursively by `K^0 = ⊤` and `K^{p+1} = span(ι '' N) * K^p`. -/
def koszulFiltration (N : Submodule R M) : ℕ → Submodule R (ExteriorAlgebra R M)
  | 0 => ⊤
  | p + 1 => Submodule.span R (ExteriorAlgebra.ι R '' (N : Set M)) * koszulFiltration N p

/-- The zeroth step of the Koszul filtration is `⊤`. -/
@[simp]
theorem koszulFiltration_zero (N : Submodule R M) :
    koszulFiltration N 0 = ⊤ := (rfl)

/-- The `(p + 1)`-st step of the Koszul filtration is `span(ι '' N) * K^p`. -/
theorem koszulFiltration_succ (N : Submodule R M) (p : ℕ) :
    koszulFiltration N (p + 1) =
      Submodule.span R (ExteriorAlgebra.ι R '' (N : Set M)) * koszulFiltration N p := (rfl)

/-- Every element `ι R v` with `v ∈ N` lies in `koszulFiltration N 1`. -/
theorem ι_mem_koszulFiltration_one {N : Submodule R M} {v : M} (hv : v ∈ N) :
    ExteriorAlgebra.ι R v ∈ koszulFiltration N 1 := by
  rw [koszulFiltration_succ, koszulFiltration_zero]
  simpa only [mul_one] using Submodule.mul_mem_mul
    (Submodule.subset_span (Set.mem_image_of_mem _ hv))
    (Submodule.mem_top : (1 : ExteriorAlgebra R M) ∈ ⊤)

/-- Left multiplication by `ι R v` (`v ∈ N`) raises the Koszul filtration degree by `1`. -/
theorem ι_mul_mem_koszulFiltration_succ {N : Submodule R M} {p : ℕ} {v : M}
    {x : ExteriorAlgebra R M} (hv : v ∈ N) (hx : x ∈ koszulFiltration N p) :
    ExteriorAlgebra.ι R v * x ∈ koszulFiltration N (p + 1) :=
  Submodule.mul_mem_mul (Submodule.subset_span (Set.mem_image_of_mem _ hv)) hx

/-- `koszulFiltration N p` is closed under right multiplication by arbitrary elements of
`ExteriorAlgebra R M`. -/
theorem mul_mem_koszulFiltration_right {N : Submodule R M} {p : ℕ} {x : ExteriorAlgebra R M}
    (hx : x ∈ koszulFiltration N p) (y : ExteriorAlgebra R M) :
    x * y ∈ koszulFiltration N p := by
  induction p generalizing x with
  | zero => exact Submodule.mem_top
  | succ p ih =>
    rw [koszulFiltration_succ] at hx ⊢
    refine Submodule.mul_induction_on' (fun a ha b hb ↦ ?_) (fun a _ b _ ha hb ↦ ?_) hx
    · rw [mul_assoc]
      exact Submodule.mul_mem_mul ha (ih hb)
    · rw [add_mul]
      exact Submodule.add_mem _ ha hb

/-- `koszulFiltration N p` is closed under `CliffordAlgebra.involute`. -/
theorem involute_mem_koszulFiltration {N : Submodule R M} {p : ℕ} {x : ExteriorAlgebra R M}
    (hx : x ∈ koszulFiltration N p) :
    involute (Q := (0 : QuadraticForm R M)) x ∈ koszulFiltration N p := by
  induction p generalizing x with
  | zero => exact Submodule.mem_top
  | succ p ih =>
    rw [koszulFiltration_succ] at hx ⊢
    refine Submodule.mul_induction_on' (fun a ha b hb ↦ ?_) (fun a _ b _ ha hb ↦ ?_) hx
    · rw [map_mul]
      refine Submodule.mul_mem_mul ?_ (ih hb)
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨v, hv, rfl⟩
        rw [involute_ι]
        exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_image_of_mem _ hv))
      · rw [map_zero]
        exact Submodule.zero_mem _
      · intro u w _ _ ihu ihw
        rw [map_add]
        exact Submodule.add_mem _ ihu ihw
      · intro r u _ ihu
        rw [map_smul]
        exact Submodule.smul_mem _ r ihu
    · rw [map_add]
      exact Submodule.add_mem _ ha hb

/-- `koszulFiltration N p` is closed under left multiplication by arbitrary elements of
`ExteriorAlgebra R M`. -/
theorem mul_mem_koszulFiltration_left {N : Submodule R M} {p : ℕ} (y : ExteriorAlgebra R M)
    {x : ExteriorAlgebra R M} (hx : x ∈ koszulFiltration N p) :
    y * x ∈ koszulFiltration N p := by
  induction p generalizing x y with
  | zero => exact Submodule.mem_top
  | succ p ih =>
    rw [koszulFiltration_succ] at hx ⊢
    refine Submodule.mul_induction_on' (fun a ha b hb ↦ ?_) (fun a _ b _ ha hb ↦ ?_) hx
    · rw [← mul_assoc]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨v, hv, rfl⟩
        rw [mul_ι_eq_ι_mul_involute, mul_assoc]
        exact Submodule.mul_mem_mul (Submodule.subset_span (Set.mem_image_of_mem _ hv)) (ih _ hb)
      · simp only [mul_zero, zero_mul, Submodule.zero_mem]
      · intro u w _ _ ihu ihw
        rw [mul_add, add_mul]
        exact Submodule.add_mem _ ihu ihw
      · intro r u _ ihu
        rw [mul_smul_comm, smul_mul_assoc]
        exact Submodule.smul_mem _ r ihu
    · rw [mul_add]
      exact Submodule.add_mem _ ha hb

/-- The Koszul filtration is decreasing: `K^{p + 1} ≤ K^p`. -/
theorem koszulFiltration_succ_le (N : Submodule R M) (p : ℕ) :
    koszulFiltration N (p + 1) ≤ koszulFiltration N p := by
  rw [koszulFiltration_succ, Submodule.mul_le]
  intro a _ b hb
  exact mul_mem_koszulFiltration_left a hb

/-- The Koszul filtration is antitone: `p ≤ q → K^q ≤ K^p`. -/
theorem koszulFiltration_antitone (N : Submodule R M) :
    Antitone (koszulFiltration N) :=
  antitone_nat_of_succ_le (koszulFiltration_succ_le N)

/-- The Koszul filtration is strictly multiplicative: `K^p * K^q = K^{p + q}`. -/
theorem koszulFiltration_mul (N : Submodule R M) (p q : ℕ) :
    koszulFiltration N p * koszulFiltration N q = koszulFiltration N (p + q) := by
  induction p with
  | zero =>
    rw [zero_add, koszulFiltration_zero]
    refine le_antisymm ?_ ?_
    · rw [Submodule.mul_le]
      intro a _ b hb
      exact mul_mem_koszulFiltration_left a hb
    · intro x hx
      simpa only [one_mul] using Submodule.mul_mem_mul
        (Submodule.mem_top : (1 : ExteriorAlgebra R M) ∈ ⊤) hx
  | succ p ih =>
    rw [koszulFiltration_succ, mul_assoc, ih, Nat.succ_add, koszulFiltration_succ]

/-- Product of elements in `K^p` and `K^q` lies in `K^{p + q}`. -/
theorem mul_mem_koszulFiltration_add {N : Submodule R M} {p q : ℕ}
    {x y : ExteriorAlgebra R M} (hx : x ∈ koszulFiltration N p) (hy : y ∈ koszulFiltration N q) :
    x * y ∈ koszulFiltration N (p + q) := by
  rw [← koszulFiltration_mul]
  exact Submodule.mul_mem_mul hx hy

end General

end ExteriorAlgebra

namespace TauCeti.KaehlerDeRham

section DeRhamKoszul

variable (k R S : Type*) [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]

/-- The **de Rham Koszul filtration** on `ExteriorAlgebra S Ω[S⁄k]` for a tower `k → R → S`:
the Koszul filtration associated to the image of `KaehlerDifferential.mapBaseChange k R S`. -/
noncomputable def koszulFiltration : ℕ → Submodule S (ExteriorAlgebra S Ω[S⁄k]) :=
  ExteriorAlgebra.koszulFiltration
    (LinearMap.range (KaehlerDifferential.mapBaseChange k R S))

/-- Unfolding `TauCeti.KaehlerDeRham.koszulFiltration` as a general exterior Koszul filtration. -/
theorem koszulFiltration_eq (p : ℕ) :
    koszulFiltration k R S p =
      ExteriorAlgebra.koszulFiltration
        (LinearMap.range (KaehlerDifferential.mapBaseChange k R S)) p :=
  (rfl)

/-- `extDeriv k S` sends every degree-one generator in the image of `mapBaseChange k R S`
into `koszulFiltration k R S 1`. -/
theorem extDeriv_ι_mem_koszulFiltration_one {ω : Ω[S⁄k]}
    (hω : ω ∈ LinearMap.range (KaehlerDifferential.mapBaseChange k R S)) :
    extDeriv k S (ExteriorAlgebra.ι S ω) ∈ koszulFiltration k R S 1 := by
  rcases hω with ⟨t, rfl⟩
  induction t using TensorProduct.inductionOn with
  | tmul s η =>
    have hη : η ∈ Submodule.span R (Set.range (KaehlerDifferential.D k R)) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hη
    · rintro _ ⟨r, rfl⟩
      have hmap :
          KaehlerDifferential.mapBaseChange k R S (s ⊗ₜ[R] KaehlerDifferential.D k R r) =
            s • KaehlerDifferential.D k S (algebraMap R S r) := by
        rw [KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D]
      rw [hmap, _root_.map_smul, Algebra.smul_def, extDeriv_mul, extDeriv_ι_D, mul_zero, add_zero,
        extDeriv_algebraMap]
      have hmem : KaehlerDifferential.D k S (algebraMap R S r) ∈
          LinearMap.range (KaehlerDifferential.mapBaseChange k R S) := by
        refine ⟨(1 : S) ⊗ₜ[R] KaehlerDifferential.D k R r, ?_⟩
        rw [KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
      exact ExteriorAlgebra.mul_mem_koszulFiltration_left _
        (ExteriorAlgebra.ι_mem_koszulFiltration_one hmem)
    · simp only [tmul_zero, map_zero, Submodule.zero_mem]
    · intro η₁ η₂ _ _ ih₁ ih₂
      rw [tmul_add, map_add, map_add, map_add]
      exact Submodule.add_mem _ ih₁ ih₂
    · intro r η₁ _ ih₁
      rw [← smul_tmul, Algebra.smul_def, ← smul_eq_mul, ← smul_tmul', _root_.map_smul,
        _root_.map_smul, Algebra.smul_def, extDeriv_mul, extDeriv_algebraMap]
      have hmem1 : ExteriorAlgebra.ι S (KaehlerDifferential.mapBaseChange k R S (s ⊗ₜ[R] η₁)) ∈
          koszulFiltration k R S 1 :=
        ExteriorAlgebra.ι_mem_koszulFiltration_one ⟨s ⊗ₜ[R] η₁, rfl⟩
      refine Submodule.add_mem _ (ExteriorAlgebra.mul_mem_koszulFiltration_left _ hmem1) ?_
      have hinv : involute (Q := (0 : QuadraticForm S Ω[S⁄k]))
          (algebraMap S (ExteriorAlgebra S Ω[S⁄k]) (algebraMap R S r)) =
          algebraMap S (ExteriorAlgebra S Ω[S⁄k]) (algebraMap R S r) := involute.commutes _
      rw [hinv, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ ih₁
  | add t₁ t₂ ih₁ ih₂ =>
    rw [map_add, map_add, map_add]
    exact Submodule.add_mem _ ih₁ ih₂

/-- **Differential stability of the Koszul filtration**: for every `p : ℕ`, the exterior
differential `extDeriv k S` maps `koszulFiltration k R S p` into itself. -/
theorem extDeriv_mem_koszulFiltration {p : ℕ} {x : ExteriorAlgebra S Ω[S⁄k]}
    (hx : x ∈ koszulFiltration k R S p) :
    extDeriv k S x ∈ koszulFiltration k R S p := by
  induction p generalizing x with
  | zero => exact Submodule.mem_top
  | succ p ih =>
    rw [koszulFiltration, ExteriorAlgebra.koszulFiltration_succ] at hx ⊢
    refine Submodule.mul_induction_on' (fun a ha b hb ↦ ?_) (fun a _ b _ ha hb ↦ ?_) hx
    · rw [extDeriv_mul]
      refine Submodule.add_mem _ ?_ ?_
      · have hda : extDeriv k S a ∈
            ExteriorAlgebra.koszulFiltration
              (LinearMap.range (KaehlerDifferential.mapBaseChange k R S)) 1 := by
          refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
          · rintro _ ⟨ω, hω, rfl⟩
            exact extDeriv_ι_mem_koszulFiltration_one k R S hω
          · simp only [map_zero, Submodule.zero_mem]
          · intro u w _ _ ihu ihw
            rw [map_add]
            exact Submodule.add_mem _ ihu ihw
          · intro s u hu ihu
            rw [Algebra.smul_def, extDeriv_mul]
            refine Submodule.add_mem _ ?_ ?_
            · have hu1 : u ∈ ExteriorAlgebra.koszulFiltration
                  (LinearMap.range (KaehlerDifferential.mapBaseChange k R S)) 1 := by
                rw [ExteriorAlgebra.koszulFiltration_succ,
                  ExteriorAlgebra.koszulFiltration_zero]
                simpa only [mul_one] using Submodule.mul_mem_mul hu
                  (Submodule.mem_top : (1 : ExteriorAlgebra S Ω[S⁄k]) ∈ ⊤)
              exact ExteriorAlgebra.mul_mem_koszulFiltration_left _ hu1
            · have hinv : involute (Q := (0 : QuadraticForm S Ω[S⁄k]))
                  (algebraMap S (ExteriorAlgebra S Ω[S⁄k]) s) =
                  algebraMap S (ExteriorAlgebra S Ω[S⁄k]) s := involute.commutes s
              rw [hinv, ← Algebra.smul_def]
              exact Submodule.smul_mem _ s ihu
        have hmul := ExteriorAlgebra.mul_mem_koszulFiltration_add hda hb
        rwa [Nat.add_comm, ExteriorAlgebra.koszulFiltration_succ] at hmul
      · have hinva : involute (Q := (0 : QuadraticForm S Ω[S⁄k])) a ∈
            Submodule.span S (ExteriorAlgebra.ι S ''
              (LinearMap.range (KaehlerDifferential.mapBaseChange k R S) : Set Ω[S⁄k])) := by
          refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
          · rintro _ ⟨ω, hω, rfl⟩
            rw [involute_ι]
            exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_image_of_mem _ hω))
          · simp only [map_zero, Submodule.zero_mem]
          · intro u w _ _ ihu ihw
            rw [map_add]
            exact Submodule.add_mem _ ihu ihw
          · intro s u _ ihu
            rw [_root_.map_smul]
            exact Submodule.smul_mem _ s ihu
        exact Submodule.mul_mem_mul hinva (ih hb)
    · rw [map_add]
      exact Submodule.add_mem _ ha hb

/-- Every element of `koszulFiltration k R S 1` lies in the kernel of the restriction map
`ExteriorAlgebra.map (KaehlerDifferential.map k R S S) : Ω^•_{S/k} →ₐ[S] Ω^•_{S/R}`. -/
theorem map_eq_zero_of_mem_koszulFiltration_one {x : ExteriorAlgebra S Ω[S⁄k]}
    (hx : x ∈ koszulFiltration k R S 1) :
    ExteriorAlgebra.map (KaehlerDifferential.map k R S S) x = 0 := by
  rw [koszulFiltration, ExteriorAlgebra.koszulFiltration_succ,
    ExteriorAlgebra.koszulFiltration_zero] at hx
  refine Submodule.mul_induction_on' (fun a ha b _ ↦ ?_) (fun a _ b _ ha hb ↦ ?_) hx
  · rw [map_mul]
    suffices h : ExteriorAlgebra.map (KaehlerDifferential.map k R S S) a = 0 by
      rw [h, zero_mul]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      rw [ExteriorAlgebra.map_apply_ι]
      have hzero :
          KaehlerDifferential.map k R S S (KaehlerDifferential.mapBaseChange k R S t) = 0 := by
        induction t using TensorProduct.inductionOn with
        | tmul s η =>
          rw [KaehlerDifferential.mapBaseChange_tmul, _root_.map_smul]
          suffices hη0 : KaehlerDifferential.map k R S S (KaehlerDifferential.map k k R S η) = 0 by
            rw [hη0, smul_zero]
          have hη : η ∈ Submodule.span R (Set.range (KaehlerDifferential.D k R)) := by
            rw [KaehlerDifferential.span_range_derivation]
            trivial
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hη
          · rintro _ ⟨r, rfl⟩
            rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D, Algebra.algebraMap_self,
              RingHom.id_apply, Derivation.map_algebraMap]
          · simp
          · intro u w _ _ ihu ihw
            simp [map_add, ihu, ihw]
          · intro r u _ ihu
            simp [_root_.map_smul, ihu]
        | add t₁ t₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      rw [hzero, map_zero]
    · simp
    · intro u w _ _ ihu ihw
      simp [map_add, ihu, ihw]
    · intro s u _ ihu
      simp [ihu]
  · simp [map_add, ha, hb]

end DeRhamKoszul

end TauCeti.KaehlerDeRham
