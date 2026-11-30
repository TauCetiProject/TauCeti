/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import TauCeti.Algebra.TrivSqZeroExt.Ideal
public import TauCeti.RingTheory.FormalGroup.Deformation.Basic
public import TauCeti.RingTheory.FormalGroup.Deformation.LubinTate
public import TauCeti.RingTheory.FormalGroup.Height.Basic
public import TauCeti.RingTheory.FormalGroup.SymmetricCocycle.Deformation
public import TauCeti.RingTheory.FormalGroup.SymmetricCocycle.LubinTate
public import TauCeti.RingTheory.Ideal.Maps
public import TauCeti.RingTheory.Ideal.Operations
import Mathlib.RingTheory.AdicCompletion.Noetherian
import TauCeti.Algebra.Module.Torsion.Finite
import TauCeti.RingTheory.FormalGroup.Deformation.Lifting
import TauCeti.RingTheory.FormalGroup.Deformation.StarIso
import TauCeti.RingTheory.FormalGroup.LazardRing.Basic
import TauCeti.RingTheory.LocalRing.RingHom.Basic
import TauCeti.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.Ideal.Basis
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Coordinate.Lifting

/-!
# Square-zero fibres of finite-height formal group deformations

Let `F₀` be a commutative formal group law over a field `k` of characteristic `p`, and let
`q : A →+* B` be a surjective ring homomorphism compatible with `π_A : A →+* k` and `π_B : B →+* k`
(`π_B.comp q = π_A`). Building on `TauCeti.RingTheory.FormalGroup.SymmetricCocycle.Deformation`,
`TauCeti.RingTheory.FormalGroup.SymmetricCocycle.LubinTate`, and
`TauCeti.RingTheory.FormalGroup.Deformation.LubinTate`, this file classifies framed lifts
(`TauCeti.FormalGroupLift`) and coordinate-equivalence classes of deformations
(`TauCeti.FormalGroupDeformation`) across square-zero extensions.

## Main definitions and results

* `FormalGroup.deformationCocycle_map_lubinTateLaw`: expresses the deformation cocycle between two
  square-zero-close specializations of the generic Lubin–Tate law as a linear combination of the
  canonical Lubin–Tate cocycles.
* `TauCeti.FormalGroupLift.deformByCocycle`, `TauCeti.FormalGroupLift.deformByCocycle_zero`,
  `TauCeti.FormalGroupLift.map_deformByCocycle`,
  `TauCeti.FormalGroupLift.deformationCocycleEquiv`: identifies the square-zero fibre of
  `FormalGroupLift.map q hq` with symmetric 2-cocycles without constant term with coefficients in
  `RingHom.ker q`.
* `TauCeti.FormalGroupLift.deformByLubinTate`,
  `TauCeti.FormalGroupLift.deformationCocycle_deformByLubinTate`,
  `TauCeti.FormalGroupLift.deformByLubinTate_zero`,
  `TauCeti.FormalGroupLift.map_deformByLubinTate`: explicit framed lifts deformed by the canonical
  Lubin–Tate cocycles.
* `TauCeti.FormalGroupDeformation.deformByLubinTate`,
  `TauCeti.FormalGroupDeformation.map_deformByLubinTate_of_map_ker_le`,
  `TauCeti.FormalGroupDeformation.squareZeroFiberEquiv`: at finite height `h`, identifies
  `Fin (h - 1) → RingHom.ker q` with the fibre of `FormalGroupDeformation.map q hq` over
  `⟦F.map q hq⟧` when `B` is an `𝔪`-adically Hausdorff local ring, `π_B` is surjective,
  `RingHom.ker q` is finitely generated, and `RingHom.ker π_A * RingHom.ker q = ⊥`.
* `TauCeti.FormalGroupDeformation.bijective_map_of_height_eq_one`: rigidity at height `1`.
* `TauCeti.FormalGroupDeformation.dualNumberEquiv`: identifies the tangent space over
  `DualNumber k` with `Fin (h - 1) → k`.

## References

* J. Lubin and J. Tate, *Formal moduli for one-parameter formal Lie groups*, Bull. Soc. Math.
  France 94 (1966), §1–§2.
* M. Hazewinkel, *Formal Groups and Applications*, Academic Press (1978), §22.
-/

public section

noncomputable section

open MvPowerSeries FormalGroup

namespace FormalGroup

open TauCeti TauCeti.LazardRing

/-- **Deformation cocycle of a square-zero specialization of the generic Lubin–Tate law.** If
`g, g' : MvPowerSeries (Fin (h - 1)) R →+* A` agree on constant series (`g.comp C = g'.comp C`) and
differ by elements of a square-zero ideal `I` (`I * I = ⊥`) on the parameters `X i`, then the
deformation cocycle of `(F.lubinTateLaw hp h).map g` relative to `(F.lubinTateLaw hp h).map g'`
is `∑ i : Fin (h - 1), (g (X i) - g' (X i)) • ((F.lubinTateLaw hp h).map g').lubinTateCocycle`
`(TauCeti.lubinTateIndex hp i)`. -/
theorem deformationCocycle_map_lubinTateLaw {R A : Type*} [CommRing R] [CommRing A]
    {F : FormalGroup R} [F.IsComm] {p h : ℕ} (hp : 1 < p) {I : Ideal A} (hI : I * I = ⊥)
    {g g' : MvPowerSeries (Fin (h - 1)) R →+* A} (hC : g.comp C = g'.comp C)
    (hmem : ∀ i : Fin (h - 1), g (X i) - g' (X i) ∈ I) :
    ((F.lubinTateLaw hp h).map g').deformationCocycle ((F.lubinTateLaw hp h).map g) =
      ∑ i : Fin (h - 1), (g (X i) - g' (X i)) •
        ((F.lubinTateLaw hp h).map g').lubinTateCocycle (TauCeti.lubinTateIndex hp i) := by
  classical
  let φ : LazardRing →+* A := g.comp (LazardRing.lift ⟨F.lubinTateLaw hp h, inferInstance⟩)
  let ψ : LazardRing →+* A := g'.comp (LazardRing.lift ⟨F.lubinTateLaw hp h, inferInstance⟩)
  have hlt : LazardRing.formalGroup.map (LazardRing.lift ⟨F.lubinTateLaw hp h, inferInstance⟩) =
      F.lubinTateLaw hp h := LazardRing.map_lift _
  have hφ : (F.lubinTateLaw hp h).map g = LazardRing.formalGroup.map φ := by
    rw [← hlt, FormalGroup.map_comp]
  have hψ : (F.lubinTateLaw hp h).map g' = LazardRing.formalGroup.map ψ := by
    rw [← hlt, FormalGroup.map_comp]
  have hC' : ∀ x, g (C x) = g' (C x) := fun x ↦ RingHom.congr_fun hC x
  let s : Finset ℕ+ := Finset.univ.image (fun i : Fin (h - 1) ↦ TauCeti.lubinTateIndex hp i)
  have hagree : ∀ m ∉ s, φ (generator m) = ψ (generator m) := fun m hm ↦ by
    have hn : ∀ i : Fin (h - 1), TauCeti.lubinTateIndex hp i ≠ m := fun i hi ↦
      hm (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
    simp only [φ, ψ, RingHom.comp_apply, F.lift_lubinTateLaw_generator_of_forall_ne hp hn]
    exact hC' _
  have hs_mem : ∀ m ∈ s, φ (generator m) - ψ (generator m) ∈ I := by
    rintro m hm
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hm
    simp only [φ, ψ, RingHom.comp_apply, F.lift_lubinTateLaw_generator_lubinTateIndex, map_add,
      hC' _, add_sub_add_left_eq_sub]
    exact hmem i
  conv_lhs => rw [hψ, hφ]
  rw [FormalGroup.deformationCocycle_map_of_sub_generator_mem hI s hagree hs_mem,
    Finset.sum_image (fun i _ j _ hij ↦
      Fin.val_injective (TauCeti.lubinTateIndex_injective hp hij))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [φ, ψ, RingHom.comp_apply, F.lift_lubinTateLaw_generator_lubinTateIndex, map_add,
    hC' _, add_sub_add_left_eq_sub, FormalGroup.lubinTateCocycle_congr hψ.symm]

end FormalGroup

namespace TauCeti

namespace FormalGroupLift

variable {A B k : Type*} [CommRing A] [CommRing B] [CommRing k]
  {π_A : A →+* k} {π_B : B →+* k} {F₀ : FormalGroup k}

/-- Deforming a lift `F : FormalGroupLift π_A F₀` by a symmetric 2-cocycle whose coefficients lie in
a square-zero ideal `I ≤ RingHom.ker π_A` gives a lift of `F₀` to `A`. -/
noncomputable def deformByCocycle (F : FormalGroupLift π_A F₀) {I : Ideal A} (hI : I * I = ⊥)
    (hIπ : I ≤ RingHom.ker π_A) {Φ : MvPowerSeries (Fin 2) A}
    (hΦ : F.formalGroup.IsSymmetricCocycle Φ) (hΦ₀ : constantCoeff Φ = 0)
    (hΦI : ∀ d, coeff d Φ ∈ I) : FormalGroupLift π_A F₀ where
  formalGroup := F.formalGroup.deformByCocycle hI hΦ hΦ₀ hΦI
  isComm := inferInstance
  map_eq := (F.formalGroup.map_deformByCocycle_eq hI π_A hIπ hΦ hΦ₀ hΦI).trans F.map_eq

/-- The underlying formal group law of `F.deformByCocycle`. -/
@[simp]
theorem formalGroup_deformByCocycle (F : FormalGroupLift π_A F₀) {I : Ideal A} (hI : I * I = ⊥)
    (hIπ : I ≤ RingHom.ker π_A) {Φ : MvPowerSeries (Fin 2) A}
    (hΦ : F.formalGroup.IsSymmetricCocycle Φ) (hΦ₀ : constantCoeff Φ = 0)
    (hΦI : ∀ d, coeff d Φ ∈ I) :
    (F.deformByCocycle hI hIπ hΦ hΦ₀ hΦI).formalGroup =
      F.formalGroup.deformByCocycle hI hΦ hΦ₀ hΦI := (rfl)

/-- Deforming a framed lift `F` by the zero cocycle leaves `F` unchanged. -/
@[simp]
theorem deformByCocycle_zero (F : FormalGroupLift π_A F₀) {I : Ideal A} (hI : I * I = ⊥)
    (hIπ : I ≤ RingHom.ker π_A) :
    F.deformByCocycle hI hIπ .zero (map_zero _) (fun _ ↦ by simp) = F :=
  FormalGroupLift.ext (F.formalGroup.deformByCocycle_zero hI)

/-- Base change along `f : A →+* B'` compatible with reductions transports
`F.deformByCocycle` to `(F.map f hf).deformByCocycle` for any square-zero ideal
`J ≤ RingHom.ker π_B'` containing `I.map f`. -/
theorem map_deformByCocycle (F : FormalGroupLift π_A F₀) {I : Ideal A} (hI : I * I = ⊥)
    (hIπ : I ≤ RingHom.ker π_A) {B' : Type*} [CommRing B'] {π_B' : B' →+* k}
    (f : A →+* B') (hf : π_B'.comp f = π_A) {J : Ideal B'} (hJ : J * J = ⊥)
    (hJπ : J ≤ RingHom.ker π_B') (hIJ : I.map f ≤ J) {Φ : MvPowerSeries (Fin 2) A}
    (hΦ : F.formalGroup.IsSymmetricCocycle Φ) (hΦ₀ : constantCoeff Φ = 0)
    (hΦI : ∀ d, coeff d Φ ∈ I) :
    (F.deformByCocycle hI hIπ hΦ hΦ₀ hΦI).map f hf =
      (F.map f hf).deformByCocycle hJ hJπ (Φ := MvPowerSeries.map f Φ)
        (by rw [formalGroup_map]; exact hΦ.map f)
        (by rw [MvPowerSeries.constantCoeff_map, hΦ₀, map_zero])
        (fun d ↦ hIJ (Ideal.mem_map_of_mem f (hΦI d))) :=
  FormalGroupLift.ext <| by
    rw [formalGroup_map, formalGroup_deformByCocycle, formalGroup_deformByCocycle,
      F.formalGroup.map_deformByCocycle hI f hJ hIJ hΦ hΦ₀ hΦI]
    ext d
    simp only [FormalGroup.toPowerSeries_deformByCocycle, FormalGroupLift.formalGroup_map]

private noncomputable def fiberToFormalGroupEquiv (F : FormalGroupLift π_A F₀) {q : A →+* B}
    (hq : π_B.comp q = π_A) :
    {G : FormalGroupLift π_A F₀ // G.map q hq = F.map q hq} ≃
      {G : FormalGroup A //
        G.IsComm ∧
          ∀ d, coeff d (G.toPowerSeries - F.formalGroup.toPowerSeries) ∈ RingHom.ker q} where
  toFun G := ⟨G.val.formalGroup, G.val.isComm, (G.val.map_eq_map_iff F hq).mp G.property⟩
  invFun G :=
    have hmap : G.val.map q = F.formalGroup.map q :=
      (G.val.map_eq_map_iff F.formalGroup q).mpr fun d ↦ RingHom.mem_ker.mp (G.property.2 d)
    ⟨{ formalGroup := G.val
       isComm := G.property.1
       map_eq :=
         have h1 : G.val.map (π_B.comp q) = F.formalGroup.map (π_B.comp q) := by
           rw [← FormalGroup.map_comp, hmap, FormalGroup.map_comp]
         (congrArg (FormalGroup.map G.val) hq.symm).trans
           (h1.trans ((congrArg (FormalGroup.map F.formalGroup) hq).trans F.map_eq)) },
      (FormalGroupLift.map_eq_map_iff _ F hq).mpr G.property.2⟩
  left_inv _ := Subtype.ext (FormalGroupLift.ext rfl)
  right_inv _ := Subtype.ext rfl

@[simp]
private theorem fiberToFormalGroupEquiv_apply_coe (F : FormalGroupLift π_A F₀) {q : A →+* B}
    (hq : π_B.comp q = π_A) (G : {G : FormalGroupLift π_A F₀ // G.map q hq = F.map q hq}) :
    (F.fiberToFormalGroupEquiv hq G).val = G.val.formalGroup :=
  (rfl)

@[simp]
private theorem formalGroup_fiberToFormalGroupEquiv_symm (F : FormalGroupLift π_A F₀) {q : A →+* B}
    (hq : π_B.comp q = π_A)
    (G : {G : FormalGroup A //
      G.IsComm ∧ ∀ d, coeff d (G.toPowerSeries - F.formalGroup.toPowerSeries) ∈ RingHom.ker q}) :
    ((F.fiberToFormalGroupEquiv hq).symm G).val.formalGroup = G.val :=
  (rfl)

/-- **Framed square-zero lifts as symmetric 2-cocycles.** Given `hq : π_B.comp q = π_A` with
`RingHom.ker q * RingHom.ker q = ⊥` and a reference lift `F : FormalGroupLift π_A F₀`, the lifts
`G : FormalGroupLift π_A F₀` with `G.map q hq = F.map q hq` correspond bijectively to symmetric
2-cocycles of `F.formalGroup` without constant term and with coefficients in `RingHom.ker q`. -/
noncomputable def deformationCocycleEquiv (F : FormalGroupLift π_A F₀) {q : A →+* B}
    (hq : π_B.comp q = π_A) (hker : RingHom.ker q * RingHom.ker q = ⊥) :
    {G : FormalGroupLift π_A F₀ // G.map q hq = F.map q hq} ≃
      {Φ : MvPowerSeries (Fin 2) A //
        F.formalGroup.IsSymmetricCocycle Φ ∧ constantCoeff Φ = 0 ∧
          ∀ d, coeff d Φ ∈ RingHom.ker q} :=
  (F.fiberToFormalGroupEquiv hq).trans (F.formalGroup.deformationCocycleEquiv hker)

/-- Evaluating `FormalGroupLift.deformationCocycleEquiv` computes `deformationCocycle`. -/
@[simp]
theorem deformationCocycleEquiv_apply_coe (F : FormalGroupLift π_A F₀) {q : A →+* B}
    (hq : π_B.comp q = π_A) (hker : RingHom.ker q * RingHom.ker q = ⊥)
    (G : {G : FormalGroupLift π_A F₀ // G.map q hq = F.map q hq}) :
    (F.deformationCocycleEquiv hq hker G).val =
      F.formalGroup.deformationCocycle G.val.formalGroup := by
  rw [deformationCocycleEquiv, Equiv.trans_apply, FormalGroup.deformationCocycleEquiv_apply_coe,
    fiberToFormalGroupEquiv_apply_coe]

/-- Evaluating the inverse of `FormalGroupLift.deformationCocycleEquiv` constructs
`FormalGroupLift.deformByCocycle`. -/
@[simp]
theorem deformationCocycleEquiv_symm_apply_coe (F : FormalGroupLift π_A F₀) {q : A →+* B}
    (hq : π_B.comp q = π_A) (hker : RingHom.ker q * RingHom.ker q = ⊥)
    (Φ : {Φ : MvPowerSeries (Fin 2) A //
      F.formalGroup.IsSymmetricCocycle Φ ∧ constantCoeff Φ = 0 ∧
        ∀ d, coeff d Φ ∈ RingHom.ker q}) :
    ((F.deformationCocycleEquiv hq hker).symm Φ).val =
      F.deformByCocycle hker (hq ▸ RingHom.ker_le_ker_comp q π_B)
        Φ.property.1 Φ.property.2.1 Φ.property.2.2 := by
  refine FormalGroupLift.ext ?_
  rw [deformationCocycleEquiv, Equiv.symm_trans_apply,
    formalGroup_fiberToFormalGroupEquiv_symm, formalGroup_deformByCocycle]
  exact FormalGroup.deformationCocycleEquiv_symm_apply_coe F.formalGroup hker Φ

/-- Deforming a reference lift `F : FormalGroupLift π_A F₀` along a tuple
`m : Fin (h - 1) → RingHom.ker q` using the canonical Lubin–Tate symmetric 2-cocycles in degrees
`p, p², …, p^(h - 1)`. -/
noncomputable def deformByLubinTate (F : FormalGroupLift π_A F₀) {q : A →+* B}
    (hq : π_B.comp q = π_A) (hker : RingHom.ker q * RingHom.ker q = ⊥)
    (p h : ℕ) [hp : Fact p.Prime] (m : Fin (h - 1) → RingHom.ker q) :
    FormalGroupLift π_A F₀ :=
  F.deformByCocycle hker (hq ▸ RingHom.ker_le_ker_comp q π_B)
    (FormalGroup.IsSymmetricCocycle.sum (s := Finset.univ) fun j _ ↦
      (F.formalGroup.isSymmetricCocycle_lubinTateCocycle (lubinTateIndex hp.out.one_lt j.val)).smul
        (m j : A))
    (by rw [map_sum]; exact Finset.sum_eq_zero fun j _ ↦ by simp)
    (fun d ↦ by
      rw [map_sum]
      exact Ideal.sum_mem _ fun j _ ↦ by
        rw [coeff_smul]; exact (RingHom.ker q).mul_mem_right _ (m j).property)

/-- The deformation cocycle of `F.deformByLubinTate` relative to `F` is the linear combination of
the canonical Lubin–Tate cocycles. -/
@[simp]
theorem deformationCocycle_deformByLubinTate (F : FormalGroupLift π_A F₀) {q : A →+* B}
    (hq : π_B.comp q = π_A) (hker : RingHom.ker q * RingHom.ker q = ⊥)
    (p h : ℕ) [hp : Fact p.Prime] (m : Fin (h - 1) → RingHom.ker q) :
    F.formalGroup.deformationCocycle (F.deformByLubinTate hq hker p h m).formalGroup =
      ∑ j : Fin (h - 1),
        (m j : A) • F.formalGroup.lubinTateCocycle (lubinTateIndex hp.out.one_lt j.val) := by
  rw [deformByLubinTate, formalGroup_deformByCocycle,
    FormalGroup.deformationCocycle_deformByCocycle]

/-- Deforming a framed lift by `0` leaves it unchanged. -/
@[simp]
theorem deformByLubinTate_zero (F : FormalGroupLift π_A F₀) {q : A →+* B}
    (hq : π_B.comp q = π_A) (hker : RingHom.ker q * RingHom.ker q = ⊥)
    (p h : ℕ) [Fact p.Prime] :
    F.deformByLubinTate hq hker p h 0 = F := by
  simp [deformByLubinTate]

/-- Every Lubin–Tate deformation of `F` along `m : Fin (h - 1) → RingHom.ker q` maps to `F.map q hq`
over `B`. -/
@[simp]
theorem map_deformByLubinTate (F : FormalGroupLift π_A F₀) {q : A →+* B}
    (hq : π_B.comp q = π_A) (hker : RingHom.ker q * RingHom.ker q = ⊥)
    (p h : ℕ) [Fact p.Prime] (m : Fin (h - 1) → RingHom.ker q) :
    (F.deformByLubinTate hq hker p h m).map q hq = F.map q hq :=
  FormalGroupLift.ext <| by
    rw [formalGroup_map, formalGroup_map, deformByLubinTate, formalGroup_deformByCocycle]
    exact F.formalGroup.map_deformByCocycle_eq hker q le_rfl _ _ _

/-- Base change along a compatible homomorphism `f : A →+* A'` carrying `RingHom.ker q` into
`RingHom.ker q'` transports `F.deformByLubinTate` to `(F.map f hf).deformByLubinTate` with
coefficients mapped by `f`. -/
theorem map_deformByLubinTate_of_map_ker_le {A' B' : Type*} [CommRing A'] [CommRing B']
    {π_A' : A' →+* k} {π_B' : B' →+* k} (F : FormalGroupLift π_A F₀) {q : A →+* B}
    (hq : π_B.comp q = π_A) (hker : RingHom.ker q * RingHom.ker q = ⊥)
    {q' : A' →+* B'} (hq' : π_B'.comp q' = π_A') (hker' : RingHom.ker q' * RingHom.ker q' = ⊥)
    (f : A →+* A') (hf : π_A'.comp f = π_A) (hfq : (RingHom.ker q).map f ≤ RingHom.ker q')
    {p h : ℕ} [hp : Fact p.Prime] (m : Fin (h - 1) → RingHom.ker q) :
    (F.deformByLubinTate hq hker p h m).map f hf =
      (F.map f hf).deformByLubinTate hq' hker' p h
        (fun j ↦ ⟨f (m j), hfq (Ideal.mem_map_of_mem f (m j).property)⟩) := by
  rw [deformByLubinTate, deformByLubinTate,
    F.map_deformByCocycle hker (hq ▸ RingHom.ker_le_ker_comp q π_B) f hf hker'
      (hq' ▸ RingHom.ker_le_ker_comp q' π_B') hfq]
  refine FormalGroupLift.ext ?_
  have hsum :
      MvPowerSeries.map f
          (∑ i : Fin (h - 1),
            (m i : A) • F.formalGroup.lubinTateCocycle (lubinTateIndex hp.out.one_lt i.val)) =
        ∑ i : Fin (h - 1),
          (⟨f (m i), hfq (Ideal.mem_map_of_mem f (m i).property)⟩ : RingHom.ker q').val •
            (F.map f hf).formalGroup.lubinTateCocycle (lubinTateIndex hp.out.one_lt i.val) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MvPowerSeries.map_smul_ringHom, FormalGroup.map_lubinTateCocycle,
      FormalGroup.lubinTateCocycle_congr (FormalGroupLift.formalGroup_map F f hf).symm]
  ext d
  simp only [formalGroup_deformByCocycle, FormalGroup.toPowerSeries_deformByCocycle,
    formalGroup_map, hsum]

end FormalGroupLift

namespace FormalGroupDeformation

section SquareZeroFiber

open _root_.IsLocalRing

variable {A B k : Type*} [CommRing A] [CommRing B] [Field k]
  {π_A : A →+* k} {π_B : B →+* k} {F₀ : FormalGroup k}

private theorem coeff_deformByLubinTate_sub_mem (F : FormalGroupLift π_A F₀) {q : A →+* B}
    (hq : π_B.comp q = π_A) (hker : RingHom.ker q * RingHom.ker q = ⊥)
    (p h : ℕ) [Fact p.Prime] (m : Fin (h - 1) → RingHom.ker q) (d : Fin 2 →₀ ℕ) :
    coeff d ((F.deformByLubinTate hq hker p h m).formalGroup.toPowerSeries -
      F.formalGroup.toPowerSeries) ∈ RingHom.ker q :=
  ((F.deformByLubinTate hq hker p h m).map_eq_map_iff F hq).mp
    (F.map_deformByLubinTate hq hker p h m) d

/-- Deforming a reference lift `F : FormalGroupLift π_A F₀` along a tuple
`m : Fin (h - 1) → RingHom.ker q` using the canonical Lubin–Tate symmetric 2-cocycles in degrees
`p, p², …, p^(h - 1)`. -/
noncomputable def deformByLubinTate (F : FormalGroupLift π_A F₀) {q : A →+* B}
    (hq : π_B.comp q = π_A) (hker : RingHom.ker q * RingHom.ker q = ⊥)
    (p h : ℕ) [Fact p.Prime] (m : Fin (h - 1) → RingHom.ker q) :
    FormalGroupDeformation π_A F₀ :=
  ⟦F.deformByLubinTate hq hker p h m⟧

/-- Unfolding `FormalGroupDeformation.deformByLubinTate` as the class of
`FormalGroupLift.deformByLubinTate`. -/
theorem deformByLubinTate_def (F : FormalGroupLift π_A F₀) {q : A →+* B}
    (hq : π_B.comp q = π_A) (hker : RingHom.ker q * RingHom.ker q = ⊥)
    (p h : ℕ) [Fact p.Prime] (m : Fin (h - 1) → RingHom.ker q) :
    deformByLubinTate F hq hker p h m = ⟦F.deformByLubinTate hq hker p h m⟧ := (rfl)

/-- Deforming `F` by `0` gives the deformation class `⟦F⟧`. -/
@[simp]
theorem deformByLubinTate_zero (F : FormalGroupLift π_A F₀) {q : A →+* B}
    (hq : π_B.comp q = π_A) (hker : RingHom.ker q * RingHom.ker q = ⊥)
    (p h : ℕ) [Fact p.Prime] :
    deformByLubinTate F hq hker p h 0 = ⟦F⟧ :=
  congrArg Quotient.mk'' (F.deformByLubinTate_zero hq hker p h)

/-- Every Lubin–Tate deformation along `m : Fin (h - 1) → RingHom.ker q` maps to `⟦F.map q hq⟧`
over `B`. -/
@[simp]
theorem map_deformByLubinTate (F : FormalGroupLift π_A F₀) {q : A →+* B}
    (hq : π_B.comp q = π_A) (hker : RingHom.ker q * RingHom.ker q = ⊥)
    (p h : ℕ) [Fact p.Prime] (m : Fin (h - 1) → RingHom.ker q) :
    FormalGroupDeformation.map q hq (deformByLubinTate F hq hker p h m) = ⟦F.map q hq⟧ := by
  rw [deformByLubinTate, map_mk, FormalGroupLift.map_deformByLubinTate]

/-- Base change along a compatible homomorphism `f : A →+* A'` carrying `RingHom.ker q` into
`RingHom.ker q'` transports `deformByLubinTate` to `deformByLubinTate` of `F.map f hf` with
coefficients mapped by `f`. -/
theorem map_deformByLubinTate_of_map_ker_le {A' B' : Type*} [CommRing A'] [CommRing B']
    {π_A' : A' →+* k} {π_B' : B' →+* k} (F : FormalGroupLift π_A F₀) {q : A →+* B}
    (hq : π_B.comp q = π_A) (hker : RingHom.ker q * RingHom.ker q = ⊥)
    {q' : A' →+* B'} (hq' : π_B'.comp q' = π_A') (hker' : RingHom.ker q' * RingHom.ker q' = ⊥)
    (f : A →+* A') (hf : π_A'.comp f = π_A) (hfq : (RingHom.ker q).map f ≤ RingHom.ker q')
    {p h : ℕ} [Fact p.Prime] (m : Fin (h - 1) → RingHom.ker q) :
    FormalGroupDeformation.map f hf (deformByLubinTate F hq hker p h m) =
      deformByLubinTate (F.map f hf) hq' hker' p h
        (fun j ↦ ⟨f (m j), hfq (Ideal.mem_map_of_mem f (m j).property)⟩) := by
  rw [deformByLubinTate, deformByLubinTate, map_mk]
  exact congrArg Quotient.mk'' (F.map_deformByLubinTate_of_map_ker_le hq hker hq' hker' f hf hfq m)

section IdealBasis

variable {I : Ideal A} [Module k I]

private theorem sum_smul_lubinTate_eq (hπ_A : Function.Surjective π_A)
    (hsmul : ∀ (a : A) (y : I), ((π_A a • y : I) : A) = a * y.val)
    {n : ℕ} (b : Fin n → I) (F : FormalGroupLift π_A F₀) (p h : ℕ) [hp : Fact p.Prime]
    (c : Fin n → Fin (h - 1) → k) (m : Fin (h - 1) → I) (hm : ∀ j, m j = ∑ i, c i j • b i) :
    ∑ j : Fin (h - 1),
        (m j : A) • F.formalGroup.lubinTateCocycle (lubinTateIndex hp.out.one_lt j.val) =
      ∑ i, (b i : A) • ∑ j : Fin (h - 1),
        Function.surjInv hπ_A (c i j) •
          F.formalGroup.lubinTateCocycle (lubinTateIndex hp.out.one_lt j.val) := by
  trans ∑ j, ∑ i, (Function.surjInv hπ_A (c i j) * (b i : A)) •
      F.formalGroup.lubinTateCocycle (lubinTateIndex hp.out.one_lt j.val)
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [congrArg Subtype.val (hm j), Submodule.coe_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← hsmul, Function.surjInv_eq hπ_A]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm (Function.surjInv _ _), mul_smul]

private theorem isSymmetricCocycle_basisComp
    (hsmul : ∀ (a : A) (y : I), ((π_A a • y : I) : A) = a * y.val)
    {n : ℕ} (b : Module.Basis (Fin n) k I) (F : FormalGroupLift π_A F₀)
    {Φ : MvPowerSeries (Fin 2) A} (hΦ : F.formalGroup.IsSymmetricCocycle Φ)
    (hΦI : ∀ d, coeff d Φ ∈ I) (i : Fin n) :
    F₀.IsSymmetricCocycle (basisComp b hΦI i) := by
  refine ⟨?_, ?_⟩
  · have h := basisComp_congr b (hf₁ := coeff_subst_mem_of_coeff_mem .X_X hΦI) (hf₂ := hΦI)
      hΦ.subst_swap i
    simpa only [basisComp_subst hsmul b hΦI .X_X i,
      ← Function.comp_def (MvPowerSeries.map π_A), MvPowerSeries.map_comp_X_pair] using h
  · have hs1 : HasSubst ![(X 0 : MvPowerSeries (Fin 3) A), X 1] := .X_X
    have hs2 : HasSubst ![F.formalGroup.toPowerSeries.subst
        ![(X 0 : MvPowerSeries (Fin 3) A), X 1], X 2] :=
      .cons_subst_zero_left 0 1 2 F.formalGroup.zero_constantCoeff
    have hs3 : HasSubst ![(X 0 : MvPowerSeries (Fin 3) A),
        F.formalGroup.toPowerSeries.subst ![X 1, X 2]] :=
      .cons_subst_zero_right 0 1 2 F.formalGroup.zero_constantCoeff
    have hs4 : HasSubst ![(X 1 : MvPowerSeries (Fin 3) A), X 2] := .X_X
    have hsub {b : Fin 2 → MvPowerSeries (Fin 3) A} (hb : HasSubst b) :=
      coeff_subst_mem_of_coeff_mem hb hΦI
    have hadd {b₁ b₂ : Fin 2 → MvPowerSeries (Fin 3) A} (hb₁ : HasSubst b₁) (hb₂ : HasSubst b₂)
        (d : Fin 3 →₀ ℕ) : coeff d (Φ.subst b₁ + Φ.subst b₂) ∈ I := by
      rw [map_add]; exact I.add_mem (hsub hb₁ d) (hsub hb₂ d)
    have h := basisComp_congr b (hf₁ := hadd hs1 hs2) (hf₂ := hadd hs3 hs4)
      hΦ.subst_add_subst_eq i
    rw [basisComp_add b (hsub hs1) (hsub hs2), basisComp_add b (hsub hs3) (hsub hs4),
      basisComp_subst hsmul b hΦI hs1 i, basisComp_subst hsmul b hΦI hs2 i,
      basisComp_subst hsmul b hΦI hs3 i, basisComp_subst hsmul b hΦI hs4 i] at h
    simpa only [← Function.comp_def (MvPowerSeries.map π_A), MvPowerSeries.map_comp_X_pair,
      F.formalGroup.map_comp_subst_left π_A, F.formalGroup.map_comp_subst_right π_A,
      F.map_eq] using h

end IdealBasis

private theorem deformationCocycle_deformByLubinTate_sub {F G : FormalGroupLift π_A F₀}
    {q : A →+* B} (hq : π_B.comp q = π_A) (hker : RingHom.ker q * RingHom.ker q = ⊥) (p h : ℕ)
    [hp : Fact p.Prime] (m : Fin (h - 1) → RingHom.ker q)
    (hFG : ∀ d, coeff d (G.formalGroup.toPowerSeries - F.formalGroup.toPowerSeries) ∈
      RingHom.ker q) :
    (F.deformByLubinTate hq hker p h m).formalGroup.deformationCocycle G.formalGroup =
      F.formalGroup.deformationCocycle G.formalGroup -
        ∑ j : Fin (h - 1),
          (m j : A) • F.formalGroup.lubinTateCocycle (lubinTateIndex hp.out.one_lt j.val) := by
  have hFm := coeff_deformByLubinTate_sub_mem F hq hker p h m
  have htrans := FormalGroup.deformationCocycle_trans hker hFm fun d ↦ by
    rw [← sub_sub_sub_cancel_right _ _ F.formalGroup.toPowerSeries, map_sub]
    exact (RingHom.ker q).sub_mem (hFG d) (hFm d)
  rw [FormalGroupLift.deformationCocycle_deformByLubinTate] at htrans
  linear_combination -htrans

variable [F₀.IsComm]

private theorem map_lubinTateCocycle_lift (F : FormalGroupLift π_A F₀) (m : ℕ+) :
    MvPowerSeries.map π_A (F.formalGroup.lubinTateCocycle m) = F₀.lubinTateCocycle m :=
  (FormalGroup.map_lubinTateCocycle π_A F.formalGroup m).trans
    (FormalGroup.lubinTateCocycle_congr F.map_eq m)

private theorem map_sum_smul_lubinTateCocycle (hπ_A : Function.Surjective π_A)
    (F : FormalGroupLift π_A F₀) (p h : ℕ) [hp : Fact p.Prime] (c : Fin (h - 1) → k) :
    MvPowerSeries.map π_A (∑ j : Fin (h - 1),
      Function.surjInv hπ_A (c j) •
        F.formalGroup.lubinTateCocycle (lubinTateIndex hp.out.one_lt j.val)) =
      ∑ j : Fin (h - 1), c j • F₀.lubinTateCocycle (lubinTateIndex hp.out.one_lt j.val) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [MvPowerSeries.map_smul_ringHom, Function.surjInv_eq hπ_A, map_lubinTateCocycle_lift]

private theorem ker_mul_ker_eq_bot {q : A →+* B} (hq : π_B.comp q = π_A)
    (hker : RingHom.ker π_A * RingHom.ker q = ⊥) :
    RingHom.ker q * RingHom.ker q = ⊥ :=
  Ideal.mul_self_eq_bot_of_le_of_mul_eq_bot (hq ▸ RingHom.ker_le_ker_comp q π_B) hker

private theorem eq_zero_of_sum_lubinTateCocycle_eq_homDefect (hπ_A : Function.Surjective π_A)
    {q : A →+* B} (hFG : (RingHom.ker q).FG) (hker : RingHom.ker π_A * RingHom.ker q = ⊥)
    {p h : ℕ} [hp : Fact p.Prime] [CharP k p] (hF₀ : F₀.height p = h)
    (F : FormalGroupLift π_A F₀) {m : Fin (h - 1) → RingHom.ker q} {g : PowerSeries A}
    (hgI : ∀ n, PowerSeries.coeff n g ∈ RingHom.ker q)
    (hsum : ∑ j : Fin (h - 1),
        (m j : A) • F.formalGroup.lubinTateCocycle (lubinTateIndex hp.out.one_lt j.val) =
      F.formalGroup.homDefect 𝔾ₐ g) : m = 0 := by
  obtain ⟨inst, _, b, hsmul⟩ := Ideal.exists_finBasis_of_surjective hπ_A hFG hker
  let _ := inst
  have hgI' := PowerSeries.mvCoeff_mem_of_coeff_mem hgI
  let gA (i : Fin _) : PowerSeries A := liftOfSurjective hπ_A (basisComp b hgI' i)
  have heq : ∑ i, (b i : A) • ∑ j : Fin (h - 1),
        Function.surjInv hπ_A (b.repr (m j) i) •
          F.formalGroup.lubinTateCocycle (lubinTateIndex hp.out.one_lt j.val) =
      ∑ i, (b i : A) • F.formalGroup.homDefect 𝔾ₐ (gA i) := by
    rw [← sum_smul_lubinTate_eq hπ_A hsmul b F p h _ m fun j ↦ (b.sum_repr (m j)).symm, hsum,
      ← FormalGroup.homDefect_𝔾ₐ_sum_smul, ← eq_sum_smul_liftOfSurjective hπ_A hsmul b hgI']
  have hc0 (i : Fin _) : (fun j : Fin (h - 1) ↦ b.repr (m j) i) = 0 := by
    have hmap := map_eq_of_sum_smul_eq hsmul b heq i
    rw [map_sum_smul_lubinTateCocycle, FormalGroup.map_homDefect_𝔾ₐ, F.map_eq] at hmap
    exact (F₀.sum_smul_lubinTateCocycle_eq_homDefect_𝔾ₐ_iff hp.out
      (F₀.height_eq_natCast_iff.mp hF₀).ge).mp ⟨PowerSeries.map π_A (gA i), hmap⟩
  funext j
  exact b.repr.injective (Finsupp.ext fun i ↦ by
    rw [Pi.zero_apply, map_zero, Finsupp.zero_apply]; exact congrFun (hc0 i) j)

private theorem deformByLubinTate_injective [IsLocalRing B] [IsHausdorff (maximalIdeal B) B]
    (hπ_B : Function.Surjective π_B) {q : A →+* B} (hq : π_B.comp q = π_A)
    (hq_surj : Function.Surjective q) (hFG : (RingHom.ker q).FG)
    (hker : RingHom.ker π_A * RingHom.ker q = ⊥) {p h : ℕ} [Fact p.Prime] [CharP k p]
    (hF₀ : F₀.height p = h) (F : FormalGroupLift π_A F₀) :
    Function.Injective
      (deformByLubinTate F hq (ker_mul_ker_eq_bot hq hker) p h) := by
  set hker_sq := ker_mul_ker_eq_bot hq hker
  have hπ_A : Function.Surjective π_A := hq ▸ hπ_B.comp hq_surj
  intro m₁ m₂ hm
  obtain ⟨φ, hφ_π, hφ_eq⟩ := (mk_eq_mk_iff _ _).mp hm
  have hψ1 : FormalCoordinate.map q φ = 1 :=
    FormalCoordinate.eq_one_of_smul_eq_of_map_eq_one hπ_B
      (by rw [(F.map q hq).map_eq, hF₀])
      (by rw [← FormalCoordinate.map_comp, hq, hφ_π]) (by
        have h1 := congrArg (FormalGroup.map · q) hφ_eq
        rwa [FormalGroup.map_smul, ← FormalGroupLift.formalGroup_map _ q hq,
          ← FormalGroupLift.formalGroup_map _ q hq,
          FormalGroupLift.map_deformByLubinTate, FormalGroupLift.map_deformByLubinTate] at h1)
  have hφI := (FormalCoordinate.map_eq_one_iff q φ).mp hψ1
  set G₁ := F.deformByLubinTate hq hker_sq p h m₁
  set G₂ := F.deformByLubinTate hq hker_sq p h m₂
  obtain ⟨g, -, hgI, hcoc⟩ :=
    (G₁.formalGroup.exists_smul_eq_iff_exists_deformationCocycle_eq_homDefect_𝔾ₐ
      G₂.formalGroup hker_sq).mp ⟨φ, hφI, hφ_eq⟩
  rw [FormalGroup.homDefect_𝔾ₐ_eq_of_coeff_mem hker_sq
        (coeff_deformByLubinTate_sub_mem F hq hker_sq p h m₁) hgI,
      deformationCocycle_deformByLubinTate_sub hq hker_sq p h m₁
        (coeff_deformByLubinTate_sub_mem F hq hker_sq p h m₂),
      FormalGroupLift.deformationCocycle_deformByLubinTate] at hcoc
  have hdiff : ∑ j : Fin (h - 1), ((m₂ j - m₁ j : RingHom.ker q) : A) •
      F.formalGroup.lubinTateCocycle (lubinTateIndex ‹Fact p.Prime›.out.one_lt j.val) =
      F.formalGroup.homDefect 𝔾ₐ g := by
    simpa [AddSubgroupClass.coe_sub, sub_smul, Finset.sum_sub_distrib] using hcoc
  exact (sub_eq_zero.mp (eq_zero_of_sum_lubinTateCocycle_eq_homDefect hπ_A hFG hker hF₀ F
    hgI hdiff)).symm

/-- Decomposes the `i`-th `k`-basis component of an `I`-valued symmetric 2-cocycle `Φ` over `k`
into a linear combination of Lubin–Tate cocycles and a coboundary. -/
private theorem exists_lubinTate_decomp_basisComp
    {I : Ideal A} [Module k I]
    (hsmul : ∀ (a : A) (y : I), ((π_A a • y : I) : A) = a * y.val)
    {n : ℕ} (b : Module.Basis (Fin n) k I) {p h : ℕ} [hp : Fact p.Prime] [CharP k p]
    (hF₀ : F₀.height p = h) (F : FormalGroupLift π_A F₀) {Φ : MvPowerSeries (Fin 2) A}
    (hΦ_coc : F.formalGroup.IsSymmetricCocycle Φ) (hΦ₀ : constantCoeff Φ = 0)
    (hΦI : ∀ d, coeff d Φ ∈ I) (i : Fin n) :
    ∃ (c : Fin (h - 1) → k) (gk : PowerSeries k),
      PowerSeries.constantCoeff gk = 0 ∧
        basisComp b hΦI i =
          ∑ j : Fin (h - 1), c j • F₀.lubinTateCocycle (lubinTateIndex hp.out.one_lt j.val) +
          F₀.homDefect 𝔾ₐ gk := by
  have h0 : constantCoeff (basisComp b hΦI i) = 0 := by
    have hΦ0' : (⟨constantCoeff Φ, by simpa using hΦI 0⟩ : I) = 0 := Subtype.ext hΦ₀
    simp [hΦ0']
  obtain ⟨c, ⟨gk, hgk₀, hgk⟩, -⟩ :=
    (isSymmetricCocycle_basisComp hsmul b F hΦ_coc hΦI
      i).existsUnique_sum_smul_lubinTateCocycle_add_homDefect_𝔾ₐ hp.out
      (CharP.cast_eq_zero k p) (F₀.height_eq_natCast_iff.mp hF₀).ge
      (F₀.coeff_nsmulSeries_ne_zero_of_height_eq hF₀).isUnit h0
  exact ⟨c, gk, hgk₀, hgk⟩

private theorem exists_lubinTate_decomp_of_coeff_mem (hπ_A : Function.Surjective π_A)
    {q : A →+* B} (hFG : (RingHom.ker q).FG) (hker : RingHom.ker π_A * RingHom.ker q = ⊥)
    {p h : ℕ} [hp : Fact p.Prime] [CharP k p] (hF₀ : F₀.height p = h)
    (F : FormalGroupLift π_A F₀) {Φ : MvPowerSeries (Fin 2) A}
    (hΦ_coc : F.formalGroup.IsSymmetricCocycle Φ) (hΦ₀ : constantCoeff Φ = 0)
    (hΦI : ∀ d, coeff d Φ ∈ RingHom.ker q) :
    ∃ (m : Fin (h - 1) → RingHom.ker q) (g : PowerSeries A),
      PowerSeries.constantCoeff g = 0 ∧ (∀ n, PowerSeries.coeff n g ∈ RingHom.ker q) ∧
      Φ = ∑ j : Fin (h - 1),
          (m j : A) • F.formalGroup.lubinTateCocycle (lubinTateIndex hp.out.one_lt j.val) +
        F.formalGroup.homDefect 𝔾ₐ g := by
  -- 1. Equip `RingHom.ker q` with a finite `k`-basis `b`.
  obtain ⟨inst, _, b, hsmul⟩ := Ideal.exists_finBasis_of_surjective hπ_A hFG hker
  let _ := inst
  -- 2. Decompose each basis component over `k` and lift the coboundary series to `A`.
  choose ck gk hgk₀ hΦk_eq using fun i ↦
    exists_lubinTate_decomp_basisComp hsmul b hF₀ F hΦ_coc hΦ₀ hΦI i
  let gA (i : Fin _) : PowerSeries A :=
    liftOfSurjective hπ_A (gk i) -
      PowerSeries.C (PowerSeries.constantCoeff (liftOfSurjective hπ_A (gk i)))
  -- 3. Reassemble the `RingHom.ker q`-valued combination and verify it componentwise along `b`.
  refine ⟨fun j ↦ ∑ i, ck i j • b i, ∑ i, (b i : A) • gA i,
    by rw [map_sum]; exact Finset.sum_eq_zero fun i _ ↦ by simp [gA],
    fun n ↦ by
      rw [map_sum]; exact Ideal.sum_mem _ fun i _ ↦ by
        rw [PowerSeries.coeff_smul, smul_eq_mul]
        exact (RingHom.ker q).mul_mem_right _ (b i).property,
    ?_⟩
  rw [sum_smul_lubinTate_eq hπ_A hsmul b F p h ck _ (fun _ ↦ rfl),
    FormalGroup.homDefect_𝔾ₐ_sum_smul, ← Finset.sum_add_distrib]
  conv_lhs => rw [eq_sum_smul_liftOfSurjective hπ_A hsmul b hΦI]
  simp_rw [← smul_add]
  refine sum_smul_eq_of_map_eq hsmul b fun i ↦ ?_
  have hgA : PowerSeries.map π_A (gA i) = gk i := by
    have hlift : PowerSeries.map π_A (liftOfSurjective hπ_A (gk i)) = gk i :=
      MvPowerSeries.map_liftOfSurjective hπ_A (gk i)
    dsimp only [gA]
    rw [map_sub, PowerSeries.map_C, ← PowerSeries.constantCoeff_map, hlift, hgk₀ i, map_zero,
      sub_zero]
  rw [map_liftOfSurjective, map_add, map_sum_smul_lubinTateCocycle, FormalGroup.map_homDefect_𝔾ₐ,
    F.map_eq, hgA, hΦk_eq]

private theorem deformByLubinTate_surjective {q : A →+* B} (hπ_B : Function.Surjective π_B)
    (hq : π_B.comp q = π_A) (hq_surj : Function.Surjective q) (hFG : (RingHom.ker q).FG)
    (hker : RingHom.ker π_A * RingHom.ker q = ⊥) {p h : ℕ} [Fact p.Prime] [CharP k p]
    (hF₀ : F₀.height p = h) (F : FormalGroupLift π_A F₀) :
    Function.Surjective (fun m : Fin (h - 1) → RingHom.ker q ↦
      (⟨deformByLubinTate F hq (ker_mul_ker_eq_bot hq hker) p h m,
        map_deformByLubinTate F hq _ p h m⟩ :
        {x : FormalGroupDeformation π_A F₀ //
          FormalGroupDeformation.map q hq x = ⟦F.map q hq⟧})) := by
  have hle : RingHom.ker q ≤ RingHom.ker π_A := hq ▸ RingHom.ker_le_ker_comp q π_B
  set hker_sq := ker_mul_ker_eq_bot hq hker
  have hπ_A : Function.Surjective π_A := hq ▸ hπ_B.comp hq_surj
  have : IsLocalHom q := q.isLocalHom_of_surjective_of_isNilpotent_ker hq_surj fun _ hy ↦
    Ideal.isNilpotent_of_mul_self_eq_bot hker_sq hy
  rintro ⟨x, hx⟩
  induction x using Quotient.inductionOn with | _ G₀ =>
  -- Normalize the representative `G₀` so that `G.map q hq = F.map q hq`, then decompose
  -- `F.deformationCocycle G` into Lubin–Tate cocycles plus a coboundary `homDefect 𝔾ₐ g`.
  obtain ⟨G, hG_eq, hGq⟩ :=
    exists_mk_eq_and_map_eq hq (FormalCoordinate.map_surjective_of_isLocalHom q hq_surj) hx
  have hFG_mem := (G.map_eq_map_iff F hq).mp hGq
  obtain ⟨m, g, hg₀, hgI, hΦ_decomp⟩ :=
    exists_lubinTate_decomp_of_coeff_mem hπ_A hFG hker hF₀ F
      (F.formalGroup.isSymmetricCocycle_deformationCocycle G.formalGroup hker_sq hFG_mem)
      (F.formalGroup.constantCoeff_deformationCocycle G.formalGroup)
      (FormalGroup.coeff_deformationCocycle_mem_iff.mpr hFG_mem)
  set Fm := F.deformByLubinTate hq hker_sq p h m
  have hFmG_coc : Fm.formalGroup.deformationCocycle G.formalGroup =
      Fm.formalGroup.homDefect 𝔾ₐ g := by
    rw [FormalGroup.homDefect_𝔾ₐ_eq_of_coeff_mem hker_sq
          (coeff_deformByLubinTate_sub_mem F hq hker_sq p h m) hgI,
        deformationCocycle_deformByLubinTate_sub hq hker_sq p h m hFG_mem, hΦ_decomp,
        add_sub_cancel_left]
  obtain ⟨φ, hφI, hφ_smul⟩ :=
    (Fm.formalGroup.exists_smul_eq_iff_exists_deformationCocycle_eq_homDefect_𝔾ₐ
      G.formalGroup hker_sq).mpr ⟨g, hg₀, hgI, hFmG_coc⟩
  have hφ_π : FormalCoordinate.map π_A φ = 1 :=
    (FormalCoordinate.map_eq_one_iff π_A φ).mpr fun n ↦ hle (hφI n)
  exact ⟨m, Subtype.ext (((mk_eq_mk_iff Fm G).mpr ⟨φ, hφ_π, hφ_smul⟩).trans hG_eq)⟩

/-- **Lubin–Tate square-zero fibre theorem.** Let `F₀` be a commutative formal group law of finite
height `h` over a field `k` of characteristic `p`. Let `q : A →+* B` be a surjective ring
homomorphism compatible with reductions `π_A : A →+* k` and `π_B : B →+* k` (`π_B` surjective),
where `B` is an `𝔪`-adically Hausdorff local ring, `RingHom.ker q` is finitely generated, and
`RingHom.ker π_A * RingHom.ker q = ⊥`. Then for every lift `F : FormalGroupLift π_A F₀`,
`deformByLubinTate` gives an equivalence from `Fin (h - 1) → RingHom.ker q` onto the fibre of
`FormalGroupDeformation.map q hq` over `⟦F.map q hq⟧`. -/
noncomputable def squareZeroFiberEquiv [IsLocalRing B] [IsHausdorff (maximalIdeal B) B]
    (hπ_B : Function.Surjective π_B) {q : A →+* B} (hq : π_B.comp q = π_A)
    (hq_surj : Function.Surjective q) (hFG : (RingHom.ker q).FG)
    (hker : RingHom.ker π_A * RingHom.ker q = ⊥) {p h : ℕ} [Fact p.Prime] [CharP k p]
    (hF₀ : F₀.height p = h) (F : FormalGroupLift π_A F₀) :
    (Fin (h - 1) → RingHom.ker q) ≃
      {x : FormalGroupDeformation π_A F₀ //
        FormalGroupDeformation.map q hq x = ⟦F.map q hq⟧} :=
  Equiv.ofBijective
    (fun m ↦ ⟨deformByLubinTate F hq (ker_mul_ker_eq_bot hq hker) p h m,
      map_deformByLubinTate F hq _ p h m⟩)
    ⟨fun _ _ hm ↦ deformByLubinTate_injective hπ_B hq hq_surj hFG hker hF₀ F
      (congrArg Subtype.val hm),
    deformByLubinTate_surjective hπ_B hq hq_surj hFG hker hF₀ F⟩

/-- `squareZeroFiberEquiv` acts by `deformByLubinTate`. -/
@[simp]
theorem squareZeroFiberEquiv_apply_coe [IsLocalRing B] [IsHausdorff (maximalIdeal B) B]
    (hπ_B : Function.Surjective π_B) {q : A →+* B} (hq : π_B.comp q = π_A)
    (hq_surj : Function.Surjective q) (hFG : (RingHom.ker q).FG)
    (hker : RingHom.ker π_A * RingHom.ker q = ⊥) {p h : ℕ} [Fact p.Prime] [CharP k p]
    (hF₀ : F₀.height p = h) (F : FormalGroupLift π_A F₀)
    (m : Fin (h - 1) → RingHom.ker q) :
    (squareZeroFiberEquiv hπ_B hq hq_surj hFG hker hF₀ F m).val =
      deformByLubinTate F hq
        (Ideal.mul_self_eq_bot_of_le_of_mul_eq_bot (hq ▸ RingHom.ker_le_ker_comp q π_B) hker)
        p h m := by
  rw [squareZeroFiberEquiv]
  exact congrArg Subtype.val (congrFun (Equiv.coe_ofBijective _ _) m)

/-- **Height-one rigidity across square-zero extensions.** If `F₀` has height `1` over a field `k`
of characteristic `p`, then base change of deformations along any surjective `q : A →+* B` onto an
`𝔪`-adically Hausdorff local ring `B` with finitely generated kernel annihilated by `ker π_A` is
bijective. -/
theorem bijective_map_of_height_eq_one [IsLocalRing B] [IsHausdorff (maximalIdeal B) B]
    (hπ_B : Function.Surjective π_B) {q : A →+* B} (hq : π_B.comp q = π_A)
    (hq_surj : Function.Surjective q) (hFG : (RingHom.ker q).FG)
    (hker : RingHom.ker π_A * RingHom.ker q = ⊥) {p : ℕ} [Fact p.Prime] [CharP k p]
    (hF₀ : F₀.height p = 1) :
    Function.Bijective
      (FormalGroupDeformation.map q hq :
        FormalGroupDeformation π_A F₀ → FormalGroupDeformation π_B F₀) := by
  refine ⟨fun x₁ x₂ hx ↦ ?_, map_surjective hq hq_surj⟩
  induction x₂ using Quotient.inductionOn with | _ F =>
  rw [map_mk] at hx
  have : IsEmpty (Fin (1 - 1)) := inferInstanceAs (IsEmpty (Fin 0))
  have hsub := (squareZeroFiberEquiv hπ_B hq hq_surj hFG hker hF₀ F).symm.injective.subsingleton
  exact congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨x₁, hx⟩ ⟨⟦F⟧, map_mk q hq F⟩)

private noncomputable def dualNumberTrivialLift (F₀ : FormalGroup k) [F₀.IsComm] :
    FormalGroupLift (TrivSqZeroExt.fstHom k k k).toRingHom F₀ :=
  FormalGroupLift.ofSection F₀ (TrivSqZeroExt.fstHom k k k).toRingHom
    (algebraMap k (DualNumber k)) (RingHom.ext fun x ↦ by simp)

private theorem dualNumberTrivialLift_def (F₀ : FormalGroup k) [F₀.IsComm] :
    dualNumberTrivialLift F₀ =
      FormalGroupLift.ofSection F₀ (TrivSqZeroExt.fstHom k k k).toRingHom
        (algebraMap k (DualNumber k)) (RingHom.ext fun x ↦ by simp) := (rfl)

/-- **The Lubin–Tate tangent space.** For a commutative formal group law `F₀` of finite height `h`
over a field `k` of characteristic `p`, the set of deformations of `F₀` over the dual numbers
`DualNumber k = k[ε]` (`ε² = 0`) is canonically equivalent to `Fin (h - 1) → k`. -/
noncomputable def dualNumberEquiv {p h : ℕ} [Fact p.Prime] [CharP k p]
    (hF₀ : F₀.height p = h) :
    (Fin (h - 1) → k) ≃
      FormalGroupDeformation (TrivSqZeroExt.fstHom k k k).toRingHom F₀ :=
  (Equiv.piCongrRight fun _ ↦ (TrivSqZeroExt.kerIdealLinearEquiv k k).toEquiv).trans <|
    (squareZeroFiberEquiv (B := k) (π_B := RingHom.id k)
      (q := (TrivSqZeroExt.fstHom k k k).toRingHom)
      Function.surjective_id (RingHom.id_comp _)
      TrivSqZeroExt.fst_surjective (TrivSqZeroExt.fg_kerIdeal (R := k) (M := k))
      ((pow_two _).symm.trans (TrivSqZeroExt.kerIdeal_sq k k))
      hF₀ (dualNumberTrivialLift F₀)).trans
      (Equiv.subtypeUnivEquiv fun _ ↦ Subsingleton.elim _ _)

/-- Evaluating `dualNumberEquiv` deforms the trivial lift along `ε • cⱼ`. -/
theorem dualNumberEquiv_apply {p h : ℕ} [Fact p.Prime] [CharP k p]
    (hF₀ : F₀.height p = h) (c : Fin (h - 1) → k) :
    dualNumberEquiv hF₀ c =
      deformByLubinTate
        (FormalGroupLift.ofSection F₀ (TrivSqZeroExt.fstHom k k k).toRingHom
          (algebraMap k (DualNumber k)) (RingHom.ext fun x ↦ by simp))
        (RingHom.id_comp _) ((pow_two _).symm.trans (TrivSqZeroExt.kerIdeal_sq k k))
        p h (fun j ↦ ⟨TrivSqZeroExt.inr (c j), by simp [RingHom.mem_ker]⟩) := by
  have h1 : dualNumberEquiv hF₀ c =
      (squareZeroFiberEquiv (B := k) (π_B := RingHom.id k)
        (q := (TrivSqZeroExt.fstHom k k k).toRingHom)
        Function.surjective_id (RingHom.id_comp _)
        TrivSqZeroExt.fst_surjective (TrivSqZeroExt.fg_kerIdeal (R := k) (M := k))
        ((pow_two _).symm.trans (TrivSqZeroExt.kerIdeal_sq k k))
        hF₀ (dualNumberTrivialLift F₀)
        (Equiv.piCongrRight (fun _ ↦ (TrivSqZeroExt.kerIdealLinearEquiv k k).toEquiv) c)).val :=
    (Equiv.trans_apply _ _ c).trans
      (Equiv.subtypeUnivEquiv_apply (fun _ ↦ Subsingleton.elim _ _) _)
  refine h1.trans ((squareZeroFiberEquiv_apply_coe _ _ _ _ _ _ _ _).trans ?_)
  rw [dualNumberTrivialLift_def]
  congr 1
  funext j
  exact Subtype.ext <| by
    rw [Equiv.piCongrRight_apply, Pi.map_apply, LinearEquiv.coe_toEquiv,
      TrivSqZeroExt.coe_kerIdealLinearEquiv]

end SquareZeroFiber

end FormalGroupDeformation

end TauCeti
