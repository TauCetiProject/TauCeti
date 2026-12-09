/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ModEq

/-!
# Residue classes in a finite adelic box

Reduce the `S`-projection of a vector of the integral box `B_S` modulo the completion `N Ô` of an
ideal `N` of `R`. The indicators of the residue classes are the finite factors in the residue
expansion of a Schrödinger vacuum.

Two vectors of the box have the same residue exactly when the projected coordinates of their
difference lie in `N Ô`. For a principal ideal `r R` with `r ≠ 0` this means that the difference
lies in the scaled box `r B_S`, so the indicator of the class of a vector `y` of the box is the
indicator of the translate `y + r B_S`; a residue not represented in the box has the zero
indicator. When `N ≠ 0` and the local integer rings at the places in `S` are compact, every residue
indicator is Schwartz–Bruhat above `S`.

## Main definitions

* `TauCeti.integralBoxResidue`: the reduction modulo `N Ô` of a vector of `B_S`.
* `TauCeti.integralBoxResidueIndicator`: the indicator of one residue class in `B_S`.

## Main results

* `TauCeti.integralBoxResidue_eq_iff_sub_mem`: two vectors of `B_S` have the same residue modulo
  `N Ô` exactly when the projected coordinates of their difference lie in `N Ô`.
* `TauCeti.integralBoxResidue_eq_iff`: modulo `r Ô`, exactly when their difference lies in
  `r B_S`.
* `TauCeti.integralBoxResidueIndicator_integralBoxResidue`: the indicator of the class of `y`
  modulo `r Ô` is the indicator of `y + r B_S`.
* `TauCeti.isSchwartzBruhatAbove_integralBoxResidueIndicator`: for `N ≠ 0`, residue indicators
  modulo `N Ô` are Schwartz–Bruhat above `S` when the local integer rings at `S` are compact.

The residue indicators follow TauCeti PR #49518 (sqrt-of-2), and the residue classes play the role
of the `modDatum` indices of `New.exists_rho_finVec_vacElem_eq_sum_modDatum` in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing

namespace TauCeti

variable {R K ι : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Finite ι]

/-- An integral finite idele `t` scales the box into itself: `t B_S ≤ B_S`. -/
theorem scaledIntegralBox_le_integralBox {S : Set (HeightOneSpectrum R)}
    {t : (FiniteAdeleRing R K)ˣ} (ht : (t : FiniteAdeleRing R K) ∈ integralAdeles R K) :
    scaledIntegralBox (K := K) (ι := ι) S t ≤ integralBox S := by
  intro x hx
  obtain ⟨v, hv, hpr⟩ := exists_projectPlaces_eq_smul_of_mem_scaledIntegralBox hx
  refine (mem_integralBox_iff S x).mpr fun i ↦ ?_
  rw [hpr, Pi.smul_apply, smul_eq_mul]
  exact mul_mem ht (hv i)

/-- The finite idele of a nonzero `r ∈ R` is integral. -/
private theorem unitEmbedding_mk0_mem_integralAdeles {r : R} (hr : algebraMap R K r ≠ 0) :
    ((unitEmbedding R K (Units.mk0 _ hr) : (FiniteAdeleRing R K)ˣ) : FiniteAdeleRing R K) ∈
      integralAdeles R K := by
  rw [unitEmbedding_apply, Units.val_mk0, ← IsScalarTower.algebraMap_apply]
  exact Subalgebra.algebraMap_mem _ r

/-- The reduction modulo `N Ô` of the `S`-projection of a vector of the integral box `B_S`. -/
def integralBoxResidue (S : Set (HeightOneSpectrum R)) (N : Ideal R)
    (x : integralBox (K := K) (ι := ι) S) : ι → integralAdeles R K ⧸ completedIdeal K N :=
  fun i ↦ Ideal.Quotient.mk _
    ⟨projectPlaces S x.val i, (mem_integralBox_iff S x.val).mp x.property i⟩

/-- Each coordinate of the residue is the class of the projected integral coordinate. -/
@[simp]
theorem integralBoxResidue_apply (S : Set (HeightOneSpectrum R)) (N : Ideal R)
    (x : integralBox (K := K) (ι := ι) S) (i : ι) :
    integralBoxResidue S N x i = Ideal.Quotient.mk (completedIdeal K N)
      ⟨projectPlaces S x.val i, (mem_integralBox_iff S x.val).mp x.property i⟩ := (rfl)

/-- Two vectors of the box have the same residue modulo `N Ô` exactly when the projected
coordinates of their difference lie in `N Ô`. -/
theorem integralBoxResidue_eq_iff_sub_mem (S : Set (HeightOneSpectrum R)) (N : Ideal R)
    (x y : integralBox (K := K) (ι := ι) S) :
    integralBoxResidue S N x = integralBoxResidue S N y ↔
      ∀ i, (⟨projectPlaces S (x.val - y.val) i, (mem_integralBox_iff S _).mp
        (sub_mem x.property y.property) i⟩ : integralAdeles R K) ∈ completedIdeal K N := by
  simp only [funext_iff, integralBoxResidue_apply, Ideal.Quotient.eq]
  refine forall_congr' fun i ↦ Iff.of_eq (congrArg (· ∈ completedIdeal K N) (Subtype.ext ?_))
  simp [projectPlaces_sub]

/-- Equal residues modulo `N Ô` give equal residues modulo `N' Ô` for every `N' ⊇ N`. -/
theorem integralBoxResidue_eq_of_le {S : Set (HeightOneSpectrum R)} {N N' : Ideal R}
    (h : N ≤ N') {x y : integralBox (K := K) (ι := ι) S}
    (hxy : integralBoxResidue S N x = integralBoxResidue S N y) :
    integralBoxResidue S N' x = integralBoxResidue S N' y :=
  (integralBoxResidue_eq_iff_sub_mem S N' x y).mpr fun i ↦
    completedIdeal_mono (K := K) h ((integralBoxResidue_eq_iff_sub_mem S N x y).mp hxy i)

/-- Modulo `r Ô`, two vectors of the box have the same residue exactly when their difference
lies in the scaled box `r B_S`. -/
theorem integralBoxResidue_eq_iff (S : Set (HeightOneSpectrum R)) {r : R}
    (hr : algebraMap R K r ≠ 0) (x y : integralBox (K := K) (ι := ι) S) :
    integralBoxResidue S (Ideal.span {r}) x = integralBoxResidue S (Ideal.span {r}) y ↔
      x.val - y.val ∈ scaledIntegralBox S (unitEmbedding R K (Units.mk0 _ hr)) := by
  have hr₀ : r ≠ 0 := fun h ↦ hr (by rw [h, map_zero])
  simp only [mem_scaledIntegralBox, mem_integralBox_iff, integralBoxResidue_apply, funext_iff,
    Ideal.Quotient.eq]
  refine forall_congr' fun i ↦ ?_
  have hp : projectPlaces S ((unitEmbedding R K (Units.mk0 _ hr))⁻¹ • (x.val - y.val)) i =
      algebraMap K _ (algebraMap R K r)⁻¹ *
        (projectPlaces S x.val i - projectPlaces S y.val i) := by
    rw [projectPlaces_smul, projectPlaces_sub, Pi.smul_apply, Pi.sub_apply, Units.smul_def,
      smul_eq_mul, ← map_inv, unitEmbedding_apply, Units.val_inv_eq_inv_val, Units.val_mk0]
  rw [hp, ← modEq_iff_inv_mul_mem (K := K) hr₀]
  exact (modEq_iff_sub_mem_completedIdeal ⟨_, (mem_integralBox_iff S x.val).mp x.property i⟩
    ⟨_, (mem_integralBox_iff S y.val).mp y.property i⟩).symm

/-- The indicator of the vectors of the box `B_S` whose residue modulo `N Ô` is `a`. -/
def integralBoxResidueIndicator (S : Set (HeightOneSpectrum R)) (N : Ideal R)
    (a : ι → integralAdeles R K ⧸ completedIdeal K N) : (ι → FiniteAdeleRing R K) → ℂ :=
  {x | ∃ hx : x ∈ integralBox S, integralBoxResidue S N ⟨x, hx⟩ = a}.indicator fun _ ↦ 1

/-- The residue indicator is the indicator of the vectors of the box with residue `a`. -/
theorem integralBoxResidueIndicator_def (S : Set (HeightOneSpectrum R)) (N : Ideal R)
    (a : ι → integralAdeles R K ⧸ completedIdeal K N) :
    integralBoxResidueIndicator S N a =
      {x | ∃ hx : x ∈ integralBox S, integralBoxResidue S N ⟨x, hx⟩ = a}.indicator
        fun _ ↦ 1 := (rfl)

/-- At a vector of the box with residue `a`, the residue indicator is `1`. -/
@[simp]
theorem integralBoxResidueIndicator_of_integralBoxResidue_eq (S : Set (HeightOneSpectrum R))
    (N : Ideal R) (a : ι → integralAdeles R K ⧸ completedIdeal K N) {x : ι → FiniteAdeleRing R K}
    (hx : x ∈ integralBox S) (h : integralBoxResidue S N ⟨x, hx⟩ = a) :
    integralBoxResidueIndicator S N a x = 1 := by
  rw [integralBoxResidueIndicator_def]
  exact Set.indicator_of_mem (Set.mem_ofPred.mpr ⟨hx, h⟩) _

/-- At a vector of the box with another residue, the residue indicator vanishes. -/
theorem integralBoxResidueIndicator_of_integralBoxResidue_ne (S : Set (HeightOneSpectrum R))
    (N : Ideal R) (a : ι → integralAdeles R K ⧸ completedIdeal K N) {x : ι → FiniteAdeleRing R K}
    (hx : x ∈ integralBox S) (h : integralBoxResidue S N ⟨x, hx⟩ ≠ a) :
    integralBoxResidueIndicator S N a x = 0 := by
  rw [integralBoxResidueIndicator_def]
  exact Set.indicator_of_notMem (by rintro ⟨_, h'⟩; exact h h') _

/-- Off the box, the residue indicator vanishes. -/
@[simp]
theorem integralBoxResidueIndicator_of_notMem (S : Set (HeightOneSpectrum R)) (N : Ideal R)
    (a : ι → integralAdeles R K ⧸ completedIdeal K N) {x : ι → FiniteAdeleRing R K}
    (hx : x ∉ integralBox S) : integralBoxResidueIndicator S N a x = 0 := by
  rw [integralBoxResidueIndicator_def]
  exact Set.indicator_of_notMem (by rintro ⟨h, -⟩; exact hx h) _

/-- The residue indicator is nonzero exactly on the vectors of the box with residue `a`. -/
theorem integralBoxResidueIndicator_ne_zero_iff (S : Set (HeightOneSpectrum R)) (N : Ideal R)
    (a : ι → integralAdeles R K ⧸ completedIdeal K N) (x : ι → FiniteAdeleRing R K) :
    integralBoxResidueIndicator S N a x ≠ 0 ↔
      ∃ h : x ∈ integralBox S, integralBoxResidue S N ⟨x, h⟩ = a := by
  rw [integralBoxResidueIndicator_def, Set.indicator_apply_ne_zero]
  simp

/-- The residue indicator only depends on the coordinates at `S`. -/
@[simp]
theorem integralBoxResidueIndicator_projectPlaces (S : Set (HeightOneSpectrum R)) (N : Ideal R)
    (a : ι → integralAdeles R K ⧸ completedIdeal K N) (x : ι → FiniteAdeleRing R K) :
    integralBoxResidueIndicator S N a (projectPlaces S x) =
      integralBoxResidueIndicator S N a x := by
  by_cases hx : x ∈ integralBox S
  · have hx' := (projectPlaces_mem_integralBox S x).mpr hx
    have he : integralBoxResidue S N ⟨projectPlaces S x, hx'⟩ =
        integralBoxResidue S N ⟨x, hx⟩ := by
      funext i
      simp [projectPlaces_projectPlaces]
    by_cases ha : integralBoxResidue S N ⟨x, hx⟩ = a
    · rw [integralBoxResidueIndicator_of_integralBoxResidue_eq S N a hx' (he.trans ha),
        integralBoxResidueIndicator_of_integralBoxResidue_eq S N a hx ha]
    · rw [integralBoxResidueIndicator_of_integralBoxResidue_ne S N a hx'
          fun h ↦ ha (he.symm.trans h),
        integralBoxResidueIndicator_of_integralBoxResidue_ne S N a hx ha]
  · rw [integralBoxResidueIndicator_of_notMem S N a hx,
      integralBoxResidueIndicator_of_notMem S N a (mt (projectPlaces_mem_integralBox S x).mp hx)]

/-- The indicator of the residue class of `y` modulo `r Ô` is the indicator of the translate
`y + r B_S`. -/
theorem integralBoxResidueIndicator_integralBoxResidue (S : Set (HeightOneSpectrum R)) {r : R}
    (hr : algebraMap R K r ≠ 0) (y : integralBox (K := K) (ι := ι) S)
    (x : ι → FiniteAdeleRing R K) :
    integralBoxResidueIndicator S (Ideal.span {r}) (integralBoxResidue S (Ideal.span {r}) y) x =
      (scaledIntegralBox (K := K) (ι := ι) S (unitEmbedding R K (Units.mk0 _ hr)) :
        Set (ι → FiniteAdeleRing R K)).indicator (fun _ ↦ (1 : ℂ)) (x - y.val) := by
  by_cases hx : x ∈ integralBox S
  · by_cases h : integralBoxResidue S (Ideal.span {r}) ⟨x, hx⟩ =
        integralBoxResidue S (Ideal.span {r}) y
    · rw [integralBoxResidueIndicator_of_integralBoxResidue_eq _ _ _ hx h,
        Set.indicator_of_mem ((integralBoxResidue_eq_iff S hr ⟨x, hx⟩ y).mp h)]
    · rw [integralBoxResidueIndicator_of_integralBoxResidue_ne _ _ _ hx h,
        Set.indicator_of_notMem (mt (integralBoxResidue_eq_iff S hr ⟨x, hx⟩ y).mpr h)]
  · rw [integralBoxResidueIndicator_of_notMem _ _ _ hx, Set.indicator_of_notMem]
    have hle := scaledIntegralBox_le_integralBox (K := K) (ι := ι) (S := S)
      (unitEmbedding_mk0_mem_integralAdeles hr)
    exact fun h ↦ hx <| by simpa using add_mem (hle h) y.property

/-- For a nonzero ideal `N`, the residue indicators modulo `N Ô` are Schwartz–Bruhat above `S`,
provided the local integer rings at the places in `S` are compact. They are constant on the
cosets of the open subgroup `r B_S` for any nonzero `r ∈ N`. -/
theorem isSchwartzBruhatAbove_integralBoxResidueIndicator (S : Set (HeightOneSpectrum R))
    [∀ v : S, CompactSpace (v.val.adicCompletionIntegers K)] {N : Ideal R} (hN : N ≠ ⊥)
    (a : ι → integralAdeles R K ⧸ completedIdeal K N) :
    IsSchwartzBruhatAbove S (integralBoxResidueIndicator (K := K) (ι := ι) S N a) := by
  obtain ⟨r, hrN, hr₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  have hr : algebraMap R K r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr₀
  have hle := scaledIntegralBox_le_integralBox (K := K) (ι := ι) (S := S)
    (unitEmbedding_mk0_mem_integralAdeles hr)
  refine isSchwartzBruhatAbove_iff.mpr ⟨(IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦ ?_,
    integralBoxResidueIndicator_projectPlaces S N a, _,
    isCompact_projectPlaces_piIntegralAdeles S, ?_⟩
  · filter_upwards [((scaledIntegralBox S (unitEmbedding R K (Units.mk0 _ hr))).isOpen.preimage
      (continuous_sub_right x)).mem_nhds (by simp)] with y hy
    by_cases hx : x ∈ integralBox S
    · have hy' : y ∈ integralBox S := by simpa using add_mem (hle hy) hx
      have he : integralBoxResidue S N ⟨y, hy'⟩ = integralBoxResidue S N ⟨x, hx⟩ :=
        integralBoxResidue_eq_of_le ((Ideal.span_singleton_le_iff_mem N).mpr hrN)
          ((integralBoxResidue_eq_iff S hr _ _).mpr hy)
      by_cases ha : integralBoxResidue S N ⟨x, hx⟩ = a
      · rw [integralBoxResidueIndicator_of_integralBoxResidue_eq S N a hy' (he.trans ha),
          integralBoxResidueIndicator_of_integralBoxResidue_eq S N a hx ha]
      · rw [integralBoxResidueIndicator_of_integralBoxResidue_ne S N a hy'
            fun h ↦ ha (he.symm.trans h),
          integralBoxResidueIndicator_of_integralBoxResidue_ne S N a hx ha]
    · have hy' : y ∉ integralBox S := fun h ↦ hx (by simpa using sub_mem h (hle hy))
      rw [integralBoxResidueIndicator_of_notMem S N a hy',
        integralBoxResidueIndicator_of_notMem S N a hx]
  · rintro _ ⟨x, hx, rfl⟩
    have hxB : x ∈ integralBox S := by
      by_contra h
      exact Function.mem_support.mp hx (integralBoxResidueIndicator_of_notMem S N a h)
    exact ⟨projectPlaces S x,
      (mem_integralBox_iff_projectPlaces_mem_piIntegralAdeles S x).mp hxB,
      projectPlaces_projectPlaces S x⟩

end TauCeti
