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

For a principal ideal `r R` with `r ≠ 0`, two vectors of the box have the same residue exactly
when their difference lies in the scaled box `r B_S`. So the indicator of a residue class is the
indicator of a translate of `r B_S`, hence Schwartz–Bruhat above `S`.

## Main definitions

* `TauCeti.integralBoxResidue`: the reduction modulo `N Ô` of a vector of `B_S`.
* `TauCeti.integralBoxResidueIndicator`: the indicator of one residue class in `B_S`.

## Main results

* `TauCeti.integralBoxResidue_eq_iff`: modulo `r Ô`, two vectors of `B_S` have the same residue
  exactly when their difference lies in `r B_S`.
* `TauCeti.integralBoxResidueIndicator_integralBoxResidue`: the indicator of the class of `y`
  modulo `r Ô` is the indicator of `y + r B_S`.
* `TauCeti.isSchwartzBruhatAbove_integralBoxResidueIndicator`: residue indicators modulo `r Ô`
  are Schwartz–Bruhat above `S`.

The residue indicators follow TauCeti PR #49518 (sqrt-of-2), and the residue classes play the role
of the `modDatum` indices of `New.exists_rho_finVec_vacElem_eq_sum_modDatum` in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing

namespace TauCeti

variable {R K ι : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Finite ι]

/-- The reduction modulo `N Ô` of the `S`-projection of a vector of the integral box `B_S`. -/
def integralBoxResidue (S : Set (HeightOneSpectrum R)) (N : Ideal R)
    (x : integralBox (K := K) (ι := ι) S) : ι → integralAdeles R K ⧸ completedIdeal K N :=
  fun i ↦ Ideal.Quotient.mk _
    ⟨projectPlaces S x.val i, (mem_integralBox_iff S x.val).mp x.property i⟩

/-- Modulo `r Ô`, two vectors of the box have the same residue exactly when their difference
lies in the scaled box `r B_S`. -/
theorem integralBoxResidue_eq_iff (S : Set (HeightOneSpectrum R)) {r : R} (hr : r ≠ 0)
    (x y : integralBox (K := K) (ι := ι) S) :
    integralBoxResidue S (Ideal.span {r}) x = integralBoxResidue S (Ideal.span {r}) y ↔
      x.val - y.val ∈ scaledIntegralBox S (unitOfNeZero r hr) := by
  simp only [mem_scaledIntegralBox, mem_integralBox_iff, integralBoxResidue, funext_iff,
    Ideal.Quotient.eq]
  refine forall_congr' fun i ↦ ?_
  have hp : projectPlaces S (((unitOfNeZero (K := K) r hr)⁻¹ : (FiniteAdeleRing R K)ˣ) •
      (x.val - y.val)) i = algebraMap K _ (algebraMap R K r)⁻¹ *
        (projectPlaces S x.val i - projectPlaces S y.val i) := by
    simp only [projectPlaces_eq_smul, Pi.smul_apply, Pi.sub_apply, Units.smul_def, smul_eq_mul,
      coe_inv_unitOfNeZero]
    ring
  rw [hp, ← modEq_iff_inv_mul_mem (K := K) hr]
  exact (modEq_iff_sub_mem_completedIdeal ⟨_, (mem_integralBox_iff S x.val).mp x.property i⟩
    ⟨_, (mem_integralBox_iff S y.val).mp y.property i⟩).symm

open Classical in
/-- The indicator of the vectors of the box `B_S` whose residue modulo `N Ô` is `a`. -/
def integralBoxResidueIndicator (S : Set (HeightOneSpectrum R)) (N : Ideal R)
    (a : ι → integralAdeles R K ⧸ completedIdeal K N) (x : ι → FiniteAdeleRing R K) : ℂ :=
  if h : x ∈ integralBox S then if integralBoxResidue S N ⟨x, h⟩ = a then 1 else 0 else 0

/-- On the box, the residue indicator tests the residue. -/
theorem integralBoxResidueIndicator_of_mem (S : Set (HeightOneSpectrum R)) (N : Ideal R)
    (a : ι → integralAdeles R K ⧸ completedIdeal K N) {x : ι → FiniteAdeleRing R K}
    (hx : x ∈ integralBox S) [Decidable (integralBoxResidue S N ⟨x, hx⟩ = a)] :
    integralBoxResidueIndicator S N a x =
      if integralBoxResidue S N ⟨x, hx⟩ = a then 1 else 0 := by
  by_cases h : integralBoxResidue S N ⟨x, hx⟩ = a <;> simp [integralBoxResidueIndicator, hx, h]

/-- Off the box, the residue indicator vanishes. -/
@[simp]
theorem integralBoxResidueIndicator_of_notMem (S : Set (HeightOneSpectrum R)) (N : Ideal R)
    (a : ι → integralAdeles R K ⧸ completedIdeal K N) {x : ι → FiniteAdeleRing R K}
    (hx : x ∉ integralBox S) : integralBoxResidueIndicator S N a x = 0 := by
  simp only [integralBoxResidueIndicator, hx, ↓reduceDIte]

/-- The residue indicator is nonzero exactly on the vectors of the box with residue `a`. -/
theorem integralBoxResidueIndicator_ne_zero_iff (S : Set (HeightOneSpectrum R)) (N : Ideal R)
    (a : ι → integralAdeles R K ⧸ completedIdeal K N) (x : ι → FiniteAdeleRing R K) :
    integralBoxResidueIndicator S N a x ≠ 0 ↔
      ∃ h : x ∈ integralBox S, integralBoxResidue S N ⟨x, h⟩ = a := by
  unfold integralBoxResidueIndicator
  split_ifs with hx ha <;> simp [*]

/-- The residue indicator only depends on the coordinates at `S`. -/
@[simp]
theorem integralBoxResidueIndicator_projectPlaces (S : Set (HeightOneSpectrum R)) (N : Ideal R)
    (a : ι → integralAdeles R K ⧸ completedIdeal K N) (x : ι → FiniteAdeleRing R K) :
    integralBoxResidueIndicator S N a (projectPlaces S x) =
      integralBoxResidueIndicator S N a x := by
  classical
  by_cases hx : x ∈ integralBox S
  · have hx' := (projectPlaces_mem_integralBox S x).mpr hx
    have he : integralBoxResidue S N ⟨projectPlaces S x, hx'⟩ =
        integralBoxResidue S N ⟨x, hx⟩ := by
      funext i
      simp [integralBoxResidue, projectPlaces_projectPlaces]
    rw [integralBoxResidueIndicator_of_mem S N a hx', integralBoxResidueIndicator_of_mem S N a hx,
      he]
  · rw [integralBoxResidueIndicator_of_notMem S N a hx,
      integralBoxResidueIndicator_of_notMem S N a (mt (projectPlaces_mem_integralBox S x).mp hx)]

/-- The indicator of the residue class of `y` modulo `r Ô` is the indicator of the translate
`y + r B_S`. -/
theorem integralBoxResidueIndicator_integralBoxResidue (S : Set (HeightOneSpectrum R)) {r : R}
    (hr : r ≠ 0) (y : integralBox (K := K) (ι := ι) S) (x : ι → FiniteAdeleRing R K) :
    integralBoxResidueIndicator S (Ideal.span {r}) (integralBoxResidue S (Ideal.span {r}) y) x =
      (scaledIntegralBox (K := K) (ι := ι) S (unitOfNeZero r hr) :
        Set (ι → FiniteAdeleRing R K)).indicator (fun _ ↦ (1 : ℂ)) (x - y.val) := by
  classical
  by_cases hx : x ∈ integralBox S
  · rw [integralBoxResidueIndicator_of_mem _ _ _ hx, Set.indicator_apply]
    exact if_congr (integralBoxResidue_eq_iff S hr ⟨x, hx⟩ y) rfl rfl
  · rw [integralBoxResidueIndicator_of_notMem _ _ _ hx, Set.indicator_of_notMem]
    have hle := scaledIntegralBox_le_integralBox (K := K) (ι := ι) (S := S)
      ((coe_unitOfNeZero (K := K) r hr).symm ▸ Subalgebra.algebraMap_mem _ r)
    exact fun h ↦ hx <| by simpa using add_mem (hle h) y.property

/-- Residue indicators modulo `r Ô`, for `r ≠ 0`, are Schwartz–Bruhat above `S`. -/
theorem isSchwartzBruhatAbove_integralBoxResidueIndicator
    [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]
    (S : Set (HeightOneSpectrum R)) {r : R} (hr : r ≠ 0)
    (a : ι → integralAdeles R K ⧸ completedIdeal K (Ideal.span {r})) :
    IsSchwartzBruhatAbove S (integralBoxResidueIndicator (K := K) (ι := ι) S _ a) := by
  by_cases ha : ∃ y, integralBoxResidue S (Ideal.span {r}) y = a
  · obtain ⟨y, rfl⟩ := ha
    convert (isSchwartzBruhatAbove_scaledIntegralBox (K := K) (ι := ι) S
      (unitOfNeZero r hr)).comp_add (-y.val) using 1
    funext x
    rw [integralBoxResidueIndicator_integralBoxResidue, sub_eq_add_neg]
  · convert IsSchwartzBruhatAbove.zero (K := K) (ι := ι) (S := S) using 1
    funext x
    rw [Pi.zero_apply, ← not_ne_iff, integralBoxResidueIndicator_ne_zero_iff]
    exact fun ⟨h, hx⟩ ↦ ha ⟨⟨x, h⟩, hx⟩

end TauCeti
