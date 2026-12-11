/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.LocalInner
import Mathlib.MeasureTheory.Group.Integral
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
indicator.

More generally, a function `Ψ` of vectors of residues lifts to finite adelic vectors: the lift at
`x` is `Ψ` of the residue of the `S`-projection of `x` when that projection is integral, and `0`
otherwise. When `S` is the set of places of a modulus `𝔪` and `N = 𝔪`, so that `Ô / 𝔪 Ô` is the
residue ring `R_𝔪`, this is the lift of a function modulo `𝔪`, used as a test vector in the Weil
representation of a dual pair. The residue indicator is the lift of the indicator of one residue.
When `N ≠ 0` and the local integer rings at the places in `S` are compact, every lift is
Schwartz–Bruhat above `S`.

## Main definitions

* `TauCeti.integralBoxResidue`: the reduction modulo `N Ô` of a vector of `B_S`, an additive
  homomorphism.
* `TauCeti.integralBoxResidueLift`: the lift of a function `Ψ` of residues modulo `N Ô`.
* `TauCeti.integralBoxResidueIndicator`: the indicator of one residue class in `B_S`.

## Main results

* `TauCeti.integralBoxResidue_eq_iff_sub_mem`: two vectors of `B_S` have the same residue modulo
  `N Ô` exactly when the projected coordinates of their difference lie in `N Ô`.
* `TauCeti.integralBoxResidue_span_singleton_eq_iff_sub_mem_scaledIntegralBox`: modulo `r Ô`,
  exactly when their difference lies in `r B_S`.
* `TauCeti.isLocallyConstant_integralBoxResidueLift` and
  `TauCeti.isSchwartzBruhatAbove_integralBoxResidueLift`: for `N ≠ 0`, the lift is locally
  constant, and it is Schwartz–Bruhat above `S` when the local integer rings at `S` are compact.
* `TauCeti.integralBoxResidueLift_single`: the residue indicator of `a` is the lift of the
  indicator of `a`, the point mass at `a`.
* `TauCeti.integralBoxResidueLift_one`, `TauCeti.integralBoxResidueLift_mul` and
  `TauCeti.integralBoxResidueLift_star`: the lift of `1` is the box indicator, and the lift is
  multiplicative and commutes with conjugation.
* `TauCeti.integralBoxResidueLift_zero`, `TauCeti.integralBoxResidueLift_add`,
  `TauCeti.integralBoxResidueLift_neg`, `TauCeti.integralBoxResidueLift_sub` and
  `TauCeti.integralBoxResidueLift_smul`: the lift is additive and `ℂ`-linear.
* `TauCeti.integralBoxResidueLift_integralBoxResidue_add`: translating `Ψ` by the residue of a
  vector `z` of `B_S` translates the lift by `z`.
* `TauCeti.integralBoxResidue_coe_eq_mk` and `TauCeti.integralBoxResidueLift_mk_add`: when `S`
  contains the places dividing `N`, the residue of an integral vector is its reduction modulo
  `N Ô`, so translating `Ψ` by that reduction translates the lift by the vector.
* `TauCeti.setIntegral_integralBoxResidueLift` and `TauCeti.localInner_integralBoxResidueLift`:
  when `S` contains the places dividing `N ≠ 0` and the residues are finite in number, the
  integral of a lift over the vectors integral outside `S` is the mean of `Ψ` times the mass of
  `Ô^ι`, and the local inner product of two lifts is the mean of `conj Ψ * Ψ'` times that mass.
* `TauCeti.finsum_integralBoxResidueIndicator`: when the box has finitely many represented
  residues, their indicators sum to the indicator of the box.
* `TauCeti.integralBoxResidueIndicator_span_singleton_eq_indicator_scaledIntegralBox_sub`: the
  indicator of the class of `y` modulo `r Ô` is the indicator of `y + r B_S`.
* `TauCeti.integralBoxResidueIndicator_eq_of_sub_mem_scaledIntegralBox` and
  `TauCeti.isLocallyConstant_integralBoxResidueIndicator`: for nonzero `r ∈ N`, the residue
  indicators modulo `N Ô` are constant on the cosets of `r B_S`, hence locally constant.
* `TauCeti.isSchwartzBruhatAbove_integralBoxResidueIndicator`: for `N ≠ 0`, residue indicators
  modulo `N Ô` are Schwartz–Bruhat above `S` when the local integer rings at `S` are compact.

The residue indicators follow TauCeti PR #49518 (sqrt-of-2), and the residue classes play the role
of the `modDatum` indices of `New.exists_rho_finVec_vacElem_eq_sum_modDatum` in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`. The lift is adapted from
`New.Modulus.liftFn`, `New.Modulus.isSchwartzBruhat_liftFn`, `New.Modulus.liftFn_one`,
`New.Modulus.liftFn_single`, `New.Modulus.liftFn_reduction_add` and
`New.Modulus.localInner_liftFn` in `grh/src/Lib/Weil/DualPair/Defs.lean` of the same revision
(Apache 2.0, Copyright 2026 Anthropic, PBC). The source reduces through a fixed map
`Ô → 𝒪_E / 𝔪`; here the residues are taken in `Ô / 𝔪 Ô` directly.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing

namespace TauCeti

variable {R K ι : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Finite ι]

/-- The reduction modulo `N Ô` of the `S`-projection of a vector of the integral box `B_S`, as an
additive homomorphism. -/
def integralBoxResidue (S : Set (HeightOneSpectrum R)) (N : Ideal R) :
    integralBox (K := K) (ι := ι) S →+ (ι → integralAdeles R K ⧸ completedIdeal K N) where
  toFun x i := Ideal.Quotient.mk _
    ⟨projectPlaces S x.val i, (mem_integralBox_iff S x.val).mp x.property i⟩
  map_zero' := by
    funext i
    simp only [Pi.zero_apply]
    rw [← map_zero (Ideal.Quotient.mk (completedIdeal K N))]
    congr 1
    ext
    simp [projectPlaces_zero]
  map_add' x y := by
    funext i
    simp only [Pi.add_apply]
    rw [← map_add]
    congr 1
    ext
    simp [projectPlaces_add]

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

/-- Modulo `r Ô`, for nonzero `r`, two vectors of the box have the same residue exactly when their
difference lies in the scaled box `r B_S`. -/
theorem integralBoxResidue_span_singleton_eq_iff_sub_mem_scaledIntegralBox
    (S : Set (HeightOneSpectrum R)) {r : R}
    (hr : algebraMap R K r ≠ 0) (x y : integralBox (K := K) (ι := ι) S) :
    integralBoxResidue S (Ideal.span {r}) x = integralBoxResidue S (Ideal.span {r}) y ↔
      x.val - y.val ∈ scaledIntegralBox S (unitEmbedding R K (Units.mk0 _ hr)) := by
  have hr₀ : r ≠ 0 := fun h ↦ hr (by rw [h, map_zero])
  have hu : (((unitEmbedding R K (Units.mk0 _ hr))⁻¹ : (FiniteAdeleRing R K)ˣ) :
      FiniteAdeleRing R K) = algebraMap K _ (algebraMap R K r)⁻¹ := by
    rw [← map_inv, unitEmbedding_apply, Units.val_inv_eq_inv_val, Units.val_mk0]
  rw [integralBoxResidue_eq_iff_sub_mem, mem_scaledIntegralBox]
  refine (forall_congr' fun i ↦ ?_).trans (mem_integralBox_iff S _).symm
  have hp : projectPlaces S ((unitEmbedding R K (Units.mk0 _ hr))⁻¹ • (x.val - y.val)) i =
      algebraMap K _ (algebraMap R K r)⁻¹ *
        (projectPlaces S x.val i - projectPlaces S y.val i) := by
    rw [projectPlaces_smul, projectPlaces_sub]
    simp [Units.smul_def, hu]
  rw [hp, ← modEq_iff_inv_mul_mem (K := K) hr₀,
    modEq_iff_sub_mem_completedIdeal ⟨_, (mem_integralBox_iff S x.val).mp x.property i⟩
      ⟨_, (mem_integralBox_iff S y.val).mp y.property i⟩]
  exact Iff.of_eq (congrArg (· ∈ completedIdeal K _) (Subtype.ext (by simp [projectPlaces_sub])))

/-- For nonzero `r`, the scaled box `r B_S` lies in `B_S`. -/
theorem scaledIntegralBox_unitEmbedding_le_integralBox (S : Set (HeightOneSpectrum R))
    {r : R} (hr : algebraMap R K r ≠ 0) :
    scaledIntegralBox (K := K) (ι := ι) S (unitEmbedding R K (Units.mk0 _ hr)) ≤
      integralBox S := by
  refine scaledIntegralBox_le_integralBox fun v _ ↦ mem_integralAdeles.mp ?_ v
  rw [unitEmbedding_apply, Units.val_mk0, ← IsScalarTower.algebraMap_apply]
  exact (integralAdeles R K).algebraMap_mem r

open Classical in
/-- The lift of a function `Ψ` of residues modulo `N Ô`: at a vector of the box `B_S` it is
`Ψ` of the residue of the `S`-projection, and off the box it is `0`. -/
def integralBoxResidueLift (S : Set (HeightOneSpectrum R)) (N : Ideal R)
    (Ψ : (ι → integralAdeles R K ⧸ completedIdeal K N) → ℂ) (x : ι → FiniteAdeleRing R K) : ℂ :=
  if hx : x ∈ integralBox S then Ψ (integralBoxResidue S N ⟨x, hx⟩) else 0

/-- At a vector of the box, the lift is `Ψ` of its residue. -/
@[simp]
theorem integralBoxResidueLift_of_mem (S : Set (HeightOneSpectrum R)) (N : Ideal R)
    (Ψ : (ι → integralAdeles R K ⧸ completedIdeal K N) → ℂ) {x : ι → FiniteAdeleRing R K}
    (hx : x ∈ integralBox S) :
    integralBoxResidueLift S N Ψ x = Ψ (integralBoxResidue S N ⟨x, hx⟩) := by
  simp [integralBoxResidueLift, hx]

/-- Off the box, the lift vanishes. -/
@[simp]
theorem integralBoxResidueLift_of_notMem (S : Set (HeightOneSpectrum R)) (N : Ideal R)
    (Ψ : (ι → integralAdeles R K ⧸ completedIdeal K N) → ℂ) {x : ι → FiniteAdeleRing R K}
    (hx : x ∉ integralBox S) : integralBoxResidueLift S N Ψ x = 0 := by
  simp [integralBoxResidueLift, hx]

/-- Two vectors that lie in the box together and have the same residue modulo `N Ô` whenever they
do take the same value under the lift. -/
theorem integralBoxResidueLift_congr (S : Set (HeightOneSpectrum R)) (N : Ideal R)
    (Ψ : (ι → integralAdeles R K ⧸ completedIdeal K N) → ℂ) {x y : ι → FiniteAdeleRing R K}
    (hB : x ∈ integralBox S ↔ y ∈ integralBox S)
    (h : ∀ (hx : x ∈ integralBox S) (hy : y ∈ integralBox S),
      integralBoxResidue S N ⟨x, hx⟩ = integralBoxResidue S N ⟨y, hy⟩) :
    integralBoxResidueLift S N Ψ x = integralBoxResidueLift S N Ψ y := by
  by_cases hx : x ∈ integralBox S
  · rw [integralBoxResidueLift_of_mem S N Ψ hx, integralBoxResidueLift_of_mem S N Ψ (hB.mp hx),
      h hx (hB.mp hx)]
  · rw [integralBoxResidueLift_of_notMem S N Ψ hx,
      integralBoxResidueLift_of_notMem S N Ψ (hB.not.mp hx)]

/-- The lift only depends on the coordinates at `S`. -/
@[simp]
theorem integralBoxResidueLift_projectPlaces (S : Set (HeightOneSpectrum R)) (N : Ideal R)
    (Ψ : (ι → integralAdeles R K ⧸ completedIdeal K N) → ℂ) (x : ι → FiniteAdeleRing R K) :
    integralBoxResidueLift S N Ψ (projectPlaces S x) = integralBoxResidueLift S N Ψ x := by
  refine integralBoxResidueLift_congr S N Ψ (projectPlaces_mem_integralBox S x) fun _ _ ↦ ?_
  funext i
  simp [projectPlaces_projectPlaces]

/-- The lift is constant on the cosets of the open subgroup `r B_S`, for any `r ∈ N` with nonzero
image in `K`. -/
theorem integralBoxResidueLift_eq_of_sub_mem_scaledIntegralBox
    (S : Set (HeightOneSpectrum R)) {N : Ideal R}
    (Ψ : (ι → integralAdeles R K ⧸ completedIdeal K N) → ℂ) {r : R} (hrN : r ∈ N)
    (hr : algebraMap R K r ≠ 0) {x y : ι → FiniteAdeleRing R K}
    (h : y - x ∈ scaledIntegralBox (K := K) (ι := ι) S (unitEmbedding R K (Units.mk0 _ hr))) :
    integralBoxResidueLift S N Ψ y = integralBoxResidueLift S N Ψ x := by
  have hle := scaledIntegralBox_unitEmbedding_le_integralBox (K := K) (ι := ι) S hr
  refine integralBoxResidueLift_congr S N Ψ
    ⟨fun hy ↦ by simpa using sub_mem hy (hle h), fun hx ↦ by simpa using add_mem (hle h) hx⟩
    fun _ _ ↦ ?_
  exact integralBoxResidue_eq_of_le ((Ideal.span_singleton_le_iff_mem N).mpr hrN)
    ((integralBoxResidue_span_singleton_eq_iff_sub_mem_scaledIntegralBox S hr _ _).mpr h)

/-- For a nonzero ideal `N`, the lift is locally constant: it is constant on the cosets of the
open subgroup `r B_S` for any nonzero `r ∈ N`. -/
theorem isLocallyConstant_integralBoxResidueLift (S : Set (HeightOneSpectrum R)) {N : Ideal R}
    (hN : N ≠ ⊥) (Ψ : (ι → integralAdeles R K ⧸ completedIdeal K N) → ℂ) :
    IsLocallyConstant (integralBoxResidueLift (K := K) (ι := ι) S N Ψ) := by
  obtain ⟨r, hrN, hr₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  have hr : algebraMap R K r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr₀
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦ ?_
  filter_upwards [((scaledIntegralBox S (unitEmbedding R K (Units.mk0 _ hr))).isOpen.preimage
    (continuous_sub_right x)).mem_nhds (by simp)] with y hy
  exact integralBoxResidueLift_eq_of_sub_mem_scaledIntegralBox S Ψ hrN hr hy

/-- For a nonzero ideal `N`, the lift of a function of residues modulo `N Ô` is
Schwartz–Bruhat above `S`, provided the local integer rings at the places in `S` are compact. -/
theorem isSchwartzBruhatAbove_integralBoxResidueLift (S : Set (HeightOneSpectrum R))
    [∀ v : S, CompactSpace (v.val.adicCompletionIntegers K)] {N : Ideal R} (hN : N ≠ ⊥)
    (Ψ : (ι → integralAdeles R K ⧸ completedIdeal K N) → ℂ) :
    IsSchwartzBruhatAbove S (integralBoxResidueLift (K := K) (ι := ι) S N Ψ) := by
  -- The lift vanishes off the box, so it is its product with the box indicator.
  have he : integralBoxResidueLift (K := K) (ι := ι) S N Ψ = fun x ↦
      integralBoxResidueLift S N Ψ x * ((integralBox (K := K) (ι := ι) S).toAddSubgroup :
        Set (ι → FiniteAdeleRing R K)).indicator (fun _ ↦ (1 : ℂ)) x := by
    funext x
    by_cases hx : x ∈ integralBox (K := K) (ι := ι) S
    · rw [Set.indicator_of_mem (by simpa using hx), mul_one]
    · rw [integralBoxResidueLift_of_notMem S N Ψ hx, zero_mul]
  rw [he]
  exact (isSchwartzBruhatAbove_integralBox S).mul_left
    (isLocallyConstant_integralBoxResidueLift S hN Ψ)
    (integralBoxResidueLift_projectPlaces S N Ψ)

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
@[simp]
theorem integralBoxResidueIndicator_of_integralBoxResidue_ne (S : Set (HeightOneSpectrum R))
    (N : Ideal R) (a : ι → integralAdeles R K ⧸ completedIdeal K N) {x : ι → FiniteAdeleRing R K}
    (hx : x ∈ integralBox S) (h : integralBoxResidue S N ⟨x, hx⟩ ≠ a) :
    integralBoxResidueIndicator S N a x = 0 := by
  rw [integralBoxResidueIndicator_def]
  exact Set.indicator_of_notMem (by rintro ⟨_, h'⟩; exact h h') _

/-- Off the box, the residue indicator vanishes. -/
@[simp]
theorem integralBoxResidueIndicator_eq_zero_of_notMem_integralBox (S : Set (HeightOneSpectrum R))
    (N : Ideal R)
    (a : ι → integralAdeles R K ⧸ completedIdeal K N) {x : ι → FiniteAdeleRing R K}
    (hx : x ∉ integralBox S) : integralBoxResidueIndicator S N a x = 0 := by
  rw [integralBoxResidueIndicator_def]
  exact Set.indicator_of_notMem (by rintro ⟨h, -⟩; exact hx h) _

/-- The lift of the point mass at `a` is the residue indicator of `a`. -/
@[simp]
theorem integralBoxResidueLift_single (S : Set (HeightOneSpectrum R)) (N : Ideal R)
    [DecidableEq (ι → integralAdeles R K ⧸ completedIdeal K N)]
    (a : ι → integralAdeles R K ⧸ completedIdeal K N) :
    integralBoxResidueLift S N (Pi.single a 1) = integralBoxResidueIndicator (K := K) S N a := by
  funext x
  by_cases hx : x ∈ integralBox S
  · rw [integralBoxResidueLift_of_mem S N _ hx, Pi.single_apply]
    split_ifs with h
    · exact (integralBoxResidueIndicator_of_integralBoxResidue_eq S N a hx h).symm
    · exact (integralBoxResidueIndicator_of_integralBoxResidue_ne S N a hx h).symm
  · rw [integralBoxResidueLift_of_notMem S N _ hx,
      integralBoxResidueIndicator_eq_zero_of_notMem_integralBox S N a hx]

/-- The residue indicator is nonzero exactly on the vectors of the box with residue `a`. -/
theorem integralBoxResidueIndicator_ne_zero_iff (S : Set (HeightOneSpectrum R)) (N : Ideal R)
    (a : ι → integralAdeles R K ⧸ completedIdeal K N) (x : ι → FiniteAdeleRing R K) :
    integralBoxResidueIndicator S N a x ≠ 0 ↔
      ∃ h : x ∈ integralBox S, integralBoxResidue S N ⟨x, h⟩ = a := by
  rw [integralBoxResidueIndicator_def, Set.indicator_apply_ne_zero]
  simp

/-- If the box represents only finitely many residues, its residue indicators sum to the box
indicator. Residues not represented in the box contribute the zero function. -/
theorem finsum_integralBoxResidueIndicator (S : Set (HeightOneSpectrum R)) (N : Ideal R)
    (hfinite : (Set.range (integralBoxResidue (K := K) (ι := ι) S N)).Finite) :
    (∑ᶠ a, integralBoxResidueIndicator (K := K) (ι := ι) S N a) =
      (integralBox (K := K) (ι := ι) S : Set (ι → FiniteAdeleRing R K)).indicator 1 := by
  have hs : (Function.support (integralBoxResidueIndicator (K := K) (ι := ι) S N)).Finite := by
    refine hfinite.subset fun a ha ↦ ?_
    by_contra h
    apply ha
    funext x
    by_contra hx
    obtain ⟨hb, hr⟩ := (integralBoxResidueIndicator_ne_zero_iff S N a x).mp hx
    exact h ⟨⟨x, hb⟩, hr⟩
  funext x
  rw [finsum_apply hs]
  by_cases hx : x ∈ integralBox (K := K) S
  · rw [Set.indicator_of_mem hx, Pi.one_apply,
      finsum_eq_single _ (integralBoxResidue S N ⟨x, hx⟩) (fun a ha ↦
        integralBoxResidueIndicator_of_integralBoxResidue_ne S N a hx (Ne.symm ha))]
    exact integralBoxResidueIndicator_of_integralBoxResidue_eq S N _ hx rfl
  · rw [Set.indicator_of_notMem hx]
    exact finsum_eq_zero_of_forall_eq_zero fun a ↦
      integralBoxResidueIndicator_eq_zero_of_notMem_integralBox S N a hx

/-- Two vectors that lie in the box together and have the same residue modulo `N Ô` whenever they
do take the same value under every residue indicator modulo `N Ô`. -/
theorem integralBoxResidueIndicator_congr (S : Set (HeightOneSpectrum R)) (N : Ideal R)
    (a : ι → integralAdeles R K ⧸ completedIdeal K N) {x y : ι → FiniteAdeleRing R K}
    (hB : x ∈ integralBox S ↔ y ∈ integralBox S)
    (h : ∀ (hx : x ∈ integralBox S) (hy : y ∈ integralBox S),
      integralBoxResidue S N ⟨x, hx⟩ = integralBoxResidue S N ⟨y, hy⟩) :
    integralBoxResidueIndicator S N a x = integralBoxResidueIndicator S N a y := by
  classical
  rw [← integralBoxResidueLift_single]
  exact integralBoxResidueLift_congr S N _ hB h

/-- The residue indicator only depends on the coordinates at `S`. -/
@[simp]
theorem integralBoxResidueIndicator_projectPlaces (S : Set (HeightOneSpectrum R)) (N : Ideal R)
    (a : ι → integralAdeles R K ⧸ completedIdeal K N) (x : ι → FiniteAdeleRing R K) :
    integralBoxResidueIndicator S N a (projectPlaces S x) =
      integralBoxResidueIndicator S N a x := by
  classical
  rw [← integralBoxResidueLift_single]
  exact integralBoxResidueLift_projectPlaces S N _ x

/-- For nonzero `r` and a vector `y` of the box `B_S`, the indicator of the residue class of `y`
modulo `r Ô` is the indicator of the translate `y + r B_S`. -/
theorem integralBoxResidueIndicator_span_singleton_eq_indicator_scaledIntegralBox_sub
    (S : Set (HeightOneSpectrum R)) {r : R} (hr : algebraMap R K r ≠ 0)
    (y : integralBox (K := K) (ι := ι) S) (x : ι → FiniteAdeleRing R K) :
    integralBoxResidueIndicator S (Ideal.span {r}) (integralBoxResidue S (Ideal.span {r}) y) x =
      (scaledIntegralBox (K := K) (ι := ι) S (unitEmbedding R K (Units.mk0 _ hr)) :
        Set (ι → FiniteAdeleRing R K)).indicator (fun _ ↦ (1 : ℂ)) (x - y.val) := by
  have hle := scaledIntegralBox_unitEmbedding_le_integralBox (K := K) (ι := ι) S hr
  rw [integralBoxResidueIndicator_def]
  refine Set.indicator_const_eq_indicator_const ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨hx, hxy⟩
    exact (integralBoxResidue_span_singleton_eq_iff_sub_mem_scaledIntegralBox S hr ⟨x, hx⟩ y).mp hxy
  · have hx : x ∈ integralBox S := by simpa using add_mem (hle h) y.property
    exact Set.mem_ofPred.mpr ⟨hx,
      (integralBoxResidue_span_singleton_eq_iff_sub_mem_scaledIntegralBox S hr ⟨x, hx⟩ y).mpr h⟩

/-- The residue indicators modulo `N Ô` are constant on the cosets of the open subgroup `r B_S`,
for any `r ∈ N` with nonzero image in `K`. -/
theorem integralBoxResidueIndicator_eq_of_sub_mem_scaledIntegralBox
    (S : Set (HeightOneSpectrum R)) {N : Ideal R} (a : ι → integralAdeles R K ⧸ completedIdeal K N)
    {r : R} (hrN : r ∈ N) (hr : algebraMap R K r ≠ 0) {x y : ι → FiniteAdeleRing R K}
    (h : y - x ∈ scaledIntegralBox (K := K) (ι := ι) S (unitEmbedding R K (Units.mk0 _ hr))) :
    integralBoxResidueIndicator S N a y = integralBoxResidueIndicator S N a x := by
  classical
  rw [← integralBoxResidueLift_single]
  exact integralBoxResidueLift_eq_of_sub_mem_scaledIntegralBox S _ hrN hr h

/-- For a nonzero ideal `N`, the residue indicators modulo `N Ô` are locally constant: they are
constant on the cosets of the open subgroup `r B_S` for any nonzero `r ∈ N`. -/
theorem isLocallyConstant_integralBoxResidueIndicator (S : Set (HeightOneSpectrum R))
    {N : Ideal R} (hN : N ≠ ⊥) (a : ι → integralAdeles R K ⧸ completedIdeal K N) :
    IsLocallyConstant (integralBoxResidueIndicator (K := K) (ι := ι) S N a) := by
  classical
  rw [← integralBoxResidueLift_single]
  exact isLocallyConstant_integralBoxResidueLift S hN _

/-- For a nonzero ideal `N`, the residue indicators modulo `N Ô` are Schwartz–Bruhat above `S`,
provided the local integer rings at the places in `S` are compact. -/
theorem isSchwartzBruhatAbove_integralBoxResidueIndicator (S : Set (HeightOneSpectrum R))
    [∀ v : S, CompactSpace (v.val.adicCompletionIntegers K)] {N : Ideal R} (hN : N ≠ ⊥)
    (a : ι → integralAdeles R K ⧸ completedIdeal K N) :
    IsSchwartzBruhatAbove S (integralBoxResidueIndicator (K := K) (ι := ι) S N a) := by
  classical
  rw [← integralBoxResidueLift_single]
  exact isSchwartzBruhatAbove_integralBoxResidueLift S hN _

/-! ### Algebra and translation of lifts -/

/-- The lift of the constant function `1` is the indicator of the box `B_S`. -/
@[simp]
theorem integralBoxResidueLift_one (S : Set (HeightOneSpectrum R)) (N : Ideal R) :
    integralBoxResidueLift (K := K) (ι := ι) S N 1 =
      (integralBox (K := K) (ι := ι) S : Set (ι → FiniteAdeleRing R K)).indicator 1 := by
  funext x
  by_cases hx : x ∈ integralBox (K := K) (ι := ι) S <;> simp [hx]

/-- The lift of `0` is `0`. -/
@[simp]
theorem integralBoxResidueLift_zero (S : Set (HeightOneSpectrum R)) (N : Ideal R) :
    integralBoxResidueLift (K := K) (ι := ι) S N 0 = 0 := by
  funext x
  by_cases hx : x ∈ integralBox (K := K) (ι := ι) S <;> simp [hx]

/-- The lift of a sum is the sum of the lifts. -/
@[simp]
theorem integralBoxResidueLift_add (S : Set (HeightOneSpectrum R)) (N : Ideal R)
    (Ψ Ψ' : (ι → integralAdeles R K ⧸ completedIdeal K N) → ℂ) :
    integralBoxResidueLift S N (Ψ + Ψ') =
      integralBoxResidueLift S N Ψ + integralBoxResidueLift S N Ψ' := by
  funext x
  by_cases hx : x ∈ integralBox (K := K) (ι := ι) S <;> simp [hx]

/-- The lift of a negation is the negation of the lift. -/
@[simp]
theorem integralBoxResidueLift_neg (S : Set (HeightOneSpectrum R)) (N : Ideal R)
    (Ψ : (ι → integralAdeles R K ⧸ completedIdeal K N) → ℂ) :
    integralBoxResidueLift S N (-Ψ) = -integralBoxResidueLift S N Ψ := by
  funext x
  by_cases hx : x ∈ integralBox (K := K) (ι := ι) S <;> simp [hx]

/-- The lift of a difference is the difference of the lifts. -/
@[simp]
theorem integralBoxResidueLift_sub (S : Set (HeightOneSpectrum R)) (N : Ideal R)
    (Ψ Ψ' : (ι → integralAdeles R K ⧸ completedIdeal K N) → ℂ) :
    integralBoxResidueLift S N (Ψ - Ψ') =
      integralBoxResidueLift S N Ψ - integralBoxResidueLift S N Ψ' := by
  funext x
  by_cases hx : x ∈ integralBox (K := K) (ι := ι) S <;> simp [hx]

/-- The lift of a scalar multiple is the scalar multiple of the lift. -/
@[simp]
theorem integralBoxResidueLift_smul (S : Set (HeightOneSpectrum R)) (N : Ideal R) (c : ℂ)
    (Ψ : (ι → integralAdeles R K ⧸ completedIdeal K N) → ℂ) :
    integralBoxResidueLift S N (c • Ψ) = c • integralBoxResidueLift S N Ψ := by
  funext x
  by_cases hx : x ∈ integralBox (K := K) (ι := ι) S <;> simp [hx]

/-- The lift of a pointwise product is the pointwise product of the lifts. -/
@[simp]
theorem integralBoxResidueLift_mul (S : Set (HeightOneSpectrum R)) (N : Ideal R)
    (Ψ Ψ' : (ι → integralAdeles R K ⧸ completedIdeal K N) → ℂ) :
    integralBoxResidueLift S N (Ψ * Ψ') =
      integralBoxResidueLift S N Ψ * integralBoxResidueLift S N Ψ' := by
  funext x
  by_cases hx : x ∈ integralBox (K := K) (ι := ι) S <;> simp [hx]

/-- The lift of the complex conjugate of `Ψ` is the complex conjugate of the lift. -/
@[simp]
theorem integralBoxResidueLift_star (S : Set (HeightOneSpectrum R)) (N : Ideal R)
    (Ψ : (ι → integralAdeles R K ⧸ completedIdeal K N) → ℂ) :
    integralBoxResidueLift S N (star Ψ) = star (integralBoxResidueLift S N Ψ) := by
  funext x
  by_cases hx : x ∈ integralBox (K := K) (ι := ι) S <;> simp [hx]

/-- Translating `Ψ` by the residue of a vector `z` of the box translates its lift by `z`. -/
theorem integralBoxResidueLift_integralBoxResidue_add (S : Set (HeightOneSpectrum R))
    (N : Ideal R) (Ψ : (ι → integralAdeles R K ⧸ completedIdeal K N) → ℂ)
    (z : integralBox (K := K) (ι := ι) S) (x : ι → FiniteAdeleRing R K) :
    integralBoxResidueLift S N (fun b ↦ Ψ (integralBoxResidue S N z + b)) x =
      integralBoxResidueLift S N Ψ (z.val + x) := by
  by_cases hx : x ∈ integralBox S
  · rw [integralBoxResidueLift_of_mem S N _ hx,
      integralBoxResidueLift_of_mem S N Ψ (add_mem z.property hx), ← map_add]
    exact congrArg (fun y ↦ Ψ (integralBoxResidue S N y)) (Subtype.ext rfl)
  · rw [integralBoxResidueLift_of_notMem S N _ hx, integralBoxResidueLift_of_notMem S N Ψ
      fun h ↦ hx (by simpa using sub_mem h z.property)]

/-- If every place dividing `N` lies in `S`, the residue of an integral vector `z` is its
reduction modulo `N Ô`. -/
theorem integralBoxResidue_coe_eq_mk {S : Set (HeightOneSpectrum R)} {N : Ideal R}
    (hS : ∀ v : HeightOneSpectrum R, N ≤ v.asIdeal → v ∈ S) (z : ι → integralAdeles R K) :
    integralBoxResidue S N ⟨_, coe_mem_integralBox S z⟩ =
      fun i ↦ Ideal.Quotient.mk (completedIdeal K N) (z i) := by
  funext i
  rw [integralBoxResidue_apply]
  exact Ideal.Quotient.eq.2 (mem_completedIdeal_iff_forall_valued_le.2
    fun v k hk hle ↦ by simp [hS v (hle.trans (Ideal.pow_le_self hk.ne'))])

/-- If every place dividing `N` lies in `S`, translating `Ψ` by the reduction modulo `N Ô` of an
integral vector `z` translates its lift by `z`. -/
theorem integralBoxResidueLift_mk_add {S : Set (HeightOneSpectrum R)} {N : Ideal R}
    (hS : ∀ v : HeightOneSpectrum R, N ≤ v.asIdeal → v ∈ S)
    (Ψ : (ι → integralAdeles R K ⧸ completedIdeal K N) → ℂ) (z : ι → integralAdeles R K)
    (x : ι → FiniteAdeleRing R K) :
    integralBoxResidueLift S N
        (fun b ↦ Ψ ((fun i ↦ Ideal.Quotient.mk (completedIdeal K N) (z i)) + b)) x =
      integralBoxResidueLift S N Ψ ((fun i ↦ (z i : FiniteAdeleRing R K)) + x) := by
  rw [← integralBoxResidue_coe_eq_mk hS z]
  exact integralBoxResidueLift_integralBoxResidue_add S N Ψ
    ⟨_, coe_mem_integralBox S z⟩ x

section Inner

open MeasureTheory
open scoped ComplexConjugate

variable [MeasurableSpace (ι → FiniteAdeleRing R K)] [BorelSpace (ι → FiniteAdeleRing R K)]

/-- For an additively left-invariant measure, integrals over `integralBox T` are invariant under
translation by a vector of `integralBox T`. -/
theorem setIntegral_integralBox_add_left (T : Set (HeightOneSpectrum R))
    (μ : Measure (ι → FiniteAdeleRing R K)) [μ.IsAddLeftInvariant]
    (f : (ι → FiniteAdeleRing R K) → ℂ) {z : ι → FiniteAdeleRing R K}
    (hz : z ∈ integralBox (K := K) (ι := ι) T) :
    ∫ x in (integralBox (K := K) (ι := ι) T : Set _), f (z + x) ∂μ =
      ∫ x in (integralBox (K := K) (ι := ι) T : Set _), f x ∂μ := by
  have hB := (integralBox (K := K) (ι := ι) T).isOpen.measurableSet
  rw [← integral_indicator hB, ← integral_indicator hB,
    ← integral_add_left_eq_self (μ := μ) (Set.indicator _ f) z]
  congr 1
  funext x
  by_cases hx : x ∈ integralBox (K := K) (ι := ι) T
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (add_mem hz hx)]
  · rw [Set.indicator_of_notMem hx,
      Set.indicator_of_notMem fun h ↦ hx ((add_mem_cancel_left hz).mp h)]

variable [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]

/-- Let every place dividing the nonzero ideal `N` lie in `S`, and let the residues modulo `N Ô`
be finite in number. For an additively left-invariant measure finite on compact sets, the
integral of the lift of `F` over the vectors integral outside `S` is the mean of `F` over the
residues, times the mass of the integral lattice `Ô^ι`. -/
theorem setIntegral_integralBoxResidueLift {S : Set (HeightOneSpectrum R)} {N : Ideal R}
    (hN : N ≠ ⊥) (hS : ∀ v : HeightOneSpectrum R, N ≤ v.asIdeal → v ∈ S)
    [Fintype (ι → integralAdeles R K ⧸ completedIdeal K N)]
    (μ : Measure (ι → FiniteAdeleRing R K)) [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (F : (ι → integralAdeles R K ⧸ completedIdeal K N) → ℂ) :
    ∫ x in (integralBox (K := K) (ι := ι) Sᶜ : Set _), integralBoxResidueLift S N F x ∂μ =
      μ.real (piIntegralAdeles R K ι : Set (ι → FiniteAdeleRing R K)) * (∑ b, F b) /
        Fintype.card (ι → integralAdeles R K ⧸ completedIdeal K N) := by
  set B : Set (ι → FiniteAdeleRing R K) := SetLike.coe (integralBox (K := K) (ι := ι) Sᶜ)
  -- Every translate of `F` by a residue has the same integral: the residue comes from an
  -- integral vector, and the integral is invariant under translation by it.
  have htr (y : ι → integralAdeles R K ⧸ completedIdeal K N) :
      ∫ x in B, integralBoxResidueLift S N (fun b ↦ F (y + b)) x ∂μ =
        ∫ x in B, integralBoxResidueLift S N F x ∂μ := by
    obtain ⟨z, rfl⟩ := (Ideal.Quotient.mk_surjective (I := completedIdeal K N)).comp_left y
    simp only [Function.comp_def, integralBoxResidueLift_mk_add hS]
    exact setIntegral_integralBox_add_left Sᶜ μ _ (coe_mem_integralBox Sᶜ z)
  -- The translates sum to `∑ b, F b` times the indicator of `integralBox S`.
  have hsum (x : ι → FiniteAdeleRing R K) :
      ∑ y, integralBoxResidueLift S N (fun b ↦ F (y + b)) x =
        (∑ b, F b) * (conj ((integralBox (K := K) (ι := ι) S : Set _).indicator (fun _ ↦ 1) x) *
          (integralBox (K := K) (ι := ι) S : Set _).indicator (fun _ ↦ 1) x) := by
    by_cases hx : x ∈ integralBox (K := K) (ι := ι) S
    · simpa [hx] using Fintype.sum_equiv (Equiv.addRight _) _ F fun _ ↦ rfl
    · simp [hx]
  have hint (y : ι → integralAdeles R K ⧸ completedIdeal K N) :
      Integrable (integralBoxResidueLift S N (fun b ↦ F (y + b))) (μ.restrict B) :=
    (isSchwartzBruhatAbove_integralBoxResidueLift S hN _).integrableOn_integralBox_compl μ
  rw [eq_div_iff (Nat.cast_ne_zero.2 Fintype.card_ne_zero), mul_comm, ← nsmul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_congr rfl fun y _ ↦ htr y,
    ← integral_finsetSum _ fun y _ ↦ hint y]
  simp only [hsum, integral_const_mul]
  rw [mul_comm]
  exact congrArg (· * _)
    ((localInner_def S μ _ _).symm.trans (localInner_indicator_integralBox S μ))

/-- **Inner products of lifts.** Let every place dividing the nonzero ideal `N` lie in `S`, and
let the residues modulo `N Ô` be finite in number. For an additively left-invariant measure
finite on compact sets, the local inner product above `S` of the lifts of `Ψ` and `Ψ'` is the
mean of `conj Ψ * Ψ'` over the residues, times the mass of the integral lattice `Ô^ι`; for Haar
measure giving `Ô^ι` mass one, it is `#(Ô / N Ô)^ι⁻¹ * ∑ b, conj (Ψ b) * Ψ' b`. -/
theorem localInner_integralBoxResidueLift {S : Set (HeightOneSpectrum R)} {N : Ideal R}
    (hN : N ≠ ⊥) (hS : ∀ v : HeightOneSpectrum R, N ≤ v.asIdeal → v ∈ S)
    [Fintype (ι → integralAdeles R K ⧸ completedIdeal K N)]
    (μ : Measure (ι → FiniteAdeleRing R K)) [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (Ψ Ψ' : (ι → integralAdeles R K ⧸ completedIdeal K N) → ℂ) :
    localInner S μ (integralBoxResidueLift S N Ψ) (integralBoxResidueLift S N Ψ') =
      μ.real (piIntegralAdeles R K ι : Set (ι → FiniteAdeleRing R K)) *
        (∑ b, conj (Ψ b) * Ψ' b) /
          Fintype.card (ι → integralAdeles R K ⧸ completedIdeal K N) := by
  have h := setIntegral_integralBoxResidueLift (K := K) hN hS μ (star Ψ * Ψ')
  simp only [integralBoxResidueLift_mul, integralBoxResidueLift_star, Pi.mul_apply,
    Pi.star_apply, Complex.star_def] at h
  rw [localInner_def, h]

end Inner

end TauCeti
