/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import TauCeti.RepresentationTheory.Continuous.Irreducible
public import TauCeti.RepresentationTheory.Continuous.LeftRegular.Basic
public import TauCeti.RepresentationTheory.Continuous.Unitary.SquareIntegrable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.InnerProductSpace.LinearPMap.GraphSpace
import TauCeti.RepresentationTheory.Continuous.Unitary.Schur.Basic

/-!
# Admissible windows for square-integrable representations

Let `π` be a unitary representation of a group `G` on a Hilbert space `V`, and let `μ` be a
left-invariant measure on `G` (in practice a regular left Haar measure on a locally compact group).
A window `u : V` is *admissible* when `g ↦ ⟪π g u, a⟫` belongs to `L²(μ)` for every signal `a : V`,
i.e. `u ∈ π.squareIntegrableVectors μ` (`ContRepresentation.squareIntegrableVectors`).

This file develops the basic theory of admissible windows without assuming unimodularity of `G`
(Layer 1 of the Duflo–Moore operator construction):

* For any fixed window `u`, the maximal signal operator `π.coeffPMap μ u : V →ₗ.[𝕜] Lp 𝕜 2 μ`
  sending a signal `a` to `g ↦ ⟪π g u, a⟫` on its maximal `L²` domain is closed
  (`ContRepresentation.isClosed_coeffPMap`) and intertwines `π` with the left regular
  representation `μ.leftRegular` (`ContRepresentation.IsUnitary.coeffPMap_map`).
* **One-coefficient criterion**
  (`ContRepresentation.IsTopologicallyIrreducible.mem_squareIntegrableVectors_of_memLp`): for a
  topologically irreducible unitary representation on a complex Hilbert space and a left-invariant
  measure `μ`, if `⟪π(·) u, a⟫ ∈ L²(μ)` for a single nonzero signal `a`, then `u` is admissible.
  The proof applies Schur's lemma to `P ∘L P†`, where `P` is the first projection from the closed
  Hilbert graph space of `π.coeffPMap μ u` onto `V`.
* **Right-translation invariance and density**
  (`ContRepresentation.map_mem_squareIntegrableVectors_of_isHaarMeasure`,
  `ContRepresentation.IsTopologicallyIrreducible.dense_squareIntegrableVectors`): for an
  inner-regular left Haar measure `μ` on a locally compact group `G`, right translation rescales
  `μ` by the modular character, so `π.squareIntegrableVectors μ` is `π`-invariant without
  unimodularity; hence, whenever it contains a nonzero window and `π` is topologically irreducible,
  it is dense in `V`.

## Main definitions

* `ContRepresentation.coeffPMap`: the maximal signal operator `a ↦ (g ↦ ⟪π g u, a⟫)` into `L²(μ)`.

## Main statements

* `ContRepresentation.isClosed_coeffPMap`: `π.coeffPMap μ u` is a closed partial linear map.
* `ContRepresentation.IsUnitary.coeffPMap_map`: `π.coeffPMap μ u` intertwines `π` with
  `μ.leftRegular`.
* `ContRepresentation.IsTopologicallyIrreducible.mem_squareIntegrableVectors_of_memLp`: the
  one-coefficient criterion for admissibility.
* `ContRepresentation.map_mem_squareIntegrableVectors_of_isHaarMeasure`: `π`-invariance of the
  admissible windows for an inner-regular left Haar measure.
* `ContRepresentation.IsTopologicallyIrreducible.dense_squareIntegrableVectors`: density of the
  admissible windows when a nonzero admissible window exists.

## References

* M. Duflo and C. C. Moore, *On the regular representation of a nonunimodular locally compact
  group*, J. Funct. Anal. 21 (1976), 209–243, Theorem 3.
* H. Führ, *Abstract Harmonic Analysis of Continuous Wavelet Transforms*, Lecture Notes in
  Mathematics 1863, Springer (2005), §2.4.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace ContRepresentation

section Monoid

variable {𝕜 G V : Type*} [RCLike 𝕜] [Monoid G] [MeasurableSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- For a fixed window `u`, the maximal signal operator `a ↦ (g ↦ ⟪π g u, a⟫_𝕜)` from its maximal
`L²` domain into `L²(μ)`. -/
noncomputable def coeffPMap (π : ContRepresentation 𝕜 G V) (μ : Measure G) (u : V) :
    V →ₗ.[𝕜] Lp 𝕜 2 μ where
  domain :=
    { carrier := {a | MemLp (fun g ↦ ⟪π g u, a⟫_𝕜) 2 μ}
      add_mem' := fun {a b} ha hb ↦ by
        have h := ha.add hb
        simp only [Set.mem_ofPred_eq, inner_add_right]
        exact h
      zero_mem' := by
        simpa only [Set.mem_ofPred_eq, inner_zero_right] using MemLp.zero'
      smul_mem' := fun c a ha ↦ by
        simpa only [Set.mem_ofPred_eq, inner_smul_right] using ha.const_mul c }
  toFun :=
    { toFun := fun a ↦ a.property.toLp _
      map_add' := fun a b ↦ by
        simp only [Submodule.coe_add, inner_add_right]
        exact MemLp.toLp_add a.property b.property
      map_smul' := fun c a ↦ by
        simp only [Submodule.coe_smul, inner_smul_right, RingHom.id_apply]
        exact MemLp.toLp_const_smul c a.property }

variable {π : ContRepresentation 𝕜 G V} {μ : Measure G}

/-- Membership in the domain of `ContRepresentation.coeffPMap`. -/
theorem mem_coeffPMap_domain_iff {u a : V} :
    a ∈ (π.coeffPMap μ u).domain ↔ MemLp (fun g ↦ ⟪π g u, a⟫_𝕜) 2 μ :=
  Iff.rfl

/-- `π.coeffPMap μ u a` is `g ↦ ⟪π g u, a⟫` as an element of `L²(μ)`. -/
theorem coeffPMap_apply {u : V} (a : (π.coeffPMap μ u).domain) :
    π.coeffPMap μ u a = (mem_coeffPMap_domain_iff.1 a.property).toLp _ :=
  (rfl)

/-- `π.coeffPMap μ u a` is represented almost everywhere by `g ↦ ⟪π g u, a⟫`. -/
theorem coeFn_coeffPMap {u : V} (a : (π.coeffPMap μ u).domain) :
    π.coeffPMap μ u a =ᵐ[μ] fun g ↦ ⟪π g u, a⟫_𝕜 :=
  MemLp.coeFn_toLp a.property

/-- The maximal signal operator `π.coeffPMap μ u` is closed: an `L²`-convergent sequence converges
almost everywhere along a subsequence, identifying the limit with the pointwise limit of the matrix
coefficients. -/
theorem isClosed_coeffPMap (u : V) : (π.coeffPMap μ u).IsClosed := by
  refine IsSeqClosed.isClosed fun s p hs hlim ↦ ?_
  have h1 : Tendsto (fun n ↦ (s n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  have h2 : Tendsto (fun n ↦ (s n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hlim
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp h2).exists_seq_tendsto_ae
  have hall : ∀ᵐ g ∂μ, ∀ n, ((s n).2 : G → 𝕜) g = ⟪π g u, (s n).1⟫_𝕜 := by
    refine ae_all_iff.2 fun n ↦ ?_
    obtain ⟨a, ha1, ha2⟩ := (π.coeffPMap μ u).mem_graph_iff.1 (hs n)
    rw [← ha1, ← ha2]
    exact coeFn_coeffPMap a
  have hp_ae : (p.2 : G → 𝕜) =ᵐ[μ] fun g ↦ ⟪π g u, p.1⟫_𝕜 := by
    filter_upwards [hae, hall] with g hg hgn
    refine tendsto_nhds_unique hg ?_
    simp only [hgn]
    exact tendsto_const_nhds.inner (h1.comp hns.tendsto_atTop)
  have hp_mem : p.1 ∈ (π.coeffPMap μ u).domain :=
    (Lp.memLp p.2).ae_eq hp_ae
  refine (π.coeffPMap μ u).mem_graph_iff.2 ⟨⟨p.1, hp_mem⟩, rfl, Lp.ext ?_⟩
  exact (coeFn_coeffPMap ⟨p.1, hp_mem⟩).trans hp_ae.symm

end Monoid

section Group

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [MeasurableSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] {π : ContRepresentation 𝕜 G V} {μ : Measure G}

/-- A window `u` is admissible (`u ∈ π.squareIntegrableVectors μ`) if and only if the maximal
signal operator `π.coeffPMap μ u` has full domain. -/
theorem mem_squareIntegrableVectors_iff_coeffPMap_domain_eq_top {u : V} :
    u ∈ π.squareIntegrableVectors μ ↔ (π.coeffPMap μ u).domain = ⊤ := by
  simp only [mem_squareIntegrableVectors, Submodule.eq_top_iff', mem_coeffPMap_domain_iff]

/-- For a unitary representation and a left-invariant measure, the domain of `π.coeffPMap μ u` is
invariant under `π`. -/
theorem IsUnitary.map_mem_coeffPMap_domain [MeasurableMul G] [μ.IsMulLeftInvariant]
    (hu : π.IsUnitary) (u : V) (h : G) {a : V} (ha : a ∈ (π.coeffPMap μ u).domain) :
    π h a ∈ (π.coeffPMap μ u).domain := by
  have hcomp : MemLp ((fun g ↦ ⟪π g u, a⟫_𝕜) ∘ (h⁻¹ * ·)) 2 μ :=
    (mem_coeffPMap_domain_iff.1 ha).comp_measurePreserving (measurePreserving_mul_left μ h⁻¹)
  refine mem_coeffPMap_domain_iff.2 (hcomp.ae_eq (.of_forall fun g ↦ ?_))
  simp only [Function.comp_apply, hu.inner_map_right, map_mul, mul_apply_eq_comp]

/-- For a unitary representation and a left-invariant measure, `π.coeffPMap μ u` intertwines `π`
with the left regular representation `μ.leftRegular`. -/
theorem IsUnitary.coeffPMap_map [MeasurableMul G] [μ.IsMulLeftInvariant]
    (hu : π.IsUnitary) (u : V) (h : G) (a : (π.coeffPMap μ u).domain) :
    π.coeffPMap μ u ⟨π h a, hu.map_mem_coeffPMap_domain u h a.property⟩ =
      μ.leftRegular 𝕜 𝕜 2 h (π.coeffPMap μ u a) := by
  refine Lp.ext ?_
  have hleft : ∀ᵐ g ∂μ, (μ.leftRegular 𝕜 𝕜 2 h (π.coeffPMap μ u a) : G → 𝕜) g =
      (π.coeffPMap μ u a : G → 𝕜) (h⁻¹ * g) :=
    μ.coeFn_leftRegular 2 h (π.coeffPMap μ u a)
  have hpull : ∀ᵐ g ∂μ, (π.coeffPMap μ u a : G → 𝕜) (h⁻¹ * g) = ⟪π (h⁻¹ * g) u, (a : V)⟫_𝕜 :=
    (measurePreserving_mul_left μ h⁻¹).quasiMeasurePreserving.ae (coeFn_coeffPMap a)
  filter_upwards [coeFn_coeffPMap ⟨π h a, hu.map_mem_coeffPMap_domain u h a.property⟩,
    hleft, hpull] with g hg1 hg2 hg3
  rw [hg1, hg2, hg3, hu.inner_map_right, map_mul, mul_apply_eq_comp]

/-- For an inner-regular left Haar measure on a locally compact group (not necessarily unimodular),
the admissible windows `π.squareIntegrableVectors μ` are invariant under `π`: right translation
rescales `μ` by the modular character. -/
theorem map_mem_squareIntegrableVectors_of_isHaarMeasure [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular]
    (h : G) {u : V} (hu : u ∈ π.squareIntegrableVectors μ) :
    π h u ∈ π.squareIntegrableVectors μ := by
  refine mem_squareIntegrableVectors.2 fun w ↦ ?_
  have hmem : MemLp (fun g ↦ ⟪π g u, w⟫_𝕜) 2 (Measure.map (· * h) μ) := by
    rw [Measure.map_right_mul_eq_modularCharacterFun_smul μ h]
    exact (mem_squareIntegrableVectors.1 hu w).smul_measure ENNReal.coe_ne_top
  have hcomp : MemLp ((fun g ↦ ⟪π g u, w⟫_𝕜) ∘ (· * h)) 2 μ :=
    hmem.comp_of_map (measurable_mul_const h).aemeasurable
  refine hcomp.ae_eq (.of_forall fun g ↦ ?_)
  simp only [Function.comp_apply, map_mul, mul_apply_eq_comp]

/-- If a topologically irreducible representation has a nonzero admissible window for an
inner-regular left Haar measure on a locally compact group, then the admissible windows form a
dense subspace. -/
theorem IsTopologicallyIrreducible.dense_squareIntegrableVectors [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [BorelSpace G] [μ.IsHaarMeasure]
    [μ.InnerRegular] (hirr : π.IsTopologicallyIrreducible) {u : V} (hu₀ : u ≠ 0)
    (huD : u ∈ π.squareIntegrableVectors μ) :
    Dense (π.squareIntegrableVectors μ : Set V) := by
  refine (hirr.dense_span hu₀).mono ?_
  have hle : Submodule.span 𝕜 (Set.range fun g ↦ π g u) ≤ π.squareIntegrableVectors μ :=
    Submodule.span_le.2 <| by
      rintro _ ⟨g, rfl⟩
      exact map_mem_squareIntegrableVectors_of_isHaarMeasure g huD
  exact hle

end Group

section Complex

variable {G H : Type*} [Group G] [MeasurableSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : ContRepresentation ℂ G H} {μ : Measure G}

namespace IsTopologicallyIrreducible

/-- **One-coefficient criterion for admissible windows.** Let `π` be a topologically irreducible
unitary representation on a complex Hilbert space and `μ` a left-invariant measure on `G`. If
`g ↦ ⟪π g u, a⟫` is square integrable for a single nonzero signal `a`, then `u` is admissible
(`u ∈ π.squareIntegrableVectors μ`). -/
theorem mem_squareIntegrableVectors_of_memLp [MeasurableMul G] [μ.IsMulLeftInvariant]
    (hirr : π.IsTopologicallyIrreducible) (hu : π.IsUnitary) {u a : H} (ha₀ : a ≠ 0)
    (hsq : MemLp (fun g ↦ ⟪π g u, a⟫_ℂ) 2 μ) :
    u ∈ π.squareIntegrableVectors μ := by
  have : CompleteSpace (π.coeffPMap μ u).graphSpace :=
    (isClosed_coeffPMap (π := π) (μ := μ) u).completeSpace_graphSpace
  let P : (π.coeffPMap μ u).graphSpace →L[ℂ] H := (π.coeffPMap μ u).graphFst
  let U : G → (π.coeffPMap μ u).graphSpace → (π.coeffPMap μ u).graphSpace := fun g z ↦
    let x := (π.coeffPMap μ u).toGraphSpace.symm z
    (π.coeffPMap μ u).toGraphSpace ⟨π g x, hu.map_mem_coeffPMap_domain u g x.property⟩
  have hUP (g : G) (z : (π.coeffPMap μ u).graphSpace) : P (U g z) = π g (P z) := by
    dsimp only [U, P]
    rw [LinearPMap.graphFst_toGraphSpace]
    simp only [LinearPMap.coe_toGraphSpace_symm, LinearPMap.graphFst_apply]
  have hU_inner (g : G) (z w : (π.coeffPMap μ u).graphSpace) : ⟪U g z, w⟫_ℂ = ⟪z, U g⁻¹ w⟫_ℂ := by
    rw [← (π.coeffPMap μ u).inner_graphFst_add_inner_graphSnd (U g z) w,
      ← (π.coeffPMap μ u).inner_graphFst_add_inner_graphSnd z (U g⁻¹ w)]
    dsimp only [U]
    rw [LinearPMap.graphFst_toGraphSpace, LinearPMap.graphSnd_toGraphSpace,
      LinearPMap.graphFst_toGraphSpace, LinearPMap.graphSnd_toGraphSpace,
      hu.coeffPMap_map u, hu.coeffPMap_map u]
    simp only [LinearPMap.coe_toGraphSpace_symm, LinearPMap.apply_toGraphSpace_symm,
      LinearPMap.graphFst_apply, LinearPMap.graphSnd_apply]
    rw [hu.inner_map_left, (μ.isUnitary_leftRegular).inner_map_left]
  have hPadj (g : G) (x : H) : P.adjoint (π g x) = U g (P.adjoint x) := by
    refine ext_inner_right ℂ fun z ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, hU_inner, ContinuousLinearMap.adjoint_inner_left,
      hUP, hu.inner_map_left]
  set S : H →L[ℂ] H := P ∘L P.adjoint
  have hcomm (g : G) : π g * S = S * π g := by
    ext x : 1
    simp only [mul_apply_eq_comp, S, ContinuousLinearMap.comp_apply, hPadj, hUP]
  obtain ⟨c, hc⟩ := hirr.exists_eq_smul_one hu hcomm
  have hc0 : c ≠ 0 := by
    rintro rfl
    have hPadj_a : P.adjoint a = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ), ContinuousLinearMap.adjoint_inner_right,
        show P (P.adjoint a) = 0 by simpa [S] using DFunLike.congr_fun hc a, inner_zero_left]
    have hinner : ⟪a, a⟫_ℂ = 0 := by
      simpa only [ContinuousLinearMap.adjoint_inner_left, inner_zero_left,
        LinearPMap.graphFst_toGraphSpace, P] using
        congrArg (fun z ↦ ⟪z, (π.coeffPMap μ u).toGraphSpace ⟨a, hsq⟩⟫_ℂ) hPadj_a
    exact ha₀ (inner_self_eq_zero.1 hinner)
  refine mem_squareIntegrableVectors_iff_coeffPMap_domain_eq_top.2
    (Submodule.eq_top_iff'.2 fun x ↦ ?_)
  have hx : P (c⁻¹ • P.adjoint x) = x := by
    rw [map_smul, show P (P.adjoint x) = c • x by
      simpa only [S, ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self] using
        DFunLike.congr_fun hc x, inv_smul_smul₀ hc0]
  rw [← hx, LinearPMap.graphFst_apply]
  exact (π.coeffPMap μ u).fst_mem_domain_of_mem_graphSpace (c⁻¹ • P.adjoint x).property

/-- If a topologically irreducible unitary representation on a complex Hilbert space has a single
nonzero matrix coefficient `⟪π(·) u, a⟫` in `L²(μ)` with `u ≠ 0` and `a ≠ 0`, for an inner-regular
left Haar measure `μ` on a locally compact group, then the admissible windows form a dense
subspace. -/
theorem dense_squareIntegrableVectors_of_memLp [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular]
    (hirr : π.IsTopologicallyIrreducible) (hu : π.IsUnitary) {u a : H} (hu₀ : u ≠ 0)
    (ha₀ : a ≠ 0) (hsq : MemLp (fun g ↦ ⟪π g u, a⟫_ℂ) 2 μ) :
    Dense (π.squareIntegrableVectors μ : Set H) :=
  hirr.dense_squareIntegrableVectors hu₀ (hirr.mem_squareIntegrableVectors_of_memLp hu ha₀ hsq)

end IsTopologicallyIrreducible

end Complex

end ContRepresentation
