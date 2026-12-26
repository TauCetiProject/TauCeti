/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FittingIdeal.Basic
public import TauCeti.RingTheory.Grassmannian.Chart.Basic
public import TauCeti.RingTheory.Grassmannian.Columns

import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.Flat.Generators
import TauCeti.RingTheory.LocalRing.Module

/-!
# The standard charts of the Grassmannian are open and cover it

Let `M` be a module over a commutative ring `R`, and let `Module.Grassmannian.functor k` be the
Grassmannian functor `A ↦ G(k, A ⊗[R] M; A)` on commutative `R`-algebras. For `x : Fin k → M`, the
chart subfunctor `Module.Grassmannian.chartFunctor R x` consists over `A` of the points `N` for
which the images of the `1 ⊗ₜ x i` form a basis of `(A ⊗[R] M) ⧸ N`. This file proves the two
properties of these charts from which the Grassmannian scheme is glued: each chart is an open
subfunctor, and the charts cover the Grassmannian functor in the Zariski topology.

Openness is stated through an ideal. For a point `N ∈ G(k, P; A)` of an `A`-module `P` and a family
`y : Fin k → P`, the *chart locus* `Module.Grassmannian.chartLocus N y` is the zeroth Fitting ideal
of the cokernel of `A^k → P ⧸ N`, `v ↦ ∑ vᵢ yᵢ`. Over `Spec A`, its open `D(chartLocus N y)`
is the open subscheme over which the images of the `yᵢ` form a basis of `P ⧸ N`. Precisely, for a
point `N ∈ G(k, A ⊗[R] M; A)` and an algebra map `f : A → B`, the base change `map f N` lies in the
chart at `x` exactly when `chartLocus N (1 ⊗ₜ x)` extends to the unit ideal of `B`
(`Module.Grassmannian.map_mem_chart_iff`), that is, exactly when `Spec B ⟶ Spec A` factors through
`D(chartLocus N (1 ⊗ₜ x))`. This holds because the cokernel is finitely generated, its Fitting
ideals commute with base change, and its zeroth Fitting ideal is the unit ideal exactly when it
vanishes. Here `D(I)` denotes the union of the basic opens `D(f)` for `f ∈ I`.

The charts cover: for every point `N ∈ G(k, A ⊗[R] M; A)`, the chart loci `chartLocus N (1 ⊗ₜ x)`
over all `x : Fin k → M` generate the unit ideal of `A`
(`Module.Grassmannian.iSup_chartLocus_tmul_eq_top`), so the opens `D(chartLocus N (1 ⊗ₜ x))` cover
`Spec A`. At a maximal ideal `m` of `A`, the fibre `κ(m) ⊗[A] ((A ⊗[R] M) ⧸ N)` is a
`k`-dimensional vector space spanned by the images of the `1 ⊗ₜ m'`, so `k` of them form a basis,
and the cokernel at the corresponding family vanishes at `m`.

Points also lift along a ring homomorphism `A → K` to a local ring that reflects units, which need
not be surjective. This rests on the fact that such a homomorphism reflects spanning families of
vectors (`RingHom.span_range_comp_eq_top_iff_of_isLocalHom`).

## Main definitions

* `Module.Grassmannian.chartLocus N y`: the zeroth Fitting ideal of the cokernel of
  `A^k → P ⧸ N`, `v ↦ ∑ vᵢ yᵢ`.

## Main results

* `RingHom.span_range_comp_eq_top_iff_of_isLocalHom`: for a homomorphism `R → S` to a local ring
  that reflects units, vectors of `R^κ`, `κ` finite, span if and only if their images span `S^κ`.
* `Module.Grassmannian.chartLocus_eq_top_iff`: the chart locus is the unit ideal exactly when `N`
  lies in the chart at `y`.
* `Module.Grassmannian.map_mem_chart_iff_rTensor`, `Module.Grassmannian.map_mem_chart_iff`:
  **the charts are open**; the base change of `N` along `f : A → B` lies in the chart at a family
  exactly when the chart locus extends to the unit ideal of `B`.
* `Module.Grassmannian.iSup_chartLocus_eq_top`: the chart loci at the `k`-element subfamilies of a
  family generating `P ⧸ N` generate the unit ideal.
* `Module.Grassmannian.exists_mem_chart_of_isLocalRing`: over a local ring, a point lies in the
  chart at some `k` members of any family generating its quotient.
* `Module.Grassmannian.ofColumns_mem_chart_iff`,
  `Module.Grassmannian.exists_ofColumns_eq_of_mem_chart`: the points of a chart of the Grassmannian
  of a finite free module in terms of columns.
* `Module.Grassmannian.exists_ofColumns_eq`: over a local ring, every point of
  `G(k, A ⊗[R] R^ι; A)` is given by the columns of a matrix.
* `Module.Grassmannian.exists_toSubmodule_le_of_isLocalHom`: a point of the Grassmannian of `K^ι`
  over a local ring `K` lifts along any ring homomorphism `A → K` that reflects units, inside any
  submodule of `A^ι` whose image contains it.
* `Module.Grassmannian.iSup_chartLocus_tmul_eq_top`: **the charts cover**; for every
  `N ∈ G(k, A ⊗[R] M; A)` the chart loci at all `x : Fin k → M` generate the unit ideal of `A`.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7.
* [The Stacks Project, Tag 089R](https://stacks.math.columbia.edu/tag/089R), for the Grassmannian
  functor, and [Tag 07ZA](https://stacks.math.columbia.edu/tag/07ZA) for Fitting ideals.
-/

public section

universe w

open TensorProduct

open TauCeti.IsLocalRing in
/-- Let `f : R → S` be a homomorphism to a local ring that reflects units, not necessarily
surjective, so that `R` is local too. Vectors `U i` of `R^κ`, for a finite type `κ`, span
`R^κ` if and only if their images span `S^κ`. -/
theorem RingHom.span_range_comp_eq_top_iff_of_isLocalHom {R S ι κ : Type*} [CommRing R]
    [CommRing S] [IsLocalRing S] [_root_.Finite κ] (f : R →+* S) [IsLocalHom f] {U : ι → κ → R} :
    Submodule.span S (Set.range fun i ↦ f ∘ U i) = ⊤ ↔ Submodule.span R (Set.range U) = ⊤ := by
  refine ⟨fun h ↦ ?_, Submodule.span_range_comp_eq_top f⟩
  have := f.domain_isLocalRing
  have := Fintype.ofFinite κ
  classical
  rw [span_eq_top_iff_span_image_residue_eq_top, ← Set.range_comp] at h ⊢
  -- otherwise a nonzero linear form `φ` over the residue field of `R` vanishes on the reductions
  -- of the `U i`, and so does its extension `ψ` to the residue field of `S`
  by_contra hne
  obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  let F := IsLocalRing.ResidueField.map f
  let ψ := Fintype.linearCombination (IsLocalRing.ResidueField S) fun j ↦ F (φ (Pi.single j 1))
  have hφF (v : κ → R) : ψ (IsLocalRing.residue S ∘ f ∘ v) = F (φ (IsLocalRing.residue R ∘ v)) := by
    rw [LinearMap.pi_apply_eq_sum_univ φ]
    simp [ψ, F, Fintype.linearCombination_apply, ← Pi.single_apply, Pi.single_comm]
  have hψ : ψ = 0 := LinearMap.ext_on_range h fun i ↦ by
    simpa [hφF] using hle (Submodule.subset_span ⟨i, rfl⟩)
  refine hφ (LinearMap.pi_ext' fun j ↦ LinearMap.ext_ring ?_)
  have := LinearMap.congr_fun hψ (Pi.single j 1)
  rwa [Fintype.linearCombination_apply_single, one_smul, LinearMap.zero_apply, map_eq_zero] at this

namespace Module.Grassmannian

section ChartLocus

variable {A : Type*} [CommRing A] {P : Type*} [AddCommGroup P] [Module A P] {k : ℕ}

/-- The **chart locus** of `N ∈ G(k, P; A)` at `y : Fin k → P`: the zeroth Fitting ideal of the
cokernel of `A^k → P ⧸ N`, `v ↦ ∑ vᵢ yᵢ`. Its open in `Spec A` is the locus over which the
images of the `yᵢ` form a basis of `P ⧸ N` (`Module.Grassmannian.chartLocus_eq_top_iff`,
`Module.Grassmannian.map_mem_chart_iff`). -/
noncomputable def chartLocus (N : G(k, P; A)) (y : Fin k → P) : Ideal A :=
  TauCeti.fittingIdeal A
    ((P ⧸ N.toSubmodule) ⧸ Submodule.span A (Set.range (N.toSubmodule.mkQ ∘ y))) 0

theorem chartLocus_def (N : G(k, P; A)) (y : Fin k → P) :
    chartLocus N y = TauCeti.fittingIdeal A
      ((P ⧸ N.toSubmodule) ⧸ Submodule.span A (Set.range (N.toSubmodule.mkQ ∘ y))) 0 :=
  (rfl)

/-- The chart locus of `N` at `y` is the unit ideal exactly when `N` lies in the chart at `y`. -/
@[simp]
theorem chartLocus_eq_top_iff {N : G(k, P; A)} {y : Fin k → P} :
    chartLocus N y = ⊤ ↔ N ∈ chart A y := by
  rw [chartLocus_def, TauCeti.fittingIdeal_zero_eq_top_iff, Submodule.Quotient.subsingleton_iff,
    Set.range_comp, ← Submodule.map_span, Submodule.map_mkQ_eq_top, mem_chart_iff_sup_eq_top]

/-- Let `v : ι → P` be a family whose images generate `P ⧸ N`. Then the chart loci of `N` at the
families `v ∘ y`, `y : Fin k → ι`, generate the unit ideal of `A`: every point of `Spec A` has a
neighbourhood over which the images of `k` of the `v i` form a basis of `P ⧸ N`. -/
theorem iSup_chartLocus_eq_top (N : G(k, P; A)) {ι : Type*} (v : ι → P)
    (hv : N.toSubmodule ⊔ Submodule.span A (Set.range v) = ⊤) :
    ⨆ y : Fin k → ι, chartLocus N (v ∘ y) = ⊤ := by
  by_contra h
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
  have hu : Submodule.span A (Set.range (N.toSubmodule.mkQ ∘ v)) = ⊤ := by
    rwa [Set.range_comp, ← Submodule.map_span, Submodule.map_mkQ_eq_top]
  obtain ⟨y, hy⟩ := Module.exists_generators_annihilator_not_le _ hu ⟨m, hm.isPrime⟩
    (N.rankAtStalk_eq _)
  apply hy
  rw [← Module.mem_support_iff_of_finite,
    Module.mem_support_iff_nontrivial_residueField_tensorProduct]
  have hle' := (le_iSup (fun y : Fin k → ι ↦ chartLocus N (v ∘ y)) y).trans hle
  rw [chartLocus_def, TauCeti.fittingIdeal_le_iff_lt_finrank, finrank_pos_iff] at hle'
  exact hle'

/-- Let `v : ι → P` be a family whose images generate `P ⧸ N`. Over a local ring, the images of
some `k` of the `v i` already form a basis of `P ⧸ N`: the point `N` lies in the chart at one of
the families `v ∘ y`. -/
theorem exists_mem_chart_of_isLocalRing [IsLocalRing A] (N : G(k, P; A)) {ι : Type*} (v : ι → P)
    (hv : N.toSubmodule ⊔ Submodule.span A (Set.range v) = ⊤) :
    ∃ y : Fin k → ι, N ∈ chart A (v ∘ y) := by
  by_contra! h
  refine (IsLocalRing.maximalIdeal.isMaximal A).ne_top (top_le_iff.1 ?_)
  rw [← iSup_chartLocus_eq_top N v hv]
  exact iSup_le fun y ↦ IsLocalRing.le_maximalIdeal (chartLocus_eq_top_iff.not.2 (h y))

end ChartLocus

section BaseChange

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {k : ℕ}
  {A B : Type w} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- **The charts of the Grassmannian are open.** Let `N ∈ G(k, A ⊗[R] M; A)`, `y : Fin k → A ⊗[R] M`
and `f : A → B` an algebra map. The base change `map f N` lies in the chart at the image of `y`
exactly when the chart locus of `N` at `y` extends to the unit ideal of `B`, that is, exactly when
`Spec B ⟶ Spec A` factors through the open `D(chartLocus N y)`. -/
theorem map_mem_chart_iff_rTensor (f : A →ₐ[R] B) (N : G(k, A ⊗[R] M; A))
    (y : Fin k → A ⊗[R] M) :
    map f N ∈ chart B (fun i ↦ f.toLinearMap.rTensor M (y i)) ↔
      (chartLocus N y).map (f : A →+* B) = ⊤ := by
  algebraize [f.toRingHom]
  set Q := (A ⊗[R] M) ⧸ N.toSubmodule
  set g := baseChangeMkQ B N.toSubmodule
  -- `map f N` is the kernel of the surjection `g : B ⊗[R] M → B ⊗[A] Q`, so the chart condition
  -- says that the `g (f ⊗ 1) (y i) = 1 ⊗ₜ [y i]` span `B ⊗[A] Q`
  have hg : LinearMap.range g = ⊤ := LinearMap.range_eq_top.mpr (baseChangeMkQ_surjective _)
  rw [mem_chart_iff_sup_eq_top, map_toSubmodule f N, sup_comm, ← LinearMap.map_eq_top_iff hg,
    Submodule.map_span, ← Set.range_comp]
  -- and these vectors span the extension of scalars of the span of the `[y i]`
  have hspan : Submodule.span B (Set.range (g ∘ fun i ↦ f.toLinearMap.rTensor M (y i))) =
      (Submodule.span A (Set.range (N.toSubmodule.mkQ ∘ y))).baseChange B := by
    rw [Submodule.baseChange_span, ← Set.range_comp]
    congr 2
    ext i
    exact baseChangeMkQ_rTensor (B := B) N.toSubmodule (y i)
  rw [hspan, Submodule.baseChange_eq_top_iff_subsingleton, chartLocus_def]
  exact (TauCeti.fittingIdeal_zero_map_eq_top_iff B).symm

/-- **The charts of the Grassmannian are open**, at families of pure tensors. The base change
`map f N` lies in the chart at `x : Fin k → M` exactly when the chart locus of `N` at `1 ⊗ₜ x`
extends to the unit ideal of `B`. -/
theorem map_mem_chart_iff (f : A →ₐ[R] B) (N : G(k, A ⊗[R] M; A)) (x : Fin k → M) :
    map f N ∈ chart B (fun i ↦ (1 : B) ⊗ₜ[R] x i) ↔
      (chartLocus N (fun i ↦ (1 : A) ⊗ₜ[R] x i)).map (f : A →+* B) = ⊤ := by
  simpa using map_mem_chart_iff_rTensor f N fun i ↦ (1 : A) ⊗ₜ[R] x i

/-- The point with columns `U` lies in the chart at `y` exactly when the images of the `y j` under
the linear map with columns `U` form an invertible matrix. -/
theorem ofColumns_mem_chart_iff {ι : Type*} [Fintype ι] {U : ι → Fin k → A}
    {hU : Submodule.span A (Set.range U) = ⊤} {y : Fin k → A ⊗[R] (ι → R)} :
    ofColumns R U hU ∈ chart A y ↔ IsUnit (Matrix.of fun j ↦ columnMap R U (y j)) := by
  rw [mem_chart_iff_sup_eq_top, toSubmodule_ofColumns, sup_comm,
    ← LinearMap.map_eq_top_iff (LinearMap.range_eq_top.2 (columnMap_surjective_iff.2 hU)),
    Submodule.map_span, ← Set.range_comp, ← Matrix.vecMul_surjective_iff_isUnit,
    ← Fintype.range_linearCombination, LinearMap.range_eq_top]
  refine iff_of_eq (congrArg _ (funext fun v ↦ ?_))
  ext
  simp [Fintype.linearCombination_apply, Matrix.vecMul, dotProduct]

/-- A point of the chart at `y` of the Grassmannian of a finite free module is given by the columns
of a matrix whose linear map takes the `y j` to the standard basis. -/
theorem exists_ofColumns_eq_of_mem_chart {ι : Type*} [Fintype ι] {N : G(k, A ⊗[R] (ι → R); A)}
    {y : Fin k → A ⊗[R] (ι → R)} (hy : N ∈ chart A y) :
    ∃ (U : ι → Fin k → A) (hU : Submodule.span A (Set.range U) = ⊤),
      ofColumns R U hU = N ∧ ∀ j, columnMap R U (y j) = Pi.single j 1 := by
  classical
  -- the linear map of the chart is surjective, as it takes the standard basis as values
  let φ : A ⊗[R] (ι → R) →ₗ[A] Fin k → A := (chartEquiv A _ ⟨N, hy⟩).val
  have hφ : columnMap R (fun i ↦ φ (1 ⊗ₜ Pi.single i 1)) = φ := columnMap_fun_apply_tmul_single φ
  have hφy : ∀ j, φ (y j) = Pi.single j 1 := (chartEquiv A _ ⟨N, hy⟩).property
  refine ⟨fun i ↦ φ (1 ⊗ₜ Pi.single i 1), columnMap_surjective_iff (R := R).1 ?_, ?_, ?_⟩
  · rw [hφ]
    exact (TauCeti.leftInverse_fintypeLinearCombination hφy).surjective
  · ext : 1
    rw [toSubmodule_ofColumns, hφ]
    exact ker_chartEquiv_apply _ ⟨N, hy⟩
  · rwa [hφ]

/-- Over a local ring, every point of the Grassmannian of a finite free module is given by the
columns of a matrix. -/
theorem exists_ofColumns_eq [IsLocalRing A] {ι : Type*} [Fintype ι] (N : G(k, A ⊗[R] (ι → R); A)) :
    ∃ (U : ι → Fin k → A) (hU : Submodule.span A (Set.range U) = ⊤), ofColumns R U hU = N := by
  obtain ⟨y, hy⟩ := N.exists_mem_chart_of_isLocalRing ((Pi.basisFun R ι).baseChange A) (by
    rw [Basis.span_eq, sup_top_eq])
  obtain ⟨U, hU, h, -⟩ := exists_ofColumns_eq_of_mem_chart hy
  exact ⟨U, hU, h⟩

/-- Let `f : A → K` be a homomorphism to a local ring that reflects units, let `s` be a set of
indices, and let `v l`, for `l ∉ s`, be vectors of `A^ι` whose images in `K^ι` agree with the
standard basis vectors `e_l` up to combinations of the `e_j`, `j ∈ s`. Then the `v l` and the
standard basis vectors `e_l`, `l ∈ s`, span `A^ι`. -/
private theorem span_range_ite_eq_top {K ι : Type*} [CommRing K] [IsLocalRing K] [Finite ι]
    [DecidableEq ι] (f : A →+* K) [IsLocalHom f] {s : Set ι} [DecidablePred (· ∈ s)]
    {v : ι → ι → A}
    (hv : ∀ l ∉ s, Pi.single l 1 - f ∘ v l ∈
      Submodule.span K ((fun j ↦ Pi.single j 1) '' s)) :
    Submodule.span A (Set.range fun l ↦ if l ∈ s then Pi.single l 1 else v l) = ⊤ := by
  refine f.span_range_comp_eq_top_iff_of_isLocalHom.1 (top_le_iff.1 ?_)
  set P := Submodule.span K (Set.range fun l ↦ f ∘ if l ∈ s then Pi.single l 1 else v l)
  have hmem (l) (hl : l ∈ s) : (Pi.single l 1 : ι → K) ∈ P :=
    Submodule.subset_span ⟨l, by ext i; simp [hl, Pi.single_apply, apply_ite f]⟩
  rw [← (Pi.basisFun K ι).span_eq, Submodule.span_le]
  rintro _ ⟨l, rfl⟩
  rw [Pi.basisFun_apply, SetLike.mem_coe]
  by_cases hl : l ∈ s
  · exact hmem l hl
  · rw [← sub_add_cancel (Pi.single l 1) (f ∘ v l)]
    refine add_mem (Submodule.span_le.2 ?_ (hv l hl)) (Submodule.subset_span ⟨l, by simp [hl]⟩)
    rintro _ ⟨j, hj, rfl⟩
    exact hmem j hj

/-- **Lifting points along a homomorphism that reflects units.** Let `f : A → K` be a ring
homomorphism to a local ring that reflects units, for instance the residue map of a local ring. If
every vector of a point `N` of the Grassmannian of `K^ι` is the image of a vector of a submodule `F`
of `A^ι`, then `N` lifts to a point `M` of the Grassmannian of `A^ι` that is contained in `F`. -/
theorem exists_toSubmodule_le_of_isLocalHom {K ι : Type*} [CommRing K] [IsLocalRing K] [Finite ι]
    (f : A →+* K) [IsLocalHom f] (N : G(k, ι → K; K))
    {F : Submodule A (ι → A)} (hF : ∀ x ∈ N.toSubmodule, ∃ y ∈ F, f ∘ y = x) :
    ∃ M : G(k, ι → A; A), M.toSubmodule ≤ F ∧ ∀ y ∈ M.toSubmodule, f ∘ y ∈ N.toSubmodule := by
  classical
  cases nonempty_fintype ι
  have := f.domain_nontrivial
  -- `N` is the kernel of a linear map `ψ` that sends `k` of the standard basis vectors to a basis
  obtain ⟨y, hy⟩ := N.exists_mem_chart_of_isLocalRing (Pi.basisFun K ι) (by
    rw [Basis.span_eq, sup_top_eq])
  obtain ⟨⟨ψ, hψ⟩, hψN⟩ : ∃ ψ, (chartEquiv K _).symm ψ = ⟨N, hy⟩ :=
    (chartEquiv K _).symm.surjective _
  have hker (x : ι → K) : ψ x = 0 ↔ x ∈ N.toSubmodule := by
    rw [← LinearMap.mem_ker, ← toSubmodule_chartEquiv_symm_apply _ ⟨ψ, hψ⟩, hψN]
  simp only [Function.comp_apply, Pi.basisFun_apply] at hψ
  have hyinj : Function.Injective y := fun i j hij ↦ by
    by_contra h
    simpa [hij, hψ, h] using congr_fun (hψ i) i
  -- the other standard basis vectors, corrected by a combination of these, lie in `N`
  let u (l : ι) : ι → K := ∑ j, ψ (Pi.single l 1) j • Pi.single (y j) 1
  have hu (l : ι) : Pi.single l 1 - u l ∈ N.toSubmodule := by
    rw [← hker]
    ext j
    simp [u, hψ, Finset.sum_apply, Pi.single_apply]
  choose v hvF hv using fun l ↦ hF _ (hu l)
  have hspan := span_range_ite_eq_top f (s := Set.range y) (v := v) fun l _ ↦ by
    rw [hv, sub_sub_cancel]
    exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨j, rfl⟩, rfl⟩)
  let B : Basis ι A (ι → A) := .mk
    (linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge
      (finrank_fintype_fun_eq_card A).symm) hspan.ge
  let φ : (ι → A) →ₗ[A] Fin k → A := LinearMap.pi fun j ↦ B.coord (y j)
  have hφ : Function.Surjective φ := fun x ↦
    ⟨∑ j, x j • B (y j), funext fun i ↦ by simp [φ, Finsupp.single_apply, hyinj.eq_iff]⟩
  have hφv (x : ι → A) (hx : φ x = 0) : x = ∑ l, B.repr x l • v l := by
    conv_lhs => rw [← B.sum_repr x]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl : l ∈ Set.range y
    · obtain ⟨j, rfl⟩ := hl
      have hxj : B.repr x (y j) = 0 := by
        simpa only [φ, LinearMap.pi_apply, Basis.coord_apply, Pi.zero_apply] using congr_fun hx j
      rw [hxj, zero_smul, zero_smul]
    · rw [Basis.mk_apply, ite_eq_right hl]
  refine ⟨ofSurjective φ hφ (rankAtStalk_fin_fun k), fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;>
    rw [toSubmodule_ofSurjective, LinearMap.mem_ker] at hx <;> rw [hφv x hx]
  · exact sum_mem fun l _ ↦ F.smul_mem _ (hvF l)
  · have : f ∘ (∑ l, B.repr x l • v l) = ∑ l, f (B.repr x l) • (f ∘ v l) := by
      ext; simp [Finset.sum_apply]
    rw [this]
    exact sum_mem fun l _ ↦ N.toSubmodule.smul_mem _ (hv l ▸ hu l)

/-- **The charts of the Grassmannian cover it.** For every `N ∈ G(k, A ⊗[R] M; A)`, the chart loci
of `N` at the families `1 ⊗ₜ x`, `x : Fin k → M`, generate the unit ideal of `A`, so the opens
`D(chartLocus N (1 ⊗ₜ x))` cover `Spec A`. -/
theorem iSup_chartLocus_tmul_eq_top (N : G(k, A ⊗[R] M; A)) :
    ⨆ x : Fin k → M, chartLocus N (fun i ↦ (1 : A) ⊗ₜ[R] x i) = ⊤ := by
  refine iSup_chartLocus_eq_top N (fun m : M ↦ (1 : A) ⊗ₜ[R] m) (eq_top_iff.mpr ?_)
  -- the `1 ⊗ₜ m` span `A ⊗[R] M` over `A`
  rw [← Submodule.baseChange_top A, ← Submodule.span_univ, Submodule.baseChange_span,
    Set.image_univ]
  exact le_sup_right

end BaseChange

end Module.Grassmannian
