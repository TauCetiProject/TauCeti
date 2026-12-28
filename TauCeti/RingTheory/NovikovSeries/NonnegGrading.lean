/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.DirectSum
public import TauCeti.RingTheory.GradedAlgebra.MulEquiv
public import TauCeti.RingTheory.NovikovSeries.HomogeneousComponents
public import TauCeti.RingTheory.NovikovSeries.TopologicalRing
public import TauCeti.LinearAlgebra.DirectSum.CompleteFiltration
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.GradedObject
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.RingTheory.GradedAlgebra.Subalgebra
import TauCeti.LinearAlgebra.Submodule.Independent

/-!
# The dense graded algebra of nonnegative Novikov series

Every nonnegative Novikov series has only finitely many support exponents below each
period cutoff. A finite sum of homogeneous elements must in addition meet only finitely
many degrees globally. For group exponents, an additive degree map and a nontrivial
ground ring, this is a genuine restriction whenever the period is nonzero and the
degree image is infinite.

We restrict the projections of `TauCeti.RingTheory.NovikovSeries.HomogeneousComponents`
to the nonnegative subring. Their sums recover every element in the period topology.
For additive degrees, Mathlib's `DirectSum.coeAlgHom` embeds the external direct sum
as a dense subalgebra. Its homogeneous multiplication is the convolution of series.
When the degrees form an additive group, projecting a product gives a convergent
convolution over the degrees.

Both descriptions of the completion work for any degree function, including a shift
by a generator degree. As in `NovikovSeries.completionPkg`, `nonnegGradedCompletion`
packages the universal property for the uniformity induced by `DirectSum.coeLinearMap`.
For additive degrees, `DirectSum.coeLinearMap_eq_coeAlgHom` identifies this map with
the algebra embedding.
The linear equivalence `nonnegGradeEquiv` identifies the ring with the concrete
`TauCeti.filteredDirectSum` of the homogeneous pieces, matching the filtrations and
the inclusions of the algebraic direct sum. This gives access to truncation by degree
at any natural energy cutoff.
-/

public section

noncomputable section

open Set Filter
open scoped DirectSum

namespace TauCeti.NovikovSeries

variable {R H ι : Type*} [CommRing R] [AddMonoid H] {N : H →+ ℝ}

local notation "Λ" => NovikovSeries R H N
local notation "Λ₀" => nonnegSubring R N

variable (R N) in
-- Keep the carrier of nonnegSubring so that the induced grading and restrictions
-- use the same scalar action and topology as the original subring.
private def nonnegSubalgebra : Subalgebra R Λ where
  toSubsemiring := (nonnegSubring R N).toSubsemiring
  algebraMap_mem' r := by
    rw [← coe_algebraMap_nonnegSubring]
    exact (algebraMap R Λ₀ r).property

variable (R N) in
/-- The degree-`i` part of the nonnegative Novikov ring for a degree function `f`. -/
def nonnegGradeBy (f : H → ι) : ι → Submodule R Λ₀ :=
  (nonnegSubalgebra R N).grading (gradeBy R N f)

/-- Membership is measured on the support in the full series ring. -/
@[simp]
theorem mem_nonnegGradeBy_iff {f : H → ι} {i : ι} {a : Λ₀} :
    a ∈ nonnegGradeBy R N f i ↔ (a : Λ) ∈ gradeBy R N f i :=
  Subalgebra.mem_grading_iff (nonnegSubalgebra R N) (gradeBy R N f)

/-- Each degree cuts out a closed submodule for the period topology. -/
theorem isClosed_nonnegGradeBy (f : H → ι) (i : ι) :
    IsClosed (nonnegGradeBy R N f i : Set Λ₀) := by
  have h : (nonnegGradeBy R N f i : Set Λ₀) = Subtype.val ⁻¹' (gradeBy R N f i : Set Λ) :=
    Set.ext fun _ => mem_nonnegGradeBy_iff
  rw [h]
  exact (isClosed_gradeBy f i).preimage continuous_subtypeVal

/-- The homogeneous submodules are independent, even for a nonadditive degree function. -/
theorem iSupIndep_nonnegGradeBy (f : H → ι) : iSupIndep (nonnegGradeBy R N f) := by
  let T := (nonnegSubalgebra R N).toSubmodule
  have h : nonnegGradeBy R N f = fun i => (gradeBy R N f i).comap T.subtype := by
    ext i a
    -- Membership in the comap along T.subtype is membership of the underlying series.
    exact mem_nonnegGradeBy_iff
  rw [h]
  exact (iSupIndep_gradeBy f).comap_subtype (S := T)

variable (R N) in
/-- The external graded object of homogeneous nonnegative series. No internal grading of
the whole completed ring is required. -/
abbrev nonnegGradedObject (f : H → ι) : CategoryTheory.GradedObject ι (ModuleCat R) :=
  fun i => ModuleCat.of R (nonnegGradeBy R N f i)

section Projections

variable [DecidableEq ι]

variable (R N) in
/-- Continuous projection to degree `i` within the nonnegative subring. -/
def nonnegGradeProj (f : H → ι) (i : ι) : Λ₀ →L[R] Λ₀ :=
  let P : Λ →L[R] Λ := ⟨gradeProj R N f i, continuous_gradeProj f i⟩
  let T := (nonnegSubalgebra R N).toSubmodule
  have hT (a : Λ) : a ∈ T ↔ a ∈ periodFiltration R N 0 :=
    mem_nonnegSubring.trans mem_periodFiltration.symm
  P.restrict (p := T) (q := T) fun a ha =>
    (hT _).mpr (gradeProj_mem_periodFiltration f i ((hT a).mp ha))

@[simp]
theorem coe_nonnegGradeProj (f : H → ι) (i : ι) (a : Λ₀) :
    (nonnegGradeProj R N f i a : Λ) = gradeProj R N f i a :=
  (rfl)

/-- The projection lands in its specified homogeneous piece. -/
@[simp↓]
theorem nonnegGradeProj_mem_nonnegGradeBy (f : H → ι) (i : ι) (a : Λ₀) :
    nonnegGradeProj R N f i a ∈ nonnegGradeBy R N f i := by
  rw [mem_nonnegGradeBy_iff, coe_nonnegGradeProj]
  exact gradeProj_mem_gradeBy f i (a : Λ)

/-- The fixed points of a projection are exactly the series of that degree. -/
@[simp]
theorem nonnegGradeProj_eq_self_iff {f : H → ι} {i : ι} {a : Λ₀} :
    nonnegGradeProj R N f i a = a ↔ a ∈ nonnegGradeBy R N f i := by
  refine ⟨fun h => h ▸ nonnegGradeProj_mem_nonnegGradeBy f i a, fun h => ?_⟩
  rw [← Subtype.coe_inj, coe_nonnegGradeProj]
  exact gradeProj_eq_self_of_mem_gradeBy (mem_nonnegGradeBy_iff.mp h)

/-- Projection to degree `i` vanishes on every other homogeneous piece. -/
theorem nonnegGradeProj_eq_zero_of_mem_nonnegGradeBy {f : H → ι} {i j : ι} (hij : j ≠ i)
    {a : Λ₀} (ha : a ∈ nonnegGradeBy R N f j) : nonnegGradeProj R N f i a = 0 := by
  rw [← Subtype.coe_inj, coe_nonnegGradeProj, Subring.coe_zero]
  exact gradeProj_eq_zero_of_mem_gradeBy hij (mem_nonnegGradeBy_iff.mp ha)

/-- Projecting a degree-`j` component to degree `i` preserves it if the degrees agree
and gives zero otherwise. -/
@[simp]
theorem nonnegGradeProj_nonnegGradeProj (f : H → ι) (i j : ι) (a : Λ₀) :
    nonnegGradeProj R N f i (nonnegGradeProj R N f j a) =
      if j = i then nonnegGradeProj R N f j a else 0 := by
  have hj := nonnegGradeProj_mem_nonnegGradeBy f j a
  split
  · subst i
    exact nonnegGradeProj_eq_self_iff.mpr hj
  · exact nonnegGradeProj_eq_zero_of_mem_nonnegGradeBy ‹j ≠ i› hj

/-- Projection does not decrease the period bound. -/
theorem nonnegGradeProj_mem_periodIdeal (f : H → ι) (i : ι) {C : ℝ} {a : Λ₀}
    (ha : a ∈ periodIdeal R N C) : nonnegGradeProj R N f i a ∈ periodIdeal R N C := by
  rw [mem_periodIdeal, coe_nonnegGradeProj]
  exact gradeProj_mem_periodFiltration f i (mem_periodIdeal.mp ha)

/-- A real period bound on all the homogeneous components is equivalent to the
same bound on the series. -/
theorem forall_nonnegGradeProj_mem_periodIdeal_iff (f : H → ι) {C : ℝ} {a : Λ₀} :
    (∀ i, nonnegGradeProj R N f i a ∈ periodIdeal R N C) ↔ a ∈ periodIdeal R N C := by
  refine ⟨fun h => ?_, fun ha i => nonnegGradeProj_mem_periodIdeal f i ha⟩
  rw [mem_periodIdeal, mem_periodFiltration]
  intro g hg
  have hz := mem_periodFiltration.mp (mem_periodIdeal.mp (h (f g))) g hg
  simpa only [coe_nonnegGradeProj, coeff_gradeProj, ite_true] using hz

/-- Every nonnegative series is a convergent sum of its homogeneous components. -/
theorem hasSum_nonnegGradeProj (f : H → ι) (a : Λ₀) :
    HasSum (fun i => nonnegGradeProj R N f i a) a := by
  refine (Topology.IsInducing.subtypeVal.hasSum_iff (g := (nonnegSubring R N).subtype) _ _).mp ?_
  rw [Subring.subtype_apply]
  refine (hasSum_gradeProj f (a : Λ)).congr_fun fun i => ?_
  rw [Function.comp_apply, Subring.subtype_apply, coe_nonnegGradeProj]

/-- Uniqueness of convergent homogeneous expansions within the nonnegative ring. -/
theorem hasSum_iff_eq_nonnegGradeProj {f : H → ι} {b : ι → Λ₀}
    (hb : ∀ i, b i ∈ nonnegGradeBy R N f i) {a : Λ₀} :
    HasSum b a ↔ ∀ i, b i = nonnegGradeProj R N f i a := by
  rw [← Topology.IsInducing.subtypeVal.hasSum_iff (g := (nonnegSubring R N).subtype),
    hasSum_iff_eq_gradeProj (b := (nonnegSubring R N).subtype ∘ b) (f := f)
      (fun i => mem_nonnegGradeBy_iff.mp (hb i))]
  refine forall_congr' fun i => ?_
  rw [Function.comp_apply, Subring.subtype_apply, Subring.subtype_apply, ← Subtype.coe_inj,
    coe_nonnegGradeProj]

end Projections

/-- Finite sums of homogeneous nonnegative series are precisely the nonnegative series
with finite degree support. Each degree still satisfies the period cutoff condition. -/
theorem mem_iSup_nonnegGradeBy_iff_finite {f : H → ι} {a : Λ₀} :
    a ∈ ⨆ i, nonnegGradeBy R N f i ↔ (f '' (a : Λ).support).Finite := by
  classical
  constructor
  · intro ha
    apply mem_iSup_gradeBy_iff_finite.mp
    exact Submodule.iSup_induction (motive := fun b : Λ₀ => (b : Λ) ∈ ⨆ i, gradeBy R N f i) _ ha
      (fun i _ hb => Submodule.mem_iSup_of_mem i (mem_nonnegGradeBy_iff.mp hb))
      (by simp) fun _ _ hb hc => add_mem hb hc
  · intro ha
    have heq : ∑ i ∈ ha.toFinset, nonnegGradeProj R N f i a = a := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      simp only [coe_nonnegGradeProj]
      exact sum_gradeProj_eq_self (by simp)
    rw [← heq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.mem_iSup_of_mem i (nonnegGradeProj_mem_nonnegGradeBy f i a)

section Components

variable (R N) in
/-- The period filtration on a homogeneous piece, sampled at the cofinal natural cutoffs
used by `filteredDirectSum`. -/
def nonnegGradeFiltration (f : H → ι) (i : ι) (n : ℕ) :
    Submodule R (nonnegGradeBy R N f i) :=
  ((periodIdeal R N n).restrictScalars R).comap (nonnegGradeBy R N f i).subtype

variable (f : H → ι)

@[simp]
theorem mem_nonnegGradeFiltration {i : ι} {n : ℕ} {x : nonnegGradeBy R N f i} :
    x ∈ nonnegGradeFiltration R N f i n ↔ (x : Λ₀) ∈ periodIdeal R N n := by
  rw [nonnegGradeFiltration, Submodule.mem_comap, Submodule.restrictScalars_mem,
    Submodule.subtype_apply]

/-- Each closed homogeneous piece is complete and separated for the period filtration. -/
theorem isCompleteFiltration_nonnegGradeFiltration (i : ι) :
    IsCompleteFiltration (nonnegGradeFiltration R N f i) where
  antitone m n h x hx := by
    simp only [mem_nonnegGradeFiltration, mem_periodIdeal] at hx ⊢
    exact antitone_periodFiltration (Nat.cast_le.mpr h) hx
  eq_zero_of_forall_mem x hx := by
    apply Subtype.ext
    apply Subtype.ext
    rw [Submodule.coe_zero, Subring.coe_zero]
    apply eq_zero_of_forall_mem_periodFiltration
    intro C
    obtain ⟨n, hn⟩ := exists_nat_gt C
    exact antitone_periodFiltration hn.le (mem_periodIdeal.mp ((mem_nonnegGradeFiltration f).mp
      (hx n)))
  exists_limit x hx := by
    let u : ℕ → Λ := fun n => (x n : Λ₀)
    have htail (n m : ℕ) (hm : n ≤ m) : u m - u n ∈ periodFiltration R N n := by
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [← sub_add_sub_cancel (u (m + 1)) (u m) (u n)]
        refine add_mem (antitone_periodFiltration (Nat.cast_le.mpr hm) ?_) ih
        simpa only [mem_nonnegGradeFiltration, mem_periodIdeal, Submodule.coe_sub,
          AddSubgroupClass.coe_sub, u] using hx m
    have hu : CauchySeq u := by
      refine hasBasis_uniformity.cauchySeq_iff'.mpr fun C _ => ?_
      obtain ⟨n, hn⟩ := exists_nat_gt C
      exact ⟨n, fun m hm => antitone_periodFiltration hn.le (sub_mem_comm_iff.mp (htail n m hm))⟩
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hu
    have hclosed := isClosed_nonnegSubring.isClosedEmbedding_subtypeVal.isClosedMap _
      (isClosed_nonnegGradeBy (R := R) (N := N) f i)
    obtain ⟨a, ha, rfl⟩ := hclosed.mem_of_tendsto hL
      (Eventually.of_forall fun n => ⟨(x n : Λ₀), (x n).property, rfl⟩)
    refine ⟨⟨a, ha⟩, fun n => ?_⟩
    rw [mem_nonnegGradeFiltration, mem_periodIdeal, Submodule.coe_sub, AddSubgroupClass.coe_sub]
    exact (isClosed_periodFiltration n).mem_of_tendsto (hL.sub_const (u n))
      (eventually_atTop.2 ⟨n, htail n⟩)

/-- A family of homogeneous pieces belongs to the energy completion exactly when
its underlying series are summable in the nonnegative ring. -/
theorem mem_filteredDirectSum_nonnegGradeFiltration_iff
    {x : ∀ i, nonnegGradeBy R N f i} :
    x ∈ filteredDirectSum (nonnegGradeFiltration R N f) ↔
      Summable (fun i => (x i : Λ₀)) := by
  rw [mem_filteredDirectSum, Topology.IsInducing.subtypeVal.summable_iff_tsum_comp_mem_range
    (g := (nonnegSubring R N).subtype)]
  have hmem : ∑' i, (nonnegSubring R N).subtype (x i) ∈ range (nonnegSubring R N).subtype :=
    ⟨∑' i, (x i : Λ₀), isClosed_nonnegSubring.isClosedEmbedding_subtypeVal.map_tsum
      (g := (nonnegSubring R N).subtype) _⟩
  rw [and_iff_left hmem, NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
    isEnergyFiltration_periodFiltration.tendsto_nhds_zero_iff]
  simp only [mem_nonnegGradeFiltration, mem_periodIdeal, eventually_cofinite]
  constructor
  · intro hx C
    obtain ⟨n, hn⟩ := exists_nat_gt C
    exact (hx n).subset fun i hi h => hi (antitone_periodFiltration hn.le h)
  · exact fun hx n => hx n

variable [DecidableEq ι]

variable (R N) in
/-- Homogeneous decomposition identifies the nonnegative ring with the energy-completed
direct sum of its homogeneous pieces. The inverse sums the family in the period topology. -/
def nonnegGradeEquiv :
    Λ₀ ≃ₗ[R] filteredDirectSum (nonnegGradeFiltration R N f) where
  toFun a := ⟨fun i => ⟨_, nonnegGradeProj_mem_nonnegGradeBy f i a⟩,
    (mem_filteredDirectSum_nonnegGradeFiltration_iff f).mpr (hasSum_nonnegGradeProj f a).summable⟩
  invFun x := ∑' i, (x i : Λ₀)
  left_inv a := (hasSum_nonnegGradeProj f a).tsum_eq
  right_inv x := by
    have hx := ((mem_filteredDirectSum_nonnegGradeFiltration_iff f).mp x.property).hasSum
    have heq := (hasSum_iff_eq_nonnegGradeProj (fun i => (x i).property)).mp hx
    exact Subtype.ext (funext fun i => Subtype.ext (heq i).symm)
  map_add' a b := Subtype.ext (funext fun i => Subtype.ext
    (map_add (nonnegGradeProj R N f i) a b))
  map_smul' r a := Subtype.ext (funext fun i => Subtype.ext
    (map_smul (nonnegGradeProj R N f i) r a))

@[simp]
theorem coe_nonnegGradeEquiv_apply (a : Λ₀) (i : ι) :
    (nonnegGradeEquiv R N f a i : Λ₀) = nonnegGradeProj R N f i a :=
  (rfl)

/-- Projecting a reconstructed series recovers the corresponding coordinate. -/
@[simp]
theorem nonnegGradeProj_nonnegGradeEquiv_symm
    (x : filteredDirectSum (nonnegGradeFiltration R N f)) (i : ι) :
    nonnegGradeProj R N f i ((nonnegGradeEquiv R N f).symm x) = x i := by
  rw [← coe_nonnegGradeEquiv_apply, LinearEquiv.apply_symm_apply]

/-- Summing the coordinates inverts the decomposition. -/
theorem hasSum_nonnegGradeEquiv_symm (x : filteredDirectSum (nonnegGradeFiltration R N f)) :
    HasSum (fun i => (x i : Λ₀)) ((nonnegGradeEquiv R N f).symm x) := by
  rw [hasSum_iff_eq_nonnegGradeProj (fun i => (x i).property)]
  exact fun i => (nonnegGradeProj_nonnegGradeEquiv_symm f x i).symm

/-- The filtration on the completed direct sum is exactly the period filtration.
Components in different degrees cannot cancel. -/
@[simp↓] -- Apply before FilteredDirectSum.mem_filtration expands all the coordinates.
theorem nonnegGradeEquiv_mem_filtration_iff {a : Λ₀} {n : ℕ} :
    nonnegGradeEquiv R N f a ∈ FilteredDirectSum.filtration (nonnegGradeFiltration R N f) n ↔
      a ∈ periodIdeal R N n := by
  simp only [FilteredDirectSum.mem_filtration, mem_nonnegGradeFiltration,
    coe_nonnegGradeEquiv_apply]
  exact forall_nonnegGradeProj_mem_periodIdeal_iff f

end Components

section Completion

variable [DecidableEq ι] (f : H → ι)

/-- Summing a finitely supported family of homogeneous pieces is injective. -/
theorem coeLinearMap_nonnegGradeBy_injective :
    Function.Injective (DirectSum.coeLinearMap (nonnegGradeBy R N f)) :=
  -- The linear coercion is the DFinsupp.lsum of the submodule inclusions.
  (iSupIndep_nonnegGradeBy (R := R) (N := N) f).dfinsupp_lsum_injective

/-- Finite homogeneous sums are dense in the nonnegative ring for any degree function. -/
theorem denseRange_coeLinearMap_nonnegGradeBy :
    DenseRange (DirectSum.coeLinearMap (nonnegGradeBy R N f)) := by
  rw [DenseRange, ← LinearMap.coe_range, DirectSum.range_coeLinearMap]
  refine ((dense_iSup_gradeBy (R := R) (N := N) f).preimage
    isOpen_nonnegSubring.isOpenMap_subtypeVal).mono fun a ha => ?_
  exact mem_iSup_nonnegGradeBy_iff_finite.mpr (mem_iSup_gradeBy_iff_finite.mp ha)

/-- Under homogeneous decomposition the linear embedding is the inclusion of finitely
supported families into the energy completion. -/
@[simp]
theorem nonnegGradeEquiv_coeLinearMap (x : ⨁ i, nonnegGradeBy R N f i) :
    nonnegGradeEquiv R N f (DirectSum.coeLinearMap (nonnegGradeBy R N f) x) =
      FilteredDirectSum.inclusion (nonnegGradeFiltration R N f) x := by
  classical
  apply (nonnegGradeEquiv R N f).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  apply HasSum.unique _ (hasSum_nonnegGradeEquiv_symm f _)
  simp only [FilteredDirectSum.inclusion_apply]
  rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum]
  exact hasSum_sum_of_ne_finset_zero fun i hi => by
    rw [DFinsupp.notMem_support_iff.mp hi, ZeroMemClass.coe_zero]

/-- Reconstructing a finitely supported family agrees with the canonical linear map. -/
@[simp]
theorem nonnegGradeEquiv_symm_inclusion (x : ⨁ i, nonnegGradeBy R N f i) :
    (nonnegGradeEquiv R N f).symm (FilteredDirectSum.inclusion (nonnegGradeFiltration R N f) x) =
      DirectSum.coeLinearMap (nonnegGradeBy R N f) x := by
  rw [LinearEquiv.symm_apply_eq, nonnegGradeEquiv_coeLinearMap]

/-- Projection of a finite homogeneous sum recovers its indicated coordinate. -/
@[simp]
theorem nonnegGradeProj_coeLinearMap (x : ⨁ i, nonnegGradeBy R N f i) (i : ι) :
    nonnegGradeProj R N f i (DirectSum.coeLinearMap (nonnegGradeBy R N f) x) = x i := by
  rw [← coe_nonnegGradeEquiv_apply, nonnegGradeEquiv_coeLinearMap,
    FilteredDirectSum.inclusion_apply]

open UniformSpace

variable (R N) in
/-- The energy uniformity on the direct sum, induced by summing the homogeneous pieces. -/
@[instance_reducible]
def nonnegGradedUniformSpace : UniformSpace (⨁ i, nonnegGradeBy R N f i) :=
  UniformSpace.comap (DirectSum.coeLinearMap (nonnegGradeBy R N f)) inferInstance

/-- The energy uniformity on the direct sum has a basis of entourages given by pairs
whose difference lies in `periodIdeal R N C` in every degree for a common real cutoff `C`. -/
theorem hasBasis_nonnegGradedUniformSpace :
    (@uniformity _ (nonnegGradedUniformSpace R N f)).HasBasis (fun _ : ℝ => True)
      fun C => {p | ∀ i, (p.2 i : Λ₀) - (p.1 i : Λ₀) ∈ periodIdeal R N C} := by
  have heq (x y : ⨁ i, nonnegGradeBy R N f i) (C : ℝ) :
      (∀ i, (y i : Λ₀) - (x i : Λ₀) ∈ periodIdeal R N C) ↔
        DirectSum.coeLinearMap (nonnegGradeBy R N f) y -
          DirectSum.coeLinearMap (nonnegGradeBy R N f) x ∈ periodIdeal R N C := by
    rw [← forall_nonnegGradeProj_mem_periodIdeal_iff f]
    simp only [map_sub, nonnegGradeProj_coeLinearMap]
  simp only [heq]
  simp only [mem_periodIdeal, AddSubgroupClass.coe_sub]
  rw [nonnegGradedUniformSpace, uniformity_comap, uniformity_subtype]
  -- The two preimages evaluate the sum in the subring and then coerce it to the full ring.
  exact (hasBasis_uniformity.comap _).comap _

/-- The canonical linear map induces the energy uniformity on the graded direct sum. -/
theorem isUniformInducing_coeLinearMap_nonnegGradeBy :
    @IsUniformInducing _ _ (nonnegGradedUniformSpace R N f) _
      (DirectSum.coeLinearMap (nonnegGradeBy R N f)) :=
  @IsUniformInducing.mk _ _ (nonnegGradedUniformSpace R N f) _ _ rfl

variable (R N) in
/-- The nonnegative Novikov ring is the separated completion of the graded direct sum
in its energy uniformity. The structure map is the canonical linear map. -/
@[expose]
def nonnegGradedCompletion :
    @AbstractCompletion (⨁ i, nonnegGradeBy R N f i) (nonnegGradedUniformSpace R N f) :=
  @AbstractCompletion.mk _ (nonnegGradedUniformSpace R N f) Λ₀
    (DirectSum.coeLinearMap (nonnegGradeBy R N f)) inferInstance inferInstance inferInstance
    (isUniformInducing_coeLinearMap_nonnegGradeBy f)
    (denseRange_coeLinearMap_nonnegGradeBy f)

@[simp]
theorem nonnegGradedCompletion_coe :
    @AbstractCompletion.coe _ (nonnegGradedUniformSpace R N f) (nonnegGradedCompletion R N f) =
      ⇑(DirectSum.coeLinearMap (nonnegGradeBy R N f)) :=
  rfl

end Completion

section Multiplication

variable [AddMonoid ι] (δ : H →+ ι)

/-- Convolution restricts to the nonnegative pieces and adds degrees. The tensor product map
is `TauCeti.gradedMulMap (nonnegGradeBy R N δ) i j`, with pure tensors evaluated by
`TauCeti.coe_gradedMulMap_tmul`. -/
instance nonnegGradeBy.gradedMonoid : SetLike.GradedMonoid (nonnegGradeBy R N δ) :=
  inferInstanceAs (SetLike.GradedMonoid ((nonnegSubalgebra R N).grading (gradeBy R N δ)))

variable [DecidableEq ι]

/-- The graded subalgebra consists exactly of series meeting finitely many degrees. -/
theorem mem_range_coeAlgHom_nonnegGradeBy_iff {a : Λ₀} :
    a ∈ (DirectSum.coeAlgHom (nonnegGradeBy R N δ)).range ↔
      (δ '' (a : Λ).support).Finite := by
  rw [← mem_iSup_nonnegGradeBy_iff_finite, Submodule.iSup_eq_toSubmodule_range,
    Subalgebra.mem_toSubmodule]

/-- The graded subalgebra is dense in the period topology. -/
theorem denseRange_coeAlgHom_nonnegGradeBy :
    DenseRange (DirectSum.coeAlgHom (nonnegGradeBy R N δ)) := by
  rw [← funext (DirectSum.coeLinearMap_eq_coeAlgHom (nonnegGradeBy R N δ))]
  exact denseRange_coeLinearMap_nonnegGradeBy δ

/-- The canonical algebra map from the external direct sum is injective. -/
theorem coeAlgHom_nonnegGradeBy_injective :
    Function.Injective (DirectSum.coeAlgHom (nonnegGradeBy R N δ)) := by
  rw [← funext (DirectSum.coeLinearMap_eq_coeAlgHom (nonnegGradeBy R N δ))]
  exact coeLinearMap_nonnegGradeBy_injective δ

/-- The algebra embedding agrees with inclusion into the completed direct sum. -/
@[simp]
theorem nonnegGradeEquiv_coeAlgHom (x : ⨁ i, nonnegGradeBy R N δ i) :
    nonnegGradeEquiv R N δ (DirectSum.coeAlgHom (nonnegGradeBy R N δ) x) =
      FilteredDirectSum.inclusion (nonnegGradeFiltration R N δ) x := by
  rw [← DirectSum.coeLinearMap_eq_coeAlgHom, nonnegGradeEquiv_coeLinearMap]

/-- Projection after the algebra embedding recovers the indicated coordinate. -/
@[simp]
theorem nonnegGradeProj_coeAlgHom (x : ⨁ i, nonnegGradeBy R N δ i) (i : ι) :
    nonnegGradeProj R N δ i (DirectSum.coeAlgHom (nonnegGradeBy R N δ) x) = x i := by
  rw [← DirectSum.coeLinearMap_eq_coeAlgHom, nonnegGradeProj_coeLinearMap]

/-- The algebra embedding induces the energy uniformity on the graded direct sum. -/
theorem isUniformInducing_coeAlgHom_nonnegGradeBy :
    @IsUniformInducing _ _ (nonnegGradedUniformSpace R N δ) _
      (DirectSum.coeAlgHom (nonnegGradeBy R N δ)) := by
  rw [← funext (DirectSum.coeLinearMap_eq_coeAlgHom (nonnegGradeBy R N δ))]
  exact isUniformInducing_coeLinearMap_nonnegGradeBy δ

end Multiplication

section Convolution

variable [AddGroup ι] [DecidableEq ι] (δ : H →+ ι)

/-- The degree-`k` component of the product is the sum over all decompositions
`i + j = k`. This holds even if the two series have infinite degree support. -/
theorem hasSum_nonnegGradeProj_mul (a b : Λ₀) (k : ι) :
    HasSum (fun i => nonnegGradeProj R N δ i a * nonnegGradeProj R N δ (-i + k) b)
      (nonnegGradeProj R N δ k (a * b)) := by
  have h := ((hasSum_nonnegGradeProj δ a).mul_right b).map
    (nonnegGradeProj R N δ k) (nonnegGradeProj R N δ k).continuous
  refine h.congr_fun fun i => ?_
  apply Subtype.ext
  simp only [Function.comp_apply, coe_nonnegGradeProj, Subring.coe_mul]
  symm
  simpa only [add_neg_cancel_left] using
    gradeProj_add_mul_of_mem_gradeBy δ (gradeProj_mem_gradeBy δ i (a : Λ)) (-i + k) (b : Λ)

end Convolution

section Proper

variable {G : Type*} [AddGroup G] {E : G →+ ℝ} [Nontrivial R] [AddMonoid ι]
  [DecidableEq ι] (δ : G →+ ι)

/-- For group exponents over a nontrivial ground ring the dense graded subalgebra
is the whole ring exactly for zero period or finite degree image. -/
theorem coeAlgHom_nonnegGradeBy_surjective_iff :
    Function.Surjective (DirectSum.coeAlgHom (nonnegGradeBy R E δ)) ↔
      E = 0 ∨ (range δ).Finite := by
  rw [← forall_finite_image_support_iff_eq_zero_or_finite_range (R := R)]
  constructor
  · intro h a
    -- Removing the finite negative tail does not affect finiteness of degree support.
    let t : NovikovSeries R G E := ofFinsupp (a.trunc 0)
    have ht : t ∈ ⨆ i, gradeBy R E δ i := ofFinsupp_mem_iSup_gradeBy δ _
    have ha : a - t ∈ nonnegSubring R E :=
      mem_nonnegSubring.mpr (mem_periodFiltration.mp
        (sub_ofFinsupp_trunc_mem_periodFiltration 0 a))
    have hf := (mem_range_coeAlgHom_nonnegGradeBy_iff δ).mp (h ⟨_, ha⟩)
    apply mem_iSup_gradeBy_iff_finite.mp
    exact (sub_add_cancel a t) ▸ add_mem (mem_iSup_gradeBy_iff_finite.mpr hf) ht
  · intro h a
    exact (mem_range_coeAlgHom_nonnegGradeBy_iff δ).mpr (h a)

end Proper

end TauCeti.NovikovSeries
