/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.GradedObject
public import Mathlib.LinearAlgebra.TensorProduct.Submodule
public import TauCeti.RingTheory.NovikovSeries.HomogeneousComponents
public import TauCeti.RingTheory.NovikovSeries.TopologicalRing

/-!
# The graded subalgebra of the nonnegative Novikov ring

The period controls convergence and the degree determines the homogeneous piece. The
homogeneous pieces of the nonnegative Novikov ring are the submodules supported in the
corresponding degree fibres.
Their algebraic direct sum embeds as a dense subalgebra. Its image consists of series supported
in finitely many degrees, even though each homogeneous summand can itself have infinite support.
The period completion recovers all nonnegative series.

The construction restricts `NovikovSeries.gradeBy` and `NovikovSeries.gradeProj` to the
nonnegative ring and uses Mathlib's `DirectSum.coeAlgHom` for the inclusion.
-/

public section

noncomputable section

open CategoryTheory Filter Function Set Topology
open scoped DirectSum TensorProduct

namespace TauCeti.NovikovSeries

variable {R H ι : Type*} [CommRing R] [AddMonoid H] {N : H →+ ℝ}

/-- The degree-`i` submodule of the nonnegative Novikov ring for the exponent degree `f`. -/
def nonnegGradeBy (R : Type*) [CommRing R] (N : H →+ ℝ) (f : H → ι) (i : ι) :
    Submodule R (nonnegSubring R N) where
  carrier := {a | (a : NovikovSeries R H N) ∈ gradeBy R N f i}
  zero_mem' := (gradeBy R N f i).zero_mem
  add_mem' := (gradeBy R N f i).add_mem
  smul_mem' r a ha := by
    simpa only [Set.mem_ofPred_eq, coe_smul_nonnegSubring] using
      (gradeBy R N f i).smul_mem (x := (a : NovikovSeries R H N)) r ha

/-- Homogeneity in the nonnegative ring is inherited from the full Novikov ring. -/
@[simp]
theorem mem_nonnegGradeBy {f : H → ι} {i : ι} {a : nonnegSubring R N} :
    a ∈ nonnegGradeBy R N f i ↔ (a : NovikovSeries R H N) ∈ gradeBy R N f i :=
  Iff.rfl

/-- A nonnegative series is homogeneous exactly when its support lies in its degree fibre. -/
theorem mem_nonnegGradeBy_iff {f : H → ι} {i : ι} {a : nonnegSubring R N} :
    a ∈ nonnegGradeBy R N f i ↔ (a : NovikovSeries R H N).support ⊆ f ⁻¹' {i} :=
  mem_nonnegGradeBy.trans mem_gradeBy_iff

/-- The homogeneous submodules of the nonnegative Novikov ring are closed. -/
theorem isClosed_nonnegGradeBy (f : H → ι) (i : ι) :
    IsClosed (nonnegGradeBy R N f i : Set (nonnegSubring R N)) := by
  convert (isClosed_gradeBy (R := R) (N := N) f i).preimage
    (continuous_subtypeVal (p := (· ∈ nonnegSubring R N))) using 1
  rfl

/-- The nonnegative homogeneous pieces, regarded as a graded object of modules. -/
abbrev nonnegGradedObject (R : Type*) [CommRing R] (N : H →+ ℝ) (f : H → ι) :
    GradedObject ι (ModuleCat R) :=
  fun i => ModuleCat.of R (nonnegGradeBy R N f i)

section Projection

variable [DecidableEq ι]

variable (R N) in
/-- The homogeneous component of a nonnegative series, with values in its degree submodule. -/
def nonnegGradeProj (f : H → ι) (i : ι) :
    nonnegSubring R N →ₗ[R] nonnegGradeBy R N f i where
  toFun a := by
    have ha : (a : NovikovSeries R H N) ∈ periodFiltration R N 0 :=
      mem_periodFiltration.2 (mem_nonnegSubring.1 a.property)
    exact ⟨⟨gradeProj R N f i a,
      mem_nonnegSubring.2 (mem_periodFiltration.1 (gradeProj_mem_periodFiltration f i ha))⟩,
      mem_nonnegGradeBy.2 (gradeProj_mem_gradeBy f i (a : NovikovSeries R H N))⟩
  map_add' a b := Subtype.ext (Subtype.ext ((gradeProj R N f i).map_add a b))
  map_smul' r a := Subtype.ext (Subtype.ext ((gradeProj R N f i).map_smul r a))

/-- The homogeneous projection of a nonnegative series agrees with the ambient projection. -/
@[simp]
theorem coe_nonnegGradeProj (f : H → ι) (i : ι) (a : nonnegSubring R N) :
    ((nonnegGradeProj R N f i a : nonnegSubring R N) : NovikovSeries R H N) =
      gradeProj R N f i a :=
  (rfl)

/-- A nonnegative series is the convergent sum of its homogeneous components. -/
theorem hasSum_nonnegGradeProj (f : H → ι) (a : nonnegSubring R N) :
    HasSum (fun i => (nonnegGradeProj R N f i a : nonnegSubring R N)) a := by
  rw [HasSum, IsInducing.subtypeVal.tendsto_nhds_iff]
  simpa only [HasSum, Function.comp_def, AddSubmonoidClass.coe_finsetSum, coe_nonnegGradeProj] using
    (hasSum_gradeProj f (a : NovikovSeries R H N))

end Projection

/-- Homogeneous nonnegative series of distinct degrees span independent submodules. -/
theorem iSupIndep_nonnegGradeBy (f : H → ι) : iSupIndep (nonnegGradeBy R N f) := by
  intro i
  rw [Submodule.disjoint_def]
  intro a ha hb
  apply Subtype.ext
  refine Submodule.disjoint_def.1 (iSupIndep_gradeBy (R := R) (N := N) f i) _
    (mem_nonnegGradeBy.1 ha) ?_
  let incl : nonnegSubring R N →ₗ[R] NovikovSeries R H N :=
    ({ (nonnegSubring R N).subtype with commutes' := fun _ => rfl } :
      nonnegSubring R N →ₐ[R] NovikovSeries R H N).toLinearMap
  have hle : ⨆ (j) (_ : j ≠ i), nonnegGradeBy R N f j ≤
      (⨆ (j) (_ : j ≠ i), gradeBy R N f j).comap incl :=
    iSup₂_le fun j hj _ hb' => Submodule.mem_comap.2 (Submodule.mem_iSup_of_mem j
      (Submodule.mem_iSup_of_mem hj (mem_nonnegGradeBy.1 hb')))
  exact Submodule.mem_comap.1 (hle hb)

section Algebra

variable [AddMonoid ι]

/-- The unit has degree zero, and convolution adds degrees in the nonnegative Novikov ring. -/
instance nonnegGradeBy.gradedMonoid (f : H →+ ι) :
    SetLike.GradedMonoid (nonnegGradeBy R N f) where
  one_mem := mem_nonnegGradeBy.2 (SetLike.one_mem_graded (gradeBy R N f))
  mul_mem _ _ _ _ ha hb :=
    mem_nonnegGradeBy.2 (SetLike.mul_mem_graded (mem_nonnegGradeBy.1 ha) (mem_nonnegGradeBy.1 hb))

/-- Convolution, restricted to the tensor product of two homogeneous pieces. -/
def nonnegGradeByMul (f : H →+ ι) (i j : ι) :
    nonnegGradeBy R N f i ⊗[R] nonnegGradeBy R N f j →ₗ[R] nonnegGradeBy R N f (i + j) :=
  (Submodule.inclusion (Submodule.mul_le.mpr fun _ ha _ hb => SetLike.mul_mem_graded ha hb)).comp
    (Submodule.mulMap' (nonnegGradeBy R N f i) (nonnegGradeBy R N f j))

/-- On a pure tensor the homogeneous convolution map is multiplication of series. -/
@[simp]
theorem coe_nonnegGradeByMul_tmul (f : H →+ ι) {i j : ι}
    (a : nonnegGradeBy R N f i) (b : nonnegGradeBy R N f j) :
    (nonnegGradeByMul f i j (a ⊗ₜ[R] b) : nonnegSubring R N) =
      (a : nonnegSubring R N) * (b : nonnegSubring R N) := by
  simp [nonnegGradeByMul]

variable [DecidableEq ι]

/-- The direct sum of homogeneous pieces embeds in the nonnegative Novikov ring. -/
theorem injective_coeAlgHom_nonnegGradeBy (f : H →+ ι) :
    Injective (DirectSum.coeAlgHom (nonnegGradeBy R N f)) :=
  (iSupIndep_nonnegGradeBy f).dfinsupp_lsum_injective

/-- The image of the direct sum consists of the series whose support meets finitely many
degrees. -/
theorem mem_range_coeAlgHom_nonnegGradeBy_iff (f : H →+ ι) (a : nonnegSubring R N) :
    a ∈ (DirectSum.coeAlgHom (nonnegGradeBy R N f)).range ↔
      (f '' (a : NovikovSeries R H N).support).Finite := by
  rw [← Subalgebra.mem_toSubmodule, ← Submodule.iSup_eq_toSubmodule_range]
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · apply mem_iSup_gradeBy_iff_finite.1
    exact Submodule.iSup_induction
      (motive := fun b : nonnegSubring R N =>
        (b : NovikovSeries R H N) ∈ ⨆ i, gradeBy R N f i)
      _ ha (fun i _ hb => Submodule.mem_iSup_of_mem i (mem_nonnegGradeBy.1 hb))
      (zero_mem _) (fun _ _ hx hy => add_mem hx hy)
  · have hsum : ∑ i ∈ ha.toFinset, (nonnegGradeProj R N f i a : nonnegSubring R N) = a := by
      apply Subtype.ext
      simpa only [AddSubmonoidClass.coe_finsetSum, coe_nonnegGradeProj] using
        (sum_gradeProj_eq_self (f := f) (s := ha.toFinset) (a := (a : NovikovSeries R H N))
          (by simp))
    rw [← hsum]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.mem_iSup_of_mem i (nonnegGradeProj R N f i a).property

/-- The direct sum of homogeneous pieces has dense image in the period topology. -/
theorem denseRange_coeAlgHom_nonnegGradeBy (f : H →+ ι) :
    DenseRange (DirectSum.coeAlgHom (nonnegGradeBy R N f)) := fun a => by
  have h := hasSum_nonnegGradeProj f a
  rw [HasSum, SummationFilter.unconditional_filter] at h
  refine mem_closure_of_tendsto h (Eventually.of_forall fun s => ?_)
  refine ⟨∑ i ∈ s, DirectSum.of (fun i => nonnegGradeBy R N f i) i
    (nonnegGradeProj R N f i a), ?_⟩
  simp

/-- Every nonnegative series agrees below any period cutoff with an element of the algebraic
direct sum. The approximant can be taken to have finite exponent support. -/
theorem exists_sub_mem_periodIdeal_coeAlgHom_nonnegGradeBy (f : H →+ ι)
    (a : nonnegSubring R N) (C : ℝ) :
    ∃ b : ⨁ i, nonnegGradeBy R N f i,
      a - DirectSum.coeAlgHom (nonnegGradeBy R N f) b ∈ periodIdeal R N C ∧
        ((DirectSum.coeAlgHom (nonnegGradeBy R N f) b : nonnegSubring R N) :
          NovikovSeries R H N).support.Finite := by
  let t : NovikovSeries R H N := ofFinsupp (trunc C (a : NovikovSeries R H N))
  have ht : t ∈ nonnegSubring R N := mem_nonnegSubring.2 fun h hh => by
    simp [t, mem_nonnegSubring.1 a.property h hh]
  have hfin : t.support.Finite := by simp [t]
  have hm : ⟨t, ht⟩ ∈ (DirectSum.coeAlgHom (nonnegGradeBy R N f)).range :=
    (mem_range_coeAlgHom_nonnegGradeBy_iff f _).2 (hfin.image f)
  obtain ⟨b, hb⟩ := (AlgHom.mem_range _).1 hm
  refine ⟨b, ?_, ?_⟩
  · rw [hb, mem_periodIdeal]
    exact sub_ofFinsupp_trunc_mem_periodFiltration C (a : NovikovSeries R H N)
  · rw [hb]
    exact hfin

/-- The period uniformity on the direct sum of homogeneous nonnegative series, induced by their
inclusion into the nonnegative Novikov ring. -/
@[instance_reducible]
def nonnegGradedUniformSpace (f : H →+ ι) : UniformSpace (⨁ i, nonnegGradeBy R N f i) :=
  UniformSpace.comap (DirectSum.coeAlgHom (nonnegGradeBy R N f)) inferInstance

/-- The direct sum carries the uniformity induced by the inclusion into the nonnegative ring. -/
theorem isUniformInducing_coeAlgHom_nonnegGradeBy (f : H →+ ι) :
    @IsUniformInducing _ _ (nonnegGradedUniformSpace (R := R) (N := N) f) _
      (DirectSum.coeAlgHom (nonnegGradeBy R N f)) :=
  @IsUniformInducing.mk _ _ (nonnegGradedUniformSpace f) _ _ (by rfl)

/-- The nonnegative Novikov ring is the completion of the direct sum of its homogeneous pieces
for the period uniformity. -/
-- Expose the package so its space and uniformity reduce to those of the nonnegative ring.
@[expose]
def nonnegGradedCompletionPkg (f : H →+ ι) :
    @AbstractCompletion (⨁ i, nonnegGradeBy R N f i) (nonnegGradedUniformSpace f) :=
  @AbstractCompletion.mk _ (nonnegGradedUniformSpace f) (nonnegSubring R N)
    (DirectSum.coeAlgHom (nonnegGradeBy R N f)) inferInstance inferInstance inferInstance
    (isUniformInducing_coeAlgHom_nonnegGradeBy f)
    (denseRange_coeAlgHom_nonnegGradeBy f)

/-- The map into the period completion is the direct-sum inclusion. -/
@[simp]
theorem nonnegGradedCompletionPkg_coe (f : H →+ ι) :
    @AbstractCompletion.coe _ (nonnegGradedUniformSpace (R := R) (N := N) f)
      (nonnegGradedCompletionPkg f) = ⇑(DirectSum.coeAlgHom (nonnegGradeBy R N f)) :=
  (rfl)

end Algebra

section AddGroup

variable {G : Type*} [AddGroup G] {E : G →+ ℝ} [AddMonoid ι] [DecidableEq ι]

/-- Over a nontrivial coefficient ring, every nonnegative series is a finite sum of homogeneous
series exactly when the period is zero or the exponent degree has finite range. -/
theorem surjective_coeAlgHom_nonnegGradeBy_iff [Nontrivial R] (f : G →+ ι) :
    Surjective (DirectSum.coeAlgHom (nonnegGradeBy R E f)) ↔
      E = 0 ∨ (range f).Finite := by
  rw [show Surjective (DirectSum.coeAlgHom (nonnegGradeBy R E f)) ↔
      ∀ a : nonnegSubring R E, (f '' (a : NovikovSeries R G E).support).Finite from
    forall_congr' fun a =>
      (AlgHom.mem_range _).symm.trans (mem_range_coeAlgHom_nonnegGradeBy_iff f a)]
  refine ⟨fun h => ?_, fun h a => ?_⟩
  · refine (forall_finite_image_support_iff_eq_zero_or_finite_range (R := R) f).1 fun a => ?_
    -- Removing the negative-period terms discards only finitely many degrees.
    let t : NovikovSeries R G E := ofFinsupp (trunc 0 a)
    have hb : a - t ∈ nonnegSubring R E := by
      rw [← SetLike.mem_coe, ← Subring.coe_toAddSubgroup, toAddSubgroup_nonnegSubring]
      exact sub_ofFinsupp_trunc_mem_periodFiltration 0 a
    have ht : t.support.Finite := by simp [t]
    have hsub : a.support ⊆ (a - t).support ∪ t.support := by
      simpa only [sub_add_cancel] using support_add_subset (a - t) t
    exact ((h ⟨a - t, hb⟩).union (ht.image f)).subset
      ((image_mono hsub).trans (image_union ..).le)
  · exact (forall_finite_image_support_iff_eq_zero_or_finite_range (R := R) f).2 h
      (a : NovikovSeries R G E)

end AddGroup

end TauCeti.NovikovSeries
