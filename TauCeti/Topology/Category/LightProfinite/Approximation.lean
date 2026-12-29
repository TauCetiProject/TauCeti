/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.LightProfinite.AsLimit
public import TauCeti.Topology.Category.LightProfinite.AsLimit
public import TauCeti.Topology.Category.LightProfinite.Sequence

import Mathlib.Topology.Category.Profinite.CofilteredLimit
import Mathlib.Topology.Separation.Regular

/-!
# Approximating a light profinite set through its finite quotients

A light profinite set `S` is the limit of its finite quotients `S_n = S.component n`, with
projections `S.proj n`. The fibres of these projections through a point form a basis of its
neighbourhoods (`LightProfinite.hasBasis_nhds_proj`).

Choosing a point of `S` over each point of `S_n` (`LightProfinite.projSection`) gives a
locally constant map `S.approx n : S ⟶ S` with finite image that does not change the `m`th
projection for `m ≤ n` (`LightProfinite.proj_approx`). These maps converge to the identity:
together with the identity at the limit point they form a single continuous family
`S.sequenceApprox` over the convergent sequence `ℕ∪{∞}`. This expresses a section of a sheaf over
`S` as a limit of sections that factor through finite sets.
-/

public section

universe u

open CategoryTheory Limits Topology CartesianMonoidalCategory MonoidalCategory TauCeti

namespace LightProfinite

variable (S : LightProfinite.{u})

/-- The finite quotients of a light profinite set are finite. -/
instance (n : ℕ) : Finite (S.component n) :=
  inferInstanceAs (Finite (FintypeCat.toLightProfinite.obj (S.fintypeDiagram.obj ⟨n⟩)))

/-- The fibres of the projections of a light profinite set to its finite quotients through a
point form a basis of the neighbourhoods of that point. -/
theorem hasBasis_nhds_proj (s : S) :
    (𝓝 s).HasBasis (fun _ : ℕ ↦ True) fun n ↦ S.proj n ⁻¹' {S.proj n s} := by
  refine ⟨fun U ↦ ⟨fun hU ↦ ?_, fun ⟨n, _, hn⟩ ↦ Filter.mem_of_superset ?_ hn⟩⟩
  · obtain ⟨U', hU'U, hU', hsU'⟩ := mem_nhds_iff.mp hU
    obtain ⟨V, hV, hsV, hVU'⟩ := exists_isClopen_mem_of_isOpen hU' hsU'
    -- A clopen set is the preimage of a set in one of the finite quotients.
    obtain ⟨⟨n⟩, W, -, hW⟩ := Profinite.exists_isClopen_of_cofiltered
      (lightToProfinite.mapCone S.asLimitCone) (isLimitOfPreserves lightToProfinite S.asLimit) hV
    -- `lightToProfinite` does not change the underlying function of `S.proj n`.
    have key (t : S) : t ∈ V ↔ S.proj n t ∈ W := by rw [hW]; rfl
    refine ⟨n, trivial, fun s' hs' ↦ hU'U (hVU' ((key s').mpr ?_))⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hs'
    rw [hs']
    exact (key s).mp hsV
  · exact ((isOpen_discrete _).preimage (S.proj n).hom.hom.continuous).mem_nhds rfl

/-- A chosen point of `S` over each point of its `n`th finite quotient: a section of the
projection `S.fintypeProj n` (`LightProfinite.fintypeProj_projSection`). -/
noncomputable def projSection (n : ℕ) : S.fintypeDiagram.obj (Opposite.op n) → S :=
  Function.surjInv (S.fintypeProj_surjective n)

/-- The chosen point `S.projSection n t` lies over `t`. -/
@[simp]
lemma fintypeProj_projSection (n : ℕ) (t : S.fintypeDiagram.obj (Opposite.op n)) :
    S.fintypeProj n (S.projSection n t) = t :=
  Function.surjInv_eq (S.fintypeProj_surjective n) t

/-- The `n`th approximation of the identity of a light profinite set: it sends a point to a chosen
point of `S` in the same fibre of the projection to the `n`th finite quotient. -/
noncomputable def approx (n : ℕ) : S ⟶ S :=
  S.proj n ≫ (ConcreteCategory.ofHom
    ⟨S.projSection n, continuous_of_discreteTopology (X := (S.component n).toTop)⟩ :
      S.component n ⟶ S)

private lemma approx_apply (n : ℕ) (s : S) :
    S.approx n s = S.projSection n (S.fintypeProj n s) :=
  congrArg (S.projSection n) (fintypeProj_eq_iff.mpr rfl).symm

/-- The `n`th approximation factors through the projection to the `n`th finite quotient. -/
lemma exists_approx_eq_proj_comp (n : ℕ) : ∃ g : S.component n ⟶ S, S.approx n = S.proj n ≫ g :=
  ⟨_, rfl⟩

/-- The `n`th approximation is constant on the fibres of the `n`th projection. -/
lemma approx_eq_of_proj_eq {n : ℕ} {s s' : S} (h : S.proj n s = S.proj n s') :
    S.approx n s = S.approx n s' := by
  rw [approx_apply, approx_apply, fintypeProj_eq_fintypeProj_iff.mpr h]

/-- The `n`th approximation preserves the `m`th projection for every `m ≤ n`. -/
lemma proj_approx {m n : ℕ} (h : m ≤ n) (s : S) : S.proj m (S.approx n s) = S.proj m s :=
  proj_eq_of_le h (fintypeProj_eq_fintypeProj_iff.mp (by
    rw [approx_apply, fintypeProj_projSection]))

/-- `LightProfinite.proj_approx`, for the projections to the finite types of
`S.fintypeDiagram`. -/
lemma fintypeProj_approx {m n : ℕ} (h : m ≤ n) (s : S) :
    S.fintypeProj m (S.approx n s) = S.fintypeProj m s :=
  fintypeProj_eq_fintypeProj_iff.mpr (S.proj_approx h s)

/-- The function underlying `sequenceApprox`. -/
private noncomputable def sequenceApproxFun (p : (liftedSequence ⊗ S : LightProfinite.{u})) : S :=
  (liftedSequenceEquiv (fst liftedSequence.{u} S p)).elim (snd liftedSequence.{u} S p)
    fun n ↦ S.approx n (snd liftedSequence.{u} S p)

private lemma sequenceApproxFun_prodMk_sequencePoint (n : ℕ) (s : S) :
    S.sequenceApproxFun (prodMk (sequencePoint n) s) = S.approx n s := by
  simp [sequenceApproxFun]

private lemma sequenceApproxFun_prodMk_sequenceInfty (s : S) :
    S.sequenceApproxFun (prodMk sequenceInfty s) = s := by
  simp [sequenceApproxFun]

private lemma continuous_sequenceApproxFun : Continuous S.sequenceApproxFun := by
  have hfst : Continuous (fst liftedSequence.{u} S) := (fst liftedSequence.{u} S).hom.hom.continuous
  have hsnd : Continuous (snd liftedSequence.{u} S) := (snd liftedSequence.{u} S).hom.hom.continuous
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  induction p using prodMk_induction with | h c s
  induction c using liftedSequence_cases with
  | hpoint n =>
    -- Near a finite index `n`, the family is the `n`th approximation.
    have hn : {q : (liftedSequence ⊗ S : LightProfinite.{u}) |
        fst liftedSequence.{u} S q = sequencePoint n} ∈ 𝓝 (prodMk (sequencePoint n) s) :=
      ((isClopen_singleton_sequencePoint n).isOpen.preimage hfst).mem_nhds (by simp)
    refine ((S.approx n).hom.hom.continuous.comp hsnd).continuousAt.congr
      (Filter.eventuallyEq_of_mem hn fun q hq ↦ ?_)
    induction q using prodMk_induction with | h c' s'
    rw [Set.mem_ofPred_eq, fst_prodMk] at hq
    subst hq
    rw [sequenceApproxFun_prodMk_sequencePoint]
    rfl
  | hinfty =>
    -- Near the limit point, a fibre of the `n`th projection is preserved by every later
    -- approximation.
    rw [ContinuousAt, sequenceApproxFun_prodMk_sequenceInfty,
      (S.hasBasis_nhds_proj s).tendsto_right_iff]
    intro n _
    have h₁ : {q : (liftedSequence ⊗ S : LightProfinite.{u}) |
        fst liftedSequence.{u} S q ∉ sequencePoint '' Set.Iio n} ∈
          𝓝 (prodMk sequenceInfty s) :=
      (((Set.finite_Iio n).image _).isClosed.isOpen_compl.preimage hfst).mem_nhds (by simp)
    have h₂ : {q : (liftedSequence ⊗ S : LightProfinite.{u}) |
        S.proj n (snd liftedSequence.{u} S q) = S.proj n s} ∈ 𝓝 (prodMk sequenceInfty s) :=
      (((isOpen_discrete {S.proj n s}).preimage (S.proj n).hom.hom.continuous).preimage
        hsnd).mem_nhds rfl
    filter_upwards [h₁, h₂] with q hq₁ hq₂
    induction q using prodMk_induction with | h c' s'
    rw [Set.mem_ofPred_eq, fst_prodMk] at hq₁
    rw [snd_prodMk] at hq₂
    rw [Set.mem_preimage, Set.mem_singleton_iff]
    induction c' using liftedSequence_cases with
    | hpoint m =>
      rw [sequenceApproxFun_prodMk_sequencePoint,
        S.proj_approx (not_lt.mp fun h ↦ hq₁ ⟨m, h, rfl⟩), hq₂]
    | hinfty => rwa [sequenceApproxFun_prodMk_sequenceInfty]

/-- The approximations of the identity of a light profinite set `S`, as one family over the
convergent sequence: the `n`th approximation at `n`, and the identity at the limit point. -/
noncomputable def sequenceApprox : liftedSequence.{u} ⊗ S ⟶ S :=
  CompHausLike.ofHom _ ⟨S.sequenceApproxFun, S.continuous_sequenceApproxFun⟩

@[simp]
lemma sequenceApprox_prodMk_sequencePoint (n : ℕ) (s : S) :
    S.sequenceApprox (prodMk (sequencePoint n) s) = S.approx n s :=
  S.sequenceApproxFun_prodMk_sequencePoint n s

@[simp]
lemma sequenceApprox_prodMk_sequenceInfty (s : S) :
    S.sequenceApprox (prodMk sequenceInfty s) = s :=
  S.sequenceApproxFun_prodMk_sequenceInfty s

/-- At the first point of the convergent sequence, `S.sequenceApprox` is the `0`th
approximation. -/
@[reassoc (attr := simp)]
lemma sequenceHead_comp_sequenceApprox : sequenceHead S ≫ S.sequenceApprox = S.approx 0 :=
  ConcreteCategory.hom_ext _ _ fun s ↦ by
    rw [ConcreteCategory.comp_apply, sequenceHead_apply, sequenceApprox_prodMk_sequencePoint]

/-- At the limit point of the convergent sequence, `S.sequenceApprox` is the identity. -/
@[reassoc (attr := simp)]
lemma inftyPoint_whiskerRight_comp_sequenceApprox :
    inftyPoint ▷ S ≫ S.sequenceApprox = snd _ _ :=
  ConcreteCategory.hom_ext _ _ fun p ↦ by
    induction p using prodMk_induction with | h c s
    rw [ConcreteCategory.comp_apply, whiskerRight_prodMk, inftyPoint_apply,
      sequenceApprox_prodMk_sequenceInfty, snd_prodMk]

end LightProfinite
