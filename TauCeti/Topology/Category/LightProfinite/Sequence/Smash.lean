/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.LightProfinite.Sequence
public import Mathlib.Data.Nat.Pairing
import TauCeti.Topology.Compactification.OnePoint.Collapse

/-!
# The smash quotient of two convergent sequences

Collapsing the two edges at infinity of the square of the convergent sequence gives the
one-point compactification of the discrete set of pairs of natural numbers. Pairing the finite
indices identifies this quotient with the convergent sequence itself. This quotient describes
the tensor product of the reduced free modules representing null sequences.
-/

public section

open CategoryTheory Category MonoidalCategory CartesianMonoidalCategory OnePoint

universe u

namespace TauCeti

/-- The collapse of the open discrete set of finite pairs. -/
private noncomputable def smashFun : OnePoint ℕ × OnePoint ℕ → OnePoint ℕ :=
  onePointCollapse (Prod.map ((↑) : ℕ → OnePoint ℕ) ((↑) : ℕ → OnePoint ℕ)) Nat.pairEquiv

/-- Pair the finite indices, and send both edges at infinity to infinity. -/
noncomputable def sequenceSmash : liftedSequence.{u} ⊗ liftedSequence ⟶ liftedSequence :=
  ConcreteCategory.ofHom
    ⟨fun p ↦ liftedSequenceEquiv.symm
      (smashFun (liftedSequenceEquiv p.1, liftedSequenceEquiv p.2)),
      liftedSequenceEquiv.symm.continuous.comp
        ((continuous_onePointCollapse
          (OnePoint.isOpenEmbedding_coe.prodMap OnePoint.isOpenEmbedding_coe)
          (isProperMap_of_isClosedMap_of_inj continuous_of_discreteTopology Nat.pairEquiv.injective
            (fun _ _ ↦ isClosed_discrete _))).comp
          ((liftedSequenceEquiv.continuous.comp continuous_fst).prodMk
            (liftedSequenceEquiv.continuous.comp continuous_snd)))⟩

private lemma sequenceSmash_apply (x y : liftedSequence.{u}) :
    sequenceSmash (LightProfinite.prodMk x y) =
      liftedSequenceEquiv.symm (smashFun (liftedSequenceEquiv x, liftedSequenceEquiv y)) := (rfl)

@[simp]
lemma sequenceSmash_point_point (n m : ℕ) :
    sequenceSmash (LightProfinite.prodMk (sequencePoint.{u} n) (sequencePoint m)) =
      sequencePoint (Nat.pair n m) := by
  rw [sequenceSmash_apply, liftedSequenceEquiv_apply_point, liftedSequenceEquiv_apply_point]
  dsimp only [smashFun]
  exact (congrArg liftedSequenceEquiv.symm
    (onePointCollapse_apply (OnePoint.coe_injective.prodMap OnePoint.coe_injective)
      Nat.pairEquiv (n, m))).trans (liftedSequenceEquiv_symm_apply_coe _)

@[simp]
lemma sequenceSmash_infty_left (y : liftedSequence.{u}) :
    sequenceSmash (LightProfinite.prodMk sequenceInfty y) = sequenceInfty := by
  rw [sequenceSmash_apply, liftedSequenceEquiv_apply_infty]
  dsimp only [smashFun]
  rw [onePointCollapse_of_notMem_range, liftedSequenceEquiv_symm_apply_infty]
  rintro ⟨⟨n, m⟩, h⟩
  exact OnePoint.coe_ne_infty n (congrArg Prod.fst h)

@[simp]
lemma sequenceSmash_infty_right (x : liftedSequence.{u}) :
    sequenceSmash (LightProfinite.prodMk x sequenceInfty) = sequenceInfty := by
  rw [sequenceSmash_apply, liftedSequenceEquiv_apply_infty]
  dsimp only [smashFun]
  rw [onePointCollapse_of_notMem_range, liftedSequenceEquiv_symm_apply_infty]
  rintro ⟨⟨n, m⟩, h⟩
  exact OnePoint.coe_ne_infty m (congrArg Prod.snd h)

/-- The smash quotient is surjective, including at the marked point. -/
lemma sequenceSmash_surjective : Function.Surjective sequenceSmash.{u} := by
  intro x
  induction x using liftedSequence_cases with
  | hinfty => exact ⟨LightProfinite.prodMk sequenceInfty sequenceInfty, sequenceSmash_infty_left _⟩
  | hpoint n =>
    exact ⟨LightProfinite.prodMk (sequencePoint (Nat.unpair n).1)
      (sequencePoint (Nat.unpair n).2), by simp⟩

/-- Exactly the two edges at infinity are collapsed. -/
@[simp]
lemma sequenceSmash_eq_infty_iff (p : (liftedSequence.{u} ⊗ liftedSequence : LightProfinite)) :
    sequenceSmash p = sequenceInfty ↔
      fst liftedSequence liftedSequence p = sequenceInfty ∨
        snd liftedSequence liftedSequence p = sequenceInfty := by
  induction p using LightProfinite.prodMk_induction with | h x y
  simp only [LightProfinite.fst_prodMk, LightProfinite.snd_prodMk]
  induction x using liftedSequence_cases with
  | hinfty =>
    rw [sequenceSmash_infty_left]
    exact iff_of_true rfl (Or.inl rfl)
  | hpoint n =>
    induction y using liftedSequence_cases <;>
      simp only [sequenceSmash_point_point, sequenceSmash_infty_right,
        sequencePoint_ne_sequenceInfty, false_iff] <;>
      simp

/-- Away from the collapsed edges the smash quotient is injective. -/
lemma sequenceSmash_eq_iff (p q : (liftedSequence.{u} ⊗ liftedSequence : LightProfinite)) :
    sequenceSmash p = sequenceSmash q ↔
      p = q ∨ sequenceSmash p = sequenceInfty ∧ sequenceSmash q = sequenceInfty := by
  constructor
  · intro h
    by_cases hp : sequenceSmash p = sequenceInfty
    · exact Or.inr ⟨hp, h.symm.trans hp⟩
    · left
      induction p using LightProfinite.prodMk_induction with | h x y
      induction q using LightProfinite.prodMk_induction with | h z w
      rw [sequenceSmash_apply, sequenceSmash_apply] at h
      have hr := liftedSequenceEquiv.symm.injective h
      dsimp only [smashFun] at hr
      rcases (onePointCollapse_eq_onePointCollapse_iff
        (OnePoint.coe_injective.prodMap OnePoint.coe_injective) Nat.pairEquiv.injective).mp hr
        with he | ⟨hx, _⟩
      · exact congrArg₂ LightProfinite.prodMk
          (liftedSequenceEquiv.injective (congrArg Prod.fst he))
          (liftedSequenceEquiv.injective (congrArg Prod.snd he))
      · apply False.elim (hp ?_)
        rw [sequenceSmash_apply]
        exact (congrArg liftedSequenceEquiv.symm (onePointCollapse_of_notMem_range hx)).trans
          liftedSequenceEquiv_symm_apply_infty
  · rintro (rfl | ⟨hp, hq⟩)
    · rfl
    · exact hp.trans hq.symm

/-- The edge whose first coordinate is infinity. -/
noncomputable def sequenceEdgeLeft : liftedSequence.{u} ⟶ liftedSequence ⊗ liftedSequence :=
  lift (CompHausLike.const _ sequenceInfty) (𝟙 _)

/-- The edge whose second coordinate is infinity. -/
noncomputable def sequenceEdgeRight : liftedSequence.{u} ⟶ liftedSequence ⊗ liftedSequence :=
  lift (𝟙 _) (CompHausLike.const _ sequenceInfty)

@[simp]
lemma sequenceEdgeLeft_apply (x : liftedSequence.{u}) :
    sequenceEdgeLeft x = LightProfinite.prodMk sequenceInfty x := (rfl)

@[simp]
lemma sequenceEdgeRight_apply (x : liftedSequence.{u}) :
    sequenceEdgeRight x = LightProfinite.prodMk x sequenceInfty := (rfl)

@[reassoc (attr := simp)]
lemma sequenceEdgeLeft_comp_sequenceSmash :
    sequenceEdgeLeft.{u} ≫ sequenceSmash = CompHausLike.const _ sequenceInfty := by
  ext x
  exact sequenceSmash_infty_left x

@[reassoc (attr := simp)]
lemma sequenceEdgeRight_comp_sequenceSmash :
    sequenceEdgeRight.{u} ≫ sequenceSmash = CompHausLike.const _ sequenceInfty := by
  ext x
  exact sequenceSmash_infty_right x

@[reassoc (attr := simp)]
lemma sequenceEdgeLeft_fst : sequenceEdgeLeft.{u} ≫ fst _ _ =
    CompHausLike.const _ sequenceInfty := lift_fst _ _

@[reassoc (attr := simp)]
lemma sequenceEdgeLeft_snd : sequenceEdgeLeft.{u} ≫ snd _ _ = 𝟙 _ := lift_snd _ _

@[reassoc (attr := simp)]
lemma sequenceEdgeRight_fst : sequenceEdgeRight.{u} ≫ fst _ _ = 𝟙 _ := lift_fst _ _

@[reassoc (attr := simp)]
lemma sequenceEdgeRight_snd : sequenceEdgeRight.{u} ≫ snd _ _ =
    CompHausLike.const _ sequenceInfty := lift_snd _ _

/-- Factor the left edge through the cartesian left unit isomorphism. -/
lemma sequenceEdgeLeft_eq : sequenceEdgeLeft.{u} =
    (λ_ liftedSequence).inv ≫ inftyPoint ▷ liftedSequence := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [sequenceEdgeLeft_fst, assoc, whiskerRight_fst]
    -- The cartesian tensor unit is the chosen one-point light profinite space.
    erw [leftUnitor_inv_fst_assoc]
    apply ConcreteCategory.hom_ext
    intro t
    exact (inftyPoint_apply _).symm
  · simp only [sequenceEdgeLeft_snd, assoc, whiskerRight_snd]
    exact (leftUnitor_inv_snd _).symm

/-- Factor the right edge through the cartesian right unit isomorphism. -/
lemma sequenceEdgeRight_eq : sequenceEdgeRight.{u} =
    (ρ_ liftedSequence).inv ≫ liftedSequence ◁ inftyPoint := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp only [sequenceEdgeRight_snd, assoc, whiskerLeft_snd, rightUnitor_inv_snd_assoc]
    apply ConcreteCategory.hom_ext
    intro t
    exact (inftyPoint_apply _).symm

/-- The entire first marked edge maps to the marked point. -/
@[reassoc]
lemma inftyPoint_whiskerRight_comp_sequenceSmash :
    inftyPoint.{u} ▷ liftedSequence ≫ sequenceSmash = fst _ _ ≫ inftyPoint := by
  apply ConcreteCategory.hom_ext
  intro p
  induction p using LightProfinite.prodMk_induction with | h t x
  simp only [ConcreteCategory.comp_apply, LightProfinite.whiskerRight_prodMk]
  rw [inftyPoint_apply, sequenceSmash_infty_left]

/-- The entire second marked edge maps to the marked point. -/
@[reassoc]
lemma whiskerLeft_inftyPoint_comp_sequenceSmash :
    liftedSequence ◁ inftyPoint.{u} ≫ sequenceSmash = snd _ _ ≫ inftyPoint := by
  apply ConcreteCategory.hom_ext
  intro p
  induction p using LightProfinite.prodMk_induction with | h x t
  simp only [ConcreteCategory.comp_apply, LightProfinite.whiskerLeft_prodMk]
  rw [inftyPoint_apply, sequenceSmash_infty_right]

end TauCeti
