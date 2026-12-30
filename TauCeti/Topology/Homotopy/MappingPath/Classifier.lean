/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.MappingPath.Lift
import TauCeti.Topology.Homotopy.MappingPath.PathFibration
import TauCeti.Topology.Homotopy.OpenBoxLifting

/-!
# Transport of lifts along classifier homotopies

For a map `f : B → K`, a lift of `c : X → B` through the mapping-path fibre over `k`
chooses paths from `f (c x)` to `k`, continuously in `x`. As the classifier moves along a
homotopy `H`, the starting points of these paths move. Transport prepends the reversed
image tracks to the old paths. This is the action on nullhomotopies used for changes of
classifier in the description of String structures by lifts (C. Redden, *String structures
and canonical 3-forms*, Proposition 2.2).

Transport is functorial on classes of lifts and commutes with the right action by loop
families. In particular the difference of two lifts is unchanged up to homotopy. The
classification is intrinsic: the transported class consists precisely of the possible ends
of homotopies of lifts covering the specified homotopy of classifiers.
-/

public noncomputable section

open ContinuousMap Topology.Homotopy unitInterval

variable {X B K : Type*} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace K]
  {f : C(B, K)} {k : K} {c₀ c₁ c₂ : C(X, B)}

namespace TauCeti.MappingPathFiber.Lift

/-- Transport a lift of `c₀` to a lift of `c₁` by traversing the image of `H` backwards
before following the original nullhomotopy. -/
def transportAlong (l : Lift f k c₀) (H : c₀.Homotopy c₁) : Lift f k c₁ :=
  (liftEquivHomotopy f k c₁).symm
    (((Homotopy.refl f).comp H).symm.trans (liftEquivHomotopy f k c₀ l))

@[simp]
theorem liftEquivHomotopy_transportAlong (l : Lift f k c₀) (H : c₀.Homotopy c₁) :
    liftEquivHomotopy f k c₁ (l.transportAlong H) =
      ((Homotopy.refl f).comp H).symm.trans (liftEquivHomotopy f k c₀ l) :=
  Equiv.apply_symm_apply _ _

@[simp]
theorem path_transportAlong (l : Lift f k c₀) (H : c₀.Homotopy c₁) (x : X) :
    (l.transportAlong H).path x = ((H.evalAt x).map f.continuous).symm.trans (l.path x) := by
  rw [← evalAt_liftEquivHomotopy, liftEquivHomotopy_transportAlong, Homotopy.evalAt_trans,
    Homotopy.evalAt_symm, Homotopy.evalAt_refl_comp, evalAt_liftEquivHomotopy]
  -- The track endpoints (f.comp cᵢ) x and f (cᵢ x) agree by definition.
  rfl

/-- Restricting the transported lift is transport along the restricted homotopy. -/
@[simp]
theorem transportAlong_comp {Y : Type*} [TopologicalSpace Y] (l : Lift f k c₀)
    (H : c₀.Homotopy c₁) (g : C(Y, X)) :
    (l.transportAlong H).comp g = (l.comp g).transportAlong (H.compContinuousMap g) := by
  apply ext
  intro y
  ext t
  simp [Path.trans_apply]

/-- Transport depends only on the class of the lift and the homotopy class of the
image of the classifier homotopy relative to its two ends. -/
theorem Homotopic.transportAlong {l l' : Lift f k c₀} {H H' : c₀.Homotopy c₁}
    (hl : l.Homotopic l')
    (hH : ((Homotopy.refl f).comp H).Homotopic ((Homotopy.refl f).comp H')) :
    (l.transportAlong H).Homotopic (l'.transportAlong H') := by
  rw [homotopic_iff, liftEquivHomotopy_transportAlong, liftEquivHomotopy_transportAlong]
  exact hH.symm₂.hcomp (homotopic_iff.mp hl)

/-- Two classifier homotopies transport a fixed lift to the same class exactly when
their images under `f` are homotopic relative to their ends. -/
theorem transportAlong_homotopic_transportAlong_iff (l : Lift f k c₀) (H G : c₀.Homotopy c₁) :
    (l.transportAlong H).Homotopic (l.transportAlong G) ↔
      ((Homotopy.refl f).comp H).Homotopic ((Homotopy.refl f).comp G) := by
  refine ⟨?_, (Homotopic.refl l).transportAlong⟩
  rw [homotopic_iff, liftEquivHomotopy_transportAlong, liftEquivHomotopy_transportAlong]
  intro h
  let L := liftEquivHomotopy f k c₀ l
  have cancel (A : (f.comp c₀).Homotopy (f.comp c₁)) :=
    Homotopy.Homotopic.trans_trans_symm A.symm L
  have h' := (cancel ((Homotopy.refl f).comp H)).symm.trans <|
    (h.hcomp (.refl L.symm)).trans (cancel ((Homotopy.refl f).comp G))
  simpa only [Homotopy.symm_symm] using h'.symm₂

/-- A stationary classifier preserves the lift up to homotopy over the classifier. -/
theorem homotopic_transportAlong_refl (l : Lift f k c₀) :
    (l.transportAlong (.refl c₀)).Homotopic l := by
  rw [homotopic_iff, liftEquivHomotopy_transportAlong]
  rw [Homotopy.refl_comp_refl, Homotopy.symm_refl]
  exact .refl_trans _

/-- A classifier loop fixes a lift class exactly when its image is homotopic to the
stationary homotopy relative to its ends. In particular this test is independent of the
choice of lift, even for targets without a group structure. -/
theorem transportAlong_homotopic_self_iff (l : Lift f k c₀) (H : c₀.Homotopy c₀) :
    (l.transportAlong H).Homotopic l ↔
      ((Homotopy.refl f).comp H).Homotopic (.refl (f.comp c₀)) := by
  rw [← Homotopy.refl_comp_refl, ← transportAlong_homotopic_transportAlong_iff l]
  exact ⟨fun ha ↦ ha.trans l.homotopic_transportAlong_refl.symm,
    fun ha ↦ ha.trans l.homotopic_transportAlong_refl⟩

/-- Transport along a concatenation agrees up to homotopy with successive transport. -/
theorem homotopic_transportAlong_trans (l : Lift f k c₀) (H : c₀.Homotopy c₁)
    (G : c₁.Homotopy c₂) :
    (l.transportAlong (H.trans G)).Homotopic ((l.transportAlong H).transportAlong G) := by
  simp only [homotopic_iff, liftEquivHomotopy_transportAlong, Homotopy.refl_comp_trans,
    Homotopy.symm_trans]
  exact .trans_assoc _ _ _

/-- Going out and back along a classifier homotopy fixes the class of the lift. -/
theorem homotopic_transportAlong_transportAlong_symm (l : Lift f k c₀) (H : c₀.Homotopy c₁) :
    ((l.transportAlong H).transportAlong H.symm).Homotopic l := by
  refine (l.homotopic_transportAlong_trans H H.symm).symm.trans ?_
  refine ((Homotopic.refl l).transportAlong ?_).trans l.homotopic_transportAlong_refl
  rw [Homotopy.homotopic_def]
  exact (Homotopy.homotopic_def.mp (.trans_symm H)).comp_continuousMap f

/-- Transporting a lift along `H` and then back preserves its class. -/
@[simp]
theorem quotientMk_transportAlong_transportAlong_symm (l : Lift f k c₀) (H : c₀.Homotopy c₁) :
    Quotient.mk (setoid f k c₀) ((l.transportAlong H).transportAlong H.symm) = Quotient.mk _ l :=
  quotientMk_eq_iff.mpr (l.homotopic_transportAlong_transportAlong_symm H)

/-- Transporting a lift back along `H` and then forward preserves its class. -/
@[simp]
theorem quotientMk_transportAlong_symm_transportAlong (l : Lift f k c₁) (H : c₀.Homotopy c₁) :
    Quotient.mk (setoid f k c₁) ((l.transportAlong H.symm).transportAlong H) = Quotient.mk _ l := by
  simpa only [Homotopy.symm_symm] using l.quotientMk_transportAlong_transportAlong_symm H.symm

/-- Transport commutes up to homotopy with appending a family of loops at the fixed end. -/
theorem homotopic_transportAlong_appendLoops (l : Lift f k c₀) (H : c₀.Homotopy c₁)
    (α : C(X, Ω K k)) :
    ((l.transportAlong H).appendLoops α).Homotopic ((l.appendLoops α).transportAlong H) := by
  simp only [homotopic_iff, liftEquivHomotopy_appendLoops, liftEquivHomotopy_transportAlong]
  exact .trans_assoc _ _ _

/-- The difference of two transported lifts represents their original difference class. -/
theorem homotopic_difference_transportAlong (l l' : Lift f k c₀) (H : c₀.Homotopy c₁) :
    ((l.transportAlong H).difference (l'.transportAlong H)).Homotopic (l.difference l') := by
  have h := (l.homotopic_transportAlong_appendLoops H (l.difference l')).trans
    ((l.homotopic_appendLoops_difference l').transportAlong (.refl _))
  exact ((Homotopic.refl _).difference h.symm).trans (homotopic_difference_appendLoops _ _)

end TauCeti.MappingPathFiber.Lift

/-! ### Action on classes -/

namespace ContinuousMap.Homotopy

open TauCeti.MappingPathFiber TauCeti.MappingPathFiber.Lift

/-- The equivalence on classes of lifts induced by a homotopy of classifiers.
Its inverse transports along the reversed homotopy. -/
def mappingPathLiftClassEquiv (H : c₀.Homotopy c₁) (f : C(B, K)) (k : K) :
    Quotient (setoid f k c₀) ≃ Quotient (setoid f k c₁) where
  toFun := Quotient.map (·.transportAlong H) fun _ _ h ↦
    (setoid_apply _ _).mpr ((setoid_apply _ _).mp h |>.transportAlong (.refl _))
  invFun := Quotient.map (·.transportAlong H.symm) fun _ _ h ↦
    (setoid_apply _ _).mpr ((setoid_apply _ _).mp h |>.transportAlong (.refl _))
  left_inv := Quotient.ind fun l ↦ l.quotientMk_transportAlong_transportAlong_symm H
  right_inv := Quotient.ind fun l ↦ l.quotientMk_transportAlong_symm_transportAlong H

@[simp]
theorem mappingPathLiftClassEquiv_mk (H : c₀.Homotopy c₁) (l : Lift f k c₀) :
    H.mappingPathLiftClassEquiv f k (Quotient.mk _ l) = Quotient.mk _ (l.transportAlong H) :=
  (rfl)

/-- Classifier homotopies whose images are homotopic relative to the ends induce
the same equivalence. -/
theorem mappingPathLiftClassEquiv_eq_of_homotopic {H G : c₀.Homotopy c₁}
    (h : ((Homotopy.refl f).comp H).Homotopic ((Homotopy.refl f).comp G)) :
    H.mappingPathLiftClassEquiv f k = G.mappingPathLiftClassEquiv f k := by
  ext q
  induction q using Quotient.ind with | _ l
  rw [mappingPathLiftClassEquiv_mk, mappingPathLiftClassEquiv_mk, quotientMk_eq_iff]
  exact (Lift.Homotopic.refl l).transportAlong h

theorem mappingPathLiftClassEquiv_symm (H : c₀.Homotopy c₁) :
    (H.mappingPathLiftClassEquiv f k).symm = H.symm.mappingPathLiftClassEquiv f k := by
  ext q
  induction q using Quotient.ind with | _ l
  -- The inverse was defined by the same quotient map for the reversed homotopy.
  rfl

@[simp]
theorem mappingPathLiftClassEquiv_symm_mk (H : c₀.Homotopy c₁) (l : Lift f k c₁) :
    (H.mappingPathLiftClassEquiv f k).symm (Quotient.mk _ l) =
      Quotient.mk _ (l.transportAlong H.symm) := by
  rw [mappingPathLiftClassEquiv_symm, mappingPathLiftClassEquiv_mk]

@[simp]
theorem mappingPathLiftClassEquiv_refl :
    (Homotopy.refl c₀).mappingPathLiftClassEquiv f k = Equiv.refl _ := by
  ext q
  induction q using Quotient.ind with | _ l
  exact quotientMk_eq_iff.mpr l.homotopic_transportAlong_refl

/-- Concatenating classifier homotopies composes the transport equivalences in order. -/
theorem mappingPathLiftClassEquiv_trans (H : c₀.Homotopy c₁) (G : c₁.Homotopy c₂) :
    (H.trans G).mappingPathLiftClassEquiv f k =
      (H.mappingPathLiftClassEquiv f k).trans (G.mappingPathLiftClassEquiv f k) := by
  ext q
  induction q using Quotient.ind with | _ l
  exact quotientMk_eq_iff.mpr (l.homotopic_transportAlong_trans H G)

end ContinuousMap.Homotopy

namespace TauCeti.MappingPathFiber.Lift

/-- Under the loop coordinates given by corresponding reference lifts, transport is
the identity. -/
@[simp↓]
theorem classEquiv_mappingPathLiftClassEquiv (l : Lift f k c₀) (H : c₀.Homotopy c₁)
    (q : Quotient (setoid f k c₀)) :
    classEquiv (l.transportAlong H) (H.mappingPathLiftClassEquiv f k q) = classEquiv l q := by
  induction q using Quotient.ind with | _ l'
  simp only [Homotopy.mappingPathLiftClassEquiv_mk, classEquiv_mk]
  exact Quotient.sound (l.homotopic_difference_transportAlong l' H)

/-! ### Homotopies covering the classifier homotopy -/

/-- The transport formula is realized by an actual homotopy of maps to the fibre
projecting to `H`, with no reparametrization of `H`. -/
theorem exists_homotopy_transportAlong (l : Lift f k c₀) (H : c₀.Homotopy c₁) :
    ∃ L : l.val.Homotopy (l.transportAlong H).val, ∀ t x, proj f k (L (t, x)) = H (t, x) := by
  let γ := H.toContinuousMap.comp ContinuousMap.prodSwap
  have hγ (x : X) : γ (x, 0) = proj f k (l.val x) := by simp [γ]
  let L := (projLiftingFunction f k).liftFamily l.val γ hγ
  have hp (t : I) (x : X) : proj f k (L (x, t)) = H (t, x) := by
    rw [LiftingFunction.apply_liftFamily]
    simp [γ]
  refine ⟨{ toContinuousMap := L.comp .prodSwap
            map_zero_left x := by simp [L]
            map_one_left x := ?_ }, hp⟩
  refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun t ↦ ?_))
  · simpa using hp 1 x
  · simp only [ContinuousMap.toFun_eq_coe, ContinuousMap.comp_apply,
      ContinuousMap.prodSwap_apply, LiftingFunction.liftFamily_apply, L]
    refine (DFunLike.congr_fun (projLiftingFunction_lift_one_val_snd f k (l.val x)
      (γ.curry x) (hγ x)) t).trans ?_
    rw [← path_apply (l.transportAlong H), path_transportAlong]
    simp [Path.trans_apply, path_apply, γ]
    split <;> rfl

/-- A lift over `c₁` is in the transported class exactly when it is the end of a
homotopy from the initial lift lying over `H`. -/
theorem transportAlong_homotopic_iff (l : Lift f k c₀) (H : c₀.Homotopy c₁)
    (l' : Lift f k c₁) :
    (l.transportAlong H).Homotopic l' ↔
      ∃ L : l.val.Homotopy l'.val, ∀ t x, proj f k (L (t, x)) = H (t, x) := by
  obtain ⟨L, hL⟩ := l.exists_homotopy_transportAlong H
  rw [homotopic_def]
  exact (isHurewiczFibration_proj f k).homotopicWith_iff_exists_homotopy_lift L hL

/-- Forgetting the classifier, two lifts are homotopic precisely when some homotopy
of their classifiers transports the first class to the second. -/
theorem homotopic_val_iff (l : Lift f k c₀) (l' : Lift f k c₁) :
    l.val.Homotopic l'.val ↔ ∃ H : c₀.Homotopy c₁, (l.transportAlong H).Homotopic l' := by
  constructor
  · rintro ⟨L⟩
    let H := ((Homotopy.refl (proj f k)).comp L).cast l.property l'.property
    exact ⟨H, (l.transportAlong_homotopic_iff H l').mpr ⟨L, fun t x ↦ by simp [H]⟩⟩
  · rintro ⟨H, h⟩
    obtain ⟨L, -⟩ := (l.transportAlong_homotopic_iff H l').mp h
    exact ⟨L⟩

end TauCeti.MappingPathFiber.Lift
