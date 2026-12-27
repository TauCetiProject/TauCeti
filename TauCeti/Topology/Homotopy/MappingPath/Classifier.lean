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

namespace TauCeti.MappingPathFiber.Lift

variable {X B K : Type*} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace K]
  {f : C(B, K)} {k : K} {c₀ c₁ c₂ : C(X, B)}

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

/-! ### Action on classes -/

variable (f k) in
/-- The equivalence on classes of lifts induced by a homotopy of classifiers.
Its inverse transports along the reversed homotopy. -/
def transportAlongEquiv (H : c₀.Homotopy c₁) :
    Quotient (setoid f k c₀) ≃ Quotient (setoid f k c₁) where
  toFun := Quotient.map (·.transportAlong H) fun _ _ h ↦
    (setoid_apply _ _).mpr ((setoid_apply _ _).mp h |>.transportAlong (.refl _))
  invFun := Quotient.map (·.transportAlong H.symm) fun _ _ h ↦
    (setoid_apply _ _).mpr ((setoid_apply _ _).mp h |>.transportAlong (.refl _))
  left_inv := Quotient.ind fun l ↦
    quotientMk_eq_iff.mpr (l.homotopic_transportAlong_transportAlong_symm H)
  right_inv := Quotient.ind fun l ↦ quotientMk_eq_iff.mpr (by
    simpa using l.homotopic_transportAlong_transportAlong_symm H.symm)

@[simp]
theorem transportAlongEquiv_mk (H : c₀.Homotopy c₁) (l : Lift f k c₀) :
    transportAlongEquiv f k H (Quotient.mk _ l) = Quotient.mk _ (l.transportAlong H) :=
  (rfl)

/-- Classifier homotopies whose images are homotopic relative to the ends induce
the same equivalence. -/
theorem transportAlongEquiv_eq_of_homotopic {H G : c₀.Homotopy c₁}
    (h : ((Homotopy.refl f).comp H).Homotopic ((Homotopy.refl f).comp G)) :
    transportAlongEquiv f k H = transportAlongEquiv f k G := by
  ext q
  induction q using Quotient.ind with | _ l
  rw [transportAlongEquiv_mk, transportAlongEquiv_mk, quotientMk_eq_iff]
  exact (Homotopic.refl l).transportAlong h

@[simp]
theorem transportAlongEquiv_symm (H : c₀.Homotopy c₁) :
    (transportAlongEquiv f k H).symm = transportAlongEquiv f k H.symm := by
  ext q
  induction q using Quotient.ind with | _ l
  -- The inverse was defined by the same quotient map for the reversed homotopy.
  rfl

@[simp]
theorem transportAlongEquiv_refl :
    transportAlongEquiv f k (.refl c₀) = Equiv.refl _ := by
  ext q
  induction q using Quotient.ind with | _ l
  exact quotientMk_eq_iff.mpr l.homotopic_transportAlong_refl

/-- Concatenating classifier homotopies composes the transport equivalences in order. -/
theorem transportAlongEquiv_trans (H : c₀.Homotopy c₁) (G : c₁.Homotopy c₂) :
    transportAlongEquiv f k (H.trans G) =
      (transportAlongEquiv f k H).trans (transportAlongEquiv f k G) := by
  ext q
  induction q using Quotient.ind with | _ l
  exact quotientMk_eq_iff.mpr (l.homotopic_transportAlong_trans H G)

/-- Under the loop coordinates given by corresponding reference lifts, transport is
the identity. -/
@[simp]
theorem classEquiv_transportAlongEquiv (l : Lift f k c₀) (H : c₀.Homotopy c₁)
    (q : Quotient (setoid f k c₀)) :
    classEquiv (l.transportAlong H) (transportAlongEquiv f k H q) = classEquiv l q := by
  induction q using Quotient.ind with | _ l'
  simp only [transportAlongEquiv_mk, classEquiv_mk]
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
  constructor
  · intro h
    obtain ⟨V⟩ := homotopic_def.mp h
    -- Following L by the vertical homotopy V adds a pause to H. Lift the removal
    -- of this pause relative to both ends, using the other three sides of the box.
    let M := L.trans V.toHomotopy
    have hM (t : I) (x : X) : proj f k (M (t, x)) = (H.trans (.refl c₁)) (t, x) := by
      simp only [M, Homotopy.trans_apply]
      split
      · exact hL _ _
      · simpa using DFunLike.congr_fun (V.prop _) x
    obtain ⟨A, h₀, h₁⟩ := Homotopy.homotopic_iff_exists.mp (Homotopy.Homotopic.trans_refl H)
    obtain ⟨G, hG, hJ⟩ := (isHurewiczFibration_proj f k).exists_lift_openBox
      (⟨fun p : X × I × I ↦ M (p.2.1, p.1), by fun_prop⟩)
      (⟨fun p ↦ A (p.2.1, p.2.2, p.1), by fun_prop⟩) (by
        rintro x ⟨t, s⟩ (rfl | rfl | rfl) <;> simp [hM, h₀])
    refine ⟨{ toFun p := G (p.2, p.1, 1)
              map_zero_left x := (hJ x (0, 1) (Or.inr (Or.inl rfl))).trans (M.apply_zero x)
              map_one_left x := (hJ x (1, 1) (Or.inr (Or.inr rfl))).trans (M.apply_one x) },
      fun t x ↦ (congr_fun hG (x, t, 1)).trans (h₁ t x)⟩
  · rintro ⟨M, hM⟩
    obtain ⟨V, h₀, h₁, hV⟩ := (isHurewiczFibration_proj f k).exists_homotopy_endpoints
      (H.toContinuousMap.comp .prodSwap) (L.toContinuousMap.comp .prodSwap)
      (M.toContinuousMap.comp .prodSwap) (fun x t ↦ hL t x) (fun x t ↦ hM t x) (by simp)
    exact homotopic_def.mpr ⟨{
      toContinuousMap := V.comp .prodSwap
      map_zero_left x := by simpa using h₀ x
      map_one_left x := by simpa using h₁ x
      prop' s := ContinuousMap.ext fun x ↦ by simpa using hV x s }⟩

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
