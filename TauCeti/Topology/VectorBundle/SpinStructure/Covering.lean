/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Covering.DeckChange
public import TauCeti.Topology.FiberBundle.GroupCocycle
public import TauCeti.Topology.VectorBundle.SpinStructure.Basic

/-!
# Spin structures from equivariant frames on a quotient covering

Let a discrete group Γ act on X on the left with quotient covering p : X → B. An orthonormal
frame of E at each p(x) can vary continuously with x without being constant on fibres. Suppose
it changes under Γ by the vector action of a homomorphism σ : Γ → Spin(n). Then it gives a
Spin structure on E itself. The covering need not be finite or universal.

We use the deck changes of local inverses to present X as a right principal bundle. A point
of right coordinate g is the translate by g⁻¹ of the chosen lift. Extension of structure group
along σ gives the Spin structure. The canonical map from X into this bundle recovers the
original frames, including their dependence on the lift of the base point.
-/

@[expose] public section

open Bundle TauCeti CliffordAlgebra MulOpposite Filter Topology
noncomputable section

namespace IsQuotientCoveringMap

variable {X B : Type*} {Γ : Type} [TopologicalSpace X] [TopologicalSpace B] [Group Γ]
  [MulAction Γ X] {p : X → B} (hp : IsQuotientCoveringMap p Γ)
  [TopologicalSpace Γ] [DiscreteTopology Γ]

/-- The right principal bundle of the covering, in coordinates given by the local inverses. -/
abbrev deckCore : FiberBundleCore X B Γ :=
  fiberBundleCoreOfGroupCocycle (fun x ↦ (hp.isLocalHomeomorph.localInverseAt x).source)
    hp.deckChange (fun _ _ _ _ h ↦ hp.deckChange_mul_deckChange h) Γ
    (fun x ↦ (hp.isLocalHomeomorph.localInverseAt x).open_source)
    (Function.surjInv hp.surjective)
    (hp.isLocalHomeomorph.mem_localInverseAt_surjInv_source hp.surjective)
    (hp.continuousOn_comp_deckChange id)

/-- Stored coordinate in the preferred chart. -/
def deckCoord {b : B} (u : hp.deckCore.Fiber b) : Γ := u

/-- A right coordinate represents the inverse translate of the chosen lift. -/
def deckPoint (z : TotalSpace Γ hp.deckCore.Fiber) : X :=
  (hp.deckCoord z.snd)⁻¹ • Function.surjInv hp.surjective z.proj

/-- The point upstairs lies above the base of its coordinate. -/
theorem proj_deckPoint (z : TotalSpace Γ hp.deckCore.Fiber) : p (hp.deckPoint z) = z.proj := by
  rw [deckPoint, hp.map_smul, Function.surjInv_eq hp.surjective]

/-- Right translation corresponds to the inverse deck action on the cover. -/
theorem deckPoint_smul (b : B) (g : Γ) (u : hp.deckCore.Fiber b) :
    hp.deckPoint ⟨b, op g • u⟩ = g⁻¹ • hp.deckPoint ⟨b, u⟩ := by
  change ((hp.deckCoord u) * g)⁻¹ • Function.surjInv hp.surjective b =
    g⁻¹ • ((hp.deckCoord u)⁻¹ • Function.surjInv hp.surjective b)
  rw [mul_inv_rev, mul_smul]

/-- In a chart the coordinate is locally constant and the chosen local inverse is continuous. -/
theorem continuous_deckPoint : Continuous hp.deckPoint := by
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  let e := Function.surjInv hp.surjective z.proj
  let t := hp.deckCore.localTriv e
  have ht : t.baseSet = (hp.isLocalHomeomorph.localInverseAt e).source :=
    fiberBundleCoreOfGroupCocycle_localTriv_baseSet ..
  have he : z ∈ t.source :=
    t.mem_source.mpr (ht.symm ▸
      hp.isLocalHomeomorph.mem_localInverseAt_surjInv_source hp.surjective z.proj)
  have hc := t.continuousAt he
  have hs := (hp.isLocalHomeomorph.localInverseAt e).continuousAt
    (show z.proj ∈ _ from ht ▸ t.mem_source.mp he)
  have hd := (hp.toContinuousConstSMul.continuous_const_smul (t z).2⁻¹).continuousAt.comp
    (hs.comp (hp.deckCore.continuous_proj.continuousAt (x := z)))
  have ht' : ∀ᶠ y in 𝓝 z, (t y).2 = (t z).2 :=
    hc.snd (isOpen_discrete {(t z).2} |>.mem_nhds (Set.mem_singleton _))
  refine hd.congr ?_
  filter_upwards [t.open_source.mem_nhds he, ht'] with y hy hy'
  have hm := hp.deckChange_smul_localInverseAt
    (e := Function.surjInv hp.surjective y.proj) (e' := e) (x := y.proj)
    ⟨hp.isLocalHomeomorph.mem_localInverseAt_surjInv_source hp.surjective y.proj,
      ht ▸ t.mem_source.mp hy⟩
  rw [hp.isLocalHomeomorph.localInverseAt_surjInv_apply_self hp.surjective] at hm
  have hyc : (t y).2 = hp.deckChange (Function.surjInv hp.surjective y.proj) e y.proj *
      hp.deckCoord y.snd :=
    congrArg Prod.snd (fiberBundleCoreOfGroupCocycle_localTriv_apply _ _ _ _ _ _ _ _ e
      y.proj (hp.deckCoord y.snd))
  change (t z).2⁻¹ • hp.isLocalHomeomorph.localInverseAt e y.proj = _
  rw [← hy', hyc]
  rw [mul_inv_rev, mul_smul, ← hm, inv_smul_smul]
  rfl

/-- The coordinate of a point in the chart chosen over its image. -/
def deckUnit (x : X) : hp.deckCore.Fiber (p x) :=
  hp.deckChange x (Function.surjInv hp.surjective (p x)) (p x)

/-- Going back to the cover recovers the original point. -/
@[simp]
theorem deckPoint_deckUnit (x : X) : hp.deckPoint ⟨p x, hp.deckUnit x⟩ = x :=
  inv_smul_eq_iff.mpr (hp.deckChange_surjInv_right_smul_self x).symm

/-- In any chart the coordinate is given by the transition from the point to that chart. -/
theorem localTriv_deckUnit (x e : X) (h : p x ∈ (hp.isLocalHomeomorph.localInverseAt e).source) :
    hp.deckCore.localTriv e ⟨p x, hp.deckUnit x⟩ = (p x, hp.deckChange x e (p x)) := by
  unfold deckUnit deckCore
  rw [fiberBundleCoreOfGroupCocycle_localTriv_apply, smul_eq_mul,
    hp.deckChange_mul_deckChange ⟨⟨hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source,
      hp.isLocalHomeomorph.mem_localInverseAt_surjInv_source hp.surjective (p x)⟩, h⟩]

/-- Passing from points of the cover to coordinates in the principal bundle is continuous. -/
theorem continuous_deckUnit :
    Continuous (fun x ↦ TotalSpace.mk' Γ (p x) (hp.deckUnit x)) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  let t := hp.deckCore.localTriv x
  have hx := hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := x)
  refine (t.tendsto_nhds_iff (t.mem_source.mpr ?_)).mpr ⟨hp.continuous.continuousAt, ?_⟩
  · have ht : t.baseSet = (hp.isLocalHomeomorph.localInverseAt x).source :=
      fiberBundleCoreOfGroupCocycle_localTriv_baseSet ..
    rw [ht]
    exact hx
  refine (continuousAt_const (y := hp.deckChange x x (p x))).congr ?_
  filter_upwards [hp.eventually_deckChange_apply_eq hx,
    hp.continuous.continuousAt.preimage_mem_nhds
      ((hp.isLocalHomeomorph.localInverseAt x).open_source.mem_nhds hx)]
    with y hy hm
  change _ = (hp.deckCore.localTriv x ⟨p y, hp.deckUnit y⟩).2
  rw [hp.localTriv_deckUnit y x hm, hp.deckChange_symm x y, hy]
  simp

/-- The left action on the cover induces inverse right translation in the principal bundle. -/
theorem deckUnit_smul (g : Γ) (x : X) :
    TotalSpace.mk' Γ (p (g • x)) (hp.deckUnit (g • x)) =
      TotalSpace.mk' Γ (p x) (op g⁻¹ • hp.deckUnit x) := by
  let e := Function.surjInv hp.surjective (p x)
  have he := hp.isLocalHomeomorph.mem_localInverseAt_surjInv_source hp.surjective (p x)
  let mk : B → Γ → TotalSpace Γ hp.deckCore.Fiber := fun b a ↦ ⟨b, a⟩
  change mk (p (g • x))
      (hp.deckChange (g • x) (Function.surjInv hp.surjective (p (g • x))) (p (g • x))) =
    mk (p x) (hp.deckChange x e (p x) * g⁻¹)
  rw [hp.map_smul]
  rw [hp.deckChange_symm e (g • x), hp.deckChange_smul_right he, mul_inv_rev,
    ← hp.deckChange_symm e x]

variable {F : Type*} {E : B → Type} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)] {n : ℕ}
  (f : ∀ x, EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] E (p x))
  (hf : ∀ v, Continuous fun x ↦ TotalSpace.mk' F (p x) (f x v))

/-- The cover itself is a reduction of the frame bundle via the deck representation. -/
def deckFrameLift (ρ : Γ →* (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (he : ∀ g x v, TotalSpace.mk' F (p (g • x)) (f (g • x) (WithLp.toLp 2 (ρ g v))) =
      TotalSpace.mk' F (p x) (f x (WithLp.toLp 2 v))) :
    OrthonormalFrameLift F E n Γ ρ where
  P := hp.deckCore.Fiber
  toFrame z := ⟨p (hp.deckPoint z), f (hp.deckPoint z)⟩
  continuous_toFrame := OrthonormalFrameBundle.continuous_iff.mpr fun v ↦
    (hf v).comp hp.continuous_deckPoint
  proj_toFrame := hp.proj_deckPoint
  toFrame_smul b u g v := by
    have h := he g (g⁻¹ • hp.deckPoint ⟨b, u⟩) v
    rw [smul_inv_smul] at h
    change TotalSpace.mk' F _ (f (hp.deckPoint ⟨b, op g • u⟩) _) = _
    rw [hp.deckPoint_smul]
    exact h.symm

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F E] [VectorBundle ℝ F E]

variable (σ : Γ →* realCliffordSpinGroupZero n)
    (he : ∀ g x v, TotalSpace.mk' F (p (g • x))
        (f (g • x) (WithLp.toLp 2 (spinVectorAction (realCliffordForm n 0) (σ g) v))) =
      TotalSpace.mk' F (p x) (f x (WithLp.toLp 2 v)))

/-- Descent of an equivariant frame through a lift of the deck representation to Spin. -/
def spinStructure : SpinStructure F E n := by
  letI : TopologicalSpace Γ := ⊥
  letI : DiscreteTopology Γ := ⟨rfl⟩
  let ρ := (QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)).subtype.comp
    (spinToSpecialOrthogonal (realCliffordForm n 0))
  exact (hp.deckFrameLift f hf (ρ.comp σ) (by simpa [ρ] using he)).extend (ρ' := ρ) σ
    continuous_of_discreteTopology rfl
    (fun g ↦ norm_toLp_specialOrthogonalGroup_realCliffordForm_apply n
      (spinToSpecialOrthogonal _ g))
    (fun v ↦ (continuous_specialOrthogonalGroup_realCliffordForm_apply n v).comp
      (continuous_spinToSpecialOrthogonal_pi (realCliffordForm n 0)))

omit [TopologicalSpace Γ] [DiscreteTopology Γ] in
/-- The descended Spin bundle receives a continuous equivariant map from the cover whose
frames are precisely the prescribed frames. This also fixes the inverse in the deck law. -/
theorem exists_spinStructure_lift :
    ∃ u : ∀ x, (hp.spinStructure f hf σ he).P (p x),
      Continuous (fun x ↦ TotalSpace.mk' (realCliffordSpinGroupZero n) (p x) (u x)) ∧
      (∀ g x, TotalSpace.mk' (realCliffordSpinGroupZero n) (p (g • x)) (u (g • x)) =
        TotalSpace.mk' (realCliffordSpinGroupZero n) (p x) (op (σ g)⁻¹ • u x)) ∧
      ∀ x, (hp.spinStructure f hf σ he).toFrame ⟨p x, u x⟩ = ⟨p x, f x⟩ := by
  let : TopologicalSpace Γ := ⊥
  let : DiscreteTopology Γ := ⟨rfl⟩
  have hc : Continuous σ := continuous_of_discreteTopology
  refine ⟨fun x ↦ PrincipalBundle.Extend.inl σ hc (hp.deckUnit x), ?_, ?_, ?_⟩
  · exact (PrincipalBundle.Extend.continuous_inl hp.deckCore.Fiber σ hc).comp
      hp.continuous_deckUnit
  · intro g x
    have h := congrArg (fun z : TotalSpace Γ hp.deckCore.Fiber ↦
      TotalSpace.mk' (realCliffordSpinGroupZero n) z.proj
        (PrincipalBundle.Extend.inl σ hc z.snd)) (hp.deckUnit_smul g x)
    simp only [TotalSpace.mk', PrincipalBundle.Extend.inl_smul, map_inv] at h
    exact h
  · intro x
    dsimp only [spinStructure]
    erw [OrthonormalFrameLift.toFrame_extend_inl]
    change OrthonormalFrameBundle.mk (p (hp.deckPoint ⟨p x, hp.deckUnit x⟩))
      (f (hp.deckPoint ⟨p x, hp.deckUnit x⟩)) = _
    rw [hp.deckPoint_deckUnit]

end IsQuotientCoveringMap

end
