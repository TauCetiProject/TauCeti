/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Associated.Basic

/-!
# Sections of associated bundles

A section of `P ×_G F` is equivalent to a function on the principal total space satisfying
`u(p • g) = g⁻¹ • u(p)`. The correspondence is characterized by `s(b) = [p,u(p)]` for
**every** frame `p` over `b`, so it does not depend on a choice of local section.
It restricts to continuous sections and continuous equivariant functions. This dictionary is
used to describe associated tensor fields and, subsequently, their covariant derivatives.

The fibre may be any space with a continuous group action; vector-space, finite-rank and
nonempty-base assumptions are unnecessary.

A vector `v` of `F` fixed by `G` defines the section `b ↦ [p, v]`, which does not depend on the
frame `p` (`TauCeti.AssociatedBundle.fixedPointSection`): its representing function is the constant
function `v`. It is continuous, and in every preferred trivialization its coordinate is `v`
(`TauCeti.AssociatedBundle.trivializationAt_fixedPointSection_snd`). On an associated vector
bundle these sections are parallel for every induced connection
(`TauCeti.AssociatedBundle.covariantDerivative_fixedPointSection`).

A continuous global section `s` of the principal bundle trivializes every associated bundle:
`(b, v) ↦ [s b, v]` is a homeomorphism `B × F ≃ₜ P ×_G F`
(`TauCeti.AssociatedBundle.prodHomeomorphOfSection`).

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*,
  Springer, 1993, §10.12 (sections of associated bundles).
-/

public section

open Bundle MulOpposite Set Topology

namespace TauCeti.AssociatedBundle

variable {G B F : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]

/-- The function of frames representing a section, characterized by
`mk G p (sectionFunction s ⟨b,p⟩) = s b`. -/
noncomputable def sectionFunction (s : ∀ b, AssociatedBundle G P F b) (p : TotalSpace G P) : F :=
  (Equiv.ofBijective (mk G p.snd) (mk_bijective p.snd)).symm (s p.proj)

/-- Reconstruct a section in any frame, not just a preferred local frame. -/
@[simp]
theorem mk_sectionFunction (s : ∀ b, AssociatedBundle G P F b) {b : B} (p : P b) :
    mk G p (sectionFunction s ⟨b, p⟩) = s b :=
  (Equiv.ofBijective (mk G p) (mk_bijective p)).apply_symm_apply _

/-- A value represents a section in a frame exactly when it reconstructs that section. -/
theorem sectionFunction_eq_iff (s : ∀ b, AssociatedBundle G P F b) {b : B} (p : P b)
    (v : F) : sectionFunction s ⟨b, p⟩ = v ↔ mk G p v = s b := by
  rw [← (mk_bijective (G := G) (F := F) p).1.eq_iff, mk_sectionFunction, eq_comm]

/-- A section constructed in a family of frames has the prescribed representing values. -/
@[simp]
theorem sectionFunction_mk (p : ∀ b, P b) (v : B → F) (b : B) :
    sectionFunction (fun b ↦ mk G (p b) (v b)) ⟨b, p b⟩ = v b :=
  (sectionFunction_eq_iff _ _ _).2 rfl

/-- Changing frame acts by the inverse group element on the representing function. -/
@[simp]
theorem sectionFunction_smul (s : ∀ b, AssociatedBundle G P F b) {b : B} (p : P b) (g : G) :
    sectionFunction s ⟨b, op g • p⟩ = g⁻¹ • sectionFunction s ⟨b, p⟩ := by
  apply (mk_bijective (G := G) (F := F) (op g • p)).1
  simp only [mk_sectionFunction, mk_smul, smul_inv_smul]

/-- The representing function of a constant scalar multiple of a section is the scalar multiple of
the representing function, for every scalar action on `F` commuting with the action of `G`. -/
@[simp]
theorem sectionFunction_const_smul {M : Type*} [SMul M F] [SMulCommClass G M F] (c : M)
    (s : ∀ b, AssociatedBundle G P F b) (p : TotalSpace G P) :
    sectionFunction (c • s) p = c • sectionFunction s p := by
  obtain ⟨b, p⟩ := p
  rw [sectionFunction_eq_iff, ← smul_mk, mk_sectionFunction, Pi.smul_apply]

/-- The representing function in a local chart is the section coordinate acted on by the
inverse principal coordinate. -/
theorem sectionFunction_eq_inv_smul (s : ∀ b, AssociatedBundle G P F b) {b₀ b : B}
    (hb : b ∈ (trivializationAt G P b₀).baseSet) (p : P b) :
    sectionFunction s ⟨b, p⟩ = (trivializationAt G P b₀ ⟨b, p⟩).2⁻¹ •
      (trivializationAt F (AssociatedBundle G P F) b₀ ⟨b, s b⟩).2 := by
  rw [eq_inv_smul_iff, ← trivializationAt_mk_snd hb, mk_sectionFunction]

/-- Sections correspond to inverse-equivariant functions on the principal total space. -/
noncomputable def sectionEquiv :
    (∀ b, AssociatedBundle G P F b) ≃
      {u : TotalSpace G P → F // ∀ (b : B) (p : P b) (g : G),
        u ⟨b, op g • p⟩ = g⁻¹ • u ⟨b, p⟩} where
  toFun s := ⟨sectionFunction s, fun _ p g ↦ sectionFunction_smul s p g⟩
  invFun u b := mk G ((FiberBundle.homeomorphAt G P b).symm 1)
    (u.val ⟨b, (FiberBundle.homeomorphAt G P b).symm 1⟩)
  left_inv s := by
    funext b
    exact mk_sectionFunction s _
  right_inv u := by
    apply Subtype.ext
    funext ⟨b, p⟩
    apply (mk_bijective (G := G) (F := F) p).1
    rw [mk_sectionFunction]
    set q := (FiberBundle.homeomorphAt G P b).symm 1
    have h := u.property b q (PrincipalBundle.division G q p)
    rw [PrincipalBundle.smul_division] at h
    rw [h]
    simpa only [PrincipalBundle.smul_division] using
      (mk_smul_inv_smul q (PrincipalBundle.division G q p) (u.val ⟨b, q⟩)).symm

/-- The forward section correspondence is the representing function. -/
@[simp]
theorem sectionEquiv_apply (s : ∀ b, AssociatedBundle G P F b) :
    (sectionEquiv s).val = sectionFunction s :=
  (rfl)

/-- The representing function of the inverse correspondence is the original function. -/
@[simp]
theorem sectionFunction_sectionEquiv_symm
    (u : {u : TotalSpace G P → F // ∀ (b : B) (p : P b) (g : G),
      u ⟨b, op g • p⟩ = g⁻¹ • u ⟨b, p⟩}) :
    sectionFunction (sectionEquiv.symm u) = u.val :=
  congrArg Subtype.val (sectionEquiv.apply_symm_apply u)

/-- The inverse section correspondence can be evaluated using any frame. -/
theorem sectionEquiv_symm_apply
    (u : {u : TotalSpace G P → F // ∀ (b : B) (p : P b) (g : G),
      u ⟨b, op g • p⟩ = g⁻¹ • u ⟨b, p⟩}) {b : B} (p : P b) :
    sectionEquiv.symm u b = mk G p (u.val ⟨b, p⟩) := by
  rw [← mk_sectionFunction (sectionEquiv.symm u) p]
  exact congrArg (mk G p) (congrFun (congrArg Subtype.val (sectionEquiv.apply_symm_apply u)) ⟨b, p⟩)

/-- A section is determined by its representing function. -/
theorem sectionFunction_injective :
    Function.Injective (sectionFunction (G := G) (P := P) (F := F)) := by
  intro s t h
  apply sectionEquiv.injective
  exact Subtype.ext h

/-! ### The section of a fixed vector -/

/-- The **section of a fixed vector**: for a vector `v` of `F` fixed by `G`, the section
`b ↦ [p, v]` of `P ×_G F`, which does not depend on the frame `p` over `b`
(`TauCeti.AssociatedBundle.fixedPointSection_apply`). Its representing function is the constant
function `v`. -/
noncomputable def fixedPointSection (v : MulAction.fixedPoints G F) :
    ∀ b, AssociatedBundle G P F b :=
  sectionEquiv.symm ⟨fun _ ↦ v, fun _ _ g ↦ (MulAction.mem_fixedPoints.1 v.property g⁻¹).symm⟩

/-- The section of a fixed vector `v` is `[p, v]` in every frame `p`. -/
theorem fixedPointSection_apply (v : MulAction.fixedPoints G F) {b : B} (p : P b) :
    fixedPointSection v b = mk G p (v : F) :=
  sectionEquiv_symm_apply _ p

/-- The representing function of the section of a fixed vector `v` is constantly `v`. -/
@[simp]
theorem sectionFunction_fixedPointSection (v : MulAction.fixedPoints G F) :
    sectionFunction (fixedPointSection (P := P) v) = fun _ ↦ (v : F) :=
  sectionFunction_sectionEquiv_symm _

/-- A section is the section of a fixed vector `v` exactly when it is `[p, v]` in every frame
`p`. -/
theorem eq_fixedPointSection_iff {s : ∀ b, AssociatedBundle G P F b}
    {v : MulAction.fixedPoints G F} :
    s = fixedPointSection v ↔ ∀ (b : B) (p : P b), s b = mk G p (v : F) := by
  refine ⟨fun h b p ↦ h ▸ fixedPointSection_apply v p, fun h ↦ funext fun b ↦ ?_⟩
  rw [h b ((FiberBundle.homeomorphAt G P b).symm 1), fixedPointSection_apply]

/-- Over a nonempty base, the sections of distinct fixed vectors are distinct. -/
theorem fixedPointSection_injective [Nonempty B] :
    Function.Injective (fixedPointSection (G := G) (P := P) (F := F)) := by
  intro v w h
  have hf := congrArg sectionFunction h
  simp only [sectionFunction_fixedPointSection] at hf
  obtain ⟨b⟩ := ‹Nonempty B›
  exact Subtype.ext (congrFun hf ⟨b, (FiberBundle.homeomorphAt G P b).symm 1⟩)

/-- In every preferred trivialization of `P ×_G F`, the section of a fixed vector `v` has
coordinate `v` over the base set. -/
theorem trivializationAt_fixedPointSection_snd (v : MulAction.fixedPoints G F) {b' b : B}
    (hb : b ∈ (trivializationAt G P b').baseSet) :
    (trivializationAt F (AssociatedBundle G P F) b' ⟨b, fixedPointSection v b⟩).2 = v := by
  rw [fixedPointSection_apply v ((FiberBundle.homeomorphAt G P b).symm 1),
    trivializationAt_mk_snd hb]
  exact MulAction.mem_fixedPoints.1 v.property _

/-- Near `x`, the section of a fixed vector `v` has coordinate `v` in the preferred trivialization
of `P ×_G F` at `x`. -/
theorem eventually_trivializationAt_fixedPointSection_snd (v : MulAction.fixedPoints G F) (x : B) :
    ∀ᶠ y in 𝓝 x,
      (trivializationAt F (AssociatedBundle G P F) x ⟨y, fixedPointSection v y⟩).2 = v := by
  filter_upwards [(trivializationAt G P x).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt G P x)] with y hy
  exact trivializationAt_fixedPointSection_snd v hy

/-- The section of a fixed vector is continuous. -/
theorem continuous_fixedPointSection (v : MulAction.fixedPoints G F) :
    Continuous fun b ↦ (⟨b, fixedPointSection v b⟩ : TotalSpace F (AssociatedBundle G P F)) :=
  continuous_iff_continuousAt.2 fun x ↦ (FiberBundle.continuousAt_totalSpace F _).2
    ⟨continuousAt_id, (continuousAt_const (y := (v : F))).congr
      ((eventually_trivializationAt_fixedPointSection_snd v x).mono fun _ h ↦ h.symm)⟩

variable [ContinuousInv G]

/-- **The coordinates of a continuous family of points in a continuous family of frames are
continuous.** If the frames `p y` and the points `e y = [p y, v y]` of the associated bundle depend
continuously on `y`, then so do the vectors `v y`. -/
theorem continuous_of_mk_eq {Y : Type*} [TopologicalSpace Y] {p : Y → TotalSpace G P}
    (hp : Continuous p) {e : ∀ y, AssociatedBundle G P F (p y).proj}
    (he : Continuous fun y ↦ (⟨(p y).proj, e y⟩ : TotalSpace F (AssociatedBundle G P F)))
    {v : Y → F} (h : ∀ y, mk G (p y).snd (v y) = e y) : Continuous v := by
  refine continuous_iff_continuousAt.2 fun y₀ ↦ ?_
  have hb := mem_baseSet_trivializationAt G P (p y₀).proj
  have hπ := (FiberBundle.continuous_proj G P).comp hp
  have hp' := ((trivializationAt G P (p y₀).proj).continuousAt
    ((trivializationAt G P (p y₀).proj).mem_source.2 hb)).comp hp.continuousAt
  have he' := ((trivializationAt F (AssociatedBundle G P F) (p y₀).proj).continuousAt
    ((trivializationAt F (AssociatedBundle G P F) (p y₀).proj).mem_source.2
      (by simpa using hb))).comp (f := fun y ↦
        (⟨(p y).proj, e y⟩ : TotalSpace F (AssociatedBundle G P F))) he.continuousAt
  refine (hp'.snd.inv.smul he'.snd).congr_of_eventuallyEq ?_
  filter_upwards [hπ.continuousAt ((trivializationAt G P (p y₀).proj).open_baseSet.mem_nhds hb)]
    with y hy
  have hv := trivializationAt_mk_snd hy (p y).snd (v y)
  rw [h y] at hv
  exact eq_inv_smul_iff.2 hv.symm

/-- A continuous section has a continuous representing function on frames. -/
theorem continuous_sectionFunction (s : ∀ b, AssociatedBundle G P F b)
    (hs : Continuous fun b ↦ (⟨b, s b⟩ : TotalSpace F (AssociatedBundle G P F))) :
    Continuous (sectionFunction s) :=
  continuous_of_mk_eq continuous_id (hs.comp (FiberBundle.continuous_proj G P))
    fun p ↦ mk_sectionFunction s p.snd

/-- Continuity of a section is equivalent to continuity of its representing function. -/
theorem continuous_sectionFunction_iff (s : ∀ b, AssociatedBundle G P F b) :
    Continuous (sectionFunction s) ↔
      Continuous fun b ↦ (⟨b, s b⟩ : TotalSpace F (AssociatedBundle G P F)) := by
  refine ⟨fun hu ↦ ?_, continuous_sectionFunction s⟩
  apply (FiberBundle.isQuotientMap_proj (F := G) (E := P)).continuous_iff.2
  exact (continuous_id.totalSpaceMk_associatedBundleMk hu).congr
    fun ⟨b, p⟩ ↦ congrArg (TotalSpace.mk b) (mk_sectionFunction s p)

/-- The section correspondence restricts to continuous sections and continuous
inverse-equivariant functions. -/
noncomputable def continuousSectionEquiv :
    {s : ∀ b, AssociatedBundle G P F b //
      Continuous fun b ↦ (⟨b, s b⟩ : TotalSpace F (AssociatedBundle G P F))} ≃
    {u : C(TotalSpace G P, F) // ∀ (b : B) (p : P b) (g : G),
      u ⟨b, op g • p⟩ = g⁻¹ • u ⟨b, p⟩} where
  toFun s := ⟨⟨sectionFunction s.val, continuous_sectionFunction s.val s.property⟩,
    fun _ p g ↦ sectionFunction_smul s.val p g⟩
  invFun u := ⟨sectionEquiv.symm ⟨u.val, u.property⟩, by
    apply (continuous_sectionFunction_iff _).1
    simpa only [sectionFunction_sectionEquiv_symm] using u.val.continuous⟩
  left_inv s := Subtype.ext (sectionEquiv.symm_apply_apply s.val)
  right_inv u := by
    apply Subtype.ext
    apply ContinuousMap.ext
    exact congrFun (congrArg Subtype.val (sectionEquiv.apply_symm_apply ⟨u.val, u.property⟩))

/-- The continuous correspondence has the same underlying representing function. -/
@[simp]
theorem continuousSectionEquiv_apply
    (s : {s : ∀ b, AssociatedBundle G P F b //
      Continuous fun b ↦ (⟨b, s b⟩ : TotalSpace F (AssociatedBundle G P F))})
    (p : TotalSpace G P) :
    (continuousSectionEquiv s).val p = sectionFunction s.val p :=
  (rfl)

/-- The continuous inverse correspondence has the same underlying section as the raw one. -/
@[simp]
theorem continuousSectionEquiv_symm_val
    (u : {u : C(TotalSpace G P, F) // ∀ (b : B) (p : P b) (g : G),
      u ⟨b, op g • p⟩ = g⁻¹ • u ⟨b, p⟩}) :
    (continuousSectionEquiv.symm u).val = sectionEquiv.symm ⟨u.val, u.property⟩ :=
  (rfl)

/-- Evaluate the continuous inverse correspondence in any frame. -/
theorem continuousSectionEquiv_symm_apply
    (u : {u : C(TotalSpace G P, F) // ∀ (b : B) (p : P b) (g : G),
      u ⟨b, op g • p⟩ = g⁻¹ • u ⟨b, p⟩}) {b : B} (p : P b) :
    (continuousSectionEquiv.symm u).val b = mk G p (u.val ⟨b, p⟩) :=
  sectionEquiv_symm_apply ⟨u.val, u.property⟩ p

/-! ### Global sections of the principal bundle -/

/-- **A global section of the principal bundle trivializes its associated bundles.** For a
continuous section `s` of `P`, the map `(b, v) ↦ [s b, v]` is a homeomorphism from `B × F` onto
the total space of the associated bundle. -/
noncomputable def prodHomeomorphOfSection (s : ∀ b, P b)
    (hs : Continuous fun b ↦ TotalSpace.mk' G b (s b)) :
    B × F ≃ₜ TotalSpace F (AssociatedBundle G P F) where
  toFun x := ⟨x.1, mk G (s x.1) x.2⟩
  invFun y := (y.proj, (Equiv.ofBijective _ (mk_bijective (F := F) (s y.proj))).symm y.snd)
  left_inv x := Prod.ext rfl (Equiv.ofBijective_symm_apply_apply _ _ x.2)
  right_inv y := congrArg (TotalSpace.mk y.proj) (Equiv.ofBijective_apply_symm_apply _ _ y.snd)
  continuous_toFun := (hs.comp continuous_fst).totalSpaceMk_associatedBundleMk continuous_snd
  continuous_invFun := by
    have hπ := FiberBundle.continuous_proj F (AssociatedBundle G P F)
    refine hπ.prodMk (continuous_iff_continuousAt.2 fun y₀ ↦ ?_)
    set e := trivializationAt G P y₀.proj
    set eA := trivializationAt F (AssociatedBundle G P F) y₀.proj
    have hb₀ := mem_baseSet_trivializationAt G P y₀.proj
    -- Near `y₀`, the representative of `y` in the frame `s y.proj` is `g⁻¹ • (eA y).2`, where
    -- `g` is the coordinate of `s y.proj` in the chart `e`.
    have hg : ContinuousAt (fun y : TotalSpace F (AssociatedBundle G P F) ↦
        (e ⟨y.proj, s y.proj⟩).2) y₀ :=
      continuous_snd.continuousAt.comp
        ((e.continuousAt (e.mem_source.2 hb₀)).comp (hs.comp hπ).continuousAt)
    have hA : ContinuousAt (fun y ↦ (eA y).2) y₀ :=
      continuous_snd.continuousAt.comp
        (eA.continuousAt (eA.mem_source.2 (by simpa [eA] using hb₀)))
    refine (hg.inv.smul hA).congr_of_eventuallyEq ?_
    filter_upwards [hπ.continuousAt (e.open_baseSet.mem_nhds hb₀)] with y hy
    obtain ⟨b, w⟩ := y
    obtain ⟨v, rfl⟩ := (mk_bijective (F := F) (s b)).2 w
    simp only [Pi.smul_apply', Pi.inv_apply, Equiv.ofBijective_symm_apply_apply]
    rw [trivializationAt_mk_snd hy, inv_smul_smul]

/-- The trivialization by a global section sends `(b, v)` to `[s b, v]`. -/
@[simp]
theorem prodHomeomorphOfSection_apply (s : ∀ b, P b)
    (hs : Continuous fun b ↦ TotalSpace.mk' G b (s b)) (x : B × F) :
    prodHomeomorphOfSection s hs x = ⟨x.1, mk G (s x.1) x.2⟩ :=
  (rfl)

/-- The inverse of the trivialization by a global section sends `[s b, v]` to `(b, v)`. -/
@[simp]
theorem prodHomeomorphOfSection_symm_mk (s : ∀ b, P b)
    (hs : Continuous fun b ↦ TotalSpace.mk' G b (s b)) (b : B) (v : F) :
    (prodHomeomorphOfSection s hs).symm ⟨b, mk G (s b) v⟩ = (b, v) :=
  (prodHomeomorphOfSection s hs).symm_apply_apply (b, v)

/-- The trivialization by a global section preserves the base point. -/
@[simp]
theorem fst_prodHomeomorphOfSection_symm (s : ∀ b, P b)
    (hs : Continuous fun b ↦ TotalSpace.mk' G b (s b)) (y : TotalSpace F (AssociatedBundle G P F)) :
    ((prodHomeomorphOfSection s hs).symm y).1 = y.proj :=
  (rfl)

/-- The second component of the inverse of the trivialization by a global section `s` is the
representative of a point in the frame `s`. -/
@[simp]
theorem mk_snd_prodHomeomorphOfSection_symm (s : ∀ b, P b)
    (hs : Continuous fun b ↦ TotalSpace.mk' G b (s b)) (y : TotalSpace F (AssociatedBundle G P F)) :
    mk G (s y.proj) ((prodHomeomorphOfSection s hs).symm y).2 = y.snd :=
  congrArg TotalSpace.snd ((prodHomeomorphOfSection s hs).apply_symm_apply y)

/-- The second component of the inverse of the trivialization by a global section `s` is `v`
exactly when the point is the class of `s` and `v`. -/
theorem snd_prodHomeomorphOfSection_symm_eq_iff (s : ∀ b, P b)
    (hs : Continuous fun b ↦ TotalSpace.mk' G b (s b)) (y : TotalSpace F (AssociatedBundle G P F))
    (v : F) : ((prodHomeomorphOfSection s hs).symm y).2 = v ↔ mk G (s y.proj) v = y.snd := by
  rw [← mk_snd_prodHomeomorphOfSection_symm s hs y]
  exact (mk_bijective (G := G) (F := F) (s y.proj)).1.eq_iff.symm.trans eq_comm

end TauCeti.AssociatedBundle
