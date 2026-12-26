/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.ActionOnSplittings
public import TauCeti.GroupTheory.GroupExtension.NonabelianH1
public import TauCeti.GroupTheory.GroupExtension.Splitting
public import TauCeti.Topology.Algebra.GroupExtension.Pullback

/-!
# Continuous section classes: restriction, maps and the action of the middle group

A map from an extension `T` of `G` to an extension `S` of `Q` identifying the kernels
lets us restrict continuous splittings modulo kernel conjugacy. The compactness and separation
hypotheses ensure that the algebraic pullback comparison is a homeomorphism.

For restriction to a decomposition group, `q : G →* Q` is the map on Galois groups and
`φ` is the comparison on arithmetic fundamental groups. `restrictOfPullback_mk_eq_mk_iff`
tests the local condition in the global group, without inverting the comparison. Conjugating
`φ` there does not change the map on classes, even when it changes `q`.

In the other direction, a continuous homomorphism `φ` between extensions of the same group `G`,
compatible with the projections, carries continuous splittings to continuous splittings and
induces `GroupExtension.ContinuousConjClasses.map`, `[t] ↦ [φ ∘ t]`. If `φ` covers an isomorphism
`q` of the quotient groups, it induces `GroupExtension.ContinuousConjClasses.mapOfEquiv`,
`[t] ↦ [φ ∘ t ∘ q⁻¹]`. This map does not change when `φ` is conjugated by an element of the target,
even though `q` may change (`GroupExtension.ContinuousConjClasses.mapOfEquiv_eq_of_conj`), and it
commutes with restriction (`GroupExtension.ContinuousConjClasses.restrictOfPullback_mapOfEquiv`).
Restriction can be done in stages
(`GroupExtension.ContinuousConjClasses.restrictOfPullback_restrictOfPullback`).

When left and right multiplications in `E` and `G` are continuous, the action of the middle
group `E` on splittings by conjugation on both sides (`GroupExtension.Splitting.instMulAction`)
preserves continuous splittings (`GroupExtension.continuousSplittings`), and the classes
`GroupExtension.ContinuousConjClasses` are exactly its orbits on continuous splittings
(`GroupExtension.ContinuousConjClasses.equivOrbitRelQuotient`).

## References

* L. A. Betts and J. Stix, *Galois sections and p-adic period mappings*, Definition 1.1.
* D. Harari and J. Stix, *Descent obstruction and fundamental exact sequence*, Introduction.
-/

public section

namespace GroupExtension.ContinuousConjClasses

variable {N E Q N' E' G : Type*} [Group N] [Group E] [Group Q] [Group N'] [Group E'] [Group G]
  [TopologicalSpace Q] [TopologicalSpace G] [TopologicalSpace E] [TopologicalSpace E']
  [CompactSpace E'] [T2Space G] [T2Space E]
  {S : GroupExtension N E Q} (q : G →* Q) (T : GroupExtension N' E' G)
  (φ : E' →* E) (e : N' ≃* N) (hinl : φ.comp T.inl = S.inl.comp e.toMonoidHom)
  (hπ : S.rightHom.comp φ = q.comp T.rightHom) (hT : Continuous T.rightHom)
  (hφ : Continuous φ) (hq : Continuous q)

/-- Restrict continuous section classes along a map of extensions inducing an isomorphism
on kernels. -/
noncomputable def restrictOfPullback : S.ContinuousConjClasses → T.ContinuousConjClasses :=
  lift (fun s hs ↦ mk (s.restrictOfPullback q T φ e hinl hπ)
    ((s.continuous_restrictOfPullback_iff q T φ e hinl hπ hT hφ).mpr (hs.comp hq)))
    fun _ _ _ _ h ↦ mk_eq_mk_iff.mpr (h.restrictOfPullback q T φ e hinl hπ)

/-- The restriction of a class is represented by the restriction of any representative. -/
@[simp]
theorem restrictOfPullback_mk (s : S.Splitting) (hs : Continuous s) :
    (mk s hs).restrictOfPullback q T φ e hinl hπ hT hφ hq =
      mk (s.restrictOfPullback q T φ e hinl hπ)
        ((s.continuous_restrictOfPullback_iff q T φ e hinl hπ hT hφ).mpr (hs.comp hq)) := by
  rw [restrictOfPullback, lift_mk]

/-- A local representative gives the restricted class precisely when one global kernel
conjugation identifies its image with the global representative along `q`. -/
theorem restrictOfPullback_mk_eq_mk_iff (s : S.Splitting) (hs : Continuous s)
    (t : T.Splitting) (ht : Continuous t) :
    (mk s hs).restrictOfPullback q T φ e hinl hπ hT hφ hq = mk t ht ↔
      ∃ n : N, ∀ g, s (q g) = S.inl n * φ (t g) * (S.inl n)⁻¹ := by
  rw [restrictOfPullback_mk, mk_eq_mk_iff, Splitting.isConj_restrictOfPullback_iff]

/-- After fixing the source and target extensions, two comparisons related by inner
conjugation in the target total group induce the same restriction on classes. -/
theorem restrictOfPullback_eq_of_conj {q' : G →* Q} {φ' : E' →* E} {e' : N' ≃* N}
    (hinl' : φ'.comp T.inl = S.inl.comp e'.toMonoidHom)
    (hπ' : S.rightHom.comp φ' = q'.comp T.rightHom) (hφ' : Continuous φ') (hq' : Continuous q')
    (b : E) (hb : ∀ x, φ' x = b * φ x * b⁻¹) :
    restrictOfPullback q' T φ' e' hinl' hπ' hT hφ' hq' =
      restrictOfPullback q T φ e hinl hπ hT hφ hq := by
  funext c
  induction c using induction_on with
  | mk s hs =>
    rw [restrictOfPullback_mk, restrictOfPullback_mk, mk_eq_mk_iff]
    exact s.isConj_restrictOfPullback_of_conj q T φ e hinl hπ hinl' hπ' b hb

end GroupExtension.ContinuousConjClasses

namespace GroupExtension

variable {N E G : Type*} [Group N] [Group E] [Group G] (S : GroupExtension N E G)
  [TopologicalSpace G] [SeparatelyContinuousMul G] [TopologicalSpace E]
  [SeparatelyContinuousMul E]

/-- The continuous splittings of an extension, as a sub-action of the action of the middle group
`E` on all splittings by conjugation on both sides: when left and right multiplications in `E`
and `G` are continuous, a translate `σ ↦ γ * t (q γ⁻¹ * σ * q γ) * γ⁻¹` of a continuous
splitting `t` is continuous. -/
def continuousSplittings : SubMulAction E S.Splitting where
  carrier := {t | Continuous t}
  smul_mem' γ t ht :=
    (((ht.comp ((continuous_id.const_mul _).mul_const _)).const_mul _).mul_const _).congr
      fun σ ↦ (Splitting.smul_apply γ t σ).symm

variable {S}

@[simp]
theorem mem_continuousSplittings {t : S.Splitting} :
    t ∈ S.continuousSplittings ↔ Continuous t :=
  Iff.rfl

/-- A translate of a splitting by an element of `E` is continuous exactly when the splitting is. -/
@[simp]
theorem Splitting.continuous_smul_iff (γ : E) {t : S.Splitting} :
    Continuous (γ • t) ↔ Continuous t :=
  ⟨fun h ↦ inv_smul_smul γ t ▸ S.continuousSplittings.smul_mem γ⁻¹ h,
    S.continuousSplittings.smul_mem γ⟩

/-- Two continuous splittings lie in one orbit of `E` exactly when they are `N`-conjugate. -/
theorem mem_orbit_continuousSplittings_iff_isConj {t s : S.continuousSplittings} :
    t ∈ MulAction.orbit E s ↔ S.IsConj t s :=
  SubMulAction.mem_orbit_subMul_iff.trans Splitting.mem_orbit_iff_isConj

namespace ContinuousConjClasses

/-- The `N`-conjugacy classes of continuous splittings are the orbits of the action of `E` on
continuous splittings. -/
def equivOrbitRelQuotient :
    S.ContinuousConjClasses ≃ MulAction.orbitRel.Quotient E S.continuousSplittings where
  toFun := lift (fun t ht ↦ Quotient.mk _ ⟨t, mem_continuousSplittings.2 ht⟩) fun _ _ _ _ h ↦
    Quotient.sound (MulAction.orbitRel_apply.2 (mem_orbit_continuousSplittings_iff_isConj.2 h))
  invFun := Quotient.lift (fun t ↦ mk t.val (mem_continuousSplittings.1 t.property)) fun _ _ h ↦
    mk_eq_mk_iff.2 (mem_orbit_continuousSplittings_iff_isConj.1 (MulAction.orbitRel_apply.1 h))
  left_inv x := induction_on x fun _ _ ↦ by rw [lift_mk, Quotient.lift_mk]
  right_inv := Quotient.ind fun _ ↦ by rw [Quotient.lift_mk, lift_mk]

@[simp]
theorem equivOrbitRelQuotient_mk (t : S.Splitting) (ht : Continuous t) :
    equivOrbitRelQuotient (mk t ht) =
      (Quotient.mk _ ⟨t, mem_continuousSplittings.2 ht⟩ :
        MulAction.orbitRel.Quotient E S.continuousSplittings) := by
  simp [equivOrbitRelQuotient]

@[simp]
theorem equivOrbitRelQuotient_symm_mk (t : S.continuousSplittings) :
    equivOrbitRelQuotient.symm
        (Quotient.mk _ t : MulAction.orbitRel.Quotient E S.continuousSplittings) =
      mk t.val (mem_continuousSplittings.1 t.property) := by
  simp [equivOrbitRelQuotient]

/-- Translating a continuous splitting by an element of `E` does not change its class. -/
@[simp]
theorem mk_smul (γ : E) (t : S.Splitting) (ht : Continuous t) :
    mk (γ • t) ((Splitting.continuous_smul_iff γ).2 ht) = mk t ht :=
  mk_eq_mk_iff.2 (Splitting.mem_orbit_iff_isConj.1 ⟨γ, rfl⟩)

end ContinuousConjClasses

end GroupExtension

namespace GroupExtension.ContinuousConjClasses

variable {N E G : Type*} [Group N] [Group E] [Group G] {S : GroupExtension N E G}
  [TopologicalSpace G] [TopologicalSpace E]

section Map

variable {N' E' : Type*} [Group N'] [Group E'] [TopologicalSpace E'] {S' : GroupExtension N' E' G}
  (φ : E →ₜ* E') (hφ : ∀ e, S'.rightHom (φ e) = S.rightHom e)

/-- A continuous homomorphism `φ` of extensions of `G`, compatible with the projections, maps the
class of a continuous splitting `t` to the class of `φ ∘ t`. -/
def map : S.ContinuousConjClasses → S'.ContinuousConjClasses :=
  lift (fun t ht ↦ mk (t.map φ.toMonoidHom hφ) (by simpa using φ.continuous.comp ht))
    fun _ _ _ _ h ↦ mk_eq_mk_iff.2 (h.map φ.toMonoidHom hφ)

@[simp]
theorem map_mk (t : S.Splitting) (ht : Continuous t) :
    map φ hφ (mk t ht) = mk (t.map φ.toMonoidHom hφ) (by simpa using φ.continuous.comp ht) :=
  lift_mk _ _ t ht

@[simp]
theorem map_id (x : S.ContinuousConjClasses) :
    map (ContinuousMonoidHom.id E) (fun _ ↦ by simp) x = x :=
  induction_on x fun t ht ↦ by
    rw [map_mk]
    congr 1
    exact DFunLike.ext _ _ fun g ↦ by simp

theorem map_map {N'' E'' : Type*} [Group N''] [Group E''] [TopologicalSpace E'']
    {S'' : GroupExtension N'' E'' G} (ψ : E' →ₜ* E'')
    (hψ : ∀ e, S''.rightHom (ψ e) = S'.rightHom e) (x : S.ContinuousConjClasses) :
    map ψ hψ (map φ hφ x) = map (ψ.comp φ) (fun e ↦ by simp [hψ, hφ]) x :=
  induction_on x fun t ht ↦ by
    rw [map_mk, map_mk, map_mk]
    congr 1
    exact DFunLike.ext _ _ fun g ↦ by simp

end Map

section MapOfEquiv

variable {N' E' G' : Type*} [Group N'] [Group E'] [Group G'] [TopologicalSpace E']
  [TopologicalSpace G'] {S' : GroupExtension N' E' G'} (φ : E →ₜ* E') (q : G ≃ₜ* G')
  (h : ∀ e, S'.rightHom (φ e) = q (S.rightHom e))

/-- A continuous homomorphism `φ` of extensions, covering an isomorphism `q` of the quotient
groups, maps the class of a continuous splitting `t` to the class of `φ ∘ t ∘ q⁻¹`. -/
def mapOfEquiv : S.ContinuousConjClasses → S'.ContinuousConjClasses :=
  lift (fun t ht ↦ mk (t.mapOfMulEquiv φ.toMonoidHom q.toMulEquiv h)
      ((φ.continuous.comp (ht.comp q.symm.continuous)).congr fun _ ↦
        (Splitting.mapOfMulEquiv_apply _ _ _ _ _).symm))
    fun _ _ _ _ htu ↦ mk_eq_mk_iff.2 (htu.mapOfMulEquiv φ.toMonoidHom q.toMulEquiv h)

@[simp]
theorem mapOfEquiv_mk (t : S.Splitting) (ht : Continuous t) :
    mapOfEquiv φ q h (mk t ht) = mk (t.mapOfMulEquiv φ.toMonoidHom q.toMulEquiv h)
      ((φ.continuous.comp (ht.comp q.symm.continuous)).congr fun _ ↦
        (Splitting.mapOfMulEquiv_apply _ _ _ _ _).symm) :=
  lift_mk _ _ t ht

/-- Over the identity of the quotient, `GroupExtension.ContinuousConjClasses.mapOfEquiv` is
`GroupExtension.ContinuousConjClasses.map`. -/
theorem mapOfEquiv_refl {S' : GroupExtension N' E' G}
    (hφ : ∀ e, S'.rightHom (φ e) = S.rightHom e) (x : S.ContinuousConjClasses) :
    mapOfEquiv φ (.refl G) (fun e ↦ by simpa using hφ e) x = map φ hφ x :=
  induction_on x fun t ht ↦ by
    rw [mapOfEquiv_mk, map_mk]
    congr 1
    refine DFunLike.ext _ _ fun g ↦ ?_
    simp only [Splitting.mapOfMulEquiv_apply, Splitting.coe_map, Function.comp_apply]
    -- The inverse of `ContinuousMulEquiv.refl G` is the identity by definition.
    rfl

theorem mapOfEquiv_mapOfEquiv {N'' E'' G'' : Type*} [Group N''] [Group E''] [Group G'']
    [TopologicalSpace E''] [TopologicalSpace G''] {S'' : GroupExtension N'' E'' G''}
    (ψ : E' →ₜ* E'') (r : G' ≃ₜ* G'') (hψ : ∀ e, S''.rightHom (ψ e) = r (S'.rightHom e))
    (x : S.ContinuousConjClasses) :
    mapOfEquiv ψ r hψ (mapOfEquiv φ q h x) =
      mapOfEquiv (ψ.comp φ) (q.trans r) (fun e ↦ by simp [hψ, h]) x :=
  induction_on x fun t ht ↦ by
    rw [mapOfEquiv_mk, mapOfEquiv_mk, mapOfEquiv_mk]
    congr 1
    refine DFunLike.ext _ _ fun g ↦ ?_
    simp only [Splitting.mapOfMulEquiv_apply]
    -- The inverse of `q.trans r` is the composite of the inverses by definition.
    rfl

/-- Two homomorphisms of extensions that differ by conjugation by an element of the target induce
the same map on classes. They may cover different isomorphisms of the quotient groups. -/
theorem mapOfEquiv_eq_of_conj {φ' : E →ₜ* E'} {q' : G ≃ₜ* G'}
    (h' : ∀ e, S'.rightHom (φ' e) = q' (S.rightHom e)) (γ : E')
    (hγ : ∀ e, φ' e = γ * φ e * γ⁻¹) : mapOfEquiv φ' q' h' = mapOfEquiv φ q h := by
  funext x
  induction x using induction_on with
  | mk t ht =>
    rw [mapOfEquiv_mk, mapOfEquiv_mk, mk_eq_mk_iff,
      Splitting.mapOfMulEquiv_eq_smul (φ := φ.toMonoidHom) (q := q.toMulEquiv) h h' γ hγ]
    exact Splitting.isConj_smul γ _

end MapOfEquiv

section RestrictOfPullback

variable {Q N₁ E₁ G₁ : Type*} [Group Q] [Group N₁] [Group E₁] [Group G₁] [TopologicalSpace Q]
  [TopologicalSpace E₁] [TopologicalSpace G₁] [CompactSpace E₁] [T2Space G₁] [T2Space E]
  {S : GroupExtension N E Q} {q : G₁ →* Q} {T : GroupExtension N₁ E₁ G₁}
  {φ : E₁ →* E} {e : N₁ ≃* N} (hinl : φ.comp T.inl = S.inl.comp e.toMonoidHom)
  (hπ : S.rightHom.comp φ = q.comp T.rightHom) (hT : Continuous T.rightHom)
  (hφ : Continuous φ) (hq : Continuous q)

/-- **Restriction commutes with maps of extensions.** Let `φS : E →ₜ* E'` and `φT : E₁ →ₜ* E₁'` be
homomorphisms of extensions covering isomorphisms of the quotient groups, and let `φ : E₁ →* E` and
`φ' : E₁' →* E'` be comparisons along which classes are restricted. If the square of these four
homomorphisms commutes, then so does the square of maps on classes. -/
theorem restrictOfPullback_mapOfEquiv {N' E' Q' N₁' E₁' G₁' : Type*} [Group N'] [Group E']
    [Group Q'] [Group N₁'] [Group E₁'] [Group G₁'] [TopologicalSpace E'] [TopologicalSpace Q']
    [TopologicalSpace E₁'] [TopologicalSpace G₁'] [CompactSpace E₁'] [T2Space G₁'] [T2Space E']
    {S' : GroupExtension N' E' Q'} {q' : G₁' →* Q'} {T' : GroupExtension N₁' E₁' G₁'}
    {φ' : E₁' →* E'} {e' : N₁' ≃* N'} (hinl' : φ'.comp T'.inl = S'.inl.comp e'.toMonoidHom)
    (hπ' : S'.rightHom.comp φ' = q'.comp T'.rightHom) (hT' : Continuous T'.rightHom)
    (hφ' : Continuous φ') (hq' : Continuous q')
    (φS : E →ₜ* E') (qS : Q ≃ₜ* Q') (hS : ∀ x, S'.rightHom (φS x) = qS (S.rightHom x))
    (φT : E₁ →ₜ* E₁') (qT : G₁ ≃ₜ* G₁') (hTT' : ∀ x, T'.rightHom (φT x) = qT (T.rightHom x))
    (hsq : ∀ x, φ' (φT x) = φS (φ x)) (c : S.ContinuousConjClasses) :
    (c.mapOfEquiv φS qS hS).restrictOfPullback q' T' φ' e' hinl' hπ' hT' hφ' hq' =
      (c.restrictOfPullback q T φ e hinl hπ hT hφ hq).mapOfEquiv φT qT hTT' := by
  have hquot (g : G₁) : q' (qT g) = qS (q g) := by
    obtain ⟨x, rfl⟩ := T.rightHom_surjective g
    have h₁ : S'.rightHom (φ' (φT x)) = q' (T'.rightHom (φT x)) := DFunLike.congr_fun hπ' _
    have h₂ : S.rightHom (φ x) = q (T.rightHom x) := DFunLike.congr_fun hπ x
    rw [← hTT', ← h₁, hsq, hS, h₂]
  induction c using induction_on with
  | mk s hs =>
    rw [mapOfEquiv_mk, restrictOfPullback_mk, restrictOfPullback_mk, mapOfEquiv_mk]
    congr 1
    refine (Splitting.restrictOfPullback_eq_iff _ _ _ _ _ _ _ _).2 fun g ↦ ?_
    obtain ⟨g, rfl⟩ := qT.surjective g
    have h₁ : qT.toMulEquiv.symm (qT g) = g := qT.toMulEquiv.symm_apply_apply g
    have h₂ : qS.toMulEquiv.symm (q' (qT g)) = q g := by
      rw [hquot]
      exact qS.toMulEquiv.symm_apply_apply _
    rw [Splitting.mapOfMulEquiv_apply, Splitting.mapOfMulEquiv_apply, h₁, h₂]
    exact (hsq _).trans (congrArg φS (s.map_restrictOfPullback_apply q T φ e hinl hπ g))

/-- **Restriction in stages.** Restricting classes along a comparison `φ : E₁ →* E` and then along
`ψ : E₂ →* E₁` is restricting them along a comparison that is equal to `φ ∘ ψ`. -/
theorem restrictOfPullback_restrictOfPullback {N₂ E₂ G₂ : Type*} [Group N₂] [Group E₂] [Group G₂]
    [TopologicalSpace E₂] [TopologicalSpace G₂] [CompactSpace E₂] [T2Space G₂] [T2Space E₁]
    {r : G₂ →* G₁} {U : GroupExtension N₂ E₂ G₂} {ψ : E₂ →* E₁} {e₁ : N₂ ≃* N₁}
    (hinl₁ : ψ.comp U.inl = T.inl.comp e₁.toMonoidHom)
    (hπ₁ : T.rightHom.comp ψ = r.comp U.rightHom) (hU : Continuous U.rightHom)
    (hψ : Continuous ψ) (hr : Continuous r) {q₂ : G₂ →* Q} {φ₂ : E₂ →* E} {e₂ : N₂ ≃* N}
    (hinl₂ : φ₂.comp U.inl = S.inl.comp e₂.toMonoidHom)
    (hπ₂ : S.rightHom.comp φ₂ = q₂.comp U.rightHom) (hφ₂ : Continuous φ₂) (hq₂ : Continuous q₂)
    (hcomp : ∀ x, φ₂ x = φ (ψ x)) (c : S.ContinuousConjClasses) :
    (c.restrictOfPullback q T φ e hinl hπ hT hφ hq).restrictOfPullback r U ψ e₁ hinl₁ hπ₁ hU
        hψ hr = c.restrictOfPullback q₂ U φ₂ e₂ hinl₂ hπ₂ hU hφ₂ hq₂ := by
  have hquot (g : G₂) : q₂ g = q (r g) := by
    obtain ⟨x, rfl⟩ := U.rightHom_surjective g
    have h₁ : S.rightHom (φ₂ x) = q₂ (U.rightHom x) := DFunLike.congr_fun hπ₂ x
    have h₂ : S.rightHom (φ (ψ x)) = q (T.rightHom (ψ x)) := DFunLike.congr_fun hπ _
    have h₃ : T.rightHom (ψ x) = r (U.rightHom x) := DFunLike.congr_fun hπ₁ x
    rw [← h₁, hcomp, h₂, h₃]
  induction c using induction_on with
  | mk s hs =>
    rw [restrictOfPullback_mk, restrictOfPullback_mk, restrictOfPullback_mk]
    congr 1
    refine ((Splitting.restrictOfPullback_eq_iff _ _ _ _ _ _ _ _).2 fun g ↦ ?_).symm
    rw [hcomp, Splitting.map_restrictOfPullback_apply, Splitting.map_restrictOfPullback_apply,
      hquot]

end RestrictOfPullback

end GroupExtension.ContinuousConjClasses
