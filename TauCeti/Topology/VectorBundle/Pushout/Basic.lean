/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.VectorBundle.Basic
public import TauCeti.Topology.Category.CompHaus.Pushout
import TauCeti.Topology.VectorBundle.Contractible
import TauCeti.Topology.FiberBundle.Separation
import TauCeti.Topology.VectorBundle.Hom
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Vector bundles clutched over a pushout of compact Hausdorff spaces

Let `i : S ⟶ X` and `j : S ⟶ Y` be maps of compact Hausdorff spaces with pushout
`M = pushout i j`, and let `u ∈ GLₙ(C(S, 𝕜))` be a clutching function, a continuous family of
invertible matrices over `S`. The **clutched bundle** of `u` is obtained from the trivial bundles
`X × 𝕜ⁿ` and `Y × 𝕜ⁿ` by identifying `(i s, v)` with `(j s, u(s) v)` for `s ∈ S`.

A vector bundle `E` over `M` is presented in this way by a pair of continuous frames, one along
each of the maps `X → M` and `Y → M`, whose transition over `S` is `u`. This is the structure
`CompHaus.ClutchingFrames i j u E`. The data determines `E`:

* the map `(X × 𝕜ⁿ) ⊔ (Y × 𝕜ⁿ) → E` given by the frames is a quotient map
  (`CompHaus.ClutchingFrames.isQuotientMap_totalMap`), so the total space of `E` is the quotient
  of the two trivial bundles;
* two bundles with clutching frames for the same `u` are isomorphic, by an isomorphism that
  matches the frames (`CompHaus.ClutchingFrames.exists_continuousLinearEquiv`).

Neither `i` nor `j` is assumed injective here. Existence of a bundle with clutching frames for every
`u`, when functions extend from `S` along one of the legs, is `CompHaus.exists_clutchingFrames` in
`TauCeti/Topology/VectorBundle/Pushout/Projection.lean`.

## Main definitions

* `CompHaus.ClutchingFrames i j u E`: frames of `E` along the two legs of the pushout with
  transition `u` over `S`.
* `CompHaus.ClutchingFrames.totalMap`: the map from the disjoint union of the two trivial bundles
  to the total space of `E`.

## Main results

* `CompHaus.exists_continuous_section_pushout`: continuous sections along the two legs that agree
  over `S` glue to a continuous section over the pushout.
* `CompHaus.ClutchingFrames.isQuotientMap_totalMap`: the total space is the quotient of the two
  trivial bundles.
* `CompHaus.ClutchingFrames.exists_continuousLinearEquiv`: uniqueness of the clutched bundle.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter I, Clutching Construction 4.7.
* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), §1.4 (clutching of bundles over a union of two
  compact subspaces).
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Matrix TauCeti

namespace CompHaus

universe v₁ v₂ v₃

variable {X Y S : CompHaus.{v₁}} {i : S ⟶ X} {j : S ⟶ Y}

/-- **Gluing sections over a pushout.** Let `E` be a fibre bundle with Hausdorff model fibre over
the pushout of two maps of compact Hausdorff spaces. Continuous families `a x` and `b y` of points
of the fibres over the images of `x ∈ X` and `y ∈ Y` that agree over `S` come from a continuous
section of `E`. -/
theorem exists_continuous_section_pushout {F : Type*} [TopologicalSpace F] [T2Space F]
    {E : ↥(pushout i j) → Type*} [∀ m, TopologicalSpace (E m)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {a : ∀ x, E (pushout.inl i j x)} {b : ∀ y, E (pushout.inr i j y)}
    (ha : Continuous fun x ↦ TotalSpace.mk' F (pushout.inl i j x) (a x))
    (hb : Continuous fun y ↦ TotalSpace.mk' F (pushout.inr i j y) (b y))
    (hab : ∀ s, TotalSpace.mk' F (pushout.inl i j (i s)) (a (i s)) =
      TotalSpace.mk' F (pushout.inr i j (j s)) (b (j s))) :
    ∃ σ : ∀ m, E m, Continuous (fun m ↦ TotalSpace.mk' F m (σ m)) ∧
      (∀ x, σ (pushout.inl i j x) = a x) ∧ ∀ y, σ (pushout.inr i j y) = b y := by
  let H : C((pushout i j : CompHaus.{v₁}), TotalSpace F E) :=
    continuousMapPushoutDesc i j ⟨_, ha⟩ ⟨_, hb⟩ hab
  have hl (x : X) : H (pushout.inl i j x) = TotalSpace.mk' F _ (a x) :=
    continuousMapPushoutDesc_inl i j _ _ hab x
  have hr (y : Y) : H (pushout.inr i j y) = TotalSpace.mk' F _ (b y) :=
    continuousMapPushoutDesc_inr i j _ _ hab y
  have hσ (m : (pushout i j : CompHaus.{v₁})) : ∃ e : E m, TotalSpace.mk' F m e = H m := by
    obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := pushout_jointly_surjective i j m
    exacts [⟨a x, (hl x).symm⟩, ⟨b y, (hr y).symm⟩]
  choose σ hσ using hσ
  exact ⟨σ, H.continuous.congr fun m ↦ (hσ m).symm,
    fun x ↦ TotalSpace.mk_inj.1 ((hσ _).trans (hl x)),
    fun y ↦ TotalSpace.mk_inj.1 ((hσ _).trans (hr y))⟩

variable {𝕜 : Type v₂} [NontriviallyNormedField 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

variable (i j) in
/-- **Clutching frames.** For a clutching function `u ∈ GLₙ(C(S, 𝕜))`, a presentation of the bundle
`E` over `pushout i j` as the bundle glued from `X × 𝕜ⁿ` and `Y × 𝕜ⁿ` along `u`: continuous frames
of `E` along the two legs such that the vector with coordinates `v` in the frame at `i s` is the
vector with coordinates `u(s) v` in the frame at `j s`. -/
@[ext]
structure ClutchingFrames (u : GL n C(S, 𝕜)) (E : ↥(pushout i j) → Type v₃)
    [∀ m, AddCommGroup (E m)] [∀ m, Module 𝕜 (E m)] [∀ m, TopologicalSpace (E m)]
    [TopologicalSpace (TotalSpace (n → 𝕜) E)] where
  /-- The frame of `E` along the leg `X → pushout i j`. -/
  inl (x : X) : (n → 𝕜) ≃L[𝕜] E (pushout.inl i j x)
  /-- The frame of `E` along the leg `Y → pushout i j`. -/
  inr (y : Y) : (n → 𝕜) ≃L[𝕜] E (pushout.inr i j y)
  continuous_inl : Continuous fun q : X × (n → 𝕜) ↦
    TotalSpace.mk' (n → 𝕜) (pushout.inl i j q.1) (inl q.1 q.2)
  continuous_inr : Continuous fun q : Y × (n → 𝕜) ↦
    TotalSpace.mk' (n → 𝕜) (pushout.inr i j q.1) (inr q.1 q.2)
  mk_inl_eq_mk_inr (s : S) (v : n → 𝕜) :
    TotalSpace.mk' (n → 𝕜) (pushout.inl i j (i s)) (inl (i s) v) =
      TotalSpace.mk' (n → 𝕜) (pushout.inr i j (j s))
        (inr (j s) ((u : Matrix n n C(S, 𝕜)).map (FunLike.evalRingHom C(S, 𝕜) s) *ᵥ v))

namespace ClutchingFrames

variable {u : GL n C(S, 𝕜)} {E : ↥(pushout i j) → Type v₃}

section Total

variable [∀ m, AddCommGroup (E m)] [∀ m, Module 𝕜 (E m)] [∀ m, TopologicalSpace (E m)]
    [TopologicalSpace (TotalSpace (n → 𝕜) E)] (a : ClutchingFrames i j u E)

/-- Two vectors over the image of `s ∈ S`, given by coordinates in the two frames, agree exactly
when their coordinates correspond under `u(s)`. -/
theorem mk_inl_eq_mk_inr_iff (s : S) (v w : n → 𝕜) :
    TotalSpace.mk' (n → 𝕜) (pushout.inl i j (i s)) (a.inl (i s) v) =
        TotalSpace.mk' (n → 𝕜) (pushout.inr i j (j s)) (a.inr (j s) w) ↔
      (u : Matrix n n C(S, 𝕜)).map (FunLike.evalRingHom C(S, 𝕜) s) *ᵥ v = w := by
  rw [a.mk_inl_eq_mk_inr, TotalSpace.mk_inj, (a.inr (j s)).injective.eq_iff]

/-- The map from the disjoint union of the trivial bundles `X × 𝕜ⁿ` and `Y × 𝕜ⁿ` to the total space
of `E` that sends a point and a coordinate vector to the vector of `E` they describe. -/
def totalMap : (X × (n → 𝕜)) ⊕ (Y × (n → 𝕜)) → TotalSpace (n → 𝕜) E :=
  Sum.elim (fun q ↦ TotalSpace.mk' _ (pushout.inl i j q.1) (a.inl q.1 q.2))
    fun q ↦ TotalSpace.mk' _ (pushout.inr i j q.1) (a.inr q.1 q.2)

@[simp]
theorem totalMap_inl (q : X × (n → 𝕜)) :
    a.totalMap (.inl q) = TotalSpace.mk' _ (pushout.inl i j q.1) (a.inl q.1 q.2) :=
  (rfl)

@[simp]
theorem totalMap_inr (q : Y × (n → 𝕜)) :
    a.totalMap (.inr q) = TotalSpace.mk' _ (pushout.inr i j q.1) (a.inr q.1 q.2) :=
  (rfl)

/-- Every vector of `E` is described by coordinates in one of the two frames. -/
theorem surjective_totalMap : Function.Surjective a.totalMap := by
  rintro ⟨m, e⟩
  obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := pushout_jointly_surjective i j m
  · exact ⟨.inl (x, (a.inl x).symm e), by simp⟩
  · exact ⟨.inr (y, (a.inr y).symm e), by simp⟩

/-- **The total space of a clutched bundle is a quotient**: it carries the quotient topology of the
disjoint union of the two trivial bundles. -/
theorem isQuotientMap_totalMap [CompleteSpace 𝕜] [FiberBundle (n → 𝕜) E]
    [VectorBundle 𝕜 (n → 𝕜) E] : Topology.IsQuotientMap a.totalMap :=
  (isClosedMap_sumElim.2 ⟨isClosedMap_of_continuous_frame a.continuous_inl,
    isClosedMap_of_continuous_frame a.continuous_inr⟩).isQuotientMap
      (a.continuous_inl.sumElim a.continuous_inr) a.surjective_totalMap

end Total

section Unique

variable [CompleteSpace 𝕜] [∀ m, AddCommGroup (E m)] [∀ m, Module 𝕜 (E m)]
  [∀ m, TopologicalSpace (E m)]
  [TopologicalSpace (TotalSpace (n → 𝕜) E)] [FiberBundle (n → 𝕜) E] [VectorBundle 𝕜 (n → 𝕜) E]
  {E' : ↥(pushout i j) → Type*} [∀ m, AddCommGroup (E' m)] [∀ m, Module 𝕜 (E' m)]
  [∀ m, TopologicalSpace (E' m)] [TopologicalSpace (TotalSpace (n → 𝕜) E')]
  [FiberBundle (n → 𝕜) E'] [VectorBundle 𝕜 (n → 𝕜) E']

omit [CompleteSpace 𝕜] [FiberBundle (n → 𝕜) E] [VectorBundle 𝕜 (n → 𝕜) E]
  [FiberBundle (n → 𝕜) E'] [VectorBundle 𝕜 (n → 𝕜) E'] [Fintype n] [DecidableEq n]
  [TopologicalSpace (TotalSpace (n → 𝕜) E)] [TopologicalSpace (TotalSpace (n → 𝕜) E')] in
/-- If the frames `φ, φ'` of `E` and `ψ, ψ'` of `E'` have the same transition `k`, the homomorphisms
`ψ ∘ φ⁻¹` and `ψ' ∘ φ'⁻¹` from `E` to `E'` agree. -/
private theorem mk_comp_symm_eq_of_mk_eq {m m' : ↥(pushout i j)} {φ : (n → 𝕜) ≃L[𝕜] E m}
    {φ' : (n → 𝕜) ≃L[𝕜] E m'} {ψ : (n → 𝕜) ≃L[𝕜] E' m} {ψ' : (n → 𝕜) ≃L[𝕜] E' m'}
    {k : (n → 𝕜) → n → 𝕜}
    (hφ : ∀ v, TotalSpace.mk' (n → 𝕜) m (φ v) = TotalSpace.mk' (n → 𝕜) m' (φ' (k v)))
    (hψ : ∀ v, TotalSpace.mk' (n → 𝕜) m (ψ v) = TotalSpace.mk' (n → 𝕜) m' (ψ' (k v))) :
    TotalSpace.mk' ((n → 𝕜) →L[𝕜] (n → 𝕜)) (E := fun m ↦ E m →L[𝕜] E' m) m
        ((ψ : (n → 𝕜) →L[𝕜] E' m).comp (φ.symm : E m →L[𝕜] (n → 𝕜))) =
      TotalSpace.mk' ((n → 𝕜) →L[𝕜] (n → 𝕜)) (E := fun m ↦ E m →L[𝕜] E' m) m'
        ((ψ' : (n → 𝕜) →L[𝕜] E' m').comp (φ'.symm : E m' →L[𝕜] (n → 𝕜))) := by
  obtain rfl : m = m' := congrArg TotalSpace.proj (hφ 0)
  refine congrArg (TotalSpace.mk' _ m) (ContinuousLinearMap.ext fun e ↦ ?_)
  have h := TotalSpace.mk_inj.1 (hφ (φ.symm e))
  rw [ContinuousLinearEquiv.apply_symm_apply, ← φ'.symm_apply_eq] at h
  simpa [h] using TotalSpace.mk_inj.1 (hψ (φ.symm e))

/-- **Uniqueness of the clutched bundle.** Two vector bundles over the pushout with clutching frames
for the same clutching function `u` are isomorphic, by linear isomorphisms of the fibres that are
continuous in both directions on total spaces and carry the frames of the first bundle to those of
the second. -/
theorem exists_continuousLinearEquiv (a : ClutchingFrames i j u E)
    (a' : ClutchingFrames i j u E') :
    ∃ Φ : ∀ m, E m ≃L[𝕜] E' m,
      Continuous (fun p : TotalSpace (n → 𝕜) E ↦ TotalSpace.mk' (n → 𝕜) p.proj (Φ p.proj p.snd)) ∧
      Continuous (fun p : TotalSpace (n → 𝕜) E' ↦
        TotalSpace.mk' (n → 𝕜) p.proj ((Φ p.proj).symm p.snd)) ∧
      (∀ x v, Φ _ (a.inl x v) = a'.inl x v) ∧ ∀ y v, Φ _ (a.inr y v) = a'.inr y v := by
  have (m : ↥(pushout i j)) : IsTopologicalAddGroup (E' m) :=
    VectorBundle.isTopologicalAddGroup 𝕜 (n → 𝕜) E' m
  have (m : ↥(pushout i j)) : ContinuousSMul 𝕜 (E' m) :=
    VectorBundle.continuousSMul 𝕜 (n → 𝕜) E' m
  obtain ⟨A, -, hl, hr⟩ := exists_continuous_section_pushout (i := i) (j := j)
    (F := (n → 𝕜) →L[𝕜] (n → 𝕜)) (E := fun m ↦ E m →L[𝕜] E' m)
    (continuous_comp_symm_of_continuous_frame a.continuous_inl
      (ψ := fun x ↦ (a'.inl x : (n → 𝕜) →L[𝕜] E' _)) a'.continuous_inl)
    (continuous_comp_symm_of_continuous_frame a.continuous_inr
      (ψ := fun y ↦ (a'.inr y : (n → 𝕜) →L[𝕜] E' _)) a'.continuous_inr)
    fun s ↦ mk_comp_symm_eq_of_mk_eq (a.mk_inl_eq_mk_inr s) (a'.mk_inl_eq_mk_inr s)
  have hA (m) : ∃ e : E m ≃L[𝕜] E' m, (e : E m →L[𝕜] E' m) = A m := by
    obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := pushout_jointly_surjective i j m
    exacts [⟨(a.inl x).symm.trans (a'.inl x), (hl x).symm⟩,
      ⟨(a.inr y).symm.trans (a'.inr y), (hr y).symm⟩]
  choose Φ hΦ using hA
  have hΦl (x v) : Φ _ (a.inl x v) = a'.inl x v := by
    rw [← ContinuousLinearEquiv.coe_coe, hΦ, hl]; simp
  have hΦr (y v) : Φ _ (a.inr y v) = a'.inr y v := by
    rw [← ContinuousLinearEquiv.coe_coe, hΦ, hr]; simp
  refine ⟨Φ, a.isQuotientMap_totalMap.continuous_iff.2 ?_,
    a'.isQuotientMap_totalMap.continuous_iff.2 ?_, hΦl, hΦr⟩
  · refine a'.isQuotientMap_totalMap.continuous.congr ?_
    rintro (q | q)
    · rw [Function.comp_apply, totalMap_inl, totalMap_inl, hΦl]
    · rw [Function.comp_apply, totalMap_inr, totalMap_inr, hΦr]
  · refine a.isQuotientMap_totalMap.continuous.congr ?_
    rintro (q | q)
    · rw [Function.comp_apply, totalMap_inl, totalMap_inl, ← hΦl,
        ContinuousLinearEquiv.symm_apply_apply]
    · rw [Function.comp_apply, totalMap_inr, totalMap_inr, ← hΦr,
        ContinuousLinearEquiv.symm_apply_apply]

end Unique

end ClutchingFrames

end CompHaus
