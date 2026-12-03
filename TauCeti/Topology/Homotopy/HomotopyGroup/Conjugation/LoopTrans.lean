/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroupoid.HSpace
public import TauCeti.Topology.Homotopy.HomotopyGroup.Conjugation.Basic
import TauCeti.Topology.Homotopy.Path
import TauCeti.Topology.PathSpace.Loop

/-!
# Conjugating a concatenation of loops

Conjugation by a path `p` from `x` to `y`, `Path.conjLoop p ℓ = p⁻¹ ⬝ (ℓ ⬝ p)`, does not commute
with concatenation of loops on the nose: `p.conjLoop (ℓ₁ ⬝ ℓ₂)` runs along `p⁻¹`, `ℓ₁`, `ℓ₂` and
`p`, while `p.conjLoop ℓ₁ ⬝ p.conjLoop ℓ₂` runs back and forth along `p` between `ℓ₁` and `ℓ₂`.
Cancelling `p ⬝ p⁻¹` along the initial segments of `p`, after reassociating and inserting
constant paths, is a homotopy between the two maps `Ω X x × Ω X x → Ω X y`, and its trace is a
path class

`Path.conjLoopTransHom p ℓ₁ ℓ₂ : p.conjLoop (ℓ₁ ⬝ ℓ₂) ⟶ p.conjLoop ℓ₁ ⬝ p.conjLoop ℓ₂`

in the fundamental groupoid of `Ω X y`. Like the associator `Path.loopTransAssoc` of the loop
space, it is natural for products of path classes `u₁ ⋀ u₂` (`HSpace.pathHmul`)
(`Path.map_pathHmul_comp_conjLoopTransHom`): conjugation is a map of H-spaces up to this
comparison.

At the constant loop, conjugation sends `refl x` to `p⁻¹ ⬝ (refl ⬝ p)`, which is only contractible,
through the contraction `Path.conjLoopContraction p`. The comparison is coherent with these
contractions (`Path.conjLoopTransHom_refl_comp_pathHmul_comp_eqToHom`): comparing at the constant
loops and then contracting both conjugated constant loops side by side is contracting the conjugate
of `refl ⬝ refl`. This is a genuinely two-dimensional statement, since two paths of loops with the
same ends can differ by an element of `π₂(X, y)`. The proof observes that every loop involved runs
along `p` only: each path of loops is the image under `p : [0, 1] → X` of the same construction for
the identity path of `[0, 1]`, and there any two paths of loops with the same ends are homotopic,
through the straight line between them (`Path.homotopic_of_unitInterval`).

For caps of loops, which are path classes from a loop to the constant loop, these two facts say
that transporting caps along a path commutes with gluing them along a pair of pants
(`TauCeti.Floer.RawCap.transport_pantsGlue`).

## Main definitions

* `Path.conjLoopTransHom p ℓ₁ ℓ₂`: the comparison of the conjugate of `ℓ₁ ⬝ ℓ₂` with the
  concatenation of the conjugates.

## Main results

* `Path.map_pathHmul_comp_conjLoopTransHom`: the comparison is natural for products of path
  classes in the loop space.
* `Path.conjLoopTransHom_refl_comp_pathHmul_comp_eqToHom`: the comparison is coherent with the
  contractions of the conjugated constant loops.

## References

* A. Hatcher, *Algebraic Topology*, Section 4.1, on the action of paths on higher homotopy groups,
  and Section 3.C, on H-spaces.
-/

public section

noncomputable section

open CategoryTheory unitInterval
open scoped Topology Topology.Homotopy HSpaces

namespace Path

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-! ### The comparison homotopy -/

/-- Concatenating two loops at `x` and then conjugating by `p`. -/
private def conjLoopHmul (p : Path x y) : C(Ω X x × Ω X x, Ω X y) :=
  p.conjLoop.comp HSpace.hmul

/-- Conjugating two loops at `x` by `p` and then concatenating them. -/
private def hmulConjLoop (p : Path x y) : C(Ω X x × Ω X x, Ω X y) :=
  HSpace.hmul.comp (p.conjLoop.prodMap p.conjLoop)

/-- The loop `p⁻¹ ⬝ (ℓ₁ ⬝ (ℓ₂ ⬝ p))`. -/
private def conjLoopStep₁ (p : Path x y) : C(Ω X x × Ω X x, Ω X y) where
  toFun ℓ := p.symm.trans (ℓ.1.trans (ℓ.2.trans p))
  continuous_toFun := continuous_const.path_trans
    (continuous_fst.path_trans (continuous_snd.path_trans continuous_const))

/-- The loop `(p⁻¹ ⬝ ℓ₁) ⬝ (ℓ₂ ⬝ p)`. -/
private def conjLoopStep₂ (p : Path x y) : C(Ω X x × Ω X x, Ω X y) where
  toFun ℓ := (p.symm.trans ℓ.1).trans (ℓ.2.trans p)
  continuous_toFun := (continuous_const.path_trans continuous_fst).path_trans
    (continuous_snd.path_trans continuous_const)

/-- The loop `(p⁻¹ ⬝ (ℓ₁ ⬝ refl)) ⬝ (refl ⬝ (ℓ₂ ⬝ p))`. -/
private def conjLoopStep₃ (p : Path x y) : C(Ω X x × Ω X x, Ω X y) where
  toFun ℓ := (p.symm.trans (ℓ.1.trans (refl x))).trans ((refl x).trans (ℓ.2.trans p))
  continuous_toFun :=
    (continuous_const.path_trans (continuous_fst.path_trans continuous_const)).path_trans
      (continuous_const.path_trans (continuous_snd.path_trans continuous_const))

/-- Reassociating `(ℓ₁ ⬝ ℓ₂) ⬝ p` into `ℓ₁ ⬝ (ℓ₂ ⬝ p)` after `p⁻¹`. -/
private def conjLoopHomotopy₁ (p : Path x y) : (conjLoopHmul p).Homotopy (conjLoopStep₁ p) where
  toFun w := p.symm.trans ((transAssocHomotopy x x x y).symm (w.1, (w.2.1, w.2.2, p)))
  continuous_toFun := continuous_const.path_trans <|
    (transAssocHomotopy x x x y).symm.continuous.comp
      (continuous_fst.prodMk
        (continuous_snd.fst.prodMk (continuous_snd.snd.prodMk continuous_const)))
  map_zero_left ℓ := by simp [conjLoopHmul, HSpace.hmul]
  map_one_left ℓ := by simp [conjLoopStep₁]

/-- Reassociating `p⁻¹ ⬝ (ℓ₁ ⬝ (ℓ₂ ⬝ p))` into `(p⁻¹ ⬝ ℓ₁) ⬝ (ℓ₂ ⬝ p)`. -/
private def conjLoopHomotopy₂ (p : Path x y) : (conjLoopStep₁ p).Homotopy (conjLoopStep₂ p) where
  toFun w := transAssocHomotopy y x x y (w.1, (p.symm, w.2.1, w.2.2.trans p))
  continuous_toFun := (transAssocHomotopy y x x y).continuous.comp
      (continuous_fst.prodMk (continuous_const.prodMk
        (continuous_snd.fst.prodMk (continuous_snd.snd.path_trans continuous_const))))
  map_zero_left ℓ := by simp [conjLoopStep₁]
  map_one_left ℓ := by simp [conjLoopStep₂]

/-- Inserting constant paths after `ℓ₁` and before `ℓ₂ ⬝ p`. -/
private def conjLoopHomotopy₃ (p : Path x y) : (conjLoopStep₂ p).Homotopy (conjLoopStep₃ p) where
  toFun w := (p.symm.trans (delayReflRight (σ w.1) w.2.1)).trans
    (delayReflLeft (σ w.1) (w.2.2.trans p))
  continuous_toFun := (continuous_const.path_trans (continuous_delayReflRight.comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd.fst))).path_trans
    (continuous_delayReflLeft.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      (continuous_snd.snd.path_trans continuous_const)))
  map_zero_left ℓ := by simp [conjLoopStep₂, delayReflRight_one, delayReflLeft_one]
  map_one_left ℓ := by simp [conjLoopStep₃, delayReflRight_zero, delayReflLeft_zero]

/-- The family `(p⁻¹ ⬝ (ℓ₁ ⬝ r)) ⬝ (r⁻¹ ⬝ (ℓ₂ ⬝ p))` along the initial segments `r` of `p`. -/
private def hmulInitSegFamily (p : Path x y) (a : I) (ℓ : Ω X x × Ω X x) : Ω X y :=
  (p.symm.trans (ℓ.1.trans (p.initialSegmentFamily a))).trans
    ((p.initialSegmentFamily a).symm.trans (ℓ.2.trans p))

private theorem continuous_hmulInitSegFamily (p : Path x y) :
    Continuous fun w : I × (Ω X x × Ω X x) => hmulInitSegFamily p w.1 w.2 := by
  have hr : Continuous ↿fun w : I × (Ω X x × Ω X x) => p.initialSegmentFamily w.1 :=
    (continuous_initialSegmentFamily_uncurry p).comp (continuous_fst.fst.prodMk continuous_snd)
  have hℓ₁ : Continuous ↿fun w : I × (Ω X x × Ω X x) => w.2.1 :=
    continuous_eval.comp (continuous_fst.snd.fst.prodMk continuous_snd)
  have hℓ₂ : Continuous ↿fun w : I × (Ω X x × Ω X x) => w.2.2 :=
    continuous_eval.comp (continuous_fst.snd.snd.prodMk continuous_snd)
  have hp : Continuous ↿fun _ : I × (Ω X x × Ω X x) => p := p.continuous.comp continuous_snd
  have hps : Continuous ↿fun _ : I × (Ω X x × Ω X x) => p.symm :=
    p.symm.continuous.comp continuous_snd
  refine continuous_uncurry_iff.1 ?_
  exact trans_continuous_family _ (trans_continuous_family _ hps _
    (trans_continuous_family _ hℓ₁ _ hr)) _ (trans_continuous_family _
      (symm_continuous_family _ hr) _ (trans_continuous_family _ hℓ₂ _ hp))

/-- Inserting the initial segments `r` of `p` and their reverses in place of the constant paths. -/
private def conjLoopHomotopy₄ (p : Path x y) : (conjLoopStep₃ p).Homotopy (hmulConjLoop p) where
  toFun w := hmulInitSegFamily p w.1 w.2
  continuous_toFun := continuous_hmulInitSegFamily p
  map_zero_left ℓ := by
    ext t
    simp [hmulInitSegFamily, conjLoopStep₃, trans_apply]
  map_one_left ℓ := by
    ext t
    simp [hmulInitSegFamily, hmulConjLoop, HSpace.hmul, trans_apply]

/-- The homotopy from `(ℓ₁, ℓ₂) ↦ p⁻¹ ⬝ ((ℓ₁ ⬝ ℓ₂) ⬝ p)` to
`(ℓ₁, ℓ₂) ↦ (p⁻¹ ⬝ (ℓ₁ ⬝ p)) ⬝ (p⁻¹ ⬝ (ℓ₂ ⬝ p))`. -/
private def conjLoopHmulHomotopy (p : Path x y) : (conjLoopHmul p).Homotopy (hmulConjLoop p) :=
  (conjLoopHomotopy₁ p).trans
    ((conjLoopHomotopy₂ p).trans ((conjLoopHomotopy₃ p).trans (conjLoopHomotopy₄ p)))

/-- **Conjugation of a concatenation of loops**: the path class in `Ω X y` from
`p.conjLoop (ℓ₁ ⬝ ℓ₂)` to `p.conjLoop ℓ₁ ⬝ p.conjLoop ℓ₂`, the trace of a homotopy, continuous in
the two loops, which cancels `p ⬝ p⁻¹` between the two conjugated loops. -/
def conjLoopTransHom (p : Path x y) (ℓ₁ ℓ₂ : Ω X x) :
    (⟨p.conjLoop (ℓ₁.trans ℓ₂)⟩ : FundamentalGroupoid (Ω X y)) ⟶
      ⟨(p.conjLoop ℓ₁).trans (p.conjLoop ℓ₂)⟩ :=
  ⟦(conjLoopHmulHomotopy p).evalAt (ℓ₁, ℓ₂)⟧

/-- **Naturality of the comparison**: for path classes `u₁` and `u₂` in the loop space, conjugating
their product `u₁ ⋀ u₂` and then comparing is comparing and then taking the product of their
conjugates. -/
theorem map_pathHmul_comp_conjLoopTransHom (p : Path x y) {ℓ₁ ℓ₂ m₁ m₂ : Ω X x}
    (u₁ : (⟨ℓ₁⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨m₁⟩)
    (u₂ : (⟨ℓ₂⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨m₂⟩) :
    (FundamentalGroupoid.map p.conjLoop).map (HSpace.pathHmul u₁ u₂) ≫ p.conjLoopTransHom m₁ m₂ =
      p.conjLoopTransHom ℓ₁ ℓ₂ ≫
        HSpace.pathHmul ((FundamentalGroupoid.map p.conjLoop).map u₁)
          ((FundamentalGroupoid.map p.conjLoop).map u₂) := by
  induction u₁ using Path.Homotopic.Quotient.ind with | mk u₁ =>
  induction u₂ using Path.Homotopic.Quotient.ind with | mk u₂ =>
  have h := (FundamentalGroupoidFunctor.homotopicMapsNatIso (conjLoopHmulHomotopy p)).naturality
    (X := ⟨(ℓ₁, ℓ₂)⟩) (Y := ⟨(m₁, m₂)⟩) (Path.Homotopic.Quotient.mk (u₁.prod u₂))
  simp only [FundamentalGroupoid.map_map, ← Path.Homotopic.Quotient.mk_map,
    FundamentalGroupoidFunctor.homotopicMapsNatIso_app] at h ⊢
  rw [HSpace.pathHmul_mk, HSpace.pathHmul_mk, ← Path.Homotopic.Quotient.mk_map]
  -- both sides are the images of the product path under the two maps of pairs of loops, which
  -- agree pointwise with `conjLoopHmul p` and `hmulConjLoop p` by definition
  have h₁ : ((u₁.prod u₂).map HSpace.hmul.continuous).map p.conjLoop.continuous =
      (u₁.prod u₂).map (conjLoopHmul p).continuous := Path.ext rfl
  have h₂ : ((u₁.map p.conjLoop.continuous).prod (u₂.map p.conjLoop.continuous)).map
      HSpace.hmul.continuous = (u₁.prod u₂).map (hmulConjLoop p).continuous := Path.ext rfl
  rw [h₁, h₂]
  exact h

/-! ### Coherence with the contractions of the conjugated constant loops -/

section Transfer

/-! Each construction above only depends on the points of the paths it is built from, so it
commutes with composing all of them with one map `f`. Mathlib has no evaluation lemma for
`Path.extend` outside `[0, 1]`: the transfer through it unfolds the definition, which evaluates
the given path at one point. -/

variable {Z : Type*} [TopologicalSpace Z] (f : Z → X)

/-- If two paths are pointwise the images under `f` of two paths, their concatenation is pointwise
the image of the concatenation. -/
theorem trans_apply_of_apply {a b c : X} {a' b' c' : Z} {γ : Path a b} {γ' : Path b c}
    {δ : Path a' b'} {δ' : Path b' c'} (h : ∀ t, γ t = f (δ t)) (h' : ∀ t, γ' t = f (δ' t))
    (t : I) : (γ.trans γ') t = f ((δ.trans δ') t) := by
  rw [trans_apply, trans_apply]
  split_ifs
  exacts [h _, h' _]

/-- If a path is pointwise the image under `f` of a path, its reverse is pointwise the image of the
reverse. -/
theorem symm_apply_of_apply {a b : X} {a' b' : Z} {γ : Path a b} {δ : Path a' b'}
    (h : ∀ t, γ t = f (δ t)) (t : I) : γ.symm t = f (δ.symm t) := by
  rw [symm_apply, symm_apply]
  exact h _

/-- A constant path at the image under `f` of a point is pointwise the image of the constant path
at that point. -/
theorem refl_apply_of_apply {a : X} {a' : Z} (h : a = f a') (t : I) :
    refl a t = f (refl a' t) := by
  rw [refl_apply, refl_apply]
  exact h

private theorem extend_apply_of_apply {a b : X} {a' b' : Z} {γ : Path a b} {δ : Path a' b'}
    (h : ∀ t, γ t = f (δ t)) (u : ℝ) : γ.extend u = f (δ.extend u) :=
  h _

private theorem reparam_eval_apply_of_apply {a b : X} {a' b' : Z} {γ : Path a b}
    {δ : Path a' b'} (h : ∀ t, γ t = f (δ t)) {φ : I → I} (hφ : Continuous φ) (hφ₀ : φ 0 = 0)
    (hφ₁ : φ 1 = 1) (s t : I) :
    (Homotopy.reparam γ φ hφ hφ₀ hφ₁).eval s t =
      f ((Homotopy.reparam δ φ hφ hφ₀ hφ₁).eval s t) := by
  simp only [Homotopy.eval_apply, ContinuousMap.Homotopy.curry_apply,
    ContinuousMap.HomotopyWith.coe_toHomotopy, Homotopy.reparam_apply]
  exact extend_apply_of_apply f h _

private theorem delayReflRight_apply_of_apply {a b : X} {a' b' : Z} {γ : Path a b}
    {δ : Path a' b'} (h : ∀ t, γ t = f (δ t)) (θ t : I) :
    delayReflRight θ γ t = f (delayReflRight θ δ t) := by
  rw [delayReflRight_apply, delayReflRight_apply]
  exact h _

private theorem delayReflLeft_apply_of_apply {a b : X} {a' b' : Z} {γ : Path a b}
    {δ : Path a' b'} (h : ∀ t, γ t = f (δ t)) (θ t : I) :
    delayReflLeft θ γ t = f (delayReflLeft θ δ t) := by
  rw [delayReflLeft_apply, delayReflLeft_apply]
  exact h _

/-- If a path `p` is pointwise the image under `f` of a path `p'`, the tail of `p` from time `a` is
pointwise the image of the tail of `p'`. -/
private theorem cast_subpath_apply_of_apply {a b c : X} {a' b' c' : Z} {p : Path a b}
    {p' : Path a' b'} (h : ∀ t, p t = f (p' t)) (r : I) {hc : c = p 1} {hc' : c' = p' 1} (t : I) :
    (p.subpath r 1).cast rfl hc t = f ((p'.subpath r 1).cast rfl hc' t) := by
  simp [h]

/-- If a path `p` is pointwise the image under `f` of a path `p'`, every loop of the contraction
`Path.conjLoopContraction p` is pointwise the image of the corresponding loop for `p'`. -/
theorem conjLoopContraction_apply_of_apply {a b : X} {a' b' : Z} {p : Path a b} {p' : Path a' b'}
    (h : ∀ t, p t = f (p' t)) (r t : I) :
    p.conjLoopContraction r t = f (p'.conjLoopContraction r t) := by
  rw [conjLoopContraction_apply, conjLoopContraction_apply]
  exact trans_apply_of_apply f (symm_apply_of_apply f (cast_subpath_apply_of_apply f h r))
    (trans_apply_of_apply f (refl_apply_of_apply f (h r)) (cast_subpath_apply_of_apply f h r)) t

/-- If a path `p` and a loop `ℓ` are pointwise the images under `f` of a path `p'` and a loop `ℓ'`,
the conjugate of `ℓ` by `p` is pointwise the image of the conjugate of `ℓ'` by `p'`. -/
theorem conjLoop_apply_of_apply {a b : X} {a' b' : Z} {p : Path a b} {p' : Path a' b'}
    {ℓ : Ω X a} {ℓ' : Ω Z a'} (h : ∀ t, p t = f (p' t)) (hℓ : ∀ t, ℓ t = f (ℓ' t)) (t : I) :
    p.conjLoop ℓ t = f (p'.conjLoop ℓ' t) := by
  rw [conjLoop_apply, conjLoop_apply]
  exact trans_apply_of_apply f (symm_apply_of_apply f h) (trans_apply_of_apply f hℓ h) t

/-- If a free homotopy of loops `F` is pointwise the image under `f` of a free homotopy of loops
`G`, every loop of the conjugated homotopy `F.conjLoopPath` is pointwise the image of the
corresponding loop of `G.conjLoopPath`. -/
theorem _root_.ContinuousMap.HomotopyWith.conjLoopPath_apply_of_apply {a b : X} {a' b' : Z}
    {γ₀ : Ω X a} {γ₁ : Ω X b} {γ₀' : Ω Z a'} {γ₁' : Ω Z b'}
    {F : ContinuousMap.HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1}
    {G : ContinuousMap.HomotopyWith γ₀'.toContinuousMap γ₁'.toContinuousMap fun g => g 0 = g 1}
    (h : ∀ q, F q = f (G q)) (r t : I) : F.conjLoopPath r t = f (G.conjLoopPath r t) := by
  have hσ (s : I) : F.basepointPath s = f (G.basepointPath s) := by
    simp [h]
  rw [ContinuousMap.HomotopyWith.conjLoopPath_apply, ContinuousMap.HomotopyWith.conjLoopPath_apply]
  exact trans_apply_of_apply f (symm_apply_of_apply f (cast_subpath_apply_of_apply f hσ r))
    (trans_apply_of_apply f (fun t ↦ by simp [h]) (cast_subpath_apply_of_apply f hσ r)) t

end Transfer

private theorem refl_apply_eq_apply_refl_zero (p : Path x y) (t : I) : refl x t = p (refl 0 t) :=
  refl_apply_of_apply p p.source.symm t

private theorem conjLoopHomotopy₁_apply {a b : X} (q : Path a b)
    (w : I × (Ω X a × Ω X a)) :
    conjLoopHomotopy₁ q w =
      q.symm.trans ((transAssocHomotopy a a a b).symm (w.1, (w.2.1, w.2.2, q))) :=
  (rfl)

private theorem conjLoopHomotopy₂_apply {a b : X} (q : Path a b)
    (w : I × (Ω X a × Ω X a)) :
    conjLoopHomotopy₂ q w = transAssocHomotopy b a a b (w.1, (q.symm, w.2.1, w.2.2.trans q)) :=
  (rfl)

private theorem conjLoopHomotopy₁_refl_apply (p : Path x y) (w t : I) :
    conjLoopHomotopy₁ p (w, (refl x, refl x)) t =
      p (conjLoopHomotopy₁ Path.id (w, (refl 0, refl 0)) t) := by
  simp only [conjLoopHomotopy₁_apply, ContinuousMap.Homotopy.symm_apply,
    transAssocHomotopy_apply, reparamHomotopy_apply]
  exact trans_apply_of_apply p (symm_apply_of_apply p fun _ => rfl)
    (reparam_eval_apply_of_apply p (trans_apply_of_apply p (refl_apply_eq_apply_refl_zero p)
      (trans_apply_of_apply p (refl_apply_eq_apply_refl_zero p) fun _ => rfl)) _ _ _ _) t

private theorem conjLoopHomotopy₂_refl_apply (p : Path x y) (w t : I) :
    conjLoopHomotopy₂ p (w, (refl x, refl x)) t =
      p (conjLoopHomotopy₂ Path.id (w, (refl 0, refl 0)) t) := by
  simp only [conjLoopHomotopy₂_apply, transAssocHomotopy_apply, reparamHomotopy_apply]
  exact reparam_eval_apply_of_apply p (trans_apply_of_apply p (symm_apply_of_apply p fun _ => rfl)
    (trans_apply_of_apply p (refl_apply_eq_apply_refl_zero p)
      (trans_apply_of_apply p (refl_apply_eq_apply_refl_zero p) fun _ => rfl))) _ _ _ _ t

private theorem conjLoopHomotopy₃_refl_apply (p : Path x y) (w t : I) :
    conjLoopHomotopy₃ p (w, (refl x, refl x)) t =
      p (conjLoopHomotopy₃ Path.id (w, (refl 0, refl 0)) t) :=
  trans_apply_of_apply p (trans_apply_of_apply p (symm_apply_of_apply p fun _ => rfl)
    (delayReflRight_apply_of_apply p (refl_apply_eq_apply_refl_zero p) _))
    (delayReflLeft_apply_of_apply p (trans_apply_of_apply p (refl_apply_eq_apply_refl_zero p)
      fun _ => rfl) _) t

private theorem conjLoopHomotopy₄_refl_apply (p : Path x y) (w t : I) :
    conjLoopHomotopy₄ p (w, (refl x, refl x)) t =
      p (conjLoopHomotopy₄ Path.id (w, (refl 0, refl 0)) t) := by
  have hr : ∀ s, p.initialSegmentFamily w s = p (Path.id.initialSegmentFamily w s) := by
    intro s
    simp only [initialSegmentFamily_apply]
    exact extend_apply_of_apply p (fun _ => rfl) _
  exact trans_apply_of_apply p (trans_apply_of_apply p (symm_apply_of_apply p fun _ => rfl)
    (trans_apply_of_apply p (refl_apply_eq_apply_refl_zero p) hr))
    (trans_apply_of_apply p (symm_apply_of_apply p hr)
      (trans_apply_of_apply p (refl_apply_eq_apply_refl_zero p) fun _ => rfl)) t

private theorem conjLoopHmulHomotopy_refl_apply (p : Path x y) (w t : I) :
    conjLoopHmulHomotopy p (w, (refl x, refl x)) t =
      p (conjLoopHmulHomotopy Path.id (w, (refl 0, refl 0)) t) := by
  simp only [conjLoopHmulHomotopy, ContinuousMap.Homotopy.trans_apply]
  split_ifs
  exacts [conjLoopHomotopy₁_refl_apply p _ t, conjLoopHomotopy₂_refl_apply p _ t,
    conjLoopHomotopy₃_refl_apply p _ t, conjLoopHomotopy₄_refl_apply p _ t]

private theorem conjLoopContraction_apply_eq_apply_id (p : Path x y) (a t : I) :
    p.conjLoopContraction a t = p (Path.id.conjLoopContraction a t) := by
  rw [conjLoopContraction_apply, conjLoopContraction_apply]
  exact trans_apply_of_apply p (symm_apply_of_apply p fun _ => rfl)
    (trans_apply_of_apply p (fun _ => rfl) fun _ => rfl) t

/-- A loop at `y` that is pointwise the image under `p` of a loop in `[0, 1]` is its image under
the induced map of loop spaces. -/
private theorem eq_loopMap_of_apply (p : Path x y) {ℓ : Ω X y} {m : Ω I 1}
    (h : ∀ t, ℓ t = p (m t)) : ℓ = p.toContinuousMap.loopMap p.target m :=
  Path.ext (funext fun t => (h t).trans (ContinuousMap.loopMap_apply _ _ m t).symm)

/-- **Images of homotopic paths are homotopic.** Two paths `A` and `B` in `Y` with common ends are
homotopic once they are pointwise the images under a continuous map `Φ` of two homotopic paths
`A'` and `B'` in `Z` with common ends. -/
theorem homotopic_of_apply_of_homotopic {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (Φ : C(Z, Y)) {ℓ₀ ℓ₁ : Y} {A B : Path ℓ₀ ℓ₁} {m₀ m₁ : Z} {A' B' : Path m₀ m₁}
    (hA : ∀ a, A a = Φ (A' a)) (hB : ∀ a, B a = Φ (B' a)) (h : A'.Homotopic B') :
    A.Homotopic B := by
  obtain rfl : ℓ₀ = Φ m₀ := by rw [← A.source, hA, A'.source]
  obtain rfl : ℓ₁ = Φ m₁ := by rw [← A.target, hA, A'.target]
  obtain rfl : A = A'.map Φ.continuous := Path.ext (funext hA)
  obtain rfl : B = B'.map Φ.continuous := Path.ext (funext hB)
  exact h.map Φ

/-- Two paths between the same two loops at `y` are homotopic once they are the images under `p`
of two paths between the same two loops in `[0, 1]`. -/
private theorem homotopic_of_apply_eq_apply (p : Path x y) {ℓ₀ ℓ₁ : Ω X y} (A B : Path ℓ₀ ℓ₁)
    {m₀ m₁ : Ω I 1} (A' B' : Path m₀ m₁) (hA : ∀ a, A a = p.toContinuousMap.loopMap p.target (A' a))
    (hB : ∀ a, B a = p.toContinuousMap.loopMap p.target (B' a)) : A.Homotopic B :=
  homotopic_of_apply_of_homotopic _ hA hB (homotopic_of_unitInterval A' B')

/-- The constant path at `ℓ`, ending at a loop `ℓ'` equal to `ℓ`. -/
private def constPath {Y : Type*} [TopologicalSpace Y] {ℓ ℓ' : Y} (h : ℓ = ℓ') : Path ℓ ℓ' :=
  (Path.refl ℓ).cast rfl h.symm

private theorem constPath_apply {Y : Type*} [TopologicalSpace Y] {ℓ ℓ' : Y} (h : ℓ = ℓ')
    (a : I) : constPath h a = ℓ :=
  (rfl)

private theorem mk_constPath {Y : Type*} [TopologicalSpace Y] {ℓ ℓ' : Y} (h : ℓ = ℓ') :
    (Homotopic.Quotient.mk (constPath h) : (⟨ℓ⟩ : FundamentalGroupoid Y) ⟶ ⟨ℓ'⟩) =
      eqToHom (congrArg FundamentalGroupoid.mk h) :=
  Homotopic.Quotient.mk_eq_eqToHom_of_forall_apply_eq _ fun _ => rfl

/-- **Coherence of the comparison with the contractions of the conjugated constant loops.**
Comparing the conjugate of `refl ⬝ refl` with the concatenation of two conjugated constant loops,
then contracting both of them along `Path.conjLoopContraction p` side by side, is the same path
class as identifying `refl ⬝ refl` with `refl` and contracting its conjugate. -/
theorem conjLoopTransHom_refl_comp_pathHmul_comp_eqToHom (p : Path x y) :
    p.conjLoopTransHom (refl x) (refl x) ≫
        HSpace.pathHmul (Homotopic.Quotient.mk p.conjLoopContraction)
          (Homotopic.Quotient.mk p.conjLoopContraction) ≫
          eqToHom (congrArg FundamentalGroupoid.mk HSpace.hmul_e_e) =
      (FundamentalGroupoid.map p.conjLoop).map
          (eqToHom (congrArg FundamentalGroupoid.mk HSpace.hmul_e_e)) ≫
        Homotopic.Quotient.mk p.conjLoopContraction := by
  have h₁ := HSpace.pathHmul_mk p.conjLoopContraction p.conjLoopContraction
  have h₂ := (mk_constPath (HSpace.hmul_e_e (X := Ω X y))).symm
  have h₃ := (eqToHom_map (FundamentalGroupoid.map p.conjLoop)
    (congrArg FundamentalGroupoid.mk (HSpace.hmul_e_e (X := Ω X x)))).trans
    (mk_constPath (congrArg p.conjLoop (HSpace.hmul_e_e (X := Ω X x)))).symm
  simp only [h₃, conjLoopTransHom]
  -- `rw` cannot rewrite `h₁` and `h₂`: their objects are those of the goal only after unfolding
  -- the H-space structure of the loop space, `refl ⋀ refl = refl ⬝ refl`
  erw [h₁, h₂]
  -- every path of loops in the goal is the image under `p` of the same path for `Path.id`
  refine Path.Homotopic.Quotient.eq.2 (homotopic_of_apply_eq_apply p _ _
    (((conjLoopHmulHomotopy Path.id).evalAt (refl 0, refl 0)).trans
      (((Path.id.conjLoopContraction.prod Path.id.conjLoopContraction).map
        HSpace.hmul.continuous).trans (constPath (HSpace.hmul_e_e (X := Ω I 1)))))
    ((constPath (congrArg Path.id.conjLoop (HSpace.hmul_e_e (X := Ω I 0)))).trans
      Path.id.conjLoopContraction) ?_ ?_)
  · refine trans_apply_of_apply (p.toContinuousMap.loopMap p.target)
      (fun a => eq_loopMap_of_apply p (conjLoopHmulHomotopy_refl_apply p a))
      (trans_apply_of_apply (p.toContinuousMap.loopMap p.target)
        (fun a => eq_loopMap_of_apply p fun t => ?_) (fun _ => eq_loopMap_of_apply p fun t => ?_))
    · exact trans_apply_of_apply p (conjLoopContraction_apply_eq_apply_id p a)
        (conjLoopContraction_apply_eq_apply_id p a) t
    · exact trans_apply_of_apply p (refl_apply_of_apply p p.target.symm)
        (refl_apply_of_apply p p.target.symm) t
  · refine trans_apply_of_apply (p.toContinuousMap.loopMap p.target)
      (fun a => eq_loopMap_of_apply p fun t => ?_)
      (fun a => eq_loopMap_of_apply p (conjLoopContraction_apply_eq_apply_id p a))
    refine (congrArg (fun ℓ : Ω X y => ℓ t) (constPath_apply _ a)).trans ?_
    rw [constPath_apply, conjLoop_apply, conjLoop_apply]
    exact trans_apply_of_apply p (symm_apply_of_apply p fun _ => rfl)
      (trans_apply_of_apply p (trans_apply_of_apply p (refl_apply_eq_apply_refl_zero p)
        (refl_apply_eq_apply_refl_zero p)) fun _ => rfl) t

end Path
