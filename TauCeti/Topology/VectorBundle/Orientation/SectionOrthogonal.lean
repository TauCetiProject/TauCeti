/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Orientation.EulerClass
public import TauCeti.Topology.VectorBundle.Orientation.Transverse
public import TauCeti.Topology.VectorBundle.Subbundle.Orthogonal
import TauCeti.Topology.VectorBundle.Orientation.FiberwiseEquiv

/-!
# The Euler class of the orthogonal complement of a section

Let `E → X` be a real vector bundle of rank `n + 2` with fibre inner products and an orientation
`s`, and let `V` be a continuous nowhere vanishing section. The orthogonal complements
`V^⊥ = (ℝ V x)^⊥` form a subbundle of rank `n + 1`
(`TauCeti.hasLocalSubbundleFrames_orthogonal_span_singleton`), oriented so that `f₀, …, fₙ` is a
positive basis of `V^⊥` exactly when `V, f₀, …, fₙ` is a positive basis of `E`
(`TauCeti.VectorBundleOrientation.transverse`). This file defines its Euler class

`e(V^⊥) ∈ Hⁿ⁺¹(X; ℤ)`, `TauCeti.VectorBundleOrientation.orthogonalEulerClass`.

For the tangent bundle of an oriented Riemannian three-manifold, `V^⊥` is the oriented plane field
orthogonal to the vector field `V`, and `e(V^⊥) ∈ H²` is its first Chern class.

The class is computed by any model of the oriented bundle `V^⊥`
(`TauCeti.VectorBundleOrientation.eulerClass_eq_orthogonalEulerClass`): if `E'` is an oriented
bundle of rank `n + 1` with a continuous family of linear isomorphisms `E' x ≃ (ℝ V x)^⊥` matching
the orientations, then `e(E') = e(V^⊥)`. So `e(V^⊥)` depends only on the direction of `V`
(`TauCeti.VectorBundleOrientation.orthogonalEulerClass_eq_of_sameRay`), and since `(-V)^⊥` is
`V^⊥` with the opposite orientation, `e((-V)^⊥) = -e(V^⊥)`
(`TauCeti.VectorBundleOrientation.orthogonalEulerClass_neg_section`). It vanishes when `E` has a
second section nowhere proportional to `V`
(`TauCeti.VectorBundleOrientation.orthogonalEulerClass_eq_zero_of_linearIndependent`), whose
projection to `V^⊥` has no zeros.

The model fibre of `V^⊥` is `Fin (n + 1) → ℝ`, a type in the lowest universe, and the Euler class
is defined for a base in the universe of the model fibre, so the base `X` is a type in the lowest
universe.

## Main definitions

* `TauCeti.VectorBundleOrientation.orthogonalEulerClass`: the Euler class of the oriented orthogonal
  complement of a nowhere vanishing section.

## Main results

* `TauCeti.VectorBundleOrientation.eulerClass_eq_orthogonalEulerClass`: it is the Euler class of
  every oriented bundle isomorphic to the orthogonal complement.
* `TauCeti.VectorBundleOrientation.orthogonalEulerClass_eq_of_sameRay`: it depends only on the
  direction of the section.
* `TauCeti.VectorBundleOrientation.orthogonalEulerClass_neg_section`,
  `TauCeti.VectorBundleOrientation.orthogonalEulerClass_neg`: reversing the section or the
  orientation of `E` negates it.
* `TauCeti.VectorBundleOrientation.orthogonalEulerClass_eq_zero_of_linearIndependent`: it vanishes
  if there is a second section, nowhere proportional to the first.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9 (the Euler class and its behaviour under orientation reversal).
-/

public section

noncomputable section

open Bundle Module

namespace TauCeti.VectorBundleOrientation

variable {X : Type} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] {n : ℕ} (s : VectorBundleOrientation F E (Fin (n + 2)))
  {V W : ∀ x, E x}
  (hV : Continuous fun x ↦ (⟨x, V x⟩ : TotalSpace F E)) (hV₀ : ∀ x, V x ≠ 0)
  (hW : Continuous fun x ↦ (⟨x, W x⟩ : TotalSpace F E)) (hW₀ : ∀ x, W x ≠ 0)
  (hF : finrank ℝ F = n + 2)

/-- A nonzero vector is not orthogonal to itself. -/
private theorem notMem_orthogonal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {v : H} (hv : v ≠ 0) : v ∉ (ℝ ∙ v)ᗮ := fun h ↦
  hv (inner_self_eq_zero.1 (Submodule.mem_orthogonal_singleton_iff_inner_right.1 h))

/-- **The Euler class of the oriented orthogonal complement of a section.** For a continuous nowhere
vanishing section `V` of an oriented bundle `E` of rank `n + 2`, the class `e(V^⊥) ∈ Hⁿ⁺¹(X; ℤ)` of
the subbundle of orthogonal complements `(ℝ V x)^⊥`, oriented so that `f₀, …, fₙ` is positive
exactly when `V, f₀, …, fₙ` is a positive basis of `E`. -/
def orthogonalEulerClass :
    (TopCat.of X).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (n + 1) :=
  haveI : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  letI := subbundleTopology F (F' := Fin (n + 1) → ℝ) fun x ↦ (ℝ ∙ V x)ᗮ
  haveI hS := hasLocalSubbundleFrames_orthogonal_span_singleton (𝕜 := ℝ) hV hV₀ hF
  letI := hS.fiberBundle
  haveI := hS.vectorBundle
  (transverse (F' := Fin (n + 1) → ℝ) hF (finrank_fin_fun ℝ)
    (isEmbedding_totalSpace_subbundle F _ _).continuous s hV
    fun x ↦ notMem_orthogonal (hV₀ x)).eulerClass (finrank_fin_fun ℝ)

section Model

variable {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {E' : X → Type}
  [TopologicalSpace (TotalSpace F' E')] [∀ x, AddCommGroup (E' x)] [∀ x, Module ℝ (E' x)]
  [∀ x, TopologicalSpace (E' x)] [FiberBundle F' E'] [VectorBundle ℝ F' E']

/-- **Every model of the oriented orthogonal complement computes its Euler class.** Let `E'` be a
bundle of rank `n + 1` with an orientation `s'`, and `φ x : E' x ≃ (ℝ V x)^⊥` linear isomorphisms,
continuous as a map of total spaces into that of `E`. Suppose that over every point some positive
basis `b` of `E' x` gives a positive basis `v, φ b₀, …, φ bₙ` of `E x`, with `v` pointing in the
direction of `V x`. Then `e(E') = e(V^⊥)`. -/
theorem eulerClass_eq_orthogonalEulerClass (s' : VectorBundleOrientation F' E' (Fin (n + 1)))
    (hF' : finrank ℝ F' = n + 1) (φ : ∀ x, E' x ≃ₗ[ℝ] (ℝ ∙ V x)ᗮ)
    (hφ : Continuous fun v : TotalSpace F' E' ↦
      TotalSpace.mk' F v.proj (φ v.proj v.snd : E v.proj))
    (h : ∀ x, ∃ (b : Basis (Fin (n + 1)) ℝ (E' x)) (c : Basis (Fin (n + 2)) ℝ (E x)),
      b.orientation = s' x ∧ c.orientation = s x ∧ SameRay ℝ (V x) (c 0) ∧
        ∀ i, c i.succ = φ x (b i)) :
    s'.eulerClass hF' = s.orthogonalEulerClass hV hV₀ hF := by
  have : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  have : FiniteDimensional ℝ F' := .of_finrank_eq_succ hF'
  let := subbundleTopology F (F' := Fin (n + 1) → ℝ) fun x ↦ (ℝ ∙ V x)ᗮ
  have hS := hasLocalSubbundleFrames_orthogonal_span_singleton (𝕜 := ℝ) hV hV₀ hF
  let := hS.fiberBundle
  have := hS.vectorBundle
  have hι := isEmbedding_totalSpace_subbundle F (Fin (n + 1) → ℝ) fun x ↦ (ℝ ∙ V x)ᗮ
  have (x : X) : FiniteDimensional ℝ (E' x) := VectorBundle.finiteDimensional ℝ F' E' x
  have : ∀ x, IsTopologicalAddGroup (E' x) := VectorBundle.isTopologicalAddGroup ℝ F' E'
  have : ∀ x, ContinuousSMul ℝ (E' x) := VectorBundle.continuousSMul ℝ F' E'
  have (x : X) : T2Space (E' x) :=
    ((trivializationAt F' E' x).continuousLinearEquivAt ℝ x
      (FiberBundle.mem_baseSet_trivializationAt' x)).toHomeomorph.symm.t2Space
  refine eulerClass_eq_of_fiberwise _ (finrank_fin_fun ℝ) s' hF'
    (φ := fun x ↦ (φ x).toContinuousLinearEquiv) (hι.continuous_iff.2 hφ) fun x ↦ ?_
  obtain ⟨b, c, hb, hc, hray, hcb⟩ := h x
  have hE := (VectorBundle.finrank_eq ℝ F E x).trans hF
  have hVx : finrank ℝ (ℝ ∙ V x)ᗮ = n + 1 := (φ x).finrank_eq.symm.trans
    ((VectorBundle.finrank_eq ℝ F' E' x).trans hF')
  -- The first vector `c 0` is a multiple of `V x`, so it is not orthogonal to `V x`.
  have hc₀ : c 0 ∉ (ℝ ∙ V x)ᗮ := by
    obtain ⟨r, hr, hrc⟩ := hray.exists_pos_left (hV₀ x) (c.ne_zero 0)
    rw [← hrc, Submodule.smul_mem_iff _ hr.ne']
    exact notMem_orthogonal (hV₀ x)
  rw [transverse_apply _ _ _ _ _ _ x hE hVx,
    ← Orientation.transverse_eq_of_sameRay _ hE hVx _ hc₀ hray, ← hb]
  refine (Basis.orientation_map b (φ x)).symm.trans
    ((Orientation.transverse_eq_orientation_iff _ hE hVx hc₀ (b.map (φ x)) c ?_).2 hc).symm
  refine funext fun i ↦ Fin.cases rfl (fun j ↦ ?_) i
  simp [hcb]

end Model

/-- A positive basis `b` of a hyperplane, for the orientation induced by a transverse vector `v`,
together with the positive basis `v, b₀, …, bₙ` of the whole space. -/
private theorem exists_basis_transverse {H : Type*} [AddCommGroup H] [Module ℝ H]
    {S : Submodule ℝ H} (o : Orientation ℝ H (Fin (n + 2))) (hH : finrank ℝ H = n + 2)
    (hS : finrank ℝ S = n + 1) {v : H} (hv : v ∉ S) :
    ∃ (b : Basis (Fin (n + 1)) ℝ S) (c : Basis (Fin (n + 2)) ℝ H),
      b.orientation = o.transverse hH hS hv ∧ c.orientation = o ∧ c 0 = v ∧
        ∀ i, c i.succ = b i := by
  have : FiniteDimensional ℝ H := .of_finrank_eq_succ hH
  let b := (finBasisOfFinrankEq ℝ S hS).adjustToOrientation (o.transverse hH hS hv)
  have hb : b.orientation = o.transverse hH hS hv := Basis.orientation_adjustToOrientation _ _
  let c := Basis.mkFinConsOfNotMem v b hv hH
  have hc : ⇑c = Fin.cons v (S.subtype ∘ b) := Basis.coe_mkFinConsOfNotMem v b hv hH
  exact ⟨b, c, hb, (o.transverse_eq_orientation_iff hH hS hv b c hc).1 hb.symm, by simp [hc],
    fun i ↦ by simp [hc]⟩

/-- **The Euler class of the orthogonal complement depends only on the direction of the section.**
If two nowhere vanishing sections `V` and `W` point in the same direction at every point, then
`e(V^⊥) = e(W^⊥)`. -/
theorem orthogonalEulerClass_eq_of_sameRay (h : ∀ x, SameRay ℝ (V x) (W x)) :
    s.orthogonalEulerClass hV hV₀ hF = s.orthogonalEulerClass hW hW₀ hF := by
  have : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  let := subbundleTopology F (F' := Fin (n + 1) → ℝ) fun x ↦ (ℝ ∙ V x)ᗮ
  have hS := hasLocalSubbundleFrames_orthogonal_span_singleton (𝕜 := ℝ) hV hV₀ hF
  let := hS.fiberBundle
  have := hS.vectorBundle
  have hVW (x : X) : (ℝ ∙ V x)ᗮ = (ℝ ∙ W x)ᗮ := by
    obtain ⟨r, hr, hrV⟩ := (h x).exists_pos_left (hV₀ x) (hW₀ x)
    rw [← hrV, Submodule.span_singleton_smul_eq (IsUnit.mk0 r hr.ne')]
  refine s.eulerClass_eq_orthogonalEulerClass hW hW₀ hF _ (finrank_fin_fun ℝ)
    (fun x ↦ LinearEquiv.ofEq _ _ (hVW x))
    (isEmbedding_totalSpace_subbundle F _ fun x ↦ (ℝ ∙ V x)ᗮ).continuous fun x ↦ ?_
  have hE := (VectorBundle.finrank_eq ℝ F E x).trans hF
  have hVx : finrank ℝ (ℝ ∙ V x)ᗮ = n + 1 := by simpa using hS.finrank_eq x
  obtain ⟨b, c, hb, hc, hc₀, hcb⟩ :=
    exists_basis_transverse (s x) hE hVx (notMem_orthogonal (hV₀ x))
  refine ⟨b, c, ?_, hc, hc₀ ▸ (h x).symm, hcb⟩
  rw [hb, transverse_apply _ _ _ _ _ _ x hE hVx]

/-- **Reversing the section negates the Euler class of its orthogonal complement**:
`e((-V)^⊥) = -e(V^⊥)`, since `(-V)^⊥` is `V^⊥` with the opposite orientation. -/
theorem orthogonalEulerClass_neg_section
    (hV' : Continuous fun x ↦ (⟨x, -V x⟩ : TotalSpace F E)) (hV₀' : ∀ x, -V x ≠ 0) :
    s.orthogonalEulerClass hV' hV₀' hF = -s.orthogonalEulerClass hV hV₀ hF := by
  have : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  let := subbundleTopology F (F' := Fin (n + 1) → ℝ) fun x ↦ (ℝ ∙ V x)ᗮ
  have hS := hasLocalSubbundleFrames_orthogonal_span_singleton (𝕜 := ℝ) hV hV₀ hF
  let := hS.fiberBundle
  have := hS.vectorBundle
  have hneg (x : X) : (ℝ ∙ V x)ᗮ = (ℝ ∙ -V x)ᗮ := by
    rw [← neg_one_smul ℝ (V x), Submodule.span_singleton_smul_eq isUnit_one.neg]
  rw [orthogonalEulerClass.eq_def s hV, ← eulerClass_neg]
  refine (s.eulerClass_eq_orthogonalEulerClass hV' hV₀' hF _ (finrank_fin_fun ℝ)
    (fun x ↦ LinearEquiv.ofEq _ _ (hneg x))
    (isEmbedding_totalSpace_subbundle F _ fun x ↦ (ℝ ∙ V x)ᗮ).continuous fun x ↦ ?_).symm
  have hE := (VectorBundle.finrank_eq ℝ F E x).trans hF
  have hVx : finrank ℝ (ℝ ∙ V x)ᗮ = n + 1 := by simpa using hS.finrank_eq x
  have hv : -V x ∉ (ℝ ∙ V x)ᗮ := by rw [hneg]; exact notMem_orthogonal (hV₀' x)
  obtain ⟨b, c, hb, hc, hc₀, hcb⟩ := exists_basis_transverse (s x) hE hVx hv
  refine ⟨b, c, ?_, hc, hc₀ ▸ SameRay.rfl, hcb⟩
  rw [hb, Orientation.transverse_neg_vector _ hE hVx (notMem_orthogonal (hV₀ x)), neg_apply,
    transverse_apply _ _ _ _ _ _ x hE hVx]

/-- Reversing the orientation of the bundle negates the Euler class of the orthogonal complement of
a section. -/
@[simp]
theorem orthogonalEulerClass_neg :
    (-s).orthogonalEulerClass hV hV₀ hF = -s.orthogonalEulerClass hV hV₀ hF := by
  have : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  let := subbundleTopology F (F' := Fin (n + 1) → ℝ) fun x ↦ (ℝ ∙ V x)ᗮ
  have hS := hasLocalSubbundleFrames_orthogonal_span_singleton (𝕜 := ℝ) hV hV₀ hF
  let := hS.fiberBundle
  have := hS.vectorBundle
  rw [orthogonalEulerClass.eq_def (-s), transverse_neg]
  exact eulerClass_neg _ _

include hW in
/-- **A second section kills the Euler class of the orthogonal complement.** If `W` is a continuous
section with `V x` and `W x` linearly independent at every point, then `e(V^⊥) = 0`: the orthogonal
projection of `W` is a section of `V^⊥` without zeros. -/
theorem orthogonalEulerClass_eq_zero_of_linearIndependent
    (h : ∀ x, LinearIndependent ℝ ![V x, W x]) : s.orthogonalEulerClass hV hV₀ hF = 0 := by
  have : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  let := subbundleTopology F (F' := Fin (n + 1) → ℝ) fun x ↦ (ℝ ∙ V x)ᗮ
  have hS := hasLocalSubbundleFrames_orthogonal_span_singleton (𝕜 := ℝ) hV hV₀ hF
  let := hS.fiberBundle
  have := hS.vectorBundle
  refine eulerClass_eq_zero_of_forall_ne_zero _ _
    (s := fun x ↦ (ℝ ∙ V x)ᗮ.orthogonalProjectionOnto (W x))
    ((isEmbedding_totalSpace_subbundle F _ fun x ↦ (ℝ ∙ V x)ᗮ).continuous_iff.2
      (hS.continuous_starProjection.comp hW)) fun x hx ↦ ?_
  -- If the projection of `W x` vanished, `W x` would be a multiple of `V x`.
  rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal,
    Submodule.mem_span_singleton] at hx
  obtain ⟨r, hr⟩ := hx
  exact (LinearIndependent.pair_iff' (hV₀ x)).1 (h x) r hr

end TauCeti.VectorBundleOrientation
