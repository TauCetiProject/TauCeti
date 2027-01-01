/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.GrassmannBundle.Basic
public import TauCeti.Topology.Grassmannian.ImagePlane
public import TauCeti.Topology.Grassmannian.StarProjection.Jacobian

/-!
# Image planes and Jacobians along the planes of a Grassmann bundle

Let `E → B` and `E' → B'` be real vector bundles of finite rank whose fibres are real inner product
spaces, with Grassmann bundles `G_k(E)` and `G_k(E')` (`TauCeti.grassmannBundle`), and let
`f : B → B'` be covered by continuous linear maps `A_x : E_x →L[ℝ] E'_{f x}`, for instance a `C¹`
map between Riemannian manifolds covered by its differentials. For a point `(x, P)` of `G_k(E)` with
plane `S = range P`:

* the **Jacobian** `J_S A_x` is the factor by which `A_x` multiplies `k`-dimensional volume on `S`
  (`TauCeti.grassmannBundle.jacobian`). It vanishes exactly when `A_x` is not injective on `S`;
* where it does not vanish, the image `A_x S` is again a `k`-plane, and `(x, P)` has the **image
  plane** `(f x, P_{A_x S})` in `G_k(E')` (`TauCeti.grassmannBundle.imagePlane`).

Both are functorial: `J_S (A' ∘ A) = J_{A S} A' · J_S A`, and the image plane under a composite is
the image plane of the image plane. When both bundles have continuous fibre norms
(`TauCeti.ContinuousFiberNorm`), `f` is continuous and `A` is continuous in the coordinates of the
bundles, the Jacobian is a continuous function on `G_k(E)`, and the image plane is continuous
on the open set where the Jacobian does not vanish. Read in the Gram–Schmidt charts of `G_k(E)` and
`G_k(E')` (`Bundle.Trivialization.grassmannBundle`), given by local orthonormal frames
`σ_x : V ≃ₗᵢ[ℝ] E_x` and `σ'_y : V' ≃ₗᵢ[ℝ] E'_y`, they are the Jacobian and the image plane of the
operators `σ'_{f x}⁻¹ A_x σ_x : V → V'`, which depend continuously on `x`.

## Main declarations

* `TauCeti.grassmannBundle.jacobian`: the Jacobian of the fibre maps along a plane.
* `TauCeti.grassmannBundle.imagePlane`: the image plane of a plane on which the fibre map is
  injective.
* `TauCeti.grassmannBundle.jacobian_fiberIncl`, `TauCeti.grassmannBundle.imagePlane_fiberIncl`: both
  on the Grassmannian of one fibre.
* `TauCeti.grassmannBundle.jacobian_comp`, `TauCeti.grassmannBundle.imagePlane_comp`: functoriality.
* `TauCeti.grassmannBundle.continuous_jacobian`, `TauCeti.grassmannBundle.continuous_imagePlane`:
  continuity.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, Proceedings of the Centre for Mathematical
  Analysis, Australian National University 3, 1983, §39.
-/

public section

noncomputable section

open Bundle Filter Set Topology ContinuousLinearMap Module

namespace TauCeti.grassmannBundle

section Map

variable {B B' B'' F F' F'' : Type*} {E : B → Type*} {E' : B' → Type*} {E'' : B'' → Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [NormedAddCommGroup F''] [NormedSpace ℝ F'']
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  [∀ b, FiniteDimensional ℝ (E b)]
  [∀ b, NormedAddCommGroup (E' b)] [∀ b, InnerProductSpace ℝ (E' b)]
  [∀ b, FiniteDimensional ℝ (E' b)]
  [∀ b, NormedAddCommGroup (E'' b)] [∀ b, InnerProductSpace ℝ (E'' b)]
  [∀ b, FiniteDimensional ℝ (E'' b)] {k : ℕ}

/-! ### The Jacobian along a plane -/

/-- The **Jacobian along a plane** of continuous linear maps `A_x : E_x →L[ℝ] E'_{f x}` covering
`f : B → B'`: at the point `(x, P)` of `G_k(E)` it is the factor by which `A_x` multiplies
`k`-dimensional volume on `range P`. -/
def jacobian (f : B → B') (A : ∀ x, E x →L[ℝ] E' (f x)) (p : grassmannBundle F E k) : ℝ :=
  Euclidean.grassmannian.jacobian (A p.val.proj) ⟨p.val.snd, mem_grassmannBundle.1 p.property⟩

variable (f : B → B') (A : ∀ x, E x →L[ℝ] E' (f x))

omit [∀ b, FiniteDimensional ℝ (E' b)] in
/-- The defining formula of the Jacobian along a plane. -/
theorem jacobian_def (p : grassmannBundle F E k) :
    jacobian f A p = Euclidean.grassmannian.jacobian (A p.val.proj)
      ⟨p.val.snd, mem_grassmannBundle.1 p.property⟩ :=
  (rfl)

omit [∀ b, FiniteDimensional ℝ (E' b)] in
/-- The Jacobian along a plane is nonnegative. -/
theorem jacobian_nonneg (p : grassmannBundle F E k) : 0 ≤ jacobian f A p :=
  Euclidean.grassmannian.jacobian_nonneg _ _

omit [∀ b, FiniteDimensional ℝ (E' b)] in
variable {f A} in
/-- The Jacobian along a plane is nonzero exactly when the fibre map is injective on the plane. -/
theorem jacobian_ne_zero_iff {p : grassmannBundle F E k} :
    jacobian f A p ≠ 0 ↔ InjOn (A p.val.proj) (p.val.snd.range : Set (E p.val.proj)) :=
  Euclidean.grassmannian.jacobian_ne_zero_iff

omit [∀ b, FiniteDimensional ℝ (E' b)] in
variable {f A} in
/-- The Jacobian along a plane vanishes exactly when the fibre map is not injective on the plane. -/
theorem jacobian_eq_zero_iff {p : grassmannBundle F E k} :
    jacobian f A p = 0 ↔ ¬ InjOn (A p.val.proj) (p.val.snd.range : Set (E p.val.proj)) :=
  Euclidean.grassmannian.jacobian_eq_zero_iff

omit [∀ b, FiniteDimensional ℝ (E' b)] in
variable {f A} in
/-- An injective fibre map has positive Jacobian along every plane. -/
theorem jacobian_pos {p : grassmannBundle F E k} (h : Function.Injective (A p.val.proj)) :
    0 < jacobian f A p :=
  Euclidean.grassmannian.jacobian_pos h _

omit [∀ b, FiniteDimensional ℝ (E' b)] in
variable {f A} in
/-- A fibre map which preserves the norm on a plane has Jacobian one along it. -/
theorem jacobian_eq_one_of_norm_eq {p : grassmannBundle F E k}
    (h : ∀ v ∈ p.val.snd.range, ‖A p.val.proj v‖ = ‖v‖) : jacobian f A p = 1 :=
  Euclidean.grassmannian.jacobian_eq_one_of_norm_eq h

omit [∀ b, FiniteDimensional ℝ (E' b)] in
variable {f A} in
/-- An isometric fibre map has Jacobian one along every plane. -/
theorem jacobian_eq_one_of_isometry {p : grassmannBundle F E k} (h : Isometry (A p.val.proj)) :
    jacobian f A p = 1 :=
  Euclidean.grassmannian.jacobian_eq_one_of_isometry h _

/-- The identity has Jacobian one along every plane. -/
@[simp]
theorem jacobian_id (p : grassmannBundle F E k) :
    jacobian id (fun x ↦ ContinuousLinearMap.id ℝ (E x)) p = 1 :=
  Euclidean.grassmannian.jacobian_id _

omit [∀ b, FiniteDimensional ℝ (E' b)] in
/-- The Jacobian along a `k`-plane is at most `‖A_x‖ ^ k`. -/
theorem jacobian_le_norm_pow (p : grassmannBundle F E k) :
    jacobian f A p ≤ ‖A p.val.proj‖ ^ k :=
  Euclidean.grassmannian.jacobian_le_norm_pow _ _

/-! ### The image plane -/

variable (F') in
/-- The **image plane** `(f x, P_{A_x (range P)})` of a point `(x, P)` of `G_k(E)` at which the
Jacobian of the fibre map `A_x : E_x →L[ℝ] E'_{f x}` does not vanish, so that `A_x` maps the plane
of `P` onto a `k`-plane. -/
def imagePlane (p : {p : grassmannBundle F E k // jacobian f A p ≠ 0}) : grassmannBundle F' E' k :=
  ⟨⟨f p.val.val.proj, (A p.val.val.proj ∘L p.val.val.snd).range.starProjection⟩,
    mem_grassmannBundle.2 (Euclidean.grassmannian.starProjection_range_comp_mem
      (mem_grassmannBundle.1 p.val.property) (jacobian_ne_zero_iff.1 p.property))⟩

/-- The defining formula of the image plane. -/
@[simp]
theorem coe_imagePlane_apply (p : {p : grassmannBundle F E k // jacobian f A p ≠ 0}) :
    (imagePlane F' f A p).val =
      ⟨f p.val.val.proj, (A p.val.val.proj ∘L p.val.val.snd).range.starProjection⟩ :=
  (rfl)

/-- The image plane of `(x, P)` sits over `f x`. -/
@[simp]
theorem proj_imagePlane (p : {p : grassmannBundle F E k // jacobian f A p ≠ 0}) :
    proj (imagePlane F' f A p) = f (proj p.val) := by
  rw [proj_apply, proj_apply, coe_imagePlane_apply]

/-- The plane of `imagePlane F' f A (x, P)` is `A_x (range P)`. This is private because its
statement unfolds `imagePlane`: the plane lies in the fibre over `proj (imagePlane F' f A p)`, which
is `f x` by definition. -/
private theorem range_snd_imagePlane (p : {p : grassmannBundle F E k // jacobian f A p ≠ 0}) :
    (imagePlane F' f A p).val.snd.range = (A p.val.val.proj ∘L p.val.val.snd).range := by
  unfold imagePlane
  exact Submodule.range_starProjection _

/-- For the identity, the image plane of a plane is the plane itself. -/
@[simp]
theorem imagePlane_id (p : {p : grassmannBundle F E k //
      jacobian id (fun x ↦ ContinuousLinearMap.id ℝ (E x)) p ≠ 0}) :
    imagePlane F id (fun x ↦ ContinuousLinearMap.id ℝ (E x)) p = p.val := by
  obtain ⟨_, hP⟩ := Euclidean.grassmannian.eq_starProjection_range
    (mem_grassmannBundle.1 p.val.property)
  refine Subtype.ext ?_
  rw [coe_imagePlane_apply]
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  simp only [ContinuousLinearMap.id_comp]
  exact hP.symm

variable {f A} in
/-- For an isometric fibre map, the image plane is given by conjugation:
`P_{A_x (range P)} = A_x P A_x†`. -/
theorem coe_imagePlane_of_isometry {p : {p : grassmannBundle F E k // jacobian f A p ≠ 0}}
    (h : Isometry (A p.val.val.proj)) :
    (imagePlane F' f A p).val =
      ⟨f p.val.val.proj, A p.val.val.proj ∘L p.val.val.snd ∘L adjoint (A p.val.val.proj)⟩ := by
  rw [coe_imagePlane_apply, comp_comp_adjoint_eq_starProjection_range_comp h
    (Euclidean.grassmannian.isStarProjection (mem_grassmannBundle.1 p.val.property))]

/-! ### Functoriality -/

section Comp

variable (g : B' → B'') (A' : ∀ y, E' y →L[ℝ] E'' (g y))

omit [∀ b, FiniteDimensional ℝ (E'' b)] in
/-- **Chain rule**: `J_S (A'_{f x} ∘ A_x) = J_{A_x S} A'_{f x} · J_S A_x` where `J_S A_x ≠ 0`. -/
theorem jacobian_comp (p : {p : grassmannBundle F E k // jacobian f A p ≠ 0}) :
    jacobian (g ∘ f) (fun x ↦ A' (f x) ∘L A x) p.val =
      jacobian g A' (imagePlane F' f A p) * jacobian f A p.val :=
  -- The plane `imagePlane F' f A p` lies over `f x` by definition.
  Euclidean.grassmannian.jacobian_comp (A' (f p.val.val.proj)) (A p.val.val.proj)
    (P := ⟨p.val.val.snd, mem_grassmannBundle.1 p.val.property⟩)
    (Q := ⟨(A p.val.val.proj ∘L p.val.val.snd).range.starProjection,
      mem_grassmannBundle.1 (imagePlane F' f A p).property⟩)
    (Submodule.range_starProjection _)

omit [∀ b, FiniteDimensional ℝ (E' b)] [∀ b, FiniteDimensional ℝ (E'' b)] in
variable {f A} in
/-- If the Jacobian of `A` along a plane vanishes, so does that of `A' ∘ A`. -/
theorem jacobian_comp_eq_zero {p : grassmannBundle F E k} (h : jacobian f A p = 0) :
    jacobian (g ∘ f) (fun x ↦ A' (f x) ∘L A x) p = 0 :=
  Euclidean.grassmannian.jacobian_comp_eq_zero _ h

/-- The image plane under a composite is the image plane of the image plane. -/
theorem imagePlane_comp (p : {p : grassmannBundle F E k // jacobian f A p ≠ 0})
    (h : jacobian g A' (imagePlane F' f A p) ≠ 0)
    (h' : jacobian (g ∘ f) (fun x ↦ A' (f x) ∘L A x) p.val ≠ 0) :
    imagePlane F'' (g ∘ f) (fun x ↦ A' (f x) ∘L A x) ⟨p.val, h'⟩ =
      imagePlane F'' g A' ⟨imagePlane F' f A p, h⟩ := by
  refine Subtype.ext ?_
  simp only [coe_imagePlane_apply]
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  have hrange : ((A' (f p.val.val.proj) ∘L A p.val.val.proj) ∘L p.val.val.snd).range =
      (A' (f p.val.val.proj) ∘L
        (A p.val.val.proj ∘L p.val.val.snd).range.starProjection).range := by
    simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp,
      Submodule.range_starProjection, Submodule.map_comp]
  -- The plane `imagePlane F' f A p` is `(f x, P_{A_x (range P)})` by definition.
  change _ = (A' (f p.val.val.proj) ∘L
    (A p.val.val.proj ∘L p.val.val.snd).range.starProjection).range.starProjection
  simp only [hrange]

end Comp

/-! ### Values on a fibre -/

section Fiber

variable [TopologicalSpace B] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle ℝ F E]

omit [∀ b, FiniteDimensional ℝ (E' b)] in
/-- On the fibre over `x`, the Jacobian along a plane is that of `A_x`. -/
@[simp]
theorem jacobian_fiberIncl (x : B) (P : Euclidean.grassmannian ℝ (E x) k) :
    jacobian f A (fiberIncl F E k x P) = Euclidean.grassmannian.jacobian (A x) P := by
  have hP : fiberIncl F E k x P = ⟨⟨x, P⟩, mem_grassmannBundle.2 P.property⟩ :=
    Subtype.ext (coe_fiberIncl_apply x P)
  rw [hP, jacobian_def]

/-- On the fibre over `x`, the image plane is the image plane under `A_x` in the fibre over
`f x`. -/
@[simp]
theorem imagePlane_fiberIncl [TopologicalSpace B'] [TopologicalSpace (TotalSpace F' E')]
    [FiberBundle F' E'] [VectorBundle ℝ F' E'] (x : B) (P : Euclidean.grassmannian ℝ (E x) k)
    (h : jacobian f A (fiberIncl F E k x P) ≠ 0) :
    imagePlane F' f A ⟨fiberIncl F E k x P, h⟩ =
      fiberIncl F' E' k (f x) (Euclidean.grassmannian.imagePlane (E x) (E' (f x)) k
        ⟨(A x, P), Euclidean.grassmannian.jacobian_ne_zero_iff.1
          (jacobian_fiberIncl (F := F) f A x P ▸ h)⟩) := by
  refine Subtype.ext ?_
  rw [coe_imagePlane_apply, coe_fiberIncl_apply (f x)]
  dsimp only
  rw [coe_fiberIncl_apply, Euclidean.grassmannian.coe_imagePlane_apply]

end Fiber

end Map

/-! ### Continuity -/

section Continuity

variable {B B' F F' : Type*} {E : B → Type*} {E' : B' → Type*}
  [TopologicalSpace B] [TopologicalSpace B']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [TopologicalSpace (TotalSpace F E)] [TopologicalSpace (TotalSpace F' E')]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  [∀ b, FiniteDimensional ℝ (E b)]
  [∀ b, NormedAddCommGroup (E' b)] [∀ b, InnerProductSpace ℝ (E' b)]
  [∀ b, FiniteDimensional ℝ (E' b)]
  [FiberBundle F E] [VectorBundle ℝ F E] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  [ContinuousFiberNorm F E] [ContinuousFiberNorm F' E'] {k : ℕ}
  {f : B → B'} {A : ∀ x, E x →L[ℝ] E' (f x)}

section Charts

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ F'] {V V' : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  (φ : Trivialization F (π F E)) [φ.IsLinear ℝ]
  (φ' : Trivialization F' (π F' E')) [φ'.IsLinear ℝ]
  {ι ι' : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
  [Fintype ι'] [LinearOrder ι'] [LocallyFiniteOrderBot ι']
  (c : Module.Basis ι ℝ F) (b : OrthonormalBasis ι ℝ V)
  (c' : Module.Basis ι' ℝ F') (b' : OrthonormalBasis ι' ℝ V')

omit [FiniteDimensional ℝ F'] [∀ b, FiniteDimensional ℝ (E' b)] [ContinuousFiberNorm F' E']
  [FiniteDimensional ℝ V'] in
/-- **The Jacobian in the Gram–Schmidt charts** is that of the operators `σ'_{f x}⁻¹ A_x σ_x`. -/
private theorem jacobian_eq_jacobian_inOrthonormalFrames (p : grassmannBundle F E k) :
    jacobian f A p = Euclidean.grassmannian.jacobian
      (φ.inOrthonormalFrames φ' c b c' b' (A p.val.proj)) (φ.grassmannBundle c b k p).2 := by
  -- The frame carries the plane read in the chart to `S`. Its underlying linear map is the same by
  -- definition for the continuous linear equivalence and for the linear equivalence.
  have hrange : p.val.snd.range = (((φ.orthonormalFrameAt c b p.val.proj).toContinuousLinearEquiv :
      V →L[ℝ] E p.val.proj) ∘L ((φ.grassmannBundle c b k p).2 : V →L[ℝ] V)).range := by
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp]
    exact (φ.map_orthonormalFrameAt_range_grassmannBundle c b k p).symm
  rw [Trivialization.inOrthonormalFrames_def, Euclidean.grassmannian.jacobian_isometry_comp
      (φ'.orthonormalFrameAt c' b' (f p.val.proj)).symm.isometry,
    Euclidean.grassmannian.jacobian_comp (A p.val.proj) _
      (Q := ⟨p.val.snd, mem_grassmannBundle.1 p.property⟩) hrange,
    Euclidean.grassmannian.jacobian_eq_one_of_isometry (L := ((φ.orthonormalFrameAt c b
      p.val.proj).toContinuousLinearEquiv : V →L[ℝ] E p.val.proj))
      (φ.orthonormalFrameAt c b p.val.proj).isometry, mul_one, jacobian_def]

/-- **The image plane in the Gram–Schmidt charts** is that of the operators
`σ'_{f x}⁻¹ A_x σ_x`. -/
private theorem grassmannBundle_imagePlane
    (p : {p : grassmannBundle F E k // jacobian f A p ≠ 0}) (hp : f (proj p.val) ∈ φ'.baseSet) :
    φ'.grassmannBundle c' b' k (imagePlane F' f A p) =
      (f p.val.val.proj, Euclidean.grassmannian.imagePlane V V' k
        ⟨(φ.inOrthonormalFrames φ' c b c' b' (A p.val.val.proj), (φ.grassmannBundle c b k p.val).2),
          Euclidean.grassmannian.jacobian_ne_zero_iff.1
            (jacobian_eq_jacobian_inOrthonormalFrames φ φ' c b c' b' p.val ▸ p.property)⟩) := by
  refine Prod.ext ?_ (Euclidean.grassmannian.ext_range ?_)
  · rw [Trivialization.coe_fst' _
      (by rwa [Trivialization.grassmannBundle_baseSet, proj_imagePlane]),
      proj_imagePlane, proj_apply]
  let σ := φ.orthonormalFrameAt c b p.val.val.proj
  let σ' := φ'.orthonormalFrameAt c' b' (f p.val.val.proj)
  have h₁ : ((φ'.grassmannBundle c' b' k (imagePlane F' f A p)).2 : V' →L[ℝ] V').range.map
      (σ'.toLinearEquiv : V' →ₗ[ℝ] E' (f p.val.val.proj)) =
        (A p.val.val.proj ∘L p.val.val.snd).range :=
    -- By definition `imagePlane F' f A p` lies over `f x`, so its frame is `σ'`.
    (φ'.map_orthonormalFrameAt_range_grassmannBundle c' b' k (imagePlane F' f A p)).trans
      (range_snd_imagePlane f A p)
  have h₂ : ((φ.grassmannBundle c b k p.val).2 : V →L[ℝ] V).range.map
      (σ.toLinearEquiv : V →ₗ[ℝ] E p.val.val.proj) = p.val.val.snd.range :=
    φ.map_orthonormalFrameAt_range_grassmannBundle c b k p.val
  -- Apply the isometry `σ'_{f x}` to both planes: each becomes `A_x (range P)`.
  refine Submodule.map_injective_of_injective
    (f := (σ'.toLinearEquiv : V' →ₗ[ℝ] E' (f p.val.val.proj))) σ'.toLinearEquiv.injective
    (h₁.trans ?_)
  rw [Euclidean.grassmannian.range_coe_imagePlane_apply, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.range_comp, ← h₂, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  ext v
  simp [σ, σ']

omit [∀ b, FiniteDimensional ℝ (E' b)] [FiniteDimensional ℝ V'] in
/-- In the Gram–Schmidt charts at `p₀`, the operator `σ'_{f x}⁻¹ A_x σ_x` and the plane depend
continuously on the point `(x, P)` of the Grassmann bundle. -/
private theorem continuousAt_inOrthonormalFrames_prodMk (hf : Continuous f)
    (p₀ : grassmannBundle F E k)
    (hA : ContinuousAt (fun x ↦ inCoordinates F E F' E' (proj p₀) x (f (proj p₀)) (f x) (A x))
      (proj p₀)) :
    ContinuousAt (fun p : grassmannBundle F E k ↦
      ((trivializationAt F E (proj p₀)).inOrthonormalFrames (trivializationAt F' E' (f (proj p₀)))
        c b c' b' (A p.val.proj),
      ((trivializationAt F E (proj p₀)).grassmannBundle c b k p).2)) p₀ := by
  have hπ : Continuous fun p : grassmannBundle F E k ↦ p.val.proj :=
    continuous_proj.congr proj_apply
  let t := (trivializationAt F E (proj p₀)).grassmannBundle c b k
  refine ((Trivialization.continuousAt_inOrthonormalFrames _ _ c b c' b' hf.continuousAt hA
    (mem_baseSet_trivializationAt F E (proj p₀))
    (mem_baseSet_trivializationAt F' E' (f (proj p₀)))).comp_of_eq hπ.continuousAt
    (proj_apply p₀).symm).prodMk (continuous_snd.continuousAt.comp (t.continuousAt
      (t.mem_source.2 ?_)))
  rw [Trivialization.grassmannBundle_baseSet]
  exact mem_baseSet_trivializationAt F E (proj p₀)

end Charts

/-- **The Jacobian along a plane is continuous** on the Grassmann bundle when both bundles have
continuous fibre norms, `f` is continuous and the fibre maps `A_x` are continuous in the coordinates
of the bundles near each point. -/
theorem continuous_jacobian (hf : Continuous f)
    (hA : ∀ x₀, ContinuousAt (fun x ↦ inCoordinates F E F' E' x₀ x (f x₀) (f x) (A x)) x₀) :
    Continuous (jacobian f A : grassmannBundle F E k → ℝ) := by
  refine continuous_iff_continuousAt.2 fun p₀ ↦ ?_
  -- The model fibres are finite-dimensional, being isomorphic to fibres of `E` and `E'`.
  have : FiniteDimensional ℝ F :=
    (VectorBundle.continuousLinearEquivAt ℝ F E (proj p₀)).finiteDimensional
  have : FiniteDimensional ℝ F' :=
    (VectorBundle.continuousLinearEquivAt ℝ F' E' (f (proj p₀))).finiteDimensional
  refine (Euclidean.grassmannian.continuous_jacobian.continuousAt.comp
    (continuousAt_inOrthonormalFrames_prodMk (Module.finBasis ℝ F) (EuclideanSpace.basisFun _ ℝ)
      (Module.finBasis ℝ F') (EuclideanSpace.basisFun _ ℝ) hf p₀ (hA _))).congr
    (.of_forall fun p ↦ (jacobian_eq_jacobian_inOrthonormalFrames _ _ _ _ _ _ p).symm)

/-- The points of the Grassmann bundle at which the Jacobian does not vanish form an open set, when
both bundles have continuous fibre norms, `f` is continuous and the fibre maps `A_x` are continuous
in the coordinates of the bundles near each point. -/
theorem isOpen_setOf_jacobian_ne_zero (hf : Continuous f)
    (hA : ∀ x₀, ContinuousAt (fun x ↦ inCoordinates F E F' E' x₀ x (f x₀) (f x) (A x)) x₀) :
    IsOpen {p : grassmannBundle F E k | jacobian f A p ≠ 0} :=
  isOpen_ne_fun (continuous_jacobian hf hA) continuous_const

/-- **The image plane is continuous** on the part of the Grassmann bundle where the Jacobian does
not vanish, when both bundles have continuous fibre norms, `f` is continuous and the fibre maps
`A_x` are continuous in the coordinates of the bundles near each point. -/
theorem continuous_imagePlane (hf : Continuous f)
    (hA : ∀ x₀, ContinuousAt (fun x ↦ inCoordinates F E F' E' x₀ x (f x₀) (f x) (A x)) x₀) :
    Continuous (imagePlane F' f A :
      {p : grassmannBundle F E k // jacobian f A p ≠ 0} → grassmannBundle F' E' k) := by
  refine continuous_iff_continuousAt.2 fun p₀ ↦ ?_
  let x₀ := proj p₀.val
  -- The model fibres are finite-dimensional, being isomorphic to fibres of `E` and `E'`.
  have : FiniteDimensional ℝ F := (VectorBundle.continuousLinearEquivAt ℝ F E x₀).finiteDimensional
  have : FiniteDimensional ℝ F' :=
    (VectorBundle.continuousLinearEquivAt ℝ F' E' (f x₀)).finiteDimensional
  let φ := trivializationAt F E x₀
  let φ' := trivializationAt F' E' (f x₀)
  let c := Module.finBasis ℝ F
  let c' := Module.finBasis ℝ F'
  let b := EuclideanSpace.basisFun (Fin (finrank ℝ F)) ℝ
  let b' := EuclideanSpace.basisFun (Fin (finrank ℝ F')) ℝ
  let t' := φ'.grassmannBundle c' b' k
  have hsrc : imagePlane F' f A ⁻¹' t'.source ∈ 𝓝 p₀ := by
    rw [t'.source_eq, Trivialization.grassmannBundle_baseSet, preimage_preimage]
    simp only [proj_imagePlane]
    exact (φ'.open_baseSet.preimage (hf.comp (continuous_proj.comp continuous_subtypeVal))).mem_nhds
      (mem_baseSet_trivializationAt F' E' (f x₀))
  rw [t'.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left hsrc]
  have hπ : Continuous fun p : {p : grassmannBundle F E k // jacobian f A p ≠ 0} ↦ p.val.val.proj :=
    (continuous_proj.congr proj_apply).comp continuous_subtypeVal
  -- In the Gram–Schmidt charts, the image plane is that of the operators read in the frames.
  let D (p : {p : grassmannBundle F E k // jacobian f A p ≠ 0}) :
      (EuclideanSpace ℝ (Fin (finrank ℝ F)) →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ F'))) ×
        Euclidean.grassmannian ℝ (EuclideanSpace ℝ (Fin (finrank ℝ F))) k :=
    (φ.inOrthonormalFrames φ' c b c' b' (A p.val.val.proj), (φ.grassmannBundle c b k p.val).2)
  have hD : ContinuousAt D p₀ :=
    (continuousAt_inOrthonormalFrames_prodMk c b c' b' hf p₀.val (hA x₀)).comp
      continuous_subtypeVal.continuousAt
  have hinj p : InjOn (D p).1 ((D p).2.val.range : Set (EuclideanSpace ℝ (Fin (finrank ℝ F)))) :=
    Euclidean.grassmannian.jacobian_ne_zero_iff.1
      (jacobian_eq_jacobian_inOrthonormalFrames φ φ' c b c' b' p.val ▸ p.property)
  have himage : ContinuousAt (fun p ↦ Euclidean.grassmannian.imagePlane _ _ k ⟨D p, hinj p⟩) p₀ :=
    (Euclidean.grassmannian.imagePlane _ _ k).continuous.continuousAt.comp
      (hD.codRestrict (t := {x | InjOn x.1 (x.2.val.range : Set _)}) hinj)
  refine ((hf.continuousAt.comp hπ.continuousAt).prodMk himage).congr ?_
  filter_upwards [hsrc] with p hp
  refine (grassmannBundle_imagePlane φ φ' c b c' b' p ?_).symm
  rwa [mem_preimage, t'.mem_source, Trivialization.grassmannBundle_baseSet, proj_imagePlane] at hp

end Continuity

end TauCeti.grassmannBundle
