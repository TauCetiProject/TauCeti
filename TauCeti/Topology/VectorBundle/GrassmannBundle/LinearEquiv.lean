/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.GrassmannBundle.ImagePlane
public import TauCeti.Topology.VectorBundle.GrassmannBundle.Map
public import TauCeti.Topology.Grassmannian.LinearCongr
import TauCeti.Topology.VectorBundle.Hom

/-!
# Maps of Grassmann bundles induced by fibrewise linear equivalences

Let `E → B` and `E' → B'` be real vector bundles of finite rank whose fibres are real inner product
spaces, with Grassmann bundles `G_k(E)` and `G_k(E')` (`TauCeti.grassmannBundle`). A map
`f : B → B'` covered by continuous linear equivalences `L_x : E_x ≃L[ℝ] E'_{f x}`, not necessarily
isometric, carries a `k`-plane `S` of `E_x` to the `k`-plane `L_x S` of `E'_{f x}`. Recording planes
by their orthogonal projections, this is the map

`(x, P) ↦ (f x, P_{L_x (range P)})`

of Grassmann bundles (`TauCeti.grassmannBundle.mapLinearEquiv`), fibrewise the map
`ContinuousLinearEquiv.grassmannianMap` of Grassmannians. It is functorial
(`TauCeti.grassmannBundle.mapLinearEquiv_id`, `TauCeti.grassmannBundle.mapLinearEquiv_comp`),
and for fibrewise linear isometries it is the conjugation map `TauCeti.grassmannBundle.map`
(`TauCeti.grassmannBundle.mapLinearEquiv_toContinuousLinearEquiv`).

It is the image plane of `TauCeti.grassmannBundle.imagePlane`, which is defined at every plane
because the `L_x` are injective (`TauCeti.grassmannBundle.mapLinearEquiv_eq_imagePlane`). So when
both bundles have continuous fibre norms (`TauCeti.ContinuousFiberNorm`), `f` is continuous and `L`
is continuous in the coordinates of the bundles, the map is continuous
(`TauCeti.grassmannBundle.continuous_mapLinearEquiv`). Over a fixed base, `L` and the fibrewise
inverses `L_x⁻¹` therefore give a homeomorphism `G_k(E) ≃ₜ G_k(E')`
(`TauCeti.grassmannBundle.mapLinearEquivHomeomorph`). For two fibre metrics on one bundle, with
`L_x` the identity, this is the canonical homeomorphism between the Grassmann bundles of the two
metrics (`TauCeti.grassmannBundle.metricChangeHomeomorph` in
`TauCeti.Topology.VectorBundle.GrassmannBundle.MetricChange`).

## Main declarations

* `TauCeti.grassmannBundle.mapLinearEquiv`: the map `(x, P) ↦ (f x, P_{L_x (range P)})`.
* `TauCeti.grassmannBundle.continuous_mapLinearEquiv`: continuity.
* `TauCeti.grassmannBundle.mapLinearEquivHomeomorph`: the homeomorphism induced over a fixed base.

## References

* W. K. Allard, *On the first variation of a varifold*, Ann. of Math. (2) 95 (1972), 417–491,
  Section 3.
-/

public section

noncomputable section

open Bundle Filter Set Topology ContinuousLinearMap Module
open scoped InnerProductSpace

namespace TauCeti

namespace grassmannBundle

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

/-- The map of Grassmann bundles `(x, P) ↦ (f x, P_{L_x (range P)})` induced by a map
`f : B → B'` of the bases covered by continuous linear equivalences `L_x : E_x ≃L[ℝ] E'_{f x}` of
the fibres: a plane `S` of `E_x`, recorded by its orthogonal projection, goes to the plane
`L_x S`, recorded by its orthogonal projection for the inner product of `E'_{f x}`. -/
def mapLinearEquiv (f : B → B') (L : ∀ x, E x ≃L[ℝ] E' (f x)) (p : grassmannBundle F E k) :
    grassmannBundle F' E' k :=
  ⟨⟨f p.val.proj, ((L p.val.proj).grassmannianMap k
      ⟨p.val.snd, mem_grassmannBundle.1 p.property⟩ : E' (f p.val.proj) →L[ℝ] E' (f p.val.proj))⟩,
    mem_grassmannBundle.2
      ((L p.val.proj).grassmannianMap k ⟨p.val.snd, mem_grassmannBundle.1 p.property⟩).property⟩

variable (f : B → B') (L : ∀ x, E x ≃L[ℝ] E' (f x))

theorem coe_mapLinearEquiv_apply (p : grassmannBundle F E k) :
    (mapLinearEquiv f L p : grassmannBundle F' E' k).val =
      ⟨f p.val.proj, ((L p.val.proj).grassmannianMap k
        ⟨p.val.snd, mem_grassmannBundle.1 p.property⟩ :
          E' (f p.val.proj) →L[ℝ] E' (f p.val.proj))⟩ :=
  (rfl)

/-- The induced map covers `f`. -/
@[simp]
theorem proj_mapLinearEquiv (p : grassmannBundle F E k) :
    proj (mapLinearEquiv f L p : grassmannBundle F' E' k) = f (proj p) := by
  rw [proj_apply, proj_apply, coe_mapLinearEquiv_apply]

/-- Over a point `b`, the induced map is the map of Grassmannians induced by `L_b`. -/
@[simp]
theorem mapLinearEquiv_fiberIncl [TopologicalSpace B] [TopologicalSpace B']
    [TopologicalSpace (TotalSpace F E)] [TopologicalSpace (TotalSpace F' E')]
    [FiberBundle F E] [VectorBundle ℝ F E] [FiberBundle F' E'] [VectorBundle ℝ F' E'] (b : B)
    (P : Euclidean.grassmannian ℝ (E b) k) :
    mapLinearEquiv f L (fiberIncl F E k b P) =
      fiberIncl F' E' k (f b) ((L b).grassmannianMap k P) := by
  have h : fiberIncl F E k b P = ⟨⟨b, P⟩, mem_grassmannBundle.2 P.property⟩ :=
    Subtype.ext (coe_fiberIncl_apply b P)
  rw [h]
  exact Subtype.ext (coe_fiberIncl_apply _ _).symm

/-- The identity of the base, covered by the identities of the fibres, induces the identity. -/
@[simp]
theorem mapLinearEquiv_id :
    (mapLinearEquiv id (fun x ↦ ContinuousLinearEquiv.refl ℝ (E x)) :
      grassmannBundle F E k → grassmannBundle F E k) = id := by
  funext ⟨⟨x, P⟩, hP⟩
  refine Subtype.ext ?_
  rw [coe_mapLinearEquiv_apply]
  exact TotalSpace.ext rfl (heq_of_eq (congrArg Subtype.val
    (ContinuousLinearEquiv.grassmannianMap_refl ⟨P, mem_grassmannBundle.1 hP⟩)))

/-- **Functoriality.** The map induced by a composite is the composite of the induced maps. -/
theorem mapLinearEquiv_comp (g : B' → B'') (L' : ∀ y, E' y ≃L[ℝ] E'' (g y)) :
    (mapLinearEquiv (g ∘ f) (fun x ↦ (L x).trans (L' (f x))) :
      grassmannBundle F E k → grassmannBundle F'' E'' k) =
      (mapLinearEquiv g L' : grassmannBundle F' E' k → grassmannBundle F'' E'' k) ∘
        mapLinearEquiv f L := by
  funext ⟨⟨x, P⟩, hP⟩
  refine Subtype.ext ?_
  simp only [Function.comp_apply, coe_mapLinearEquiv_apply]
  exact TotalSpace.ext rfl (heq_of_eq (congrArg Subtype.val
    ((L x).grassmannianMap_trans (L' (f x)) ⟨P, mem_grassmannBundle.1 hP⟩)))

/-- Over a fixed base, the map induced by the fibrewise inverses `L_x⁻¹` undoes the map induced
by `L`. -/
@[simp]
theorem mapLinearEquiv_symm_mapLinearEquiv {E₂ : B → Type*} [∀ b, NormedAddCommGroup (E₂ b)]
    [∀ b, InnerProductSpace ℝ (E₂ b)] [∀ b, FiniteDimensional ℝ (E₂ b)]
    (L : ∀ x, E x ≃L[ℝ] E₂ x) (p : grassmannBundle F E k) :
    mapLinearEquiv id (fun x ↦ (L x).symm) (mapLinearEquiv id L p : grassmannBundle F' E₂ k) =
      p := by
  obtain ⟨⟨x, P⟩, hP⟩ := p
  refine Subtype.ext ?_
  simp only [coe_mapLinearEquiv_apply]
  exact TotalSpace.ext rfl (heq_of_eq (congrArg Subtype.val
    ((L x).symm_grassmannianMap_grassmannianMap ⟨P, mem_grassmannBundle.1 hP⟩)))

/-- For fibrewise linear isometries, the induced map is the conjugation map
`TauCeti.grassmannBundle.map`: `P_{U_x (range P)} = U_x P U_x⁻¹`. -/
theorem mapLinearEquiv_toContinuousLinearEquiv (U : ∀ x, E x ≃ₗᵢ[ℝ] E' (f x)) :
    (mapLinearEquiv f (fun x ↦ (U x).toContinuousLinearEquiv) :
      grassmannBundle F E k → grassmannBundle F' E' k) = map f U := by
  funext ⟨⟨x, P⟩, hP⟩
  refine Subtype.ext ?_
  rw [coe_mapLinearEquiv_apply, coe_map_apply]
  exact TotalSpace.ext rfl (heq_of_eq ((congrArg Subtype.val
    ((U x).grassmannianMap_toContinuousLinearEquiv ⟨P, mem_grassmannBundle.1 hP⟩)).trans
      ((U x).coe_grassmannianCongr_apply _)))

/-- The induced map is the image plane of the fibre maps `L_x`, which are injective on every
plane. -/
theorem mapLinearEquiv_eq_imagePlane (p : grassmannBundle F E k) :
    (mapLinearEquiv f L p : grassmannBundle F' E' k) =
      imagePlane F' f (fun x ↦ (L x : E x →L[ℝ] E' (f x)))
        ⟨p, (jacobian_pos (L p.val.proj).injective).ne'⟩ := by
  refine Subtype.ext ?_
  rw [coe_mapLinearEquiv_apply, coe_imagePlane_apply,
    ContinuousLinearEquiv.coe_grassmannianMap_apply]

/-- When every `L_x` multiplies inner products by the same constant `c²`, the induced
map is conjugation: `(x, P) ↦ (f x, L_x P L_x⁻¹)`, since `P_{L_x (range P)} = L_x P L_x⁻¹`. -/
theorem coe_mapLinearEquiv_of_inner_map_map {c : ℝ}
    (h : ∀ x u v, ⟪L x u, L x v⟫_ℝ = c ^ 2 * ⟪u, v⟫_ℝ) (p : grassmannBundle F E k) :
    (mapLinearEquiv f L p : grassmannBundle F' E' k).val =
      ⟨f p.val.proj, (L p.val.proj : E p.val.proj →L[ℝ] E' (f p.val.proj)) ∘L p.val.snd ∘L
        ((L p.val.proj).symm : E' (f p.val.proj) →L[ℝ] E p.val.proj)⟩ := by
  rw [coe_mapLinearEquiv_apply, ContinuousLinearEquiv.coe_grassmannianMap_of_inner_map_map _
    (h p.val.proj)]

end Map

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
  {f : B → B'} {L : ∀ x, E x ≃L[ℝ] E' (f x)}

/-- **The induced map of Grassmann bundles is continuous** when `f` is continuous and the fibre
maps `L_x` are continuous in the coordinates of the bundles near each point. -/
theorem continuous_mapLinearEquiv (hf : Continuous f)
    (hL : ∀ x₀, ContinuousAt (fun x ↦ inCoordinates F E F' E' x₀ x (f x₀) (f x)
      (L x : E x →L[ℝ] E' (f x))) x₀) :
    Continuous (mapLinearEquiv f L : grassmannBundle F E k → grassmannBundle F' E' k) :=
  ((continuous_imagePlane hf hL).comp (continuous_id.subtype_mk _)).congr fun p ↦
    (mapLinearEquiv_eq_imagePlane f L p).symm

variable (k) in
/-- **The homeomorphism of Grassmann bundles induced by fibrewise linear equivalences** over a
fixed base, `(x, P) ↦ (x, P_{L_x (range P)})`, when `L` is continuous in the coordinates of the
bundles. Its inverse is induced by the inverses `L_x⁻¹`, which are continuous in coordinates
because `L` is. -/
def mapLinearEquivHomeomorph {E' : B → Type*} [TopologicalSpace (TotalSpace F' E')]
    [∀ b, NormedAddCommGroup (E' b)] [∀ b, InnerProductSpace ℝ (E' b)]
    [∀ b, FiniteDimensional ℝ (E' b)] [FiberBundle F' E'] [VectorBundle ℝ F' E']
    [ContinuousFiberNorm F' E'] (L : ∀ x, E x ≃L[ℝ] E' x)
    (hL : ∀ x₀, ContinuousAt (fun x ↦ inCoordinates F E F' E' x₀ x x₀ x
      (L x : E x →L[ℝ] E' x)) x₀) :
    grassmannBundle F E k ≃ₜ grassmannBundle F' E' k where
  toFun := mapLinearEquiv id L
  invFun := mapLinearEquiv id fun x ↦ (L x).symm
  left_inv := mapLinearEquiv_symm_mapLinearEquiv L
  right_inv p := by
    simpa only [ContinuousLinearEquiv.symm_symm] using
      mapLinearEquiv_symm_mapLinearEquiv (F' := F) (fun x ↦ (L x).symm) p
  continuous_toFun := continuous_mapLinearEquiv continuous_id hL
  continuous_invFun := by
    refine continuous_mapLinearEquiv continuous_id fun x₀ ↦ ?_
    -- The model fibre `F` is finite-dimensional, being isomorphic to the fibre over `x₀`.
    have : FiniteDimensional ℝ F :=
      (VectorBundle.continuousLinearEquivAt ℝ F E x₀).finiteDimensional
    have h := (hL x₀).inCoordinates_clm_inverse (b₁ := id) (b₂ := id)
      isInvertible_equiv
    simpa only [inverse_equiv, id_eq] using h

variable {E' : B → Type*} [TopologicalSpace (TotalSpace F' E')]
  [∀ b, NormedAddCommGroup (E' b)] [∀ b, InnerProductSpace ℝ (E' b)]
  [∀ b, FiniteDimensional ℝ (E' b)] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  [ContinuousFiberNorm F' E'] (L : ∀ x, E x ≃L[ℝ] E' x)
  (hL : ∀ x₀, ContinuousAt (fun x ↦ inCoordinates F E F' E' x₀ x x₀ x
    (L x : E x →L[ℝ] E' x)) x₀)

@[simp]
theorem coe_mapLinearEquivHomeomorph :
    (mapLinearEquivHomeomorph k L hL : grassmannBundle F E k → grassmannBundle F' E' k) =
      mapLinearEquiv id L :=
  (rfl)

@[simp]
theorem coe_mapLinearEquivHomeomorph_symm :
    ((mapLinearEquivHomeomorph k L hL).symm : grassmannBundle F' E' k → grassmannBundle F E k) =
      mapLinearEquiv id fun x ↦ (L x).symm :=
  (rfl)

end Continuity

end grassmannBundle

end TauCeti
