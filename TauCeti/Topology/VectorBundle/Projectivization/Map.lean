/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Associated.BaseMap
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Associated
public import TauCeti.Topology.VectorBundle.Projectivization.LineClass
public import TauCeti.Topology.VectorBundle.Projectivization.NonzeroVector
public import TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv

/-!
# Maps of projectivizations induced by fibrewise isometries and injections

Let `E → B` and `E' → B'` be vector bundles over `𝕜 = ℝ` or `ℂ` with fibre inner products, let
`g : B' → B` be a continuous map, and let `Φ b : E' b ≃ₗᵢ E (g b)` be linear isometric equivalences
of the fibres, continuous as a map of total spaces: a bundle isometry covering `g`. The pullback
`g^* E → E` and an isometric isomorphism of bundles over `B` are the two basic examples.

Composing frames with `Φ` is a map of orthonormal frame bundles over `g`
(`TauCeti.OrthonormalFrameBundle.Fiber.baseMap`), equivariant for the unitary group of the model
space `V`, so it induces a map of projectivizations
`P(Φ) : P(E') → P(E)` over `g` (`TauCeti.ProjectiveBundle.map`), sending the line `L` of `E' b` to
the line `Φ b L` of `E (g b)` (`TauCeti.ProjectiveBundle.fiberHomeomorph_map`). It is continuous
(`TauCeti.ProjectiveBundle.continuous_map`), and it carries the tautological line of a point to the
image under `Φ` of its tautological line (`TauCeti.ProjectiveBundle.tautologicalLine_map`).

So `Φ` restricts to a fibrewise isomorphism from the tautological line bundle of `P(E')` to that of
`P(E)` over `P(Φ)` (`TauCeti.ProjectiveBundle.mapTautologicalEquiv`), continuous on total spaces
(`TauCeti.ProjectiveBundle.continuous_mapTautologicalEquiv`). Euler classes are natural for such
maps (`TauCeti.eulerClass_thomPairMapOfFiberwise`), and mod `2` Thom classes are unique, so `P(Φ)`
pulls the line class of `P(E)` back to the line class of `P(E')`
(`TauCeti.ProjectiveBundle.singularCohomologyMap_map_modTwoLineClass`). This is the input of the
naturality of the Stiefel–Whitney classes (`TauCeti.singularCohomologyMap_stiefelWhitneyClass`).
The argument only uses the isomorphism of tautological line bundles, so it applies to any map of
projectivizations covered by one
(`TauCeti.ProjectiveBundle.singularCohomologyMap_modTwoLineClass_of_continuous_tautologicalEquiv`).

Injective linear maps `φ b : E b → E' b` over `B`, of bundles of possibly different ranks, also
induce a map `P(E) → P(E')` (`TauCeti.ProjectiveBundle.mapOfInjective`), sending the line spanned
by `v` to the line spanned by `φ v` (`TauCeti.ProjectiveBundle.mapOfInjective_lineOf`). It is
continuous when `φ` is continuous on total spaces
(`TauCeti.ProjectiveBundle.continuous_mapOfInjective`), and `φ` restricts to isomorphisms of
tautological lines over it (`TauCeti.ProjectiveBundle.mapOfInjectiveTautologicalEquiv`), so it pulls
the line class of `P(E')` back to that of `P(E)`
(`TauCeti.ProjectiveBundle.singularCohomologyMap_mapOfInjective_modTwoLineClass`). The inclusion of
the projectivization of a summand of a direct sum is an example.

## Main definitions

* `TauCeti.ProjectiveBundle.map g Φ`: the map `P(E') → P(E)` of projectivizations over `g`
  induced by fibrewise isometries `Φ b : E' b ≃ₗᵢ E (g b)`.
* `TauCeti.ProjectiveBundle.mapTautologicalEquiv`: the restriction of `Φ` to an isomorphism of
  tautological lines over the map of projectivizations.
* `TauCeti.ProjectiveBundle.mapOfInjective`: the map `P(E) → P(E')` induced by fibrewise injective
  linear maps `φ b : E b → E' b`.
* `TauCeti.ProjectiveBundle.mapOfInjectiveTautologicalEquiv`: the restriction of `φ` to an
  isomorphism of tautological lines over it.

## Main results

* `TauCeti.ProjectiveBundle.map_id`, `TauCeti.ProjectiveBundle.map_comp`: the map is functorial.
* `TauCeti.ProjectiveBundle.fiberHomeomorph_map`: the map sends the line `L` to `Φ L`.
* `TauCeti.ProjectiveBundle.tautologicalLine_map`: it carries tautological lines to their images
  under `Φ`.
* `TauCeti.ProjectiveBundle.map_lineOf`: it sends the line spanned by `v` to that spanned by `Φ v`.
* `TauCeti.ProjectiveBundle.continuous_map`: it is continuous when `Φ` is continuous on total
  spaces.
* `TauCeti.ProjectiveBundle.continuous_mapTautologicalEquiv`: so is the isomorphism of tautological
  line bundles.
* `TauCeti.ProjectiveBundle.singularCohomologyMap_map_modTwoLineClass`: it pulls the line class
  back to the line class.
* `TauCeti.ProjectiveBundle.continuous_mapOfInjective`,
  `TauCeti.ProjectiveBundle.singularCohomologyMap_mapOfInjective_modTwoLineClass`: the map
  induced by injective maps is continuous and pulls the line class back to the line class.

## References

* D. Husemoller, *Fibre Bundles*, third edition, Graduate Texts in Mathematics 20, Springer
  (1994), Chapter 4, §§4–5 (maps of principal bundles and of their associated bundles).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §3 (bundle maps) and §4 (naturality of the Stiefel–Whitney classes).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Bundle Module MulOpposite
open scoped LinearAlgebra.Projectivization

namespace TauCeti.ProjectiveBundle

section Map

variable {𝕜 : Type*} [RCLike 𝕜] {B : Type*} [TopologicalSpace B] {F : Type*}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace 𝕜 (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E] [FiniteDimensional 𝕜 F]
  {B' : Type*} [TopologicalSpace B'] {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {E' : B' → Type*} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace 𝕜 (E' x)]
  [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle 𝕜 F' E']
  [ContinuousFiberNorm F' E'] [FiniteDimensional 𝕜 F']
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [FiniteDimensional 𝕜 V] [Fact (finrank 𝕜 V = finrank 𝕜 F)] [Fact (finrank 𝕜 V = finrank 𝕜 F')]
  (g : C(B', B)) (Φ : ∀ b, E' b ≃ₗᵢ[𝕜] E (g b))

variable (F F' V) in
/-- **The map of projectivizations induced by fibrewise isometries.** Linear isometric equivalences
`Φ b : E' b ≃ₗᵢ E (g b)` over `g : B' → B` induce the map `P(E') → P(E)` over `g` sending the class
`[ψ, ℓ]` of a frame and a line of `V` to `[Φ ∘ ψ, ℓ]`
(`TauCeti.OrthonormalFrameBundle.Fiber.baseMap`): the line `L` of `E' b` goes to the line `Φ b L`
of `E (g b)` (`TauCeti.ProjectiveBundle.fiberHomeomorph_map`). It is
`TauCeti.AssociatedBundle.totalSpaceBaseMap` written out, so that, with its body exposed, the base
point of an image is reducibly `g` of the base point. -/
@[reducible, expose] def map (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F' E' V)) :
    TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V) :=
  ⟨g y.proj, AssociatedBundle.baseMapEquiv g (fun _ ↦ OrthonormalFrameBundle.Fiber.baseMap g Φ)
    (fun _ p u ↦ OrthonormalFrameBundle.Fiber.baseMap_smul g Φ (op u) p) y.proj y.snd⟩

/-- The map of projectivizations lies over `g`. -/
@[simp]
theorem proj_map (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F' E' V)) :
    (map F F' V g Φ y).proj = g y.proj :=
  (rfl)

/-- The map of projectivizations is the map of associated bundles induced by the frame map. -/
theorem map_eq_totalSpaceBaseMap :
    map F F' V g Φ = AssociatedBundle.totalSpaceBaseMap g
      (fun _ ↦ OrthonormalFrameBundle.Fiber.baseMap (F := F') (F' := F) (V := V) g Φ)
      (fun _ p u ↦ OrthonormalFrameBundle.Fiber.baseMap_smul g Φ (op u) p) :=
  funext fun _ ↦ (AssociatedBundle.totalSpaceBaseMap_def _ _ _ _).symm

/-- The map of projectivizations sends `[ψ, ℓ]` over `b` to `[Φ b ∘ ψ, ℓ]` over `g b`. -/
@[simp]
theorem map_mk {b : B'} (ψ : OrthonormalFrameBundle.Fiber 𝕜 F' E' V b) (ℓ : ℙ 𝕜 V) :
    map F F' V g Φ ⟨b, AssociatedBundle.mk (unitary (V →L[𝕜] V)) ψ ℓ⟩ =
      ⟨g b, AssociatedBundle.mk (unitary (V →L[𝕜] V))
        (OrthonormalFrameBundle.Fiber.baseMap (F' := F) g Φ ψ) ℓ⟩ := by
  rw [map_eq_totalSpaceBaseMap]
  exact AssociatedBundle.totalSpaceBaseMap_mk _ _ _ ψ ℓ

omit [Fact (finrank 𝕜 V = finrank 𝕜 F')] in
/-- The identity isometries over the identity map induce the identity of `P(E)`. -/
@[simp]
theorem map_id :
    map F F V (ContinuousMap.id B) (fun b ↦ LinearIsometryEquiv.refl 𝕜 (E b)) = id := by
  -- The statement only typechecks through the reduction `ContinuousMap.id B b = b`, which `rw`
  -- cannot see through, so `map_eq_totalSpaceBaseMap` is applied as a term.
  refine (map_eq_totalSpaceBaseMap (F := F) (F' := F) (V := V) (ContinuousMap.id B) _).trans ?_
  refine .trans ?_ (AssociatedBundle.totalSpaceBaseMap_id (F := ℙ 𝕜 V))
  congr 1
  funext b ψ
  exact OrthonormalFrameBundle.Fiber.ext
    ((OrthonormalFrameBundle.Fiber.frame_baseMap _ _ ψ).trans (LinearIsometryEquiv.trans_refl _))

/-- **Functoriality of the map of projectivizations.** The map induced by the composite of
fibrewise isometries `Ψ` over `g'` and `Φ` over `g` is the composite of the induced maps. -/
theorem map_comp {B'' : Type*} [TopologicalSpace B''] {F'' : Type*} [NormedAddCommGroup F'']
    [NormedSpace 𝕜 F''] {E'' : B'' → Type*} [∀ x, NormedAddCommGroup (E'' x)]
    [∀ x, InnerProductSpace 𝕜 (E'' x)] [TopologicalSpace (TotalSpace F'' E'')]
    [FiberBundle F'' E''] [VectorBundle 𝕜 F'' E''] [ContinuousFiberNorm F'' E'']
    [FiniteDimensional 𝕜 F''] [Fact (finrank 𝕜 V = finrank 𝕜 F'')] (g' : C(B'', B'))
    (Ψ : ∀ b, E'' b ≃ₗᵢ[𝕜] E' (g' b)) :
    map F F'' V (g.comp g') (fun b ↦ (Ψ b).trans (Φ (g' b))) =
      map F F' V g Φ ∘ map F' F'' V g' Ψ := by
  rw [map_eq_totalSpaceBaseMap, map_eq_totalSpaceBaseMap, map_eq_totalSpaceBaseMap,
    ← AssociatedBundle.totalSpaceBaseMap_comp]
  congr 1
  funext b ψ
  exact (OrthonormalFrameBundle.Fiber.baseMap_baseMap g' Ψ g Φ ψ).symm

/-- **The map of projectivizations sends a line to its image.** The image of a point representing
the line `L` of `E' b` represents the line `Φ b L` of `E (g b)`. -/
@[simp]
theorem fiberHomeomorph_map (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F' E' V)) :
    fiberHomeomorph (g y.proj) (map F F' V g Φ y).snd =
      (Φ y.proj).toLinearEquiv.mapProjectivization (fiberHomeomorph y.proj y.snd) := by
  obtain ⟨b, w⟩ := y
  obtain ⟨ψ, ℓ, rfl⟩ := AssociatedBundle.exists_mk w
  rw [map_mk, fiberHomeomorph_mk, fiberHomeomorph_mk,
    LinearEquiv.mapProjectivization_mapProjectivization,
    OrthonormalFrameBundle.Fiber.frame_baseMap, LinearIsometryEquiv.toLinearEquiv_trans]

/-- **The map of projectivizations on tautological lines.** The tautological line of the image of
`y` is the image under `Φ` of the tautological line of `y`. -/
@[simp]
theorem tautologicalLine_map (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F' E' V)) :
    tautologicalLine (map F F' V g Φ y) =
      (tautologicalLine y).map ((Φ y.proj).toLinearEquiv : E' y.proj →ₗ[𝕜] E (g y.proj)) := by
  rw [tautologicalLine_def (map F F' V g Φ y), tautologicalLine_def y,
    ← LinearEquiv.submodule_mapProjectivization, ← fiberHomeomorph_map (F := F) g Φ y]

/-- A vector lies on the tautological line of `y` exactly when its image under `Φ` lies on the
tautological line of the image of `y`. -/
theorem apply_mem_tautologicalLine_map_iff (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F' E' V))
    {v : E' y.proj} :
    Φ y.proj v ∈ tautologicalLine (map F F' V g Φ y) ↔ v ∈ tautologicalLine y := by
  refine (SetLike.ext_iff.1 (tautologicalLine_map g Φ y) (Φ y.proj v)).trans
    ⟨fun ⟨x, hx, hxv⟩ ↦ ?_, fun hv ↦ Submodule.mem_map_of_mem hv⟩
  rwa [(Φ y.proj).injective hxv] at hx

/-- A vector on the tautological line of the image of `y` is the image of a vector on the
tautological line of `y`. -/
private theorem symm_apply_mem_tautologicalLine
    (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F' E' V)) {w : E (g y.proj)}
    (hw : w ∈ tautologicalLine (map F F' V g Φ y)) : (Φ y.proj).symm w ∈ tautologicalLine y :=
  (apply_mem_tautologicalLine_map_iff g Φ y).1 (by rwa [LinearIsometryEquiv.apply_symm_apply])

/-- The map of projectivizations sends the line spanned by `v` to the line spanned by `Φ v`. -/
@[simp]
theorem map_lineOf (v : TotalSpace F' E') (hv : v.snd ≠ 0) :
    map F F' V g Φ (lineOf (𝕜 := 𝕜) V v hv) = lineOf (𝕜 := 𝕜) V
      (TotalSpace.mk' F (g v.proj) (Φ v.proj v.snd)) ((map_ne_zero_iff _ (Φ _).injective).2 hv) :=
  (lineOf_eq_of_mem_tautologicalLine (y := map F F' V g Φ (lineOf (𝕜 := 𝕜) V v hv))
    ((apply_mem_tautologicalLine_map_iff g Φ (lineOf (𝕜 := 𝕜) V v hv)).2 (by
      rw [tautologicalLine_lineOf]; exact Submodule.mem_span_singleton_self _)) _).symm

/-- **Continuity of the map of projectivizations.** If `Φ` is continuous as a map of total spaces,
the induced map of projectivizations is continuous. -/
theorem continuous_map
    (hΦ : Continuous fun x : TotalSpace F' E' ↦ TotalSpace.mk' F (g x.proj) (Φ x.proj x.snd)) :
    Continuous (map F F' V g Φ) := by
  rw [map_eq_totalSpaceBaseMap]
  exact AssociatedBundle.continuous_totalSpaceBaseMap _
    (OrthonormalFrameBundle.continuous_totalSpaceMk_baseMap (V := V) hΦ)

variable (F) in
/-- **The isomorphism of tautological lines induced by `Φ`.** The restriction of `Φ y.proj` to the
tautological line of `y`, onto the tautological line of its image under the map of
projectivizations (`TauCeti.ProjectiveBundle.apply_mem_tautologicalLine_map_iff`). -/
def mapTautologicalEquiv (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F' E' V)) :
    TautologicalBundle 𝕜 F' E' V y ≃L[𝕜] TautologicalBundle 𝕜 F E V (map F F' V g Φ y) where
  toFun v := ⟨Φ y.proj v.val, mem_pullbackTautologicalLine_iff.2
    ((apply_mem_tautologicalLine_map_iff g Φ y).2 (mem_pullbackTautologicalLine_iff.1 v.property))⟩
  invFun w := ⟨(Φ y.proj).symm w.val, mem_pullbackTautologicalLine_iff.2
    (symm_apply_mem_tautologicalLine g Φ y (mem_pullbackTautologicalLine_iff.1 w.property))⟩
  map_add' v w := Subtype.ext (map_add (Φ y.proj) v.val w.val)
  map_smul' c v := Subtype.ext (map_smul (Φ y.proj) c v.val)
  left_inv v := Subtype.ext ((Φ y.proj).symm_apply_apply v.val)
  right_inv w := Subtype.ext ((Φ y.proj).apply_symm_apply w.val)
  continuous_toFun := ((Φ y.proj).continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((Φ y.proj).symm.continuous.comp continuous_subtypeVal).subtype_mk _

/-- The isomorphism of tautological lines is `Φ` on the underlying vectors. -/
@[simp]
theorem coe_mapTautologicalEquiv_apply (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F' E' V))
    (v : TautologicalBundle 𝕜 F' E' V y) :
    (mapTautologicalEquiv F g Φ y v).val = Φ y.proj v.val :=
  (rfl)

/-- The inverse of the isomorphism of tautological lines is `Φ⁻¹` on the underlying vectors. -/
@[simp]
theorem coe_mapTautologicalEquiv_symm_apply (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F' E' V))
    (w : TautologicalBundle 𝕜 F E V (map F F' V g Φ y)) :
    ((mapTautologicalEquiv F g Φ y).symm w).val = (Φ y.proj).symm w.val :=
  (rfl)

/-- **Continuity of the isomorphism of tautological lines.** If `Φ` is continuous on total spaces,
so is the induced map of tautological line bundles over the map of projectivizations: the total
space of a tautological line bundle is a subspace of `P(E) × E`. -/
theorem continuous_mapTautologicalEquiv
    (hΦ : Continuous fun x : TotalSpace F' E' ↦ TotalSpace.mk' F (g x.proj) (Φ x.proj x.snd)) :
    Continuous fun v : TotalSpace (Fin 1 → 𝕜) (TautologicalBundle 𝕜 F' E' V) ↦
      TotalSpace.mk' (Fin 1 → 𝕜) (map F F' V g Φ v.proj)
        (mapTautologicalEquiv F g Φ v.proj v.snd) := by
  refine (isEmbedding_totalSpace_subbundle F (Fin 1 → 𝕜)
    (pullbackTautologicalLine 𝕜 F E V)).continuous_iff.2 ?_
  refine (inducing_pullbackTotalSpaceEmbedding F E _).continuous_iff.2
    (((continuous_map g Φ hΦ).comp (FiberBundle.continuous_proj _ _)).prodMk ?_)
  exact hΦ.comp (continuous_tautologicalBundle_inclusion (𝕜 := 𝕜) (F := F') (E := E') (V := V))

end Map

/-! ### Maps induced by fibrewise injective maps -/

section MapOfInjective

variable {𝕜 : Type*} [RCLike 𝕜] {B : Type*} [TopologicalSpace B] {F : Type*}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace 𝕜 (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E] [FiniteDimensional 𝕜 F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] {E' : B → Type*}
  [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace 𝕜 (E' x)]
  [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle 𝕜 F' E']
  [ContinuousFiberNorm F' E'] [FiniteDimensional 𝕜 F']
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [FiniteDimensional 𝕜 V] [Fact (finrank 𝕜 V = finrank 𝕜 F)]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace 𝕜 V'] [CompleteSpace V']
  [FiniteDimensional 𝕜 V'] [Fact (finrank 𝕜 V' = finrank 𝕜 F')]
  (φ : ∀ b, E b →ₗ[𝕜] E' b) (hφ : ∀ b, Function.Injective (φ b))

variable (F' V') in
/-- **The map of projectivizations induced by fibrewise injective linear maps.** Injective linear
maps `φ b : E b → E' b` induce the map `P(E) → P(E')` over `B` sending the line `L` of `E b` to the
line `φ b L` of `E' b`. Unlike `TauCeti.ProjectiveBundle.map`, the two bundles may have different
ranks, as for the inclusion of a summand into a direct sum. Its body is exposed so that the base
point of an image is reducibly that of `y`. -/
@[expose, reducible] def mapOfInjective (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)) :
    TotalSpace (ℙ 𝕜 V') (ProjectiveBundle 𝕜 F' E' V') :=
  ⟨y.proj, (fiberHomeomorph y.proj).symm ((fiberHomeomorph y.proj y.snd).map (φ y.proj)
    (hφ y.proj))⟩

/-- The map of projectivizations induced by injective maps lies over the identity of `B`. -/
@[simp]
theorem proj_mapOfInjective (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)) :
    (mapOfInjective F' V' φ hφ y).proj = y.proj :=
  (rfl)

/-- The tautological line of the image of `y` is the image under `φ` of the tautological line of
`y`. -/
theorem tautologicalLine_mapOfInjective (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)) :
    tautologicalLine (mapOfInjective F' V' φ hφ y) = (tautologicalLine y).map (φ y.proj) := by
  refine (tautologicalLine_fiberHomeomorph_symm _).trans ?_
  rw [Projectivization.submodule_map, tautologicalLine_def]

/-- A vector lies on the tautological line of `y` exactly when its image under `φ` lies on the
tautological line of the image of `y`. -/
theorem apply_mem_tautologicalLine_mapOfInjective_iff
    (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)) {v : E y.proj} :
    φ y.proj v ∈ tautologicalLine (mapOfInjective F' V' φ hφ y) ↔ v ∈ tautologicalLine y := by
  rw [tautologicalLine_mapOfInjective]
  exact ⟨fun ⟨x, hx, hxv⟩ ↦ hφ y.proj hxv ▸ hx, Submodule.mem_map_of_mem⟩

/-- The map of projectivizations sends the line spanned by `v` to the line spanned by `φ v`. -/
@[simp]
theorem mapOfInjective_lineOf (v : TotalSpace F E) (hv : v.snd ≠ 0) :
    mapOfInjective F' V' φ hφ (lineOf (𝕜 := 𝕜) V v hv) =
      lineOf V' (TotalSpace.mk' F' v.proj (φ v.proj v.snd))
        ((map_ne_zero_iff _ (hφ v.proj)).2 hv) := by
  refine (lineOf_eq_of_mem_tautologicalLine ?_ _).symm
  rw [apply_mem_tautologicalLine_mapOfInjective_iff, tautologicalLine_lineOf]
  exact Submodule.mem_span_singleton_self _

/-- **Continuity of the map of projectivizations.** If `φ` is continuous as a map of total spaces,
the induced map of projectivizations is continuous: `[v] ↦ [φ v]` is continuous in `v`. -/
theorem continuous_mapOfInjective
    (hc : Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F' v.proj (φ v.proj v.snd)) :
    Continuous (mapOfInjective (F := F) (V := V) F' V' φ hφ) :=
  continuous_of_continuous_comp_lineOf <| (continuous_lineOf.comp ((hc.comp
    continuous_subtypeVal).subtype_mk fun v ↦ (map_ne_zero_iff _ (hφ _)).2 v.property)).congr
    fun v ↦ (mapOfInjective_lineOf φ hφ v.val v.property).symm

variable (F' V') in
/-- **The isomorphism of tautological lines induced by `φ`.** The restriction of `φ y.proj` to the
tautological line of `y`, onto the tautological line of its image
(`TauCeti.ProjectiveBundle.tautologicalLine_mapOfInjective`). Both are lines, so this bijective
linear map is a homeomorphism. -/
def mapOfInjectiveTautologicalEquiv (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)) :
    TautologicalBundle 𝕜 F E V y ≃L[𝕜]
      TautologicalBundle 𝕜 F' E' V' (mapOfInjective F' V' φ hφ y) :=
  haveI : FiniteDimensional 𝕜 (TautologicalBundle 𝕜 F E V y) :=
    .of_finrank_eq_succ (finrank_tautologicalBundle y)
  let f : TautologicalBundle 𝕜 F E V y →ₗ[𝕜]
      TautologicalBundle 𝕜 F' E' V' (mapOfInjective F' V' φ hφ y) :=
    { toFun v := ⟨φ y.proj v.val, mem_pullbackTautologicalLine_iff.2
        ((apply_mem_tautologicalLine_mapOfInjective_iff φ hφ y).2
          (mem_pullbackTautologicalLine_iff.1 v.property))⟩
      map_add' v w := Subtype.ext (map_add (φ y.proj) v.val w.val)
      map_smul' c v := Subtype.ext (map_smul (φ y.proj) c v.val) }
  LinearEquiv.toContinuousLinearEquiv <| LinearEquiv.ofBijective f
    ⟨fun v w h ↦ Subtype.ext (hφ y.proj (congrArg Subtype.val h)), fun w ↦ by
      have hw := mem_pullbackTautologicalLine_iff.1 w.property
      rw [tautologicalLine_mapOfInjective] at hw
      obtain ⟨v, hv, hw⟩ := hw
      exact ⟨⟨v, mem_pullbackTautologicalLine_iff.2 hv⟩, Subtype.ext hw⟩⟩

/-- The isomorphism of tautological lines is `φ` on the underlying vectors. -/
@[simp]
theorem coe_mapOfInjectiveTautologicalEquiv_apply
    (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)) (v : TautologicalBundle 𝕜 F E V y) :
    (mapOfInjectiveTautologicalEquiv F' V' φ hφ y v).val = φ y.proj v.val :=
  (rfl)

/-- The inverse of the isomorphism of tautological lines is inverse to `φ` on the underlying
vectors. -/
@[simp]
theorem apply_coe_mapOfInjectiveTautologicalEquiv_symm_apply
    (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V))
    (w : TautologicalBundle 𝕜 F' E' V' (mapOfInjective F' V' φ hφ y)) :
    φ y.proj ((mapOfInjectiveTautologicalEquiv F' V' φ hφ y).symm w).val = w.val :=
  congrArg Subtype.val ((mapOfInjectiveTautologicalEquiv F' V' φ hφ y).apply_symm_apply w)

/-- **Continuity of the isomorphism of tautological lines.** If `φ` is continuous on total spaces,
so is the induced map of tautological line bundles over the map of projectivizations: the total
space of a tautological line bundle is a subspace of `P(E) × E`. -/
theorem continuous_totalSpaceMk_mapOfInjectiveTautologicalEquiv
    (hc : Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F' v.proj (φ v.proj v.snd)) :
    Continuous fun v : TotalSpace (Fin 1 → 𝕜) (TautologicalBundle 𝕜 F E V) ↦
      TotalSpace.mk' (Fin 1 → 𝕜) (mapOfInjective F' V' φ hφ v.proj)
        (mapOfInjectiveTautologicalEquiv F' V' φ hφ v.proj v.snd) := by
  refine (isEmbedding_totalSpace_subbundle F' (Fin 1 → 𝕜)
    (pullbackTautologicalLine 𝕜 F' E' V')).continuous_iff.2 ?_
  refine (inducing_pullbackTotalSpaceEmbedding F' E' _).continuous_iff.2
    (((continuous_mapOfInjective φ hφ hc).comp (FiberBundle.continuous_proj _ _)).prodMk ?_)
  exact hc.comp (continuous_tautologicalBundle_inclusion (𝕜 := 𝕜) (F := F) (E := E) (V := V))

end MapOfInjective

/-! ### The line class -/

section LineClass

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] [FiniteDimensional ℝ F]
  {B' : Type} [TopologicalSpace B'] {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {E' : B' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  [ContinuousFiberNorm F' E'] [FiniteDimensional ℝ F']
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [FiniteDimensional ℝ V] [Fact (finrank ℝ V = finrank ℝ F)]
  {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
  [FiniteDimensional ℝ V'] [Fact (finrank ℝ V' = finrank ℝ F')]

/-- **Naturality of the line class along isomorphisms of tautological lines.** A map
`g : P(E') → P(E)` covered by a fibrewise isomorphism `ψ` of the tautological line bundles,
continuous on total spaces, pulls the line class of `P(E)` back to the line class of `P(E')`:
pulling the mod `2` Thom class back along `ψ` gives the mod `2` Thom class, whose Euler class is
the pull-back of the Euler class. -/
theorem singularCohomologyMap_modTwoLineClass_of_continuous_tautologicalEquiv
    {g : C(TotalSpace (ℙ ℝ V') (ProjectiveBundle ℝ F' E' V'),
      TotalSpace (ℙ ℝ V) (ProjectiveBundle ℝ F E V))}
    {ψ : ∀ y, TautologicalBundle ℝ F' E' V' y ≃L[ℝ] TautologicalBundle ℝ F E V (g y)}
    (hψ : Continuous fun v : TotalSpace (Fin 1 → ℝ) (TautologicalBundle ℝ F' E' V') ↦
      TotalSpace.mk' (Fin 1 → ℝ) (g v.proj) (ψ v.proj v.snd)) :
    TopCat.singularCohomologyMap (TopCat.ofHom g) 1 (modTwoLineClass F E V) =
      modTwoLineClass F' E' V' := by
  obtain ⟨u, hu⟩ := (existsUnique_isThomClass_of_subsingleton_units (F := Fin 1 → ℝ)
    (E := TautologicalBundle ℝ F E V) (ZMod 2)).exists
  have key := (ConcreteCategory.comp_apply _ _ _).symm.trans
    ((ConcreteCategory.congr_hom (eulerClass_thomPairMapOfFiberwise
      (R := ModuleCat.of (ZMod 2) (ZMod 2)) (k := ZMod 2) (M := ModuleCat.of (ZMod 2) (ZMod 2))
      (g := g) hψ (finrank ℝ (Fin 1 → ℝ))) u).trans (ConcreteCategory.comp_apply _ _ _))
  rw [singularCohomologyMap_modTwoLineClass _ hu,
    modTwoLineClass_eq (hu.thomPairMapOfFiberwise (g := g) hψ), key]
  -- Both sides are now the same `finrank_fin_fun ▸` cast of the same class. They differ only in
  -- implicit arguments of the cast, elaborated separately in
  -- `singularCohomologyMap_modTwoLineClass` and in `modTwoLineClass_eq`, which agree by unfolding
  -- but not reducibly.
  rfl

end LineClass

section LineClassMap

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] [FiniteDimensional ℝ F]
  {B' : Type} [TopologicalSpace B'] {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {E' : B' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  [ContinuousFiberNorm F' E'] [FiniteDimensional ℝ F']
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [FiniteDimensional ℝ V] [Fact (finrank ℝ V = finrank ℝ F)] [Fact (finrank ℝ V = finrank ℝ F')]
  {g : C(B', B)} {Φ : ∀ b, E' b ≃ₗᵢ[ℝ] E (g b)}

/-- **Naturality of the line class.** The map of projectivizations induced by fibrewise isometries
`Φ b : E' b ≃ₗᵢ E (g b)`, continuous on total spaces, pulls the line class of `P(E)` back to the
line class of `P(E')`: it restricts to an isomorphism of the tautological line bundles over it,
which preserves mod `2` Thom classes and their Euler classes. -/
theorem singularCohomologyMap_map_modTwoLineClass
    (hΦ : Continuous fun x : TotalSpace F' E' ↦ TotalSpace.mk' F (g x.proj) (Φ x.proj x.snd)) :
    TopCat.singularCohomologyMap (TopCat.ofHom ⟨map F F' V g Φ, continuous_map g Φ hΦ⟩) 1
      (modTwoLineClass F E V) = modTwoLineClass F' E' V :=
  singularCohomologyMap_modTwoLineClass_of_continuous_tautologicalEquiv
    (continuous_mapTautologicalEquiv (V := V) g Φ hΦ)

end LineClassMap

section LineClassMapOfInjective

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] [FiniteDimensional ℝ F]
  {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {E' : B → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  [ContinuousFiberNorm F' E'] [FiniteDimensional ℝ F']
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [FiniteDimensional ℝ V] [Fact (finrank ℝ V = finrank ℝ F)]
  {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
  [FiniteDimensional ℝ V'] [Fact (finrank ℝ V' = finrank ℝ F')]
  {φ : ∀ b, E b →ₗ[ℝ] E' b} {hφ : ∀ b, Function.Injective (φ b)}

/-- **Naturality of the line class for injective maps.** The map of projectivizations induced by
injective linear maps `φ b : E b → E' b`, continuous on total spaces, pulls the line class of
`P(E')` back to the line class of `P(E)`: it is covered by an isomorphism of the tautological line
bundles. -/
theorem singularCohomologyMap_mapOfInjective_modTwoLineClass
    (hc : Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F' v.proj (φ v.proj v.snd)) :
    TopCat.singularCohomologyMap
      (TopCat.ofHom ⟨mapOfInjective (V := V) F' V' φ hφ, continuous_mapOfInjective φ hφ hc⟩) 1
      (modTwoLineClass F' E' V') = modTwoLineClass F E V :=
  singularCohomologyMap_modTwoLineClass_of_continuous_tautologicalEquiv
    (continuous_totalSpaceMk_mapOfInjectiveTautologicalEquiv φ hφ hc)

end LineClassMapOfInjective

end TauCeti.ProjectiveBundle
