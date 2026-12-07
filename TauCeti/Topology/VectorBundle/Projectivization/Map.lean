/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Associated.BaseMap
public import TauCeti.Topology.VectorBundle.Projectivization.LineClass
public import TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv

/-!
# Maps of projectivizations induced by fibrewise isometries

Let `E → B` and `E' → B'` be vector bundles over `𝕜 = ℝ` or `ℂ` with fibre inner products, let
`g : B' → B` be a continuous map, and let `Φ b : E' b ≃ₗᵢ E (g b)` be linear isometric equivalences
of the fibres, continuous as a map of total spaces: a bundle isometry covering `g`. The pullback
`g^* E → E` and an isometric isomorphism of bundles over `B` are the two basic examples.

Composing frames with `Φ` is a map of orthonormal frame bundles over `g`, equivariant for the
unitary group of the model space `V`, so it induces a map of projectivizations
`P(Φ) : P(E') → P(E)` over `g` (`TauCeti.ProjectiveBundle.map`), sending the line `L` of `E' b` to
the line `Φ b L` of `E (g b)` (`TauCeti.ProjectiveBundle.fiberHomeomorph_map`). It is continuous
(`TauCeti.ProjectiveBundle.continuous_map`), and it carries the tautological line of a point to the
image under `Φ` of its tautological line (`TauCeti.ProjectiveBundle.tautologicalLine_map`).

So `Φ` restricts to a fibrewise isomorphism from the tautological line bundle of `P(E')` to that of
`P(E)` over `P(Φ)`. Euler classes are natural for such maps
(`TauCeti.eulerClass_thomPairMapOfFiberwise`), and mod `2` Thom classes are unique, so `P(Φ)` pulls
the line class of `P(E)` back to the line class of `P(E')`
(`TauCeti.ProjectiveBundle.singularCohomologyMap_map_modTwoLineClass`). This is the input of the
naturality of the Stiefel–Whitney classes
(`TauCeti.singularCohomologyMap_stiefelWhitneyClass`).

## Main definitions

* `TauCeti.ProjectiveBundle.map g Φ`: the map `P(E') → P(E)` of projectivizations over `g`
  induced by fibrewise isometries `Φ b : E' b ≃ₗᵢ E (g b)`.

## Main results

* `TauCeti.ProjectiveBundle.fiberHomeomorph_map`: the map sends the line `L` to `Φ L`.
* `TauCeti.ProjectiveBundle.tautologicalLine_map`: it carries tautological lines to their images
  under `Φ`.
* `TauCeti.ProjectiveBundle.continuous_map`: it is continuous when `Φ` is continuous on total
  spaces.
* `TauCeti.ProjectiveBundle.singularCohomologyMap_map_modTwoLineClass`: it pulls the line class
  back to the line class.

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

section FrameMap

variable {𝕜 : Type*} [RCLike 𝕜] {B : Type*} {F : Type*} {E : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace 𝕜 (E x)]
  [TopologicalSpace (TotalSpace F E)]
  {B' : Type*} {F' : Type*} {E' : B' → Type*} [∀ x, NormedAddCommGroup (E' x)]
  [∀ x, InnerProductSpace 𝕜 (E' x)] [TopologicalSpace (TotalSpace F' E')]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  (g : B' → B) (Φ : ∀ b, E' b ≃ₗᵢ[𝕜] E (g b))

/-- The map of orthonormal frames over `g` induced by `Φ`: a frame `ψ` of `E' b` goes to the frame
`Φ b ∘ ψ` of `E (g b)`. -/
private def frameMap (b : B') (ψ : OrthonormalFrameBundle.Fiber 𝕜 F' E' V b) :
    OrthonormalFrameBundle.Fiber 𝕜 F E V (g b) :=
  .ofFrame (ψ.frame.trans (Φ b))

/-- The frame map is continuous on total spaces when `Φ` is: the frame bundles carry the topology
of pointwise convergence of frames. -/
private theorem continuous_frameMap
    (hΦ : Continuous fun x : TotalSpace F' E' ↦ TotalSpace.mk' F (g x.proj) (Φ x.proj x.snd)) :
    Continuous fun x : TotalSpace (unitary (V →L[𝕜] V)) (OrthonormalFrameBundle.Fiber 𝕜 F' E' V) ↦
      TotalSpace.mk' (unitary (V →L[𝕜] V)) (g x.proj) (frameMap (F := F) g Φ x.proj x.snd) := by
  refine continuous_induced_rng.2 (OrthonormalFrameBundle.continuous_iff.2 fun v ↦ ?_)
  refine (hΦ.comp ((OrthonormalFrameBundle.continuous_totalSpaceMk_frame (𝕜 := 𝕜) (F := F')
    (E := E') (V := V) v).comp
      (OrthonormalFrameBundle.totalSpaceHomeomorph (F := F') (E := E') (V := V)).continuous)).congr
    fun x ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply,
    OrthonormalFrameBundle.coe_totalSpaceHomeomorph, OrthonormalFrameBundle.totalSpaceEquiv_apply,
    OrthonormalFrameBundle.totalSpaceEquiv_apply]
  rfl

end FrameMap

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
`[ψ, ℓ]` of a frame and a line of `V` to `[Φ ∘ ψ, ℓ]`: the line `L` of `E' b` goes to the line
`Φ b L` of `E (g b)` (`TauCeti.ProjectiveBundle.fiberHomeomorph_map`). Its body is exposed so that
the base point of an image is reducibly `g` of the base point. -/
@[reducible, expose] def map (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F' E' V)) :
    TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V) :=
  ⟨g y.proj, AssociatedBundle.baseMapEquiv g (fun b ψ ↦ .ofFrame (ψ.frame.trans (Φ b)))
    (fun _ _ _ ↦ congrArg OrthonormalFrameBundle.Fiber.ofFrame
      (LinearIsometryEquiv.trans_assoc _ _ _)) y.proj y.snd⟩

/-- The map of projectivizations lies over `g`. -/
@[simp]
theorem proj_map (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F' E' V)) :
    (map F F' V g Φ y).proj = g y.proj :=
  (rfl)

/-- The map of projectivizations is the map of associated bundles induced by the frame map. -/
private theorem map_eq_totalSpaceBaseMap :
    map F F' V g Φ = AssociatedBundle.totalSpaceBaseMap g (frameMap (F := F) g Φ)
      (fun _ _ _ ↦ congrArg OrthonormalFrameBundle.Fiber.ofFrame
        (LinearIsometryEquiv.trans_assoc _ _ _)) :=
  funext fun _ ↦ (AssociatedBundle.totalSpaceBaseMap_def _ _ _ _).symm

/-- The map of projectivizations sends `[ψ, ℓ]` over `b` to `[Φ b ∘ ψ, ℓ]` over `g b`. -/
@[simp]
theorem map_mk {b : B'} (ψ : OrthonormalFrameBundle.Fiber 𝕜 F' E' V b) (ℓ : ℙ 𝕜 V) :
    map F F' V g Φ ⟨b, AssociatedBundle.mk (unitary (V →L[𝕜] V)) ψ ℓ⟩ =
      ⟨g b, AssociatedBundle.mk (unitary (V →L[𝕜] V)) (.ofFrame (ψ.frame.trans (Φ b))) ℓ⟩ := by
  rw [map_eq_totalSpaceBaseMap]
  exact AssociatedBundle.totalSpaceBaseMap_mk _ _ _ ψ ℓ

/-- **The map of projectivizations sends a line to its image.** The image of a point representing
the line `L` of `E' b` represents the line `Φ b L` of `E (g b)`. -/
theorem fiberHomeomorph_map (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F' E' V)) :
    fiberHomeomorph (g y.proj) (map F F' V g Φ y).snd =
      (Φ y.proj).toLinearEquiv.mapProjectivization (fiberHomeomorph y.proj y.snd) := by
  obtain ⟨b, w⟩ := y
  obtain ⟨ψ, ℓ, rfl⟩ := AssociatedBundle.exists_mk w
  rw [map_mk, fiberHomeomorph_mk, fiberHomeomorph_mk,
    LinearEquiv.mapProjectivization_mapProjectivization]
  rfl

/-- **The map of projectivizations on tautological lines.** The tautological line of the image of
`y` is the image under `Φ` of the tautological line of `y`. -/
theorem tautologicalLine_map (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F' E' V)) :
    tautologicalLine (map F F' V g Φ y) =
      (tautologicalLine y).map ((Φ y.proj).toLinearEquiv : E' y.proj →ₗ[𝕜] E (g y.proj)) := by
  rw [tautologicalLine_def (map F F' V g Φ y), tautologicalLine_def y,
    ← LinearEquiv.submodule_mapProjectivization, ← fiberHomeomorph_map (F := F) g Φ y]

/-- A vector lies on the tautological line of `y` exactly when its image under `Φ` lies on the
tautological line of the image of `y`. -/
@[simp]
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

/-- **Continuity of the map of projectivizations.** If `Φ` is continuous as a map of total spaces,
the induced map of projectivizations is continuous. -/
theorem continuous_map
    (hΦ : Continuous fun x : TotalSpace F' E' ↦ TotalSpace.mk' F (g x.proj) (Φ x.proj x.snd)) :
    Continuous (map F F' V g Φ) := by
  rw [map_eq_totalSpaceBaseMap]
  exact AssociatedBundle.continuous_totalSpaceBaseMap _ (continuous_frameMap g Φ hΦ)

end Map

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
  [FiniteDimensional ℝ V] [Fact (finrank ℝ V = finrank ℝ F)] [Fact (finrank ℝ V = finrank ℝ F')]
  {g : C(B', B)} {Φ : ∀ b, E' b ≃ₗᵢ[ℝ] E (g b)}

/-- The restriction of `Φ` to the tautological line of `y`, onto the tautological line of its
image under the map of projectivizations. -/
private def tautologicalEquiv (y : TotalSpace (ℙ ℝ V) (ProjectiveBundle ℝ F' E' V)) :
    TautologicalBundle ℝ F' E' V y ≃L[ℝ] TautologicalBundle ℝ F E V (map F F' V g Φ y) where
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

/-- The restriction of `Φ` to the tautological lines is continuous on total spaces: the total space
of the tautological line bundle is a subspace of `P(E) × E`. -/
private theorem continuous_tautologicalEquiv
    (hΦ : Continuous fun x : TotalSpace F' E' ↦ TotalSpace.mk' F (g x.proj) (Φ x.proj x.snd)) :
    Continuous fun v : TotalSpace (Fin 1 → ℝ) (TautologicalBundle ℝ F' E' V) ↦
      TotalSpace.mk' (Fin 1 → ℝ) (map F F' V g Φ v.proj) (tautologicalEquiv v.proj v.snd) := by
  refine (isEmbedding_totalSpace_subbundle F (Fin 1 → ℝ)
    (pullbackTautologicalLine ℝ F E V)).continuous_iff.2 ?_
  refine (inducing_pullbackTotalSpaceEmbedding F E _).continuous_iff.2
    (((continuous_map g Φ hΦ).comp (FiberBundle.continuous_proj _ _)).prodMk ?_)
  exact hΦ.comp (continuous_tautologicalBundle_inclusion (𝕜 := ℝ) (F := F') (E := E') (V := V))

/-- **Naturality of the line class.** The map of projectivizations induced by fibrewise isometries
`Φ b : E' b ≃ₗᵢ E (g b)`, continuous on total spaces, pulls the line class of `P(E)` back to the
line class of `P(E')`: it restricts to an isomorphism of the tautological line bundles over it,
which preserves mod `2` Thom classes and their Euler classes. -/
theorem singularCohomologyMap_map_modTwoLineClass
    (hΦ : Continuous fun x : TotalSpace F' E' ↦ TotalSpace.mk' F (g x.proj) (Φ x.proj x.snd)) :
    TopCat.singularCohomologyMap (TopCat.ofHom ⟨map F F' V g Φ, continuous_map g Φ hΦ⟩) 1
      (modTwoLineClass F E V) = modTwoLineClass F' E' V := by
  obtain ⟨u, hu⟩ := (existsUnique_isThomClass_of_subsingleton_units (F := Fin 1 → ℝ)
    (E := TautologicalBundle ℝ F E V) (ZMod 2)).exists
  have hψ := continuous_tautologicalEquiv (V := V) hΦ
  -- Pulling the Thom class back along the isomorphism of tautological line bundles over the map of
  -- projectivizations gives a Thom class of the tautological line bundle of `P(E')`, whose Euler
  -- class is the pull-back of the Euler class.
  have key := (ConcreteCategory.comp_apply _ _ _).symm.trans
    ((ConcreteCategory.congr_hom (eulerClass_thomPairMapOfFiberwise
      (R := ModuleCat.of (ZMod 2) (ZMod 2)) (k := ZMod 2) (M := ModuleCat.of (ZMod 2) (ZMod 2))
      (g := ⟨_, continuous_map g Φ hΦ⟩) hψ (finrank ℝ (Fin 1 → ℝ))) u).trans
      (ConcreteCategory.comp_apply _ _ _))
  rw [singularCohomologyMap_modTwoLineClass _ hu,
    modTwoLineClass_eq (hu.thomPairMapOfFiberwise (g := ⟨_, continuous_map g Φ hΦ⟩) hψ), key]
  rfl

end LineClass

end TauCeti.ProjectiveBundle
