/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import TauCeti.Topology.VectorBundle.Projectivization.Tautological
import Mathlib.Topology.VectorBundle.FiniteDimensional
import TauCeti.Topology.VectorBundle.Subbundle.Map
import TauCeti.Topology.VectorBundle.Subbundle.Orthogonal

/-!
# The splitting principle for vector bundles

Let `E → B` be a vector bundle of rank `n` over `𝕜 = ℝ` or `ℂ` with fibre inner products over a
compact base. This file constructs a compact space `X` and a map `f : X → B`, a composite of
projections of projectivizations of vector bundles, such that the pullback of `E` to `X` is the
orthogonal sum of `n` line subbundles (`TauCeti.exists_isOrthogonalLineSplitting`).

The construction is iterated projectivization. The pullback `π^* E` to the projectivization
`π : P(E) → B` contains the tautological line bundle `L₀`, and the orthogonal complement of `L₀` is
a subbundle of rank `n - 1` (`TauCeti.HasLocalSubbundleFrames.orthogonal`). By induction the
complement splits after a further pullback `g : X → P(E)`, and the lines obtained, with `g^* L₀`,
split the pullback of `E` along `π ∘ g`. A point of `X` is a full flag of a fibre of `E`, given by
its successive orthogonal lines.

The theorem is stated for a class `P` of maps that contains the identities, is closed under
composition, and contains the projections of the projectivizations of bundles of positive rank;
the map `f` then belongs to `P`. In applications `P` consists of the maps that are injective on
some cohomology theory. No characteristic class enters, so the theorem can be used to construct
them and to prove their sum formulas.

A splitting is recorded as a family of subspaces of the fibres of the bundle
(`TauCeti.IsOrthogonalLineSplitting`), so no isomorphism with an external direct sum is chosen.

## Main definitions

* `TauCeti.IsOrthogonalLineSplitting F L`: the line subbundles `L 0, …, L (n - 1)` of a bundle with
  fibre inner products are orthogonal and span it.

## Main results

* `TauCeti.IsOrthogonalLineSplitting.isInternal`: each fibre is the internal direct sum of the
  lines.
* `TauCeti.IsOrthogonalLineSplitting.pullback`: splittings pull back.
* `TauCeti.IsOrthogonalLineSplitting.cons`: a line subbundle and a splitting of its orthogonal
  complement give a splitting.
* `TauCeti.IsOrthogonalLineSplitting.tail`: the other lines split the orthogonal complement of the
  first one.
* `TauCeti.exists_isOrthogonalLineSplitting`: the splitting principle.

## References

* A. Hatcher, [*Vector Bundles and K-Theory*](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf),
  Section 3.1 (the projective bundle and its canonical line bundle).
-/

public section

noncomputable section

open Bundle CategoryTheory Function Module
open scoped LinearAlgebra.Projectivization

universe u

namespace TauCeti

section Splitting

variable {𝕜 B : Type*} [RCLike 𝕜] [TopologicalSpace B] (F : Type*) {E : B → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace 𝕜 (E x)] {n : ℕ}

/-- An **orthogonal splitting** of a bundle `E` into `n` line subbundles `L 0, …, L (n - 1)`: each
`L i` is a family of lines of the fibres of `E` with continuous local frames, different ones are
orthogonal in every fibre, and together they span every fibre. -/
structure IsOrthogonalLineSplitting (L : Fin n → Π x, Submodule 𝕜 (E x)) : Prop where
  /-- Each summand is a line subbundle. -/
  hasLocalSubbundleFrames (i : Fin n) : HasLocalSubbundleFrames F (Fin 1) (L i)
  /-- Different summands are orthogonal. -/
  pairwise_isOrtho (x : B) : Pairwise fun i j ↦ L i x ⟂ L j x
  /-- The summands span the bundle. -/
  iSup_eq_top (x : B) : ⨆ i, L i x = ⊤

namespace IsOrthogonalLineSplitting

variable {F} {L : Fin n → Π x, Submodule 𝕜 (E x)}

/-- The summands of a splitting into line subbundles are lines. -/
theorem finrank_eq_one (hL : IsOrthogonalLineSplitting F L) (i : Fin n) (x : B) :
    finrank 𝕜 (L i x) = 1 := by
  simpa using (hL.hasLocalSubbundleFrames i).finrank_eq x

/-- The lines of a splitting form an orthogonal family in every fibre. -/
theorem orthogonalFamily (hL : IsOrthogonalLineSplitting F L) (x : B) :
    OrthogonalFamily 𝕜 (fun i ↦ L i x) fun i ↦ (L i x).subtypeₗᵢ :=
  OrthogonalFamily.of_pairwise (hL.pairwise_isOrtho x)

/-- Every fibre is the internal direct sum of the lines of a splitting. -/
theorem isInternal (hL : IsOrthogonalLineSplitting F L) (x : B) :
    DirectSum.IsInternal fun i ↦ L i x :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (hL.orthogonalFamily x).independent (hL.iSup_eq_top x)

/-- A splitting into line subbundles has as many summands as the rank of the bundle. -/
theorem eq_finrank [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiberBundle F E] [VectorBundle 𝕜 F E]
    [FiniteDimensional 𝕜 F] [Nonempty B] (hL : IsOrthogonalLineSplitting F L) :
    n = finrank 𝕜 F := by
  obtain ⟨x⟩ := ‹Nonempty B›
  have := VectorBundle.finiteDimensional 𝕜 F E x
  have h := (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun i ↦ L i x)
    (hL.isInternal x)).finrank_eq
  rw [Module.finrank_directSum] at h
  simpa [hL.finrank_eq_one, (VectorBundle.continuousLinearEquivAt 𝕜 F E x).finrank_eq] using h

/-- The pullback of an orthogonal splitting into line subbundles is one of the pullback bundle. -/
theorem pullback {B' : Type*} [TopologicalSpace B']
    (hL : IsOrthogonalLineSplitting F L) (f : C(B', B)) :
    IsOrthogonalLineSplitting F (E := (f : B' → B) *ᵖ E) fun i y ↦ L i (f y) where
  hasLocalSubbundleFrames i := (hL.hasLocalSubbundleFrames i).pullback f
  pairwise_isOrtho y := hL.pairwise_isOrtho (f y)
  iSup_eq_top y := hL.iSup_eq_top (f y)

/-- The empty family is an orthogonal splitting of a bundle with zero fibres. -/
theorem of_subsingleton [∀ x, Subsingleton (E x)] (L : Fin 0 → Π x, Submodule 𝕜 (E x)) :
    IsOrthogonalLineSplitting F L where
  hasLocalSubbundleFrames i := i.elim0
  pairwise_isOrtho _ i := i.elim0
  iSup_eq_top _ := Subsingleton.elim _ _

/-- **Splitting off one line.** Let `L₀` be a line subbundle of `E`, and `φ` a continuous fibrewise
isometric embedding of a bundle `E'` into `E` whose range is the orthogonal complement of `L₀`. Then
`L₀` and the images of the lines of an orthogonal splitting of `E'` form an orthogonal splitting
of `E`. -/
theorem cons {F' : Type*} {E' : B → Type*} [TopologicalSpace (TotalSpace F' E')]
    [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace 𝕜 (E' x)]
    {L' : Fin n → Π x, Submodule 𝕜 (E' x)} (hL' : IsOrthogonalLineSplitting F' L')
    {L₀ : Π x, Submodule 𝕜 (E x)} [∀ x, (L₀ x).HasOrthogonalProjection]
    (hL₀ : HasLocalSubbundleFrames F (Fin 1) L₀) (φ : Π x, E' x →ₗᵢ[𝕜] E x)
    (hφ : Continuous fun p : TotalSpace F' E' ↦ TotalSpace.mk' F p.proj (φ p.proj p.snd))
    (hrange : ∀ x, (φ x).toLinearMap.range = (L₀ x)ᗮ) :
    IsOrthogonalLineSplitting F (Fin.cons (α := fun _ ↦ Π x, Submodule 𝕜 (E x)) L₀
      fun i x ↦ (L' i x).map (φ x).toLinearMap) where
  hasLocalSubbundleFrames i := by
    cases i using Fin.cases with
    | zero => exact hL₀
    | succ i =>
      exact (hL'.hasLocalSubbundleFrames i).map (φ := fun x ↦ (φ x).toLinearMap) hφ
        fun x ↦ (φ x).injective
  pairwise_isOrtho x i j hij := by
    have h (i) : (L' i x).map (φ x).toLinearMap ⟂ L₀ x :=
      LinearMap.map_le_range.trans (hrange x).le
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => exact (h j).symm
    | succ i =>
      cases j using Fin.cases with
      | zero => exact h i
      | succ j =>
        exact (hL'.pairwise_isOrtho x fun hij' ↦ hij (congrArg Fin.succ hij')).map (φ x)
  iSup_eq_top x := by
    rw [← (L₀ x).sup_orthogonal_of_hasOrthogonalProjection, ← hrange x, LinearMap.range_eq_map,
      ← hL'.iSup_eq_top x, Submodule.map_iSup]
    refine le_antisymm (iSup_le fun i ↦ ?_) (sup_le ?_ (iSup_le fun i ↦ ?_))
    · cases i using Fin.cases with
      | zero => exact le_sup_left
      | succ i => exact (le_iSup (fun i ↦ (L' i x).map (φ x).toLinearMap) i).trans le_sup_right
    · exact le_iSup_of_le 0 le_rfl
    · exact le_iSup_of_le i.succ le_rfl

/-- **Restricting to the complement of the first line.** If `L 0, …, L n` is an orthogonal splitting
of `E` into line subbundles, then `L 1, …, L n` is one of the orthogonal complement of `L 0`, for
the subspace topology on the total space of the complement. -/
theorem tail {L : Fin (n + 1) → Π x, Submodule 𝕜 (E x)} (hL : IsOrthogonalLineSplitting F L)
    (F' : Type*) :
    letI := subbundleTopology F (F' := F') fun x ↦ (L 0 x)ᗮ
    IsOrthogonalLineSplitting F' (E := fun x ↦ (L 0 x)ᗮ)
      fun i x ↦ (L i.succ x).comap (L 0 x)ᗮ.subtype := by
  let := subbundleTopology F (F' := F') fun x ↦ (L 0 x)ᗮ
  have hle (i : Fin n) (x : B) : L i.succ x ≤ (L 0 x)ᗮ :=
    hL.pairwise_isOrtho x (Fin.succ_ne_zero i)
  refine ⟨fun i ↦ (hL.hasLocalSubbundleFrames i.succ).comap_subtype (hle i), fun x i j hij ↦ ?_,
    fun x ↦ Submodule.map_injective_of_injective (L 0 x)ᗮ.subtype_injective ?_⟩
  · refine Submodule.isOrtho_iff_inner_eq.2 fun u hu v hv ↦ ?_
    exact Submodule.isOrtho_iff_inner_eq.1
      (hL.pairwise_isOrtho x fun h ↦ hij (Fin.succ_injective n h)) u hu v hv
  · -- By modularity the other lines span the complement of `L 0`.
    have hsup : L 0 x ⊔ ⨆ i : Fin n, L i.succ x = ⊤ := by
      refine top_unique ((hL.iSup_eq_top x).ge.trans (iSup_le fun i ↦ ?_))
      cases i using Fin.cases with
      | zero => exact le_sup_left
      | succ i => exact (le_iSup (fun i : Fin n ↦ L i.succ x) i).trans le_sup_right
    have hmod := sup_inf_assoc_of_le (L 0 x) (iSup_le fun i ↦ hle i x)
    rw [sup_comm, hsup, top_inf_eq, (L 0 x).inf_orthogonal_eq_bot, sup_bot_eq] at hmod
    have hinf (i : Fin n) : (L 0 x)ᗮ ⊓ L i.succ x = L i.succ x := inf_eq_right.2 (hle i x)
    simp only [Submodule.map_iSup, Submodule.map_comap_subtype, Submodule.map_subtype_top, hinf]
    exact hmod.symm

end IsOrthogonalLineSplitting

end Splitting

/-! ### The splitting principle -/

section SplittingPrinciple

open ProjectiveBundle

variable {𝕜 : Type u} [RCLike 𝕜]

/-- **The splitting principle for vector bundles.** Let `P` be a class of maps that contains the
identities and is closed under composition, and contains the projection `P(E) → B` for every bundle
`E` of positive rank over a compact base `B`. For every vector bundle `E` of rank `n` with fibre
inner products over a compact base `B` there are a compact space `X` and a map `f : X → B` in `P`
such that the pullback of `E` along `f` is the orthogonal sum of `n` line subbundles.

The map `f` is an iterated projectivization: `X` is `B` for `n = 0`, and in positive rank it is the
space given by induction for the orthogonal complement of the tautological line over `P(E)`. -/
theorem exists_isOrthogonalLineSplitting (P : MorphismProperty TopCat.{u}) [P.IsMultiplicative]
    (hP : ∀ {B : Type u} [TopologicalSpace B] [CompactSpace B] {F : Type u} [NormedAddCommGroup F]
      [NormedSpace 𝕜 F] {E : B → Type u} [∀ x, NormedAddCommGroup (E x)]
      [∀ x, InnerProductSpace 𝕜 (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
      [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E] [FiniteDimensional 𝕜 F]
      {V : Type u} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
      [FiniteDimensional 𝕜 V] [Fact (finrank 𝕜 V = finrank 𝕜 F)],
      0 < finrank 𝕜 F → P (projHom 𝕜 F E V))
    {B : Type u} [TopologicalSpace B] [CompactSpace B] {F : Type u} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] (E : B → Type u) [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace 𝕜 (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E] [FiniteDimensional 𝕜 F]
    {n : ℕ} (hn : finrank 𝕜 F = n) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : CompactSpace X) (f : C(X, B)),
      P (TopCat.ofHom f) ∧
        ∃ L : Fin n → Π x, Submodule 𝕜 (((f : X → B) *ᵖ E) x), IsOrthogonalLineSplitting F L := by
  induction n generalizing B F with
  | zero =>
    have (x : B) : Subsingleton (E x) :=
      have := finrank_zero_iff.1 hn
      (VectorBundle.continuousLinearEquivAt 𝕜 F E x).toEquiv.subsingleton
    have (x : B) : Subsingleton ((((ContinuousMap.id B : C(B, B)) : B → B) *ᵖ E) x) := this x
    exact ⟨B, inferInstance, inferInstance, .id B, P.id_mem (TopCat.of B), fun i ↦ i.elim0,
      .of_subsingleton _⟩
  | succ n ih =>
    -- Over `P(E)` split off the tautological line and split its orthogonal complement.
    let V := EuclideanSpace 𝕜 (Fin (n + 1))
    have : Fact (finrank 𝕜 V = finrank 𝕜 F) := ⟨by simp [V, hn]⟩
    have (x : B) : FiniteDimensional 𝕜 (E x) := VectorBundle.finiteDimensional 𝕜 F E x
    let Q := TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)
    let q : C(Q, B) := proj 𝕜 F E V
    let L₀ : Π y : Q, Submodule 𝕜 (((q : Q → B) *ᵖ E) y) := pullbackTautologicalLine 𝕜 F E V
    have hL₀ : HasLocalSubbundleFrames F (Fin 1) L₀ :=
      hasLocalSubbundleFrames_pullbackTautologicalLine
    have (y : Q) : FiniteDimensional 𝕜 (((q : Q → B) *ᵖ E) y) := this y.proj
    have horth (y : Q) : (L₀ y).HasOrthogonalProjection := inferInstance
    have hC : HasLocalSubbundleFrames F (Fin n) fun y ↦ (L₀ y)ᗮ := by
      simpa [hn] using hL₀.orthogonal
    let : TopologicalSpace (TotalSpace (Fin n → 𝕜) fun y ↦ (L₀ y)ᗮ) := subbundleTopology F _
    let : FiberBundle (Fin n → 𝕜) fun y ↦ (L₀ y)ᗮ := hC.fiberBundle
    have : VectorBundle 𝕜 (Fin n → 𝕜) fun y ↦ (L₀ y)ᗮ := hC.vectorBundle
    have hincl := (isEmbedding_totalSpace_subbundle F (Fin n → 𝕜) fun y ↦ (L₀ y)ᗮ).continuous
    have : ContinuousFiberNorm (Fin n → 𝕜) fun y ↦ (L₀ y)ᗮ :=
      continuousFiberNorm_subbundle F _ _
    obtain ⟨X, _, _, g, hg, L, hL⟩ := ih (F := Fin n → 𝕜) (fun y ↦ (L₀ y)ᗮ) (by simp)
    have (x : X) : Submodule.HasOrthogonalProjection
        (E := (((q.comp g : C(X, B)) : X → B) *ᵖ E) x) (L₀ (g x)) := horth (g x)
    exact ⟨X, inferInstance, inferInstance, q.comp g, P.comp_mem (TopCat.ofHom g)
      (projHom 𝕜 F E V) hg (hP (by omega)), _,
      hL.cons (E := ((q.comp g : C(X, B)) : X → B) *ᵖ E) (hL₀.pullback_comp g)
        (fun x ↦ (L₀ (g x))ᗮ.subtypeₗᵢ)
        ((inducing_pullbackTotalSpaceEmbedding F E (q.comp g)).continuous_iff.2 <|
          (FiberBundle.continuous_proj (Fin n → 𝕜) _).prodMk <|
            (Pullback.continuous_lift F E q).comp (hincl.comp
              (Pullback.continuous_lift (Fin n → 𝕜) _ g)))
        fun x ↦ (L₀ (g x))ᗮ.range_subtype⟩

end SplittingPrinciple

end TauCeti
