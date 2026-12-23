/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import TauCeti.Topology.VectorBundle.Projectivization.Tautological
public import TauCeti.Topology.VectorBundle.Subbundle.LineSplitting
public import TauCeti.Topology.VectorBundle.Subbundle.Orthogonal
import Mathlib.Topology.VectorBundle.FiniteDimensional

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

## Main results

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

open ProjectiveBundle

variable {𝕜 : Type u} [RCLike 𝕜]

/-- **The splitting principle for vector bundles.** Let `P` be a class of maps that contains the
identities and is closed under composition, and contains the projection `P(E) → B` for every bundle
`E` of positive rank over a compact base `B`. For every vector bundle `E` of rank `n` with fibre
inner products over a compact base `B` there are a compact space `X` and a map `f : X → B` in `P`
such that the pullback of `E` along `f` is the orthogonal sum of `n` line subbundles. -/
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
    -- The fibre of the pullback along the identity over `x` is `E x` by definition of
    -- `Bundle.Pullback`.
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
    -- The fibre of `q^* E` over `y` is `E y.proj` by definition of `Bundle.Pullback`.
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
    -- By definition of `Bundle.Pullback`, the fibre of `(q ∘ g)^* E` over `x` and the fibre of
    -- `q^* E` over `g x` are both `E (q (g x))`, so `L₀ (g x)` is a subspace of the former.
    have (x : X) : Submodule.HasOrthogonalProjection
        (E := (((q.comp g : C(X, B)) : X → B) *ᵖ E) x) (L₀ (g x)) := horth (g x)
    -- The inclusion of `g^* (L₀ᗮ)` into `(q ∘ g)^* E` is continuous: it lies over the identity of
    -- `X`, and its composite with the lift `(q ∘ g)^* E → E` is the pullback
    -- `g^* (L₀ᗮ) → g^* q^* E` of the inclusion `L₀ᗮ → q^* E`, followed by the lifts
    -- `g^* q^* E → q^* E → E`.
    have hφ : Continuous fun p : TotalSpace (Fin n → 𝕜) ((g : X → Q) *ᵖ fun y ↦ (L₀ y)ᗮ) ↦
        TotalSpace.mk' F (E := ((q.comp g : C(X, B)) : X → B) *ᵖ E) p.proj
          ((L₀ (g p.proj))ᗮ.subtypeₗᵢ p.snd) :=
      Pullback.continuous_iff.2 ⟨Pullback.continuous_proj _ _ _,
        (Pullback.continuous_lift F E q).comp <| (Pullback.continuous_lift F _ g).comp <|
          Pullback.continuous_fiberwise (Φ := fun y ↦ (L₀ y)ᗮ.subtypeₗᵢ) hincl g⟩
    exact ⟨X, inferInstance, inferInstance, q.comp g, P.comp_mem (TopCat.ofHom g)
      (projHom 𝕜 F E V) hg (hP (by omega)), _,
      hL.cons (E := ((q.comp g : C(X, B)) : X → B) *ᵖ E) (hL₀.pullback_comp g)
        (fun x ↦ (L₀ (g x))ᗮ.subtypeₗᵢ) hφ fun x ↦ (L₀ (g x))ᗮ.range_subtype⟩

end TauCeti
