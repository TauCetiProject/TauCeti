/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Associated.Borel
public import TauCeti.Topology.VectorBundle.EulerClass
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# The Borel construction of an equivariant vector bundle

Let `P → B` be a principal `G`-bundle, and let `E → Y` be a vector bundle with model fibre `V` on
which `G` acts by linear maps of each fibre, continuously on the total space, and trivially on
the base `Y`. The Borel construction `P ×_G E → B × Y` (`TauCeti.BorelBundle G P E`) is a fibre
bundle with fibre `E y` over `(b, y)`. This file proves that it is a vector bundle, and computes its
zero section and its Thom pair.

For the universal bundle `P = EG → BG` this is the Borel construction `EG ×_G E → BG × Y` of the
`G`-vector bundle `E`. When `Y` is a fixed component of a torus action on a manifold and `E` its
normal bundle, the equivariant Thom and Euler classes of `E` are the Thom and Euler classes of that
universal bundle (Atiyah–Bott, §2). For a finite stage `P = ETₙ → (CPⁿ)^ι` of the universal bundle
of a torus `T`, the bundle `ETₙ ×_T E → (CPⁿ)^ι × Y` is the restriction of the universal one along
`(CPⁿ)^ι × Y → BT × Y`, and its Thom and Euler classes are the restrictions of the equivariant
classes. A single finite stage does not determine the equivariant classes in all degrees.

**Linearity.** The chart `TauCeti.BorelBundle.trivialization` is linear on fibres because `G` acts
linearly and the trivialization of `E` is linear. The coordinate changes between such charts are
continuous since `V` is finite-dimensional.

**The Thom pair.** The homeomorphism `TauCeti.BorelBundle.homeomorph` identifies the Thom pair of
the Borel construction, the total space with the complement of the zero section, with the pair
formed by `P ×_G E` and the subset of points with nonzero preferred coordinate
(`TauCeti.BorelBundle.thomPairIso`). When `G` preserves the zero vectors of `E`, as it does for a
linear action, it preserves the complement `E₀` of the zero section. Then this subset is
`P ×_G E₀`, the classes `[p, v]` with `v ≠ 0`
(`TauCeti.BorelBundle.mk_mem_zeroSectionCompl_iff`), and the zero section consists of the classes
`[p, 0]` (`TauCeti.BorelBundle.homeomorph_zeroSection`).

## Main definitions

* `TauCeti.BorelBundle.thomPairIso`: the Thom pair of the Borel construction, as a pair of subspaces
  of `P ×_G E`.

## Main results

* `TauCeti.BorelBundle.instVectorBundle`: the Borel construction is a vector bundle over `B × Y`
  when `E` is one and `V` is finite-dimensional over a complete field.
* `TauCeti.BorelBundle.mk_mem_zeroSectionCompl_iff` and
  `TauCeti.BorelBundle.homeomorph_zeroSection`: the complement of the zero section and the zero
  section in terms of classes `[p, v]`.

## References

* A. Borel, *Seminar on Transformation Groups*, Annals of Mathematics Studies 46, Princeton
  University Press, 1960, Chapter IV.
* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §2 (equivariant Thom and Euler classes of normal bundles of fixed components).
* G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §1 (`G`-vector bundles).
-/

public section

noncomputable section

open Bundle Set Topology

namespace TauCeti.BorelBundle

/-! ### The fibres -/

section Fiber

variable {G B Y : Type*} {P : B → Type*} {E : Y → Type*}

-- The fibre over `(b, y)` is a type synonym of `E y`, with its structure.
instance instZero [∀ y, Zero (E y)] (z : B × Y) : Zero (BorelBundle G P E z) :=
  inferInstanceAs (Zero (E z.2))

instance instAddCommMonoid [∀ y, AddCommMonoid (E y)] (z : B × Y) :
    AddCommMonoid (BorelBundle G P E z) :=
  inferInstanceAs (AddCommMonoid (E z.2))

instance instAddCommGroup [∀ y, AddCommGroup (E y)] (z : B × Y) :
    AddCommGroup (BorelBundle G P E z) :=
  inferInstanceAs (AddCommGroup (E z.2))

instance instModule {R : Type*} [Semiring R] [∀ y, AddCommMonoid (E y)] [∀ y, Module R (E y)]
    (z : B × Y) : Module R (BorelBundle G P E z) :=
  inferInstanceAs (Module R (E z.2))

end Fiber

/-! ### The vector bundle structure -/

section Vector

variable {G : Type*} [Group G] [TopologicalSpace G]
  {B : Type*} [TopologicalSpace B] {P : B → Type*} [TopologicalSpace (TotalSpace G P)]
  [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [PrincipalBundle G P]
  {Y : Type*} {V : Type*} {E : Y → Type*} [TopologicalSpace (TotalSpace V E)]
  [TopologicalSpace Y] [∀ y, TopologicalSpace (E y)] [∀ y, AddCommMonoid (E y)]
  [∀ y, DistribMulAction G (E y)] [ContinuousSMul G (TotalSpace V E)]

/-- The chart `TauCeti.BorelBundle.trivialization G P b φ` is linear on fibres when `φ` is: on the
fibre over `(x, y)` it is `φ` composed with the linear action of an element of `G`. -/
instance isLinear_trivialization {R : Type*} [Semiring R] [TopologicalSpace V] [AddCommMonoid V]
    [Module R V] [∀ y, Module R (E y)] [∀ y, SMulCommClass G R (E y)] [FiberBundle V E]
    (b : B) (φ : Trivialization V (π V E)) [φ.IsLinear R] :
    (trivialization G P b φ).IsLinear R where
  linear z hz := by
    obtain ⟨x, y⟩ := z
    rw [trivialization_baseSet] at hz
    have hφ := φ.linear R hz.2
    -- State the claim on `E y`, where `trivialization_apply` rewrites, not on its type synonym.
    have h : IsLinearMap R fun v : E y ↦ (trivialization G P b φ ⟨(x, y), v⟩).2 := by
      simp only [trivialization_apply]
      exact ((IsLinearMap.mk' _ hφ).comp (DistribSMul.toLinearMap R (E y) _)).isLinear
    exact h

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [∀ y, Module 𝕜 (E y)] [∀ y, SMulCommClass G 𝕜 (E y)] [FiberBundle V E]

variable (G P V E) in
/-- **The Borel construction is a vector bundle.** If `G` acts linearly on the fibres of a vector
bundle `E → Y` over a complete field, with finite-dimensional model fibre `V`, continuously on its
total space, then the Borel construction `P ×_G E → B × Y` is a vector bundle with model fibre
`V`. -/
instance instVectorBundle [CompleteSpace 𝕜] [FiniteDimensional 𝕜 V] [VectorBundle 𝕜 V E] :
    VectorBundle 𝕜 V (BorelBundle G P E) where
  trivialization_linear' e he := by
    obtain ⟨b, φ, hφ, rfl⟩ := mem_trivializationAtlas_iff.1 he.out
    have : MemTrivializationAtlas φ := ⟨hφ⟩
    infer_instance
  continuousOn_coordChange' e e' he he' := by
    obtain ⟨b, φ, hφ, rfl⟩ := mem_trivializationAtlas_iff.1 he.out
    obtain ⟨b', φ', hφ', rfl⟩ := mem_trivializationAtlas_iff.1 he'.out
    have : MemTrivializationAtlas φ := ⟨hφ⟩
    have : MemTrivializationAtlas φ' := ⟨hφ'⟩
    exact Trivialization.continuousOn_coordChangeL 𝕜 (trivialization G P b φ)
      (trivialization G P b' φ')

end Vector

/-! ### The zero section -/

section ZeroSection

variable {G : Type*} [Group G] [TopologicalSpace G]
  {B : Type*} [TopologicalSpace B] {P : B → Type*} [TopologicalSpace (TotalSpace G P)]
  [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [PrincipalBundle G P]
  {Y : Type*} {V : Type*} {E : Y → Type*} [TopologicalSpace (TotalSpace V E)]
  [∀ y, Zero (E y)] [∀ y, MulAction G (E y)] [ContinuousSMul G (TotalSpace V E)]

-- The high priority makes this apply before `mem_zeroSectionCompl`, which would leave a projection
-- of `AssociatedBundle.mk`.
/-- When `G` preserves the zero vectors of `E`, the class `[p, v]` lies in `P ×_G E₀` if and only
if `v ≠ 0`, for every representative `(p, v)`. -/
@[simp high]
theorem mk_mem_zeroSectionCompl_iff (h₀ : ∀ (g : G) (y : Y), g • (0 : E y) = 0) {b : B} (p : P b)
    (v : TotalSpace V E) :
    (AssociatedBundle.mk G p v : TotalSpace V E) ∈ zeroSectionCompl V E ↔ v.snd ≠ 0 := by
  rw [AssociatedBundle.mk_def]
  refine (mem_zeroSectionCompl (F := V) (E := E)
    (v := (trivializationAt G P b ⟨b, p⟩).2 • v)).trans (not_congr ?_)
  rw [TotalSpace.snd_smul, smul_eq_iff_eq_inv_smul, h₀]

/-- When `G` preserves the zero vectors of `E`, the zero section of the Borel construction is the
Borel construction of the zero section of `E`: the zero vector over `(b, y)` is the class
`[p, 0_y]`, for every point `p` of `P` over `b`. -/
theorem homeomorph_zeroSection (h₀ : ∀ (g : G) (y : Y), g • (0 : E y) = 0) {b : B} (p : P b)
    (y : Y) :
    homeomorph G P V E (zeroSection V (BorelBundle G P E) (b, y)) =
      ⟨b, AssociatedBundle.mk G p (zeroSection V E y)⟩ := by
  rw [← Homeomorph.eq_symm_apply, homeomorph_symm_mk]
  exact congrArg (TotalSpace.mk (b, y)) (h₀ _ y).symm

end ZeroSection

/-! ### The Thom pair -/

section ThomPair

universe u v

variable {G : Type*} [Group G] [TopologicalSpace G]
  {B : Type u} [TopologicalSpace B] {P : B → Type*} [TopologicalSpace (TotalSpace G P)]
  [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [PrincipalBundle G P]
  {Y : Type v} {V : Type*} {E : Y → Type (max u v)} [TopologicalSpace (TotalSpace V E)]
  [∀ y, Zero (E y)] [∀ y, MulAction G (E y)] [ContinuousSMul G (TotalSpace V E)]

variable (G P V E) in
/-- **The Thom pair of the Borel construction** `P ×_G E → B × Y` is the pair formed by the total
space of `P ×_G E` and the subset of points whose preferred coordinate is a nonzero vector of `E`.
When `G` preserves the zero vectors of `E`, this subset is `P ×_G E₀`, the classes `[p, v]` with
`v ≠ 0` for any representative (`TauCeti.BorelBundle.mk_mem_zeroSectionCompl_iff`), so the pair is
the Borel construction of the Thom pair `(E, E₀)` of `E`. Without that hypothesis `E₀` need not be
`G`-invariant, and the subset has no such description. -/
def thomPairIso : thomPair V (BorelBundle G P E) ≅
    TopPair.ofSubset (X := TopCat.of
      (TotalSpace (TotalSpace V E) (AssociatedBundle G P (TotalSpace V E))))
      {w | (w.snd : TotalSpace V E) ∈ zeroSectionCompl V E} :=
  TopPair.ofSubsetIso (homeomorph G P V E) fun z ↦ by
    rw [homeomorph_apply]
    exact mem_zeroSectionCompl.trans (mem_zeroSectionCompl (F := V) (E := E)
      (v := TotalSpace.mk' V z.proj.2 z.snd)).symm

@[simp]
theorem thomPairIso_hom_fst_apply (z : TotalSpace V (BorelBundle G P E)) :
    TopPair.Hom.fst (thomPairIso G P V E).hom z = homeomorph G P V E z := by
  simp only [thomPairIso, TopPair.ofSubsetIso_hom]
  exact TopPair.ofSubsetMap_fst_apply (X := TopCat.of (TotalSpace V (BorelBundle G P E)))
    (B := zeroSectionCompl V (BorelBundle G P E)) _ _ z

@[simp]
theorem thomPairIso_inv_fst_apply
    (w : TotalSpace (TotalSpace V E) (AssociatedBundle G P (TotalSpace V E))) :
    TopPair.Hom.fst (thomPairIso G P V E).inv w = (homeomorph G P V E).symm w := by
  simp only [thomPairIso, TopPair.ofSubsetIso_inv]
  exact TopPair.ofSubsetMap_fst_apply (X := TopCat.of
    (TotalSpace (TotalSpace V E) (AssociatedBundle G P (TotalSpace V E))))
    (B := {w | (w.snd : TotalSpace V E) ∈ zeroSectionCompl V E}) _ _ w

/-- On nonzero vectors the isomorphism of Thom pairs is the homeomorphism of total spaces. -/
theorem thomPairIso_hom_snd_apply (z : zeroSectionCompl V (BorelBundle G P E)) :
    (TopPair.Hom.snd (thomPairIso G P V E).hom z).val = homeomorph G P V E z.val := by
  simp only [thomPairIso, TopPair.ofSubsetIso_hom]
  exact TopPair.ofSubsetMap_snd_apply (X := TopCat.of (TotalSpace V (BorelBundle G P E)))
    (B := zeroSectionCompl V (BorelBundle G P E)) _ _ z

/-- On points with nonzero preferred coordinate the inverse isomorphism of Thom pairs is the inverse
homeomorphism of total spaces. -/
theorem thomPairIso_inv_snd_apply
    (w : {w : TotalSpace (TotalSpace V E) (AssociatedBundle G P (TotalSpace V E)) |
      (w.snd : TotalSpace V E) ∈ zeroSectionCompl V E}) :
    (TopPair.Hom.snd (thomPairIso G P V E).inv w).val = (homeomorph G P V E).symm w.val := by
  simp only [thomPairIso, TopPair.ofSubsetIso_inv]
  exact TopPair.ofSubsetMap_snd_apply (X := TopCat.of
    (TotalSpace (TotalSpace V E) (AssociatedBundle G P (TotalSpace V E))))
    (B := {w | (w.snd : TotalSpace V E) ∈ zeroSectionCompl V E}) _ _ w

end ThomPair

end TauCeti.BorelBundle
