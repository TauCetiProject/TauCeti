/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Basic

/-!
# Sousperfectoid Tate rings

A *perfectoid frame* of a topological ring `R` is a perfectoid Tate ring `R̃` with a continuous
ring homomorphism `ι : R → R̃` and a continuous `R`-linear map `σ : R̃ → R` such that `σ ∘ ι = id`.
A Tate ring is *sousperfectoid* if it has a perfectoid frame. Perfectoid Tate rings have the
identity frame, and sousperfectoid rings share their uniformity, reducedness and completeness.

The map `σ` need not be multiplicative, and `ι ∘ σ` is only an idempotent additive map of `R̃`.
No perfectoid base field is fixed. Completeness, the Hausdorff property and the topological
nilpotence of `p` are not part of the definition of a sousperfectoid ring, because they follow
from it.

## Main definitions

* `TauCeti.Huber.PerfectoidFrame p R`: a perfectoid frame `(R̃, ι, σ)` of `R`.
* `TauCeti.Huber.PerfectoidFrame.refl`: the identity frame of a perfectoid Tate ring.
* `TauCeti.Huber.IsSousperfectoid p R`: `R` is a Tate ring with a perfectoid frame.

## Main results

* `TauCeti.Huber.PerfectoidFrame.isClosedEmbedding_ι`: `ι` is a closed embedding.
* `TauCeti.Huber.PerfectoidFrame.powerBoundedSubring_eq_comap`: if `R` is a Tate ring, then
  `R° = ι⁻¹(R̃°)`.
* `TauCeti.Huber.IsSousperfectoid.of_isPerfectoidTateRing`: perfectoid Tate rings are
  sousperfectoid.
* `TauCeti.Huber.IsSousperfectoid.isUniform`, `TauCeti.Huber.IsSousperfectoid.isReduced`,
  `TauCeti.Huber.IsSousperfectoid.complete_and_t2`,
  `TauCeti.Huber.IsSousperfectoid.isTopologicallyNilpotent_natCast`: sousperfectoid rings are
  uniform, reduced, complete and Hausdorff, and `p` is topologically nilpotent in them.
* `TauCeti.Huber.IsSousperfectoid.of_leftInverse`: a Tate ring `S` with a continuous ring
  homomorphism `S → R` into a sousperfectoid ring that has a continuous `S`-linear left inverse is
  sousperfectoid.
* `TauCeti.Huber.IsSousperfectoid.of_ringEquiv`: the notion is invariant under isomorphisms of
  topological rings.

## References

* P. Scholze, J. Weinstein, *Berkeley lectures on p-adic geometry*, Definition 6.3.1 and
  Example 6.3.2.
* D. Hansen, K. S. Kedlaya, *Sheafiness criteria for Huber rings*, Definition 7.1 and Lemma 7.5.
* Definitions of this kind are also in the library `formal-math-library/quantum-topology`, path
  `library/Canon/RingTheory/Perfectoid/Tilt` (Apache 2.0, Copyright 2026 Anthropic PBC). No code is
  taken from there.
-/

public section

open TauCeti.Perfectoid Topology

universe u

namespace TauCeti.Huber

section Definitions

variable (p : ℕ) (R : Type u) [CommRing R] [TopologicalSpace R]

/-- A *perfectoid frame* `(R̃, ι, σ)` of a topological ring `R`: a perfectoid Tate ring `R̃`, a
continuous ring homomorphism `ι : R → R̃`, and a continuous additive map `σ : R̃ → R` that is
`R`-linear through `ι` and satisfies `σ ∘ ι = id`. The map `σ` need not be multiplicative
(Hansen–Kedlaya, Definition 7.1; Scholze–Weinstein, Definition 6.3.1). -/
structure PerfectoidFrame where
  /-- The perfectoid Tate ring `R̃`. -/
  Rt : Type u
  [commRing : CommRing Rt]
  [uniformSpace : UniformSpace Rt]
  [isUniformAddGroup : IsUniformAddGroup Rt]
  [isTopologicalRing : IsTopologicalRing Rt]
  [isTateRing : IsTateRing Rt]
  [completeSpace : CompleteSpace Rt]
  [t2Space : T2Space Rt]
  [isPerfectoidTateRing : IsPerfectoidTateRing p Rt]
  /-- The ring homomorphism `ι : R → R̃`. -/
  ι : R →+* Rt
  continuous_ι : Continuous ι
  /-- The `R`-linear retraction `σ : R̃ → R`. -/
  σ : Rt →+ R
  continuous_σ : Continuous σ
  /-- `σ` is `R`-linear, where `R` acts on `R̃` through `ι`. -/
  σ_mul (r : R) (x : Rt) : σ (ι r * x) = r * σ x
  σ_ι (r : R) : σ (ι r) = r

attribute [instance] PerfectoidFrame.commRing PerfectoidFrame.uniformSpace
  PerfectoidFrame.isUniformAddGroup PerfectoidFrame.isTopologicalRing PerfectoidFrame.isTateRing
  PerfectoidFrame.completeSpace PerfectoidFrame.t2Space PerfectoidFrame.isPerfectoidTateRing

attribute [simp] PerfectoidFrame.σ_mul PerfectoidFrame.σ_ι

/-- A topological ring is *sousperfectoid* if it is a Tate ring with a perfectoid frame. -/
class IsSousperfectoid [IsTopologicalRing R] : Prop where
  /-- A sousperfectoid ring is a Tate ring. -/
  isTateRing : IsTateRing R
  /-- A sousperfectoid ring has a perfectoid frame. -/
  nonempty_perfectoidFrame : Nonempty (PerfectoidFrame p R)

end Definitions

namespace PerfectoidFrame

variable {p : ℕ} {R : Type u} [CommRing R] [TopologicalSpace R] (F : PerfectoidFrame p R)

/-- The ring homomorphism `ι : R → R̃` of a perfectoid frame is a closed embedding. -/
theorem isClosedEmbedding_ι : IsClosedEmbedding F.ι :=
  Function.LeftInverse.isClosedEmbedding F.σ_ι F.continuous_σ F.continuous_ι

/-- The image of `ι` is the set of fixed points of the idempotent `ι ∘ σ`. -/
theorem mem_range_ι_iff {x : F.Rt} : x ∈ F.ι.range ↔ F.ι (F.σ x) = x :=
  ⟨by rintro ⟨r, rfl⟩; rw [F.σ_ι], fun h ↦ ⟨F.σ x, h⟩⟩

variable [IsTopologicalRing R] [IsTateRing R]

/-- A Tate ring with a perfectoid frame is sousperfectoid. -/
theorem isSousperfectoid (F : PerfectoidFrame p R) : IsSousperfectoid p R := ⟨‹_›, ⟨F⟩⟩

/-- An element of a Tate ring is power-bounded if and only if its image in a perfectoid frame is. -/
@[simp]
theorem isPowerBounded_ι_iff {a : R} : IsPowerBounded (F.ι a) ↔ IsPowerBounded a := by
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := R)
  exact ⟨.of_map_of_isInducing F.isClosedEmbedding_ι.isInducing,
    .map_of_isPseudoUniformizer hϖ F.continuous_ι.continuousAt⟩

/-- **Power-boundedness is detected in a perfectoid frame**: `R° = ι⁻¹(R̃°)`. -/
theorem powerBoundedSubring_eq_comap :
    powerBoundedSubring R = (powerBoundedSubring F.Rt).comap F.ι := by
  ext a
  simp [mem_powerBoundedSubring]

end PerfectoidFrame

section Identity

variable (p : ℕ) (R : Type u) [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
  [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R] [IsPerfectoidTateRing p R]

-- The body is exposed because the statements about `ι` and `σ` use that the ring `R̃` is `R`.
/-- The identity frame `(R, id, id)` of a perfectoid Tate ring `R`. -/
@[expose, simps]
def PerfectoidFrame.refl : PerfectoidFrame p R where
  Rt := R
  ι := RingHom.id R
  continuous_ι := continuous_id
  σ := AddMonoidHom.id R
  continuous_σ := continuous_id
  σ_mul _ _ := rfl
  σ_ι _ := rfl

/-- Perfectoid Tate rings are sousperfectoid (Scholze–Weinstein, Example 6.3.2(1)). -/
instance IsSousperfectoid.of_isPerfectoidTateRing : IsSousperfectoid p R :=
  (PerfectoidFrame.refl p R).isSousperfectoid

end Identity

namespace IsSousperfectoid

variable (p : ℕ) {R : Type u} [CommRing R]

section TopologicalSpace

variable [TopologicalSpace R] [IsTopologicalRing R]

/-- Sousperfectoid rings are Hausdorff. -/
theorem t2Space [IsSousperfectoid p R] : T2Space R := by
  obtain ⟨F⟩ := nonempty_perfectoidFrame (p := p) (R := R)
  exact F.isClosedEmbedding_ι.isEmbedding.t2Space

/-- Sousperfectoid rings are uniform. -/
theorem isUniform [IsSousperfectoid p R] : IsUniform R := by
  obtain ⟨F⟩ := nonempty_perfectoidFrame (p := p) (R := R)
  have := isTateRing (p := p) (R := R)
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := R)
  have := IsPerfectoidTateRing.isUniform p (R := F.Rt)
  exact .of_isInducing hϖ F.isClosedEmbedding_ι.isInducing

/-- Sousperfectoid rings are reduced. -/
theorem isReduced [IsSousperfectoid p R] : IsReduced R := by
  have := isTateRing (p := p) (R := R)
  have := t2Space p (R := R)
  have := isUniform p (R := R)
  exact IsUniform.isReduced

/-- In a sousperfectoid ring for `p`, the element `p` is topologically nilpotent. -/
theorem isTopologicallyNilpotent_natCast [IsSousperfectoid p R] :
    IsTopologicallyNilpotent (p : R) := by
  obtain ⟨F⟩ := nonempty_perfectoidFrame (p := p) (R := R)
  refine F.isClosedEmbedding_ι.isInducing.tendsto_nhds_iff.mpr ?_
  simpa [Function.comp_def, IsTopologicallyNilpotent] using
    IsPerfectoidTateRing.isTopologicallyNilpotent_natCast p (R := F.Rt)

end TopologicalSpace

/-- Sousperfectoid rings are complete. -/
theorem completeSpace [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
    [IsSousperfectoid p R] : CompleteSpace R := by
  obtain ⟨F⟩ := nonempty_perfectoidFrame (p := p) (R := R)
  have hι := AddMonoidHom.isUniformInducing_of_isInducing F.isClosedEmbedding_ι.isInducing
  exact (completeSpace_iff_isComplete_range hι).mpr
    F.isClosedEmbedding_ι.isClosed_range.isComplete

/-- Sousperfectoid rings are Hausdorff, and complete for the uniform structure of their additive
topological group. -/
theorem complete_and_t2 [TopologicalSpace R] [IsTopologicalRing R] [IsSousperfectoid p R] :
    T2Space R ∧ @CompleteSpace R (IsTopologicalAddGroup.rightUniformSpace R) := by
  let := IsTopologicalAddGroup.rightUniformSpace R
  have := isUniformAddGroup_of_addCommGroup (G := R)
  exact ⟨t2Space p, completeSpace p⟩

variable {p} [TopologicalSpace R] [IsTopologicalRing R] [IsSousperfectoid p R]
  {S : Type u} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]

/-- A Tate ring `S` with a continuous ring homomorphism `f : S → R` into a sousperfectoid ring is
sousperfectoid if `f` has a continuous `S`-linear left inverse `g` (compare Hansen–Kedlaya,
Lemma 7.5). -/
theorem of_leftInverse [IsTateRing S] (f : S →+* R) (hf : Continuous f) (g : R →+ S)
    (hg : Continuous g) (hmul : ∀ s r, g (f s * r) = s * g r) (hgf : Function.LeftInverse g f) :
    IsSousperfectoid p S := by
  obtain ⟨F⟩ := nonempty_perfectoidFrame (p := p) (R := R)
  exact PerfectoidFrame.isSousperfectoid
    { Rt := F.Rt
      ι := F.ι.comp f
      continuous_ι := F.continuous_ι.comp hf
      σ := g.comp F.σ
      continuous_σ := hg.comp F.continuous_σ
      σ_mul := by simp [hmul]
      σ_ι s := by simp [hgf s] }

/-- **Sousperfectoid rings transport along isomorphisms of topological rings.** -/
theorem of_ringEquiv (e : R ≃+* S) (he : Continuous e) (he' : Continuous e.symm) :
    IsSousperfectoid p S := by
  have := isTateRing (p := p) (R := R)
  have : IsHuberRing S := .of_isOpenQuotientMap (f := (e : R →+* S))
    ⟨e.surjective, he, e.toEquiv.continuous_symm_iff.mp he'⟩
  have : IsTateRing S := .of_continuous he
  exact of_leftInverse (e.symm : S →+* R) he' (e : R →+ S) he (by simp)
    e.apply_symm_apply

end IsSousperfectoid

end TauCeti.Huber
