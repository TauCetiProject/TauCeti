/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Algebra
import Mathlib.Algebra.Algebra.Subalgebra.Directed
import Mathlib.Topology.Algebra.UniformRing

/-!
# Subalgebras of a topological ring

A subalgebra of a topological ring, with the subspace topology, is a topological ring. Mathlib
records this for subrings (`Subring.instIsTopologicalRing`) and records only the semiring version
for subalgebras, so instance search does not find it for a subalgebra over a commutative ring.

## Main declarations

* `Subalgebra.dense_iUnion_of_dense_adjoin`: density from generators in a directed union.

* `Subalgebra.exists_continuousAlgHom_topologicalClosure`: a uniformly continuous algebra
  homomorphism from a subalgebra to a complete algebra extends to the topological closure.

* `Subalgebra.instIsTopologicalRing`: a subalgebra of a topological ring is a topological ring.
-/

public section

namespace Subalgebra

/-- A subalgebra of a topological ring is a topological ring. -/
instance instIsTopologicalRing {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [TopologicalSpace A] [IsTopologicalRing A] (S : Subalgebra R A) : IsTopologicalRing S :=
  inferInstanceAs (IsTopologicalRing S.toSubring)

/-- If the range of a continuous map from a nonempty space generates a dense subalgebra, a directed
family of subalgebras has dense union as soon as it covers the image of a dense subset. -/
theorem dense_iUnion_of_dense_adjoin {C D X ι : Type*} [CommSemiring C] [Semiring D]
    [Algebra C D] [TopologicalSpace D] [IsSemitopologicalSemiring D]
    [TopologicalSpace X] [Nonempty X] (S : ι → Subalgebra C D) (hS : Directed (· ≤ ·) S)
    {f : X → D} (hf : Continuous f) (hd : Dense (Algebra.adjoin C (Set.range f) : Set D))
    {s : Set X} (hs : Dense s) (hl : ∀ x ∈ s, ∃ i, f x ∈ S i) :
    Dense (⋃ i, (S i : Set D)) := by
  obtain ⟨x, hx⟩ := hs.nonempty
  obtain ⟨i, _⟩ := hl x hx
  have : Nonempty ι := ⟨i⟩
  rw [← Subalgebra.coe_iSup_of_directed hS]
  have h : Algebra.adjoin C (Set.range f) ≤ (⨆ i, S i).topologicalClosure := by
    apply Algebra.adjoin_le
    rw [Subalgebra.topologicalClosure_coe]
    rintro _ ⟨y, rfl⟩
    refine closure_mono ?_ (mem_closure_image hf.continuousAt (hs y))
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨j, hj⟩ := hl z hz
    exact (le_iSup S j) hj
  have hd' := hd.mono (SetLike.coe_subset_coe.mpr h)
  rwa [Subalgebra.topologicalClosure_coe, dense_closure] at hd'

/-- **Extension by continuity.** A uniformly continuous algebra homomorphism from a subalgebra `S`
to a complete Hausdorff algebra extends to a continuous algebra homomorphism on the topological
closure of `S`. -/
theorem exists_continuousAlgHom_topologicalClosure {R A B : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [UniformSpace A] [IsTopologicalSemiring A] [Semiring B] [Algebra R B]
    [UniformSpace B] [IsTopologicalSemiring B] [CompleteSpace B] [T2Space B] {S : Subalgebra R A}
    (f : S →ₐ[R] B) (hf : UniformContinuous f) :
    ∃ g : S.topologicalClosure →A[R] B,
      ∀ (x : S) (hx : (x : A) ∈ S.topologicalClosure), g ⟨x, hx⟩ = f x := by
  let i := inclusion S.le_topologicalClosure
  have hi : IsUniformInducing i.toRingHom := ⟨by
    rw [uniformity_subtype, uniformity_subtype, Filter.comap_comap]
    rfl⟩
  have hd : DenseRange i.toRingHom :=
    (denseRange_inclusion_iff S.le_topologicalClosure).mpr subset_rfl
  have hg (x) : IsDenseInducing.extendRingHom hi hd (f := f.toRingHom) hf (i x) = f x :=
    IsDenseInducing.extendRingHom_eq hi hd hf x
  exact ⟨
    { toRingHom := IsDenseInducing.extendRingHom hi hd (f := f.toRingHom) hf
      commutes' r := (congrArg _ (i.commutes r).symm).trans ((hg _).trans (f.commutes r))
      cont := IsDenseInducing.continuous_extendRingHom hi hd hf }, fun x _ ↦ hg x⟩

end Subalgebra
