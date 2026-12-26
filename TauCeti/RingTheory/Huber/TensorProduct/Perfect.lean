/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.TensorProduct.Uniform
import TauCeti.RingTheory.Huber.Perfect

/-!
# Completed tensor products of perfect Huber rings

Let `A → B` and `A → C` be adic homomorphisms of Huber rings. If `B` and `C` are perfect of
characteristic `p` with continuous `p`-th root maps, and every element of `A` is a `p`-th power,
then the completed tensor product `B ⊗̂_A C` is perfect: the `p`-th root maps of the two factors
extend to an inverse of Frobenius.

When `B` and `C` are complete Hausdorff Tate rings, the continuity of the `p`-th root maps follows
from the open mapping theorem, and `B ⊗̂_A C` is moreover uniform. So the completed tensor product
of Huber pairs on such rings agrees with the uniform completed tensor product.

## Main results

* `TauCeti.Huber.CompletedTensor.perfectRing_of_continuous`: the completed tensor product of
  Huber rings `B` and `C` is perfect if both are perfect of characteristic exponent `p` with
  continuous `p`-th root maps and every element of the base is a `p`-th power.
* `TauCeti.Huber.CompletedTensor.instPerfectRing`: over a perfect base, the completed tensor
  product of perfect complete Hausdorff Tate rings of characteristic `p` is perfect.
* `TauCeti.Huber.CompletedTensor.isUniform_of_perfectRing`: under the same hypotheses it is
  uniform.
* `TauCeti.Huber.Pair.uniformCompletedTensor.isHomeomorph_fromCompletedTensor_of_perfectRing`:
  under the same hypotheses the completed tensor product of Huber pairs maps homeomorphically to
  the uniform completed tensor product.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Remark 3.1.6(c).
-/

public section

namespace TauCeti.Huber

variable (A : Type*) {B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra A C]

section Perfect

namespace CompletedTensor

variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [IsTopologicalRing A] [IsTopologicalRing B] [IsTopologicalRing C]
  [IsAdicHom (algebraMap A B)] [IsAdicHom (algebraMap A C)]

variable {A} in
/-- **The completed tensor product of perfect rings is perfect**, if the `p`-th root maps of the
two factors are continuous and every element of the base is a `p`-th power. -/
theorem perfectRing_of_continuous {p : ℕ} [ExpChar B p] [ExpChar C p]
    [PerfectRing B p] [PerfectRing C p] (hA : Function.Surjective fun a : A ↦ a ^ p)
    (hB : Continuous (frobeniusEquiv B p).symm) (hC : Continuous (frobeniusEquiv C p).symm) :
    PerfectRing (CompletedTensor A B C) p := by
  obtain _ | ⟨hp⟩ := ‹ExpChar B p›
  · infer_instance
  rcases subsingleton_or_nontrivial (CompletedTensor A B C) with _ | _
  · exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun x ↦ ⟨x, Subsingleton.elim _ _⟩⟩
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (CompletedTensor A B C) p := charP p
  have : ExpChar (CompletedTensor A B C) p := .prime hp
  -- the `p`-th root maps of the factors agree on the base
  have h : ((inl A B C).comp (frobeniusEquiv B p).symm.toRingHom).comp (algebraMap A B) =
      ((inr A B C).comp (frobeniusEquiv C p).symm.toRingHom).comp (algebraMap A C) := by
    ext a
    obtain ⟨a, rfl⟩ := hA a
    simp
  let g : CompletedTensor A B C →+* CompletedTensor A B C := lift _ _ h
    ((continuous_inl A B C).comp hB) ((continuous_inr A B C).comp hC)
  have hg : Continuous g := continuous_lift _ _ _ _ _
  have hF : Continuous (frobenius (CompletedTensor A B C) p) := continuous_pow p
  have hgF : g.comp (frobenius _ p) = .id _ :=
    hom_ext (hg.comp hF) continuous_id (by ext; simp [g, ← RingHom.map_frobenius])
      (by ext; simp [g, ← RingHom.map_frobenius])
  have hFg : (frobenius _ p).comp g = .id _ :=
    hom_ext (hF.comp hg) continuous_id (by ext; simp [g, ← RingHom.map_frobenius])
      (by ext; simp [g, ← RingHom.map_frobenius])
  exact ⟨Function.bijective_iff_has_inverse.mpr
    ⟨g, RingHom.congr_fun hgF, RingHom.congr_fun hFg⟩⟩

end CompletedTensor

end Perfect

section Tate

variable [TopologicalSpace A] [UniformSpace B] [UniformSpace C]
  [IsTopologicalRing A] [IsUniformAddGroup B] [IsTopologicalRing B] [IsUniformAddGroup C]
  [IsTopologicalRing C] [IsAdicHom (algebraMap A B)] [IsAdicHom (algebraMap A C)]
  [IsTateRing B] [IsTateRing C] [CompleteSpace B] [CompleteSpace C] [T2Space B] [T2Space C]
  (p : ℕ) [Fact p.Prime] [CharP B p] [CharP C p]
  [PerfectRing A p] [PerfectRing B p] [PerfectRing C p]

/-- Over a perfect base, the completed tensor product of perfect complete Hausdorff Tate rings of
characteristic `p` is perfect (Kedlaya–Liu, Remark 3.1.6(c)). -/
instance CompletedTensor.instPerfectRing : PerfectRing (CompletedTensor A B C) p :=
  CompletedTensor.perfectRing_of_continuous
    (PerfectRing.bijective_frobenius (R := A) (p := p)).surjective
    (by simpa using continuous_iterateFrobeniusEquiv_symm (R := B) p 1)
    (by simpa using continuous_iterateFrobeniusEquiv_symm (R := C) p 1)

include p in
/-- Over a perfect base, the completed tensor product of perfect complete Hausdorff Tate rings of
characteristic `p` is uniform (Kedlaya–Liu, Remark 3.1.6(c)). -/
theorem CompletedTensor.isUniform_of_perfectRing : IsUniform (CompletedTensor A B C) := by
  rcases subsingleton_or_nontrivial (CompletedTensor A B C) with _ | _
  · infer_instance
  have : CharP (CompletedTensor A B C) p := CompletedTensor.charP p
  exact .of_perfectRing p

include p in
/-- **For perfect factors no uniformization is needed**: over a perfect base, for Huber pairs on
perfect complete Hausdorff Tate rings of characteristic `p`, the canonical morphism
`(B, B⁺) ⊗̂_A (C, C⁺) → (B, B⁺) ⊗̂ᵘ_A (C, C⁺)` is a homeomorphism. -/
theorem Pair.uniformCompletedTensor.isHomeomorph_fromCompletedTensor_of_perfectRing
    (S : Pair B) (T : Pair C) :
    IsHomeomorph (Pair.uniformCompletedTensor.fromCompletedTensor A S T).toRingHom :=
  (Pair.uniformCompletedTensor.isHomeomorph_fromCompletedTensor_iff A S T).mpr
    (CompletedTensor.isUniform_of_perfectRing A p)

end Tate

end TauCeti.Huber
