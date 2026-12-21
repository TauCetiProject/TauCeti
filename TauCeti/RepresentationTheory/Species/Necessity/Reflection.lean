/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.AdjointReflection
public import TauCeti.RepresentationTheory.Species.Necessity.Order
public import TauCeti.RepresentationTheory.Species.Necessity.Vectors

/-!
# Reflection of the set of indecomposable dimension vectors

An adjunction identifies the vectors other than the two exceptional simples.
In particular the number of distinct dimension vectors is unchanged. This
comparison needs no finiteness hypothesis and allows different objects of
the same dimension.
-/

public section

open CategoryTheory Comma TauCeti.DimensionSequence

universe u w

namespace TauCeti.Species

variable {D : Type u} {E : Type w} [DivisionRing D] [DivisionRing E]
    {F : FGModuleCat.{u} D ⥤ FGModuleCat.{w} E} [F.Additive]
    {G : FGModuleCat.{w} E ⥤ FGModuleCat.{u} D} [G.Additive] {a : ℕ}

/-- Away from the sink simple the source coordinate is positive. -/
theorem fst_pos_of_ne_sink {v : ℤ × ℤ} (hv : v ∈ indecomposableVectors F)
    (hne : v ≠ (0, 1)) : 0 < v.1 :=
  lt_of_le_of_ne (nonneg_of_mem_indecomposableVectors hv).1
    fun e ↦ hne (eq_sink_of_fst_eq_zero hv e.symm)

/-- The sink simple has index zero among the indecomposable dimension vectors. -/
@[simp] theorem branchIndex_sink_indecomposableVectors :
    branchIndex (indecomposableVectors F) (0, 1) = 0 :=
  branchIndex_sink fun _ hw ↦ (nonneg_of_mem_indecomposableVectors hw).1

/-- The horizontal unit vector is the last in determinant order. -/
theorem branchIndex_source_eq (hf : (indecomposableVectors F).Finite) :
    branchIndex (indecomposableVectors F) (1, 0) + 1 = (indecomposableVectors F).ncard :=
  branchIndex_source hf (source_mem_indecomposableVectors F) fun _ hw hne ↦
    lt_of_le_of_ne (nonneg_of_mem_indecomposableVectors hw).2
      fun e ↦ hne (eq_source_of_snd_eq_zero hw e.symm)

/-- Sink reflection exchanges the two punctured sets of dimension vectors. -/
theorem image_sinkReflection_indecomposableVectors (adj : G ⊣ F)
    (rank : ∀ X, Module.finrank E (F.obj X) = a * Module.finrank D X) :
    sinkReflection a '' (indecomposableVectors F \ {(0, 1)}) =
      indecomposableVectors G \ {(1, 0)} := by
  ext v
  constructor
  · rintro ⟨w, ⟨hw, hn⟩, rfl⟩
    have hp := fst_pos_of_ne_sink hw hn
    obtain ⟨X, hX, rfl⟩ := mem_indecomposableVectors_iff.mp hw
    have := hX.epi_of_dimensionVector_ne hn
    refine ⟨mem_indecomposableVectors_iff.mpr ⟨_,
      adj.indecomposable_commaSinkReflection_obj_of_epi hX,
      adj.dimensionVector_commaSinkReflection_obj X (rank _)⟩, ?_⟩
    intro he
    exact hp.ne' (congrArg Prod.snd (Set.mem_singleton_iff.mp he))
  · rintro ⟨hv, hn⟩
    obtain ⟨Y, hY, rfl⟩ := mem_indecomposableVectors_iff.mp hv
    have := adj.mono_transpose_of_dimensionVector_ne hY hn
    have he := adj.dimensionVector_commaSourceReflection_obj Y (rank _)
    refine ⟨_, ⟨mem_indecomposableVectors_iff.mpr ⟨_,
      adj.indecomposable_commaSourceReflection_obj_of_mono hY, he⟩, ?_⟩,
      by simp only [sinkReflection, sub_sub_cancel, Prod.mk.eta]⟩
    intro h
    have hy : 0 ≤ Y.dimensionVector.1 := (nonneg_of_mem_indecomposableVectors hv).1
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
    simp only [h.1, mul_zero, zero_sub] at h
    omega

/-- A vector with exactly one strict predecessor has slope equal to the
dimension multiplier. -/
theorem sinkReflection_fst_eq_zero_of_branchIndex_eq_one
    (rank : ∀ X, Module.finrank E (F.obj X) = a * Module.finrank D X)
    {v : ℤ × ℤ} (hv : v ∈ indecomposableVectors F)
    (hi : branchIndex (indecomposableVectors F) v = 1) : (sinkReflection a v).1 = 0 := by
  have hn : v ≠ (0, 1) := by
    rintro rfl
    rw [branchIndex_sink_indecomposableVectors] at hi
    contradiction
  refine le_antisymm ?_ ?_
  · by_contra! h
    have hp := fst_pos_of_ne_sink hv hn
    -- A smaller slope would give a second predecessor from the identity structure map.
    rw [branchIndex_def] at hi
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hi
    have hs : (0, 1) ∈ {u ∈ indecomposableVectors F | det u v < 0} :=
      ⟨sink_mem_indecomposableVectors F, by simpa [det_def] using hp⟩
    have ht : (1, (a : ℤ)) ∈ {u ∈ indecomposableVectors F | det u v < 0} :=
      ⟨by simpa [rank] using projective_mem_indecomposableVectors F, by
        simpa [det_def, sub_neg, sub_pos] using h⟩
    rw [hw, Set.mem_singleton_iff] at hs ht
    exact zero_ne_one (congrArg Prod.fst (hs.trans ht.symm))
  · obtain ⟨X, hX, rfl⟩ := mem_indecomposableVectors_iff.mp hv
    have := hX.epi_of_dimensionVector_ne hn
    rw [← X.dimensionVector_kernelFunctor_obj_eq_sinkReflection (rank X.left)]
    simp

end TauCeti.Species
