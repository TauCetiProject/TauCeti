/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.LogWittComplex.Hom

import TauCeti.Algebra.Algebra.Subalgebra.Lattice

/-!
# Generators of logarithmic Witt complexes

The *generators* of a logarithmic Witt complex `E` over `α : M →* R` are the forms `λ(a)`, `d λ(a)`
and `dlog m`. They need not generate the rings `E_n`, but they do for the universal complex. This
file collects what follows if they do: then `λ : W_n(R) → E_n⁰` is surjective, the restriction maps
are surjective, and there is at most one morphism from `E` to any other complex.

## Main definitions

* `TauCeti.LogWittComplex.generators`: the forms `λ(a)`, `d λ(a)` and `dlog m` at a given level.
* `TauCeti.LogWittComplex.IsGenerated`: the generators generate every level as a ring.

## Main results

* `TauCeti.LogWittComplex.IsGenerated.range_witt`: the image of `λ` is the degree-zero part.
* `TauCeti.LogWittComplex.IsGenerated.res_surjective`: restriction is surjective.
* `TauCeti.LogWittComplex.IsGenerated.hom_ext`: morphisms out of `E` are unique.

## References

* L. Hesselholt and I. Madsen, *On the K-theory of local fields*, Ann. of Math. **158** (2003),
  1–113, §3.2.
-/

public section

open TruncatedWittVector

namespace TauCeti

namespace LogWittComplex

universe w₂ w v u

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] {M : Type v} [CommMonoid M]
  {α : M →* R}

/-- The **generators** of a logarithmic Witt complex at level `n`: the forms `λ(a)`, `d λ(a)` and
`dlog m`. -/
def generators (E : LogWittComplex.{w} p α) (n : ℕ) : Set (E.carrier n) :=
  Set.range (E.witt n) ∪ Set.range (fun a ↦ E.d n (E.witt n a)) ∪ Set.range (E.dlog n)

/-- A property holds for all generators if and only if it holds for the forms `λ(a)`, `d λ(a)` and
`dlog m`. -/
theorem forall_mem_generators (E : LogWittComplex.{w} p α) (n : ℕ) {P : E.carrier n → Prop} :
    (∀ x ∈ E.generators n, P x) ↔
      (∀ a, P (E.witt n a)) ∧ (∀ a, P (E.d n (E.witt n a))) ∧ ∀ m, P (E.dlog n m) := by
  simp only [generators, Set.mem_union, or_imp, forall_and, Set.forall_mem_range, and_assoc]

/-- A logarithmic Witt complex is **generated** by the forms `λ(a)`, `d λ(a)` and `dlog m` if these
generate every level as a ring. -/
def IsGenerated (E : LogWittComplex.{w} p α) : Prop :=
  ∀ n, Algebra.adjoin ℤ (E.generators n) = ⊤

/-- The defining property of generated complexes. -/
theorem isGenerated_iff (E : LogWittComplex.{w} p α) :
    E.IsGenerated ↔ ∀ n, Algebra.adjoin ℤ (E.generators n) = ⊤ := Iff.rfl

namespace IsGenerated

variable {E : LogWittComplex.{w} p α}

/-- An additive subgroup of a level of a generated complex which contains `1` and is stable under
left multiplication by the generators is everything. -/
theorem mem_of_mul_mem (hE : E.IsGenerated) {n : ℕ} {S : Submodule ℤ (E.carrier n)} (one : 1 ∈ S)
    (witt : ∀ a, ∀ x ∈ S, E.witt n a * x ∈ S) (d_witt : ∀ a, ∀ x ∈ S, E.d n (E.witt n a) * x ∈ S)
    (dlog : ∀ m, ∀ x ∈ S, E.dlog n m * x ∈ S) (x : E.carrier n) : x ∈ S := by
  have hx : x ∈ Algebra.adjoin ℤ (E.generators n) := (isGenerated_iff E).mp hE n ▸ Algebra.mem_top
  have hS := (E.forall_mem_generators n (P := fun g ↦ ∀ x ∈ S, g • x ∈ S)).mpr ⟨witt, d_witt, dlog⟩
  simpa using Submodule.smul_mem_of_mem_adjoin S hS hx one

/-- In a generated complex every form of degree zero is the image of a Witt vector. -/
theorem range_witt (hE : E.IsGenerated) (n : ℕ) :
    Set.range (E.witt n) = E.grading n 0 := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr (E.witt_mem n)) fun x hx ↦ ?_
  -- The elements whose component of degree zero is in the image of `λ`.
  let S : Submodule ℤ (E.carrier n) :=
    { carrier := {x | ∃ a, E.witt n a = DirectSum.decompose (E.grading n) x 0}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a, ha⟩ ⟨b, hb⟩
        exact ⟨a + b, by simp [ha, hb]⟩
      smul_mem' := by
        rintro c _ ⟨a, ha⟩
        exact ⟨c • a, by rw [map_zsmul, ha, DirectSum.decompose_smul]; rfl⟩ }
  -- Products with a form of degree one have no component of degree zero.
  have hone {g : E.carrier n} (hg : g ∈ E.grading n 1) (x : E.carrier n) : g * x ∈ S := by
    have h := DirectSum.coe_decompose_mul_add_of_left_mem (E.grading n) (j := -1) hg (b := x)
    have h0 : (DirectSum.decompose (E.grading n) x (-1) : E.carrier n) = 0 := by
      simpa [E.grading_of_neg n (i := -1) (by decide)] using
        (DirectSum.decompose (E.grading n) x (-1)).property
    rw [add_neg_cancel, h0, mul_zero] at h
    exact ⟨0, by rw [h, map_zero]⟩
  obtain ⟨a, ha⟩ : x ∈ S := by
    refine hE.mem_of_mul_mem (S := S) ⟨1, ?_⟩ ?_ (fun a x _ ↦ hone (E.d_witt_mem n a) x)
      (fun m x _ ↦ hone (E.dlog_mem n m) x) x
    · rw [map_one, DirectSum.decompose_of_mem_same _ (SetLike.one_mem_graded (E.grading n))]
    · rintro a x ⟨b, hb⟩
      refine ⟨a * b, ?_⟩
      rw [map_mul, hb, ← DirectSum.coe_decompose_mul_add_of_left_mem (E.grading n) (E.witt_mem n a),
        add_zero]
  exact ⟨a, by rw [ha, DirectSum.decompose_of_mem_same _ hx]⟩

/-- Restriction is surjective in a generated complex. -/
theorem res_surjective (hE : E.IsGenerated) (n : ℕ) : Function.Surjective (E.res n) := by
  have h (a : TruncatedWittVector p n R) : ∃ b, truncate n.le_succ b = a :=
    truncate_surjective n.le_succ a
  refine LinearMap.range_eq_top.mp (Submodule.eq_top_iff'.mpr (hE.mem_of_mul_mem
    (S := (E.res n).toGradedAlgHom.toAlgHom.toLinearMap.range) ⟨1, by simp⟩ ?_ ?_ ?_))
  · rintro a _ ⟨x, rfl⟩
    obtain ⟨b, rfl⟩ := h a
    exact ⟨E.witt (n + 1) b * x, by simp⟩
  · rintro a _ ⟨x, rfl⟩
    obtain ⟨b, rfl⟩ := h a
    exact ⟨E.d (n + 1) (E.witt (n + 1) b) * x, by simp [← DGAlgHom.map_d]⟩
  · rintro m _ ⟨x, rfl⟩
    exact ⟨E.dlog (n + 1) m * x, by simp⟩

/-- Two morphisms of differential graded rings out of a level of a generated complex are equal if
they agree on the forms `λ(a)` and `dlog m`. -/
theorem dgAlgHom_ext (hE : E.IsGenerated) {n : ℕ} {B : Type*} [Ring B] {ℬ : ℤ → Submodule ℤ B}
    [GradedAlgebra ℬ] {dB : B →ₗ[ℤ] B} {hB : IsDGAlgebra ℬ dB}
    {φ ψ : DGAlgHom (E.isDGAlgebra n) hB} (witt : ∀ a, φ (E.witt n a) = ψ (E.witt n a))
    (dlog : ∀ m, φ (E.dlog n m) = ψ (E.dlog n m)) : φ = ψ := by
  refine DGAlgHom.ext fun x ↦ DFunLike.congr_fun (AlgHom.ext_of_adjoin_eq_top (hE n)
    (φ₁ := φ.toGradedAlgHom.toAlgHom) (φ₂ := ψ.toGradedAlgHom.toAlgHom) ?_) x
  exact (E.forall_mem_generators n).mpr ⟨fun a ↦ by simp [witt],
    fun a ↦ by simp [← DGAlgHom.map_d, witt], fun m ↦ by simp [dlog]⟩

/-- Two morphisms out of a generated complex are equal. -/
theorem hom_ext {E' : LogWittComplex.{w₂} p α} (hE : E.IsGenerated) (φ ψ : Hom E E') :
    φ = ψ :=
  Hom.ext fun n x ↦ DFunLike.congr_fun (hE.dgAlgHom_ext (fun a ↦ by simp) fun m ↦ by simp) x

end IsGenerated

end LogWittComplex

end TauCeti
