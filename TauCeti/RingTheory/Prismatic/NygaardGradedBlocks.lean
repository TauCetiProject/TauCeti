/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.BlockDecomposition
public import TauCeti.RingTheory.AdicCompletion.TopologicalBasis.Lift
public import TauCeti.RingTheory.Prismatic.NygaardGradedFree

/-!
# A basis for a Nygaard graded piece from translated blocks

Suppose the divided Frobenius image in degree `n` is the closed span of blocks
zero through `n` of a reduced topological basis. If the other blocks are translates
of block zero under multiplication up to units, then `grⁿ` is finite free over
`B / Fil¹` on the classes mapping to the translating elements. This is the
one-variable pattern in Bhatt and Scholze, *Prisms and prismatic cohomology*, §12.2.
-/

public noncomputable section

namespace TauCeti.Prismatic.Nygaard

open Ideal AdicBlock

section Graded

variable {B : Type*} [CommRing B] (φ : B →+* B) {d : B} (hd : IsRegular d)

local notation "π" => Ideal.Quotient.mk (span {(d : B)})
local notation "S" => B ⧸ fil φ (span {(d : B)}) 1

variable (d)

/-- The injective coefficient map governing the action on every divided image. -/
def residueFrobenius : S →+* B ⧸ span {d} :=
  Ideal.Quotient.lift _ ((π).comp φ) fun a ha ↦ by
    rw [fil_one, mem_comap] at ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha

@[simp]
theorem residueFrobenius_mk (a : B) :
    residueFrobenius φ d (Ideal.Quotient.mk _ a) = π (φ a) := (rfl)

theorem residueFrobenius_injective : Function.Injective (residueFrobenius φ d) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rwa [residueFrobenius_mk, Ideal.Quotient.eq_zero_iff_mem, ← mem_comap, ← fil_one,
    ← Ideal.Quotient.eq_zero_iff_mem] at hx

variable {d}

/-- The coefficient ring maps onto the degree-zero image. -/
theorem range_residueFrobenius :
    Set.range (residueFrobenius φ d) = Set.range (grDividedFrobenius φ hd 0) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨Submodule.Quotient.mk ⟨a, by simp⟩, ?_⟩
    rw [grDividedFrobenius_mk, dividedFrobenius_zero_apply]
    rfl
  · rintro ⟨x, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [grDividedFrobenius_mk, dividedFrobenius_zero_apply]
    exact ⟨Ideal.Quotient.mk _ (a : B), rfl⟩

variable (n : ℕ)
local notation "G" => gr φ (span {(d : B)}) n
local notation "γ" => grDividedFrobenius φ hd n

/-- The graded comparison is semilinear for the action of the first quotient. -/
theorem grDividedFrobenius_quotient_smul (a : S) (x : G) :
    γ (a • x) = residueFrobenius φ d a * γ x := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [gr_mk_smul, map_smulₛₗ, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, residueFrobenius_mk]

variable {ι A : Type*} [CommRing A] [Algebra A B] {I : Ideal A}
  [IsHausdorff I (B ⧸ span {d})]
  {v : ℕ → ι → B ⧸ span {d}} {z : ℕ → B ⧸ span {d}}
  {P : ℕ → (B ⧸ span {d}) →ₗ[A] B ⧸ span {d}} {u : ℕ → ι → Aˣ}
  (hγ : ∀ m, Set.range (grDividedFrobenius φ hd m) = ↑(step I v m))
  (hmul : ∀ m j, v 0 j * z m = (u m j : A) • v m j)
  (hP : ∀ k m j, P k (v m j) = if k = m then ((u m j)⁻¹ : Aˣ).val • v 0 j else 0)

include hγ hmul hP in
/-- Translates of the first block give a basis, with prescribed divided Frobenius values. -/
theorem exists_basis_gr_of_block_maps :
    ∃ b : Module.Basis (Fin (n + 1)) S G, ∀ k, γ (b k) = z k := by
  have h₀ := (range_residueFrobenius φ hd).trans (hγ 0)
  have h₁ : 1 ∈ step I v 0 := by
    rw [← SetLike.mem_coe, ← h₀]
    exact ⟨1, map_one _⟩
  have h (k : Fin (n + 1)) : ∃ x : G, γ x = z k := by
    change z k ∈ Set.range γ
    rw [hγ]
    exact one_mul (z k) ▸ AdicBlock.mul_mem hmul h₁ (Nat.le_of_lt_succ k.isLt)
  choose b hb using h
  have hsum (a : Fin (n + 1) → S) :
      γ (Fintype.linearCombination S b a) = ∑ k, residueFrobenius φ d (a k) * z k := by
    simp only [Fintype.linearCombination_apply, map_sum, grDividedFrobenius_quotient_smul, hb]
  have hrep (x : G) : ∃! a, Fintype.linearCombination S b a = x := by
    have hx : γ x ∈ step I v n := by
      rw [← SetLike.mem_coe, ← hγ]
      exact Set.mem_range_self _
    simpa only [← hsum, (grDividedFrobenius_injective φ hd n).eq_iff] using
      existsUnique_expansion hmul hP (residueFrobenius_injective φ d) h₀ hx
  have hli : LinearIndependent S b := by
    rw [linearIndependent_iff_injective_fintypeLinearCombination]
    exact fun a b' h' ↦ (hrep _).unique h' rfl
  have hsp : ⊤ ≤ Submodule.span S (Set.range b) := by
    intro x _
    obtain ⟨a, rfl, -⟩ := hrep x
    rw [Fintype.linearCombination_apply]
    exact sum_mem fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))
  refine ⟨Module.Basis.mk hli hsp, ?_⟩
  rw [Module.Basis.coe_mk]
  exact hb

end Graded

variable {B A κ ι : Type*} [CommRing B] [CommRing A] [Algebra A B] {I : Ideal A}
  [IsAdicComplete I B] (φ : B →+* B) {d : A}

local notation "D" => algebraMap A B d
local notation "π" => Ideal.Quotient.mk (span {D})
local notation "S" => B ⧸ fil φ (span {D}) 1

variable (hd : IsRegular (algebraMap A B d)) [IsHausdorff I (B ⧸ span {algebraMap A B d})]
  (c : AdicBasis κ I B) (e : (ℕ × ι) ≃ κ) (z : ℕ → B)
  (hγ : ∀ m, Set.range (grDividedFrobenius φ hd m) =
    ↑(step I
      (fun k j ↦ Ideal.Quotient.mk (span {algebraMap A B d}) (c.b (e (k, j)))) m))
  (hmul : ∀ m j, ∃ u : Aˣ, c.b (e (0, j)) * z m = (u : A) • c.b (e (m, j)))

include hγ hmul in
/-- When multiplication by `z m` takes the first block to block `m` up to units,
the graded piece has the indicated basis over the quotient by the first step.
The projection maps are constructed on the full adic algebra and then reduced. -/
theorem exists_basis_gr_of_blocks (n : ℕ) :
    ∃ b : Module.Basis (Fin (n + 1)) S (gr φ (span {D}) n),
      ∀ k, grDividedFrobenius φ hd n (b k) = π (z k) := by
  choose u hu using hmul
  let v (m : ℕ) (j : ι) := π (c.b (e (m, j)))
  let f (k m : ℕ) (j : ι) : B :=
    if k = m then ((u m j)⁻¹ : Aˣ).val • c.b (e (0, j)) else 0
  choose P hP using fun k ↦ c.exists_reduced_lift d
    (fun i ↦ f k (e.symm i).1 (e.symm i).2)
  refine exists_basis_gr_of_block_maps φ hd n (v := v) (P := P) (u := u)
    (z := fun k ↦ π (z k)) hγ ?_ ?_
  · intro m j
    change π _ * π _ = _
    rw [← map_mul, hu]
    exact (Ideal.Quotient.mkₐ A _).toLinearMap.map_smul _ _
  · intro k m j
    change P k (π _) = _
    rw [hP, Equiv.symm_apply_apply]
    simp only [f, v]
    split
    · exact (Ideal.Quotient.mkₐ A _).toLinearMap.map_smul _ _
    · exact map_zero _

include hγ hmul in
/-- Each graded piece is finite free and faithfully flat over the degree-zero ring. -/
theorem finite_free_faithfullyFlat_gr_of_blocks (n : ℕ) :
    Module.Finite S (gr φ (span {D}) n) ∧ Module.Free S (gr φ (span {D}) n) ∧
      Module.FaithfullyFlat S (gr φ (span {D}) n) := by
  obtain ⟨b, -⟩ := exists_basis_gr_of_blocks φ hd c e z hγ hmul n
  exact ⟨Module.Finite.of_basis b, Module.Free.of_basis b,
    Module.FaithfullyFlat.of_linearEquiv S (Fin (n + 1) →₀ S) b.repr⟩

end TauCeti.Prismatic.Nygaard
