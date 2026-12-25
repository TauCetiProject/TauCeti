/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import TauCeti.RingTheory.Subring.ResidueClass

/-!
# Topology of residue classes over a subring

Compactness passes from a subring `R` of a topological ring to each class
`R.residueClass g x₀ = x₀ + g R^ι`; for finite `ι`, openness passes as well. The same holds for the
set `R.congruentPairs g n` of congruent pairs.

For a compact subring and a topologically nilpotent unit `ϖ`, the lattices `ϖ^k R^ι` are small:
every neighbourhood of `0` contains one of them (`Subring.exists_latticeMultiple_pow_subset`).
-/

public section

open scoped Topology

namespace Subring

variable {A ι : Type*} [Ring A] (R : Subring A) [TopologicalSpace A] [IsTopologicalRing A]

/-- A class of a compact subring is compact. -/
theorem isCompact_residueClass (hR : IsCompact (R : Set A)) (g : Aˣ) (x₀ : ι → A) :
    IsCompact (R.residueClass g x₀) := by
  rw [R.residueClass_eq_pi]
  exact isCompact_univ_pi fun i ↦ hR.image (by fun_prop)

/-- A class of an open subring is open. -/
theorem isOpen_residueClass [Finite ι] (hR : IsOpen (R : Set A)) (g : Aˣ) (x₀ : ι → A) :
    IsOpen (R.residueClass g x₀) := by
  have heq : R.residueClass g x₀ =
      ⋂ i, (fun x : ι → A ↦ (↑g⁻¹ : A) * (x i - x₀ i)) ⁻¹' (R : Set A) := by
    ext x
    simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ hR.preimage (by fun_prop)

/-- The lattice `g R^ι` of a compact subring is compact. -/
theorem isCompact_latticeMultiple (hR : IsCompact (R : Set A)) (g : Aˣ) :
    IsCompact ((R.latticeMultiple g : AddSubgroup (ι → A)) : Set (ι → A)) := by
  simpa [R.residueClass_eq_vadd] using R.isCompact_residueClass hR g 0

/-- For finite `ι`, the lattice `g R^ι` of an open subring is open. -/
theorem isOpen_latticeMultiple [Finite ι] (hR : IsOpen (R : Set A)) (g : Aˣ) :
    IsOpen ((R.latticeMultiple g : AddSubgroup (ι → A)) : Set (ι → A)) := by
  simpa [R.residueClass_eq_vadd] using R.isOpen_residueClass hR g 0

/-- **Small lattices.** For a compact subring `R` and a topologically nilpotent unit `ϖ`, every
neighbourhood of `0` in `A^ι` contains the lattice `ϖ^k R^ι` for some `k`. -/
theorem exists_latticeMultiple_pow_subset (hR : IsCompact (R : Set A)) {ϖ : Aˣ}
    (hϖ : IsTopologicallyNilpotent (ϖ : A)) {W : Set (ι → A)} (hW : W ∈ 𝓝 0) :
    ∃ k : ℕ, ((R.latticeMultiple (ϖ ^ k) : AddSubgroup (ι → A)) : Set (ι → A)) ⊆ W := by
  have hK : IsCompact (Set.univ.pi fun _ : ι ↦ (R : Set A)) := isCompact_univ_pi fun _ ↦ hR
  -- by the tube lemma, `a • y ∈ W` for all `a` near `0` and all `y ∈ R^ι`
  have hsmul : ∀ᶠ a in 𝓝 (0 : A), ∀ y ∈ Set.univ.pi fun _ : ι ↦ (R : Set A), a • y ∈ W :=
    hK.eventually_forall_of_forall_eventually fun y _ ↦
      (continuous_smul.tendsto ((0 : A), y)).eventually (by rwa [zero_smul])
  obtain ⟨k, hk⟩ := (hϖ.eventually hsmul).exists
  refine ⟨k, fun x hx ↦ ?_⟩
  rw [SetLike.mem_coe, mem_latticeMultiple] at hx
  -- `x = ϖ^k • y` with `y = ϖ^{-k} x ∈ R^ι`
  have hy : (ϖ : A) ^ k • (fun i ↦ (↑(ϖ ^ k)⁻¹ : A) * x i) = x := by
    ext i
    simpa using (ϖ ^ k).mul_inv_cancel_left (x i)
  exact hy ▸ hk _ fun i _ ↦ hx i

/-- The set of congruent pairs is open when the subring is, for finite `n`. -/
theorem isOpen_congruentPairs {g : Aˣ} {n : Type*} [Finite n] (hR : IsOpen (R : Set A)) :
    IsOpen (R.congruentPairs g n) := by
  have heq : R.congruentPairs g n =
      {ω | ∀ i, ω.1 i ∈ R} ∩ {ω | ∀ i, (↑g⁻¹ : A) * (ω.1 i - ω.2 i) ∈ R} := by
    ext ω
    exact R.mem_congruentPairs
  rw [heq]
  have h (f : (n → A) × (n → A) → n → A) (hf : Continuous f) : IsOpen {ω | ∀ i, f ω i ∈ R} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ hR.preimage ((continuous_apply i).comp hf)
  exact (h (fun ω ↦ ω.1) continuous_fst).inter
    (h (fun ω i ↦ ↑g⁻¹ * (ω.1 i - ω.2 i)) (by fun_prop))

/-- The set of congruent pairs is compact when the subring is. -/
theorem isCompact_congruentPairs {g : Aˣ} {n : Type*} (hR : IsCompact (R : Set A)) :
    IsCompact (R.congruentPairs g n) := by
  have h_box : IsCompact {x : n → A | ∀ i, x i ∈ R} := by
    simpa [Set.pi] using isCompact_univ_pi fun _ : n ↦ hR
  -- The set is the image of the pairs of integral vectors under `(ω, δ) ↦ (ω, ω - g δ)`.
  convert (h_box.prod h_box).image
    (f := fun ω : (n → A) × (n → A) ↦ (ω.1, fun i ↦ ω.1 i - g * ω.2 i)) (by fun_prop) using 1
  ext ⟨x, y⟩
  simp only [mem_congruentPairs, Set.mem_image, Set.mem_prod, Set.mem_ofPred_eq, Prod.exists,
    Prod.mk.injEq]
  refine ⟨fun h ↦ ⟨x, fun i ↦ ↑g⁻¹ * (x i - y i), h, rfl, by simp⟩, ?_⟩
  rintro ⟨x', δ, ⟨hx, hδ⟩, rfl, rfl⟩
  exact ⟨hx, by simpa using hδ⟩

end Subring
