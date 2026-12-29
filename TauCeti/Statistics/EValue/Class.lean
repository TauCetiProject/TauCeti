/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.EValue.Basic
import TauCeti.MeasureTheory.Order.EssentialSupremum

/-!
# Convex classes of functions closed under lower limits

The e-variables for a set of measures of mass at most `1` are measurable, contain the constant `1`,
and form a convex set which is closed under the lower limit of sequences. These four properties are
all that the construction of optimal e-variables uses. The predicate `TauCeti.IsEVarClass` isolates
them, so that the construction also applies to e-variables under a constraint, such as a bound on
their values or measurability with respect to a smaller σ-algebra.

The main result is that such a class has an element which is infinite wherever another element is,
up to a null set for a given s-finite measure `P`. So, up to a `P`-null set, there is a largest set
on which an element of the class is infinite. This does not use the constant `1`: it holds for every
nonempty convex set of measurable functions which is closed under the lower limit of sequences, for
example for the e-variables for an arbitrary set of measures.

## Main definitions

* `TauCeti.IsEVarClass 𝓔`: `𝓔` is a convex set of measurable functions with values in `[0, ∞]`,
  which contains `1` and is closed under the lower limit of sequences.

## Main results

* `TauCeti.isEVarClass_isEVar`: the e-variables for a set of measures of mass at most `1` form such
  a class.
* `TauCeti.IsEVarClass.inter`, `TauCeti.IsEVarClass.inter_Iic`,
  `TauCeti.IsEVarClass.inter_setOf_measurable`: classes defined by an additional constraint.
* `Convex.exists_forall_eq_top_of_liminf_mem`, `Convex.exists_forall_ae_eq_top_of_liminf_mem`: the
  next two results, for a convex set which is closed under the lower limit of sequences.
* `TauCeti.IsEVarClass.exists_forall_eq_top`: for a sequence in a class, an element of the class is
  infinite wherever a term of the sequence is.
* `TauCeti.IsEVarClass.exists_forall_ae_eq_top`: for an s-finite measure, an element of the class is
  almost everywhere infinite wherever another one is.

## References

* M. Larsson, A. Ramdas, J. Ruf, *The numeraire e-variable and reverse information projection*,
  Ann. Statist. 53 (2025), 1015–1043.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2025 Rémy Degenne:
file `Statlib/EValues/EVarClass.lean` by Rémy Degenne, declarations `IsEVarClass`,
`isEVarClass_isEVar`, `IsEVarClass.inter` and `IsEVarClass.exists_forall_ae_eq_top`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {𝓔 : Set (𝓧 → ℝ≥0∞)}

/-- A convex class of measurable functions with values in `[0, ∞]` which contains the constant `1`
and is closed under the lower limit of sequences. The e-variables for a set of measures of mass at
most `1` are an example (`TauCeti.isEVarClass_isEVar`). -/
structure IsEVarClass [MeasurableSpace 𝓧] (𝓔 : Set (𝓧 → ℝ≥0∞)) : Prop where
  /-- The elements of the class are measurable. -/
  measurable ⦃X : 𝓧 → ℝ≥0∞⦄ (hX : X ∈ 𝓔) : Measurable X
  /-- The constant `1` is in the class. -/
  one_mem : 1 ∈ 𝓔
  /-- The class is convex. -/
  convex : Convex ℝ≥0∞ 𝓔
  /-- The class is closed under the lower limit of sequences. -/
  liminf_mem (X : ℕ → 𝓧 → ℝ≥0∞) (hX : ∀ n, X n ∈ 𝓔) : (fun ω ↦ liminf (X · ω) atTop) ∈ 𝓔

/-- The e-variables for a set of measures of mass at most `1` form a class. The bound on the masses
is needed: it says that `1` is an e-variable (`TauCeti.isEVar_one_iff`). -/
theorem isEVarClass_isEVar (S : Set (Measure 𝓧)) (hS : ∀ μ ∈ S, μ univ ≤ 1) :
    IsEVarClass {X | IsEVar X S} where
  measurable _ hX := hX.measurable
  one_mem := isEVar_one_iff.2 hS
  convex := convex_isEVar S
  liminf_mem _ hX := isEVar_liminf hX

namespace IsEVarClass

/-! ### Constraints -/

/-- The intersection of a class with a convex set of functions which contains `1` and is closed
under the lower limit of sequences is a class. -/
theorem inter (h𝓔 : IsEVarClass 𝓔) {C : Set (𝓧 → ℝ≥0∞)} (hC_one : 1 ∈ C) (hC : Convex ℝ≥0∞ C)
    (hC_liminf : ∀ X : ℕ → 𝓧 → ℝ≥0∞, (∀ n, X n ∈ C) → (fun ω ↦ liminf (X · ω) atTop) ∈ C) :
    IsEVarClass (𝓔 ∩ C) where
  measurable _ hX := h𝓔.measurable hX.1
  one_mem := ⟨h𝓔.one_mem, hC_one⟩
  convex := h𝓔.convex.inter hC
  liminf_mem X hX := ⟨h𝓔.liminf_mem X fun n ↦ (hX n).1, hC_liminf X fun n ↦ (hX n).2⟩

/-- The elements of a class which are bounded by a given function `g ≥ 1`, for example by a constant
`c ≥ 1`, form a class. -/
theorem inter_Iic (h𝓔 : IsEVarClass 𝓔) {g : 𝓧 → ℝ≥0∞} (hg : 1 ≤ g) : IsEVarClass (𝓔 ∩ Iic g) :=
  h𝓔.inter hg (convex_Iic g) fun _ hX ω ↦
    liminf_le_of_frequently_le' (.of_forall fun n ↦ hX n ω)

/-- The elements of a class which are measurable with respect to a given σ-algebra form a class. -/
theorem inter_setOf_measurable (m : MeasurableSpace 𝓧) {_ : MeasurableSpace 𝓧}
    {𝓔 : Set (𝓧 → ℝ≥0∞)} (h𝓔 : IsEVarClass 𝓔) : IsEVarClass (𝓔 ∩ {X | Measurable[m] X}) :=
  h𝓔.inter (measurable_const (a := 1))
    (fun _ hX _ hY a b _ _ _ ↦ (hX.const_smul a).add (hY.const_smul b))
    fun _ hX ↦ .liminf hX

/-! ### The largest set where an element is infinite -/

/-- For a sequence `X` in a convex set of functions which is closed under the lower limit of
sequences, an element of the set is infinite wherever a term of `X` is. -/
theorem _root_.Convex.exists_forall_eq_top_of_liminf_mem {𝓧 : Type*} {𝓔 : Set (𝓧 → ℝ≥0∞)}
    (h𝓔 : Convex ℝ≥0∞ 𝓔)
    (h_liminf : ∀ X : ℕ → 𝓧 → ℝ≥0∞, (∀ n, X n ∈ 𝓔) → (fun ω ↦ liminf (X · ω) atTop) ∈ 𝓔)
    {X : ℕ → 𝓧 → ℝ≥0∞} (hX : ∀ n, X n ∈ 𝓔) :
    ∃ Z ∈ 𝓔, ∀ n ω, X n ω = ∞ → Z ω = ∞ := by
  -- iterated midpoints of `X 0, …, X n` are infinite wherever one of these functions is
  have h (n : ℕ) : ∃ W ∈ 𝓔, ∀ k ≤ n, ∀ ω, X k ω = ∞ → W ω = ∞ := by
    induction n with
    | zero => exact ⟨X 0, hX 0, fun k hk ω hω ↦ by rwa [Nat.le_zero.1 hk] at hω⟩
    | succ n ih =>
      obtain ⟨W, hW, hW_top⟩ := ih
      refine ⟨(2⁻¹ : ℝ≥0∞) • W + (2⁻¹ : ℝ≥0∞) • X (n + 1), h𝓔 hW (hX _) zero_le
        zero_le ENNReal.inv_two_add_inv_two, fun k hk ω hω ↦ ?_⟩
      obtain hk | rfl := Nat.le_succ_iff.1 hk
      · simp [hW_top k hk ω hω, ENNReal.mul_top]
      · simp [hω, ENNReal.mul_top]
  choose W hW hW_top using h
  refine ⟨_, h_liminf W hW, fun n ω hω ↦ ?_⟩
  have h_ev : (W · ω) =ᶠ[atTop] fun _ ↦ ∞ :=
    (eventually_ge_atTop n).mono fun m hm ↦ hW_top m n hm ω hω
  rw [liminf_congr h_ev, liminf_const]

/-- For an s-finite measure `P`, a nonempty convex set of measurable functions which is closed under
the lower limit of sequences has an element `Z` which is infinite wherever another element `X` is,
up to a `P`-null set, which depends on `X`. -/
theorem _root_.Convex.exists_forall_ae_eq_top_of_liminf_mem (h𝓔 : Convex ℝ≥0∞ 𝓔)
    (h_liminf : ∀ X : ℕ → 𝓧 → ℝ≥0∞, (∀ n, X n ∈ 𝓔) → (fun ω ↦ liminf (X · ω) atTop) ∈ 𝓔)
    (h_ne : 𝓔.Nonempty) (h_meas : ∀ X ∈ 𝓔, Measurable X) (P : Measure 𝓧) [SFinite P] :
    ∃ Z ∈ 𝓔, ∀ X ∈ 𝓔, ∀ᵐ ω ∂P, X ω = ∞ → Z ω = ∞ := by
  -- the indicators of the sets `{X = ∞}` have an almost everywhere largest element
  let φ : ℝ≥0∞ → ℝ≥0∞ := indicator {∞} 1
  have hφ : Measurable φ := measurable_one.indicator (measurableSet_singleton _)
  have hφ_le {x z : ℝ≥0∞} : φ x ≤ φ z ↔ (x = ∞ → z = ∞) := by
    by_cases hx : x = ∞ <;> by_cases hz : z = ∞ <;> simp [φ, hx, hz]
  obtain ⟨_, ⟨Z, hZ, rfl⟩, hZ_max⟩ :=
    (h_ne.image (φ ∘ ·)).exists_forall_ae_le_of_forall_seq (μ := P)
      (by rintro _ ⟨X, hX, rfl⟩; exact (hφ.comp (h_meas X hX)).aemeasurable)
      fun f hf ↦ by
        choose X hX hXf using hf
        obtain ⟨Z, hZ, hZ_top⟩ := h𝓔.exists_forall_eq_top_of_liminf_mem h_liminf hX
        refine ⟨_, mem_image_of_mem _ hZ, fun n ↦ ae_of_all _ fun ω ↦ ?_⟩
        rw [← hXf n]
        exact hφ_le.2 (hZ_top n ω)
  exact ⟨Z, hZ, fun X hX ↦ (hZ_max _ (mem_image_of_mem _ hX)).mono fun ω ↦ hφ_le.1⟩

/-- For a sequence `X` in a class, an element of the class is infinite wherever a term of `X` is. -/
theorem exists_forall_eq_top (h𝓔 : IsEVarClass 𝓔) {X : ℕ → 𝓧 → ℝ≥0∞} (hX : ∀ n, X n ∈ 𝓔) :
    ∃ Z ∈ 𝓔, ∀ n ω, X n ω = ∞ → Z ω = ∞ :=
  h𝓔.convex.exists_forall_eq_top_of_liminf_mem h𝓔.liminf_mem hX

/-- For an s-finite measure `P`, a class has an element `Z` which is infinite wherever another
element `X` is, up to a `P`-null set, which depends on `X`. -/
theorem exists_forall_ae_eq_top (h𝓔 : IsEVarClass 𝓔) (P : Measure 𝓧) [SFinite P] :
    ∃ Z ∈ 𝓔, ∀ X ∈ 𝓔, ∀ᵐ ω ∂P, X ω = ∞ → Z ω = ∞ :=
  h𝓔.convex.exists_forall_ae_eq_top_of_liminf_mem h𝓔.liminf_mem ⟨1, h𝓔.one_mem⟩
    (fun _ hX ↦ h𝓔.measurable hX) P

end IsEVarClass

end TauCeti
