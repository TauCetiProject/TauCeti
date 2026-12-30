/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.RingTheory.Valuation.Extension
public import Mathlib.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.Valuation.LinearIndependent

/-!
# Valuation independent families

Let `v` be a valuation on an algebra `L` over a commutative ring `K`. A family `b` of elements of
`L` is *valuation independent* over `K` (`Valuation.ValuationIndependent`) when every finite
combination `∑ cᵢ • bᵢ` with coefficients in `K` has the largest of the values `v (cᵢ • bᵢ)` of
its terms: no cancellation can lower the value of a combination. In additive notation this is
`v(∑ cᵢbᵢ) = minᵢ v(cᵢbᵢ)`. A basis of a finite extension of valued fields that is valuation
independent is a *valuation basis*; such bases detect equality in the fundamental inequality
`e · f ≤ [L : K]`.

Valuation independence of nonzero vectors over a field implies linear independence. It is
preserved by injective reindexing, by multiplying the members by scalars, and by multiplying them
all on the left by a common element of `L`; it is unchanged by reindexing along an equivalence and
by scaling by units of `K`, in particular by nonzero elements when `K` is a field. For elements
of the valuation ring of an extension of valued fields that all have value `1`, valuation
independence over `K` is linear independence of the residues over the residue field of `K`;
elements with linearly independent residues automatically have value `1`.

## Main definitions

* `Valuation.ValuationIndependent v K b`: the family `b` is valuation independent over `K`.

## Main results

* `Valuation.ValuationIndependent.linearIndependent`: a valuation independent family of nonzero
  elements of a division ring is linearly independent over a field.
* `Valuation.ValuationIndependent.linearIndependent_sigma`: for valuations with values in one
  ordered monoid that agree on `K`, families of elements of nonzero value, each valuation
  independent for its own valuation, are together linearly independent if each member has a smaller
  value for every other valuation.
* `Valuation.IsEquiv.valuationIndependent_iff`: valuation independence only depends on the
  equivalence class of the valuation.
* `Valuation.valuationIndependent_of_exists_superset`: valuation independence can be tested on
  index sets containing any given finite one.
* `Valuation.ValuationIndependent.comp`, `Valuation.valuationIndependent_equiv`: reindexing.
* `Valuation.ValuationIndependent.smul`, `Valuation.valuationIndependent_units_smul_iff`,
  `Valuation.valuationIndependent_smul_iff`: scaling the members by elements of `K`.
* `Valuation.ValuationIndependent.mul_left`: multiplying the members on the left by an element of
  `L`.
* `Valuation.ValuationIndependent.extendScalars`: in a tower `K → F → L`, if every `c ∈ F` of
  nonzero value has an approximation `a ∈ K` with `v (c - a) < v c`, then a family valuation
  independent over `K` is valuation independent over `F`.
* `Valuation.HasExtension.valuationIndependent_iff_linearIndependent_residue`: elements of value
  `1` are valuation independent over `K` exactly when their residues are linearly independent over
  the residue field of `K`.
* `Valuation.HasExtension.map_eq_one_of_linearIndependent_residue`,
  `Valuation.HasExtension.valuationIndependent_of_linearIndependent_residue`: elements of the
  valuation ring with residues linearly independent over the residue field of `K` have value `1`
  and are valuation independent over `K`.

## References

* A. Blaszczok, P. Cubides Kovacsics and F.-V. Kuhlmann, *On valuation independence and defectless
  extensions of valued fields*, J. Algebra 587 (2021), Definition 1.1.
* F.-V. Kuhlmann, *Elimination of ramification I: the generalized stability theorem*, Trans. Amer.
  Math. Soc. 362 (2010), §1.
-/

public section

open IsLocalRing

namespace Valuation

section Algebra

variable {L Γ : Type*} [Ring L] [LinearOrderedCommMonoidWithZero Γ] (v : Valuation L Γ)
  {ι ι' : Type*}

/-- A family `b` in a `K`-algebra `L` is **valuation independent** over `K` for a valuation `v` on
`L` when every finite combination `∑ i ∈ s, c i • b i` with coefficients in `K` has the largest of
the values `v (c i • b i)` of its terms; additively, `v(∑ cᵢbᵢ) = minᵢ v(cᵢbᵢ)`. -/
def ValuationIndependent (K : Type*) [CommRing K] [Algebra K L] (b : ι → L) : Prop :=
  ∀ (s : Finset ι) (c : ι → K), v (∑ i ∈ s, c i • b i) = s.sup fun i ↦ v (c i • b i)

variable {K : Type*} [CommRing K] [Algebra K L] {v} {b : ι → L}

/-- The defining property of a valuation independent family. -/
theorem valuationIndependent_iff :
    v.ValuationIndependent K b ↔
      ∀ (s : Finset ι) (c : ι → K), v (∑ i ∈ s, c i • b i) = s.sup fun i ↦ v (c i • b i) :=
  Iff.rfl

/-- A combination of a valuation independent family has the largest value of its terms. -/
theorem ValuationIndependent.map_sum (h : v.ValuationIndependent K b) (s : Finset ι)
    (c : ι → K) : v (∑ i ∈ s, c i • b i) = s.sup fun i ↦ v (c i • b i) :=
  h s c

/-- A family is valuation independent when no term of a combination of it has a larger value than
the combination itself. -/
theorem valuationIndependent_iff_forall_le :
    v.ValuationIndependent K b ↔
      ∀ (s : Finset ι) (c : ι → K), ∀ i ∈ s, v (c i • b i) ≤ v (∑ i ∈ s, c i • b i) := by
  refine forall₂_congr fun s c ↦ ⟨fun h i hi ↦ ?_, fun h ↦ ?_⟩
  · exact h ▸ Finset.le_sup (f := fun i ↦ v (c i • b i)) hi
  · exact le_antisymm (v.map_sum_le fun i hi ↦ Finset.le_sup (f := fun i ↦ v (c i • b i)) hi)
      (Finset.sup_le h)

/-- Equivalent valuations have the same valuation independent families. -/
theorem IsEquiv.valuationIndependent_iff {Γ' : Type*} [LinearOrderedCommMonoidWithZero Γ']
    {w : Valuation L Γ'} (h : v.IsEquiv w) :
    v.ValuationIndependent K b ↔ w.ValuationIndependent K b := by
  simp only [valuationIndependent_iff_forall_le, h.le_iff_le]

/-- **Valuation independence can be tested on large index sets.** If every finite set of indices
lies in a finite set `t` on which every combination `∑ i ∈ t, c i • b i` has the largest value of
its terms, then `b` is valuation independent. -/
theorem valuationIndependent_of_exists_superset
    (h : ∀ s : Finset ι, ∃ t, s ⊆ t ∧
      ∀ c : ι → K, v (∑ i ∈ t, c i • b i) = t.sup fun i ↦ v (c i • b i)) :
    v.ValuationIndependent K b := by
  classical
  intro s c
  obtain ⟨t, hst, ht⟩ := h s
  -- Extend the coefficients by zero from `s` to `t`.
  have hsum : ∑ i ∈ s, c i • b i = ∑ i ∈ t, (if i ∈ s then c i else 0) • b i := by
    rw [← Finset.sum_subset hst fun i _ hi ↦ by simp [hi]]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
  have hsup : (s.sup fun i ↦ v (c i • b i)) =
      t.sup fun i ↦ v ((if i ∈ s then c i else 0) • b i) := by
    refine le_antisymm (Finset.sup_le fun i hi ↦ ?_) (Finset.sup_le fun i _ ↦ ?_)
    · simpa [hi] using Finset.le_sup (f := fun i ↦ v ((if i ∈ s then c i else 0) • b i)) (hst hi)
    by_cases hi : i ∈ s
    · simpa [hi] using Finset.le_sup (f := fun i ↦ v (c i • b i)) hi
    · simp [hi]
  rw [hsum, hsup, ht]

/-- A subfamily of a valuation independent family, indexed injectively, is valuation
independent. -/
theorem ValuationIndependent.comp (h : v.ValuationIndependent K b) (f : ι' → ι)
    (hf : Function.Injective f) : v.ValuationIndependent K (b ∘ f) := by
  intro s c
  have hc (i : ι') : Function.extend f c 0 (f i) = c i := hf.extend_apply c 0 i
  have := h.map_sum (s.map ⟨f, hf⟩) (Function.extend f c 0)
  simpa only [Finset.sum_map, Finset.sup_map, Function.Embedding.coeFn_mk, Function.comp_def,
    hc] using this

/-- Valuation independence is invariant under reindexing along an equivalence. -/
theorem valuationIndependent_equiv (e : ι' ≃ ι) :
    v.ValuationIndependent K (b ∘ e) ↔ v.ValuationIndependent K b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp e e.injective⟩
  simpa [Function.comp_def] using h.comp e.symm e.symm.injective

/-- Multiplying the members of a valuation independent family by scalars keeps it valuation
independent. -/
theorem ValuationIndependent.smul (h : v.ValuationIndependent K b) (a : ι → K) :
    v.ValuationIndependent K fun i ↦ a i • b i := by
  intro s c
  simpa only [smul_smul] using h.map_sum s fun i ↦ c i * a i

/-- Valuation independence is unchanged by multiplying the members by units of `K`. -/
theorem valuationIndependent_units_smul_iff (a : ι → Kˣ) :
    v.ValuationIndependent K (fun i ↦ a i • b i) ↔ v.ValuationIndependent K b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa only [Units.smul_def] using h.smul fun i ↦ (a i : K)⟩
  simpa only [Units.smul_def, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    one_smul] using h.smul fun i ↦ (((a i)⁻¹ : Kˣ) : K)

/-- Multiplying all members of a valuation independent family on the left by a common element of
`L` keeps it valuation independent. -/
theorem ValuationIndependent.mul_left (h : v.ValuationIndependent K b) (z : L) :
    v.ValuationIndependent K fun i ↦ z * b i := by
  intro s c
  simp_rw [← mul_smul_comm, ← Finset.mul_sum, map_mul, h.map_sum s c]
  exact Finset.apply_sup_eq_sup_comp_of_linearOrder (v z * ·)
    (fun _ _ h ↦ mul_le_mul_right h (v z)) (by simp [bot_eq_zero])

end Algebra

section ExtendScalars

variable {K F Ω Γ : Type*} [CommRing K] [CommRing F] [Ring Ω] [Algebra K F] [Algebra F Ω]
  [Algebra K Ω] [IsScalarTower K F Ω] [LinearOrderedCommMonoidWithZero Γ] {w : Valuation Ω Γ}
  {ι : Type*} {b : ι → Ω}

/-- **Valuation independence persists under approximation.** Let `K → F → Ω` be a tower of
algebras and `w` a valuation on `Ω`. If every `c ∈ F` of nonzero value is approximated by some
`a ∈ K` better than to its own size, `w (c - a) < w c`, then every family valuation independent
over `K` is valuation independent over `F`. For fields this approximation property says that
`F / K` is immediate: it changes neither the value group nor the residue field. -/
theorem ValuationIndependent.extendScalars (h : w.ValuationIndependent K b)
    (happrox : ∀ c : F, w (algebraMap F Ω c) ≠ 0 →
      ∃ a : K, w (algebraMap F Ω c - algebraMap K Ω a) < w (algebraMap F Ω c)) :
    w.ValuationIndependent F b := by
  rw [valuationIndependent_iff]
  intro s c
  set M := s.sup fun i ↦ w (c i • b i) with hM
  refine le_antisymm (w.map_sum_le fun i hi ↦ Finset.le_sup (f := fun i ↦ w (c i • b i)) hi) ?_
  rcases eq_or_ne M 0 with hM0 | hM0
  · exact hM0 ▸ zero_le
  -- Approximate the coefficient of each maximal term by an element of `K`; drop the others.
  have key : ∀ i, ∃ a : K, (i ∈ s → w ((c i - algebraMap K F a) • b i) < M) ∧
      w (a • b i) ≤ M ∧ (w (c i • b i) = M → w (a • b i) = M) := by
    intro i
    by_cases hi : w (c i • b i) = M
    · have hcb : w (algebraMap F Ω (c i)) * w (b i) = M := by
        rw [← map_mul, ← Algebra.smul_def, hi]
      have hc0 : w (algebraMap F Ω (c i)) ≠ 0 := left_ne_zero_of_mul (hcb ▸ hM0)
      have hb0 : w (b i) ≠ 0 := right_ne_zero_of_mul (hcb ▸ hM0)
      obtain ⟨a, ha⟩ := happrox (c i) hc0
      have hwa : w (algebraMap K Ω a) = w (algebraMap F Ω (c i)) :=
        w.map_eq_of_sub_lt (by rwa [w.map_sub_swap])
      have hab : w (a • b i) = M := by rw [Algebra.smul_def, map_mul, hwa, hcb]
      refine ⟨a, fun _ ↦ ?_, hab.le, fun _ ↦ hab⟩
      rw [Algebra.smul_def, _root_.map_sub, ← IsScalarTower.algebraMap_apply, map_mul, ← hcb]
      exact mul_lt_mul_of_pos_right ha (pos_iff_ne_zero.2 hb0)
    · refine ⟨0, fun his ↦ ?_, by simp, fun h ↦ absurd h hi⟩
      rw [map_zero, sub_zero]
      exact lt_of_le_of_ne (Finset.le_sup (f := fun i ↦ w (c i • b i)) his) hi
  choose a hlt hle heq using key
  -- The approximating combination over `K` has value `M`, and the error has smaller value.
  obtain ⟨i₀, hi₀, hMi₀⟩ := s.exists_mem_eq_sup
    (Finset.ne_empty_iff_nonempty.1 fun hs ↦ hM0 (by simp [hM, hs, bot_eq_zero]))
    fun i ↦ w (c i • b i)
  have hA : w (∑ i ∈ s, a i • b i) = M := by
    rw [h.map_sum]
    exact le_antisymm (Finset.sup_le fun i _ ↦ hle i)
      ((heq i₀ hMi₀.symm).symm.le.trans (Finset.le_sup (f := fun i ↦ w (a i • b i)) hi₀))
  have hE : w (∑ i ∈ s, (c i - algebraMap K F (a i)) • b i) < M :=
    w.map_sum_lt hM0 fun i hi ↦ hlt i hi
  have hsplit : ∑ i ∈ s, c i • b i =
      ∑ i ∈ s, a i • b i + ∑ i ∈ s, (c i - algebraMap K F (a i)) • b i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sub_smul, algebraMap_smul, add_sub_cancel]
  rw [hsplit, w.map_add_eq_of_lt_left (hA ▸ hE), hA]

end ExtendScalars

section Field

variable {K L Γ : Type*} [Field K] [Ring L] [Algebra K L] [LinearOrderedCommMonoidWithZero Γ]
  {v : Valuation L Γ} {ι : Type*} {b : ι → L}

/-- Valuation independence is unchanged by multiplying the members by nonzero elements of a
field `K`. -/
theorem valuationIndependent_smul_iff {a : ι → K} (ha : ∀ i, a i ≠ 0) :
    v.ValuationIndependent K (fun i ↦ a i • b i) ↔ v.ValuationIndependent K b := by
  simpa only [Units.smul_def, Units.val_mk0] using
    valuationIndependent_units_smul_iff (v := v) (b := b) fun i ↦ Units.mk0 (a i) (ha i)

end Field

section DivisionRing

variable {K L Γ : Type*} [Field K] [DivisionRing L] [Algebra K L]
  [LinearOrderedCommMonoidWithZero Γ] [Nontrivial Γ] {v : Valuation L Γ} {ι : Type*} {b : ι → L}

/-- A valuation independent family of nonzero elements is linearly independent. -/
theorem ValuationIndependent.linearIndependent (h : v.ValuationIndependent K b)
    (hb : ∀ i, b i ≠ 0) : LinearIndependent K b := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  have hsup := h.map_sum s c
  rw [hc, map_zero, eq_comm, ← bot_eq_zero, Finset.sup_eq_bot_iff] at hsup
  have hi0 := hsup i hi
  rw [bot_eq_zero, v.zero_iff, smul_eq_zero] at hi0
  exact hi0.resolve_right (hb i)

end DivisionRing

section Sigma

variable {K L Γ ι : Type*} [Field K] [Ring L] [Algebra K L]
  [LinearOrderedCommMonoidWithZero Γ]
  {u : ι → Valuation L Γ} {κ : ι → Type*} {b : ∀ i, κ i → L}

/-- **Families that are valuation independent for different valuations.** Let `u i` be valuations
on a `K`-algebra `L`, with values in one ordered monoid and with the same restriction to `K`. For
each `i` let `b i` be a family of elements of nonzero value that is valuation independent for
`u i`, and suppose that each `b j k` has a smaller value for every other `u i` than for `u j`. Then
the families `b i` together are linearly independent over `K`. -/
theorem ValuationIndependent.linearIndependent_sigma
    (hb : ∀ i, (u i).ValuationIndependent K (b i)) (h0 : ∀ i k, u i (b i k) ≠ 0)
    (hu : ∀ i j (a : K), u i (algebraMap K L a) = u j (algebraMap K L a))
    (hlt : ∀ i j, i ≠ j → ∀ k, u i (b j k) < u j (b j k)) :
    LinearIndependent K fun p : Σ i, κ i ↦ b p.1 p.2 := by
  classical
  rw [linearIndependent_iff']
  intro s c hc p hp
  have : Nontrivial Γ := nontrivial_of_ne _ _ (h0 p.1 p.2)
  by_contra hcp
  -- Among the terms, each valued by its own valuation, let the one at `(i, k)` be largest.
  obtain ⟨⟨i, k⟩, hik, hmax⟩ := s.exists_max_image (fun p ↦ u p.1 (c p • b p.1 p.2)) ⟨p, hp⟩
  have hval (j : ι) (a : K) (x : L) : u j (a • x) = u i (algebraMap K L a) * u j x := by
    rw [Algebra.smul_def, map_mul, hu j i]
  have hc0 {a : K} (ha : a ≠ 0) : u i (algebraMap K L a) ≠ 0 :=
    ((ha.isUnit.map (algebraMap K L)).map (u i)).ne_zero
  have hM : u i (c ⟨i, k⟩ • b i k) ≠ 0 := by
    refine (lt_of_lt_of_le (pos_iff_ne_zero.2 ?_) (hmax p hp)).ne'
    rw [hval]
    exact mul_ne_zero (hc0 hcp) (h0 _ _)
  -- Group the sum by the first index.
  let T (j : ι) : Finset (κ j) := s.preimage (Sigma.mk j) sigma_mk_injective.injOn
  have hT {j : ι} {l : κ j} : l ∈ T j ↔ (⟨j, l⟩ : Σ i, κ i) ∈ s := Finset.mem_preimage
  have hsum : ∑ j ∈ s.image Sigma.fst, ∑ l ∈ T j, c ⟨j, l⟩ • b j l = 0 := by
    rw [← hc, Finset.sum_sigma', Finset.sigma_image_fst_preimage_mk]
  -- For `u i`, the group of `i` has at least the largest value, and the others have a smaller one.
  have hi : u i (c ⟨i, k⟩ • b i k) ≤ u i (∑ l ∈ T i, c ⟨i, l⟩ • b i l) :=
    valuationIndependent_iff_forall_le.1 (hb i) (T i) (fun l ↦ c ⟨i, l⟩) k (hT.2 hik)
  have h := (u i).map_sum_eq_of_lt (f := fun j ↦ ∑ l ∈ T j, c ⟨j, l⟩ • b j l)
    (Finset.mem_image_of_mem Sigma.fst hik) fun j hj ↦ by
      refine ((u i).map_sum_lt hM fun l hl ↦ ?_).trans_le hi
      by_cases ha : c ⟨j, l⟩ = 0
      · simpa [ha] using pos_iff_ne_zero.2 hM
      refine lt_of_lt_of_le ?_ (hmax ⟨j, l⟩ (hT.1 hl))
      have hij : i ≠ j := fun h ↦ (Finset.mem_sdiff.1 hj).2 (Finset.mem_singleton.2 h.symm)
      rw [hval, hval]
      exact mul_lt_mul_of_pos_left (hlt i j hij l) (pos_iff_ne_zero.2 (hc0 ha))
  rw [hsum, map_zero] at h
  exact hM (le_antisymm (hi.trans h.symm.le) zero_le)

end Sigma

namespace HasExtension

variable {K L Γ₀ Γ₁ : Type*} [Field K] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₁]
  (vK : Valuation K Γ₀) (vL : Valuation L Γ₁) [vK.HasExtension vL]

local notation "K₀" => vK.valuationSubring
local notation "L₀" => vL.valuationSubring

/-- **Valuation independence of units is residual independence.** Elements `y i` of the valuation
ring of `L` of value `1` are valuation independent over `K` exactly when their residues are
linearly independent over the residue field of `K`. -/
theorem valuationIndependent_iff_linearIndependent_residue {ι : Type*} {y : ι → L₀}
    (hy : ∀ i, vL (y i : L) = 1) :
    vL.ValuationIndependent K (fun i ↦ (y i : L)) ↔
      LinearIndependent (ResidueField K₀) fun i ↦ residue L₀ (y i) := by
  have hsmul (c : K) (i : ι) : vL (c • (y i : L)) = vL (algebraMap K L c) := by
    rw [Algebra.smul_def, map_mul, hy, mul_one]
  refine ⟨fun h ↦ ?_, fun h s c ↦ ?_⟩
  · rw [linearIndependent_iff']
    intro s l hl i hi
    -- Lift the coefficients to `K₀`; the lifted combination has value less than `1`.
    choose a ha using fun j ↦ residue_surjective (R := K₀) (l j)
    let r : L₀ := ∑ j ∈ s, algebraMap K₀ L₀ (a j) * y j
    have hr : residue L₀ r = 0 := by
      have hres : residue L₀ r = ∑ j ∈ s, residue K₀ (a j) • residue L₀ (y j) := by
        simp only [r, map_sum, map_mul, Algebra.smul_def, ResidueField.algebraMap_residue]
      simpa only [hres, ha] using hl
    have hrL : (r : L) = ∑ j ∈ s, (a j : K) • (y j : L) := by
      simp [r, coe_algebraMap_valuationSubring_eq, Algebra.smul_def]
    have hlt : vL (r : L) < 1 :=
      (vL.mem_maximalIdeal_iff (a := r)).1 ((residue_eq_zero_iff r).1 hr)
    -- By valuation independence every coefficient has value less than `1`.
    rw [hrL, h.map_sum, Finset.sup_lt_iff (bot_eq_zero (α := Γ₁) ▸ zero_lt_one)] at hlt
    have hai := hlt i hi
    rw [hsmul, val_map_lt_one_iff vK vL] at hai
    rw [← ha, residue_eq_zero_iff]
    exact (vK.mem_maximalIdeal_iff (a := a i)).2 hai
  · rw [map_sum_smul_eq_sup vK vL (h.linearIndepOn _) c]
    simp only [hsmul]

/-- Elements of `L₀` whose residues are linearly independent over the residue field of `K` have
value `1`. -/
theorem map_eq_one_of_linearIndependent_residue {ι : Type*} {y : ι → L₀}
    (hy : LinearIndependent (ResidueField K₀) fun i ↦ residue L₀ (y i)) (i : ι) :
    vL (y i : L) = 1 := by
  simpa using map_sum_smul_eq_sup vK vL (s := {i}) (hy.linearIndepOn _) 1

/-- **Residually independent elements are valuation independent.** Elements of `L₀` whose
residues are linearly independent over the residue field of `K` are valuation independent over
`K`. -/
theorem valuationIndependent_of_linearIndependent_residue {ι : Type*} {y : ι → L₀}
    (hy : LinearIndependent (ResidueField K₀) fun i ↦ residue L₀ (y i)) :
    vL.ValuationIndependent K (fun i ↦ (y i : L)) :=
  (valuationIndependent_iff_linearIndependent_residue vK vL
    (map_eq_one_of_linearIndependent_residue vK vL hy)).2 hy

end HasExtension

end Valuation
