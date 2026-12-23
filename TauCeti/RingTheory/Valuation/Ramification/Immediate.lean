/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.Ramification.Idx
public import TauCeti.RingTheory.Valuation.ValuationIndependent
public import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import TauCeti.Algebra.GroupWithZero.Range
import TauCeti.RingTheory.Valuation.ValueGroupTransport

/-!
# Valuation bases under immediate extensions

An extension `F / K` of valued fields is *immediate* when it changes neither the value group nor
the residue field: the ramification index `e = [Γ_F : Γ_K]` is `1` and the residue field map
`k_K → k_F` is surjective. Equivalently, every nonzero `c ∈ F` is approximated by some `a ∈ K`
better than to its own size: `vF (c - a) < vF c`, in additive notation `v(c - a) > v(c)`. Choose
`a₁ ∈ K` with the value of `c`, then `a₂ ∈ K` with the residue of the unit `c / a₁`, and put
`a = a₁ a₂`; conversely, an approximation `a` of `c` has the value of `c`, and of a unit `c` also
its residue.

The approximation property is what valuation independence needs. Let `b` be a family in a common
valued extension `Ω` that is valuation independent over `K`: every combination `∑ aᵢ bᵢ` with
`aᵢ ∈ K` has the largest value of its terms. Then `b` stays valuation independent over `F`. In a
combination `∑ cᵢ bᵢ` with `cᵢ ∈ F`, approximate the coefficients of the terms of largest value `M`
by elements `aᵢ ∈ K` and drop the others: the combination `∑ aᵢ bᵢ` has value `M`, and the
difference has value less than `M`.

For intermediate fields `F` and `L` of `Ω / K`, a valuation basis `b` of `L / K` therefore remains
linearly independent over `F`, so `F` and `L` are linearly disjoint over `K`. When `L / K` is
algebraic, `b` spans the compositum `F(L)` over `F`, and so is a valuation basis of `F(L) / F`.
These statements are the input of the base change of defectless extensions along immediate
extensions.

## Main results

* `Valuation.ValuationIndependent.extendScalars`: if every `c ∈ F` of nonzero value has an
  approximation `a ∈ K` with `w (c - a) < w c`, then a family valuation independent over `K` is
  valuation independent over `F`.
* `Valuation.HasExtension.ramificationIdx_eq_one_and_surjective_algebraMap_residueField_iff`: an
  extension of valued fields is immediate exactly when every nonzero element is approximated by
  an element of the base, with `Valuation.HasExtension.exists_map_sub_lt` the forward direction.
* `Valuation.ValuationIndependent.extendScalars_of_ramificationIdx_eq_one`: valuation independence
  over `K` implies valuation independence over an immediate extension `F` of `K`.
* `Valuation.ValuationIndependent.linearDisjoint`: an intermediate field `F` of `Ω / K` with the
  approximation property is linearly disjoint from every intermediate field `L` with a valuation
  basis.
* `Valuation.ValuationIndependent.exists_basis_adjoin`: for such `F` and algebraic `L`, a
  valuation basis of `L / K` is a valuation basis of the compositum `F(L) / F`.

## References

* I. Kaplansky, *Maximal fields with valuations*, Duke Math. J. 9 (1942), 303–321, for immediate
  extensions and the approximation of their elements by elements of the base.
* F.-V. Kuhlmann, *Elimination of ramification I: the generalized stability theorem*, Trans. Amer.
  Math. Soc. 362 (2010), §1 and the proof of Lemma 2.5.
-/

public section

open IsLocalRing

namespace Valuation

section Approximation

variable {K F Ω Γ : Type*} [CommRing K] [CommRing F] [Ring Ω] [Algebra K F] [Algebra F Ω]
  [Algebra K Ω] [IsScalarTower K F Ω] [LinearOrderedCommGroupWithZero Γ] {w : Valuation Ω Γ}
  {ι : Type*} {b : ι → Ω}

/-- **Valuation independence persists under approximation.** Let `K → F → Ω` be a tower of
algebras and `w` a valuation on `Ω`. If every `c ∈ F` of nonzero value is approximated by some
`a ∈ K` better than to its own size, `w (c - a) < w c`, then every family valuation independent
over `K` is valuation independent over `F`. For fields this approximation property says that
`F / K` is immediate
(`Valuation.HasExtension.ramificationIdx_eq_one_and_surjective_algebraMap_residueField_iff`). -/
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
      have hwa : w (algebraMap K Ω a) = w (algebraMap F Ω (c i)) := by
        have := w.map_sub_eq_of_lt_left ha
        rwa [sub_sub_cancel] at this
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

end Approximation

/-- **Approximation forces ramification index `1`.** If every `c ∈ F` of nonzero value is
approximated by some `a ∈ K` with `w (c - a) < w c`, then every nonzero value of `w` is the value
of an element of `K`, so `[Γ_F : Γ_K] = 1`. -/
theorem ramificationIdx_eq_one_of_forall_exists_map_sub_lt {K F Γ : Type*} [CommRing K] [Ring F]
    [Algebra K F] [LinearOrderedCommGroupWithZero Γ] {w : Valuation F Γ}
    (h : ∀ c : F, w c ≠ 0 → ∃ a : K, w (c - algebraMap K F a) < w c) :
    w.ramificationIdx K = 1 := by
  rw [ramificationIdx_eq_one_iff]
  refine le_antisymm (w.valueGroup_comap_le _) (Subgroup.closure_mono fun γ hγ ↦ ?_)
  simp only [SetLike.mem_coe, MonoidWithZeroHom.mem_valueMonoid_iff, Set.mem_preimage,
    Set.mem_range, coe_toMonoidWithZeroHom, comap_apply] at hγ ⊢
  obtain ⟨c, hc⟩ := hγ
  obtain ⟨a, ha⟩ := h c (hc ▸ γ.ne_zero)
  have := w.map_sub_eq_of_lt_left ha
  rw [sub_sub_cancel] at this
  exact ⟨a, this.trans hc⟩

section HasExtension

variable {K F Γ₀ Γ₁ : Type*} [Field K] [Field F] [Algebra K F]
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₁]
  (vK : Valuation K Γ₀) {vF : Valuation F Γ₁} [vK.HasExtension vF]

local notation "K₀" => vK.valuationSubring
local notation "F₀" => vF.valuationSubring

namespace HasExtension

/-- **Elements of an immediate extension are approximated by the base.** If `vF` extends `vK`
with ramification index `1` and surjective residue field map, then every nonzero `c ∈ F` has an
`a ∈ K` with `vF (c - a) < vF c`; additively, `v(c - a) > v(c)`. -/
theorem exists_map_sub_lt (hram : vF.ramificationIdx K = 1)
    (hres : Function.Surjective (algebraMap (ResidueField K₀) (ResidueField F₀))) {c : F}
    (hc : c ≠ 0) : ∃ a : K, vF (c - algebraMap K F a) < vF c := by
  -- The value of `c` is the value of some `a₁ ∈ K`.
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : K, vF (algebraMap K F a₁) = vF c := by
    have hmem : Units.mk0 (vF c) (vF.ne_zero_iff.2 hc) ∈
        (vF.comap (algebraMap K F)).valueGroup := by
      rw [(ramificationIdx_eq_one_iff vF).1 hram]
      exact MonoidWithZeroHom.mem_valueGroup _ ⟨c, rfl⟩
    obtain ⟨a₁, ha₁⟩ := MonoidWithZeroHom.mem_valueGroup_iff.1 hmem
    exact ⟨a₁, by simpa using ha₁⟩
  have hv0 : vF (algebraMap K F a₁) ≠ 0 := ha₁ ▸ vF.ne_zero_iff.2 hc
  -- The unit `c / a₁` has the residue of some `a₂ ∈ K₀`.
  set u := c * (algebraMap K F a₁)⁻¹ with hu
  have hu1 : vF u = 1 := by rw [hu, map_mul, map_inv₀, ha₁, mul_inv_cancel₀ (vF.ne_zero_iff.2 hc)]
  obtain ⟨r, hr⟩ := hres (residue F₀ ⟨u, (vF.mem_valuationSubring_iff u).2 hu1.le⟩)
  obtain ⟨a₂, rfl⟩ := residue_surjective r
  rw [algebraMap_residue_eq_residue_algebraMap, ← sub_eq_zero, ← _root_.map_sub,
    residue_eq_zero_iff, mem_maximalIdeal_iff] at hr
  have hlt : vF (u - algebraMap K F a₂) < 1 := by
    rw [map_sub_swap]
    simpa [coe_algebraMap_valuationSubring_eq] using hr
  -- Then `a = a₁ a₂` approximates `c`.
  refine ⟨a₁ * a₂, ?_⟩
  have hc' : c - algebraMap K F (a₁ * a₂) = algebraMap K F a₁ * (u - algebraMap K F a₂) := by
    rw [hu, map_mul, mul_sub, mul_left_comm, mul_inv_cancel₀ (vF.ne_zero_iff.1 hv0), mul_one]
  rw [hc', map_mul, ← ha₁]
  exact mul_lt_of_lt_one_right (pos_iff_ne_zero.2 hv0) hlt

/-- **Approximation forces a surjective residue field map.** If every nonzero `c ∈ F` is
approximated by some `a ∈ K` with `vF (c - a) < vF c`, then every residue of `F` is the residue
of an element of the valuation ring of `K`. -/
theorem surjective_algebraMap_residueField_of_forall_exists_map_sub_lt
    (h : ∀ c : F, c ≠ 0 → ∃ a : K, vF (c - algebraMap K F a) < vF c) :
    Function.Surjective (algebraMap (ResidueField K₀) (ResidueField F₀)) := by
  intro r
  obtain ⟨y, rfl⟩ := residue_surjective r
  rcases eq_or_ne (y : F) 0 with hy | hy
  · refine ⟨0, ?_⟩
    rw [map_zero, eq_comm, residue_eq_zero_iff, show y = 0 from Subtype.ext hy]
    exact zero_mem _
  -- An approximation `a` of `y` lies in `K₀` and has the residue of `y`.
  obtain ⟨a, ha⟩ := h y hy
  have hva : vF (algebraMap K F a) = vF y := by
    have := vF.map_sub_eq_of_lt_left ha
    rwa [sub_sub_cancel] at this
  have haK : a ∈ K₀ := by
    rw [mem_valuationSubring_iff, ← val_map_le_one_iff vK vF, hva]
    exact y.property
  refine ⟨residue K₀ ⟨a, haK⟩, ?_⟩
  rw [algebraMap_residue_eq_residue_algebraMap, eq_comm, ← sub_eq_zero, ← _root_.map_sub,
    residue_eq_zero_iff, mem_maximalIdeal_iff]
  simpa [coe_algebraMap_valuationSubring_eq] using ha.trans_le y.property

/-- **Immediate extensions are those approximated by the base.** An extension `vF` of `vK` has
ramification index `[Γ_F : Γ_K] = 1` and surjective residue field map `k_K → k_F` exactly when
every nonzero `c ∈ F` has an `a ∈ K` with `vF (c - a) < vF c`; additively, `v(c - a) > v(c)`. -/
theorem ramificationIdx_eq_one_and_surjective_algebraMap_residueField_iff :
    vF.ramificationIdx K = 1 ∧
        Function.Surjective (algebraMap (ResidueField K₀) (ResidueField F₀)) ↔
      ∀ c : F, c ≠ 0 → ∃ a : K, vF (c - algebraMap K F a) < vF c :=
  ⟨fun ⟨hram, hres⟩ _ hc ↦ exists_map_sub_lt vK hram hres hc, fun h ↦
    ⟨ramificationIdx_eq_one_of_forall_exists_map_sub_lt fun c hc ↦ h c (vF.ne_zero_iff.1 hc),
      surjective_algebraMap_residueField_of_forall_exists_map_sub_lt vK h⟩⟩

end HasExtension

/-- **Valuation independence persists under immediate extensions.** Let `vF` extend `vK` with
ramification index `1` and surjective residue field map, and let `w` on a `F`-algebra `Ω` extend
`vF`. Then every family in `Ω` valuation independent over `K` is valuation independent
over `F`. -/
theorem ValuationIndependent.extendScalars_of_ramificationIdx_eq_one {Ω Γ : Type*} [Ring Ω]
    [Algebra F Ω] [Algebra K Ω] [IsScalarTower K F Ω] [LinearOrderedCommGroupWithZero Γ]
    {w : Valuation Ω Γ} [vF.HasExtension w] {ι : Type*} {b : ι → Ω}
    (h : w.ValuationIndependent K b) (hram : vF.ramificationIdx K = 1)
    (hres : Function.Surjective (algebraMap (ResidueField K₀) (ResidueField F₀))) :
    w.ValuationIndependent F b := by
  refine h.extendScalars fun c hc ↦ ?_
  obtain ⟨a, ha⟩ := HasExtension.exists_map_sub_lt vK hram hres (c := c)
    (by rintro rfl; simp at hc)
  refine ⟨a, ?_⟩
  rw [IsScalarTower.algebraMap_apply K F Ω, ← _root_.map_sub, HasExtension.val_map_lt_iff vF w]
  exact ha

end HasExtension

section IntermediateField

variable {K Ω Γ : Type*} [Field K] [Field Ω] [Algebra K Ω] [LinearOrderedCommGroupWithZero Γ]
  {w : Valuation Ω Γ} {F L : IntermediateField K Ω} {ι : Type*}

/-- **A field with the approximation property is linearly disjoint from fields with a valuation
basis.** Let `F` and `L` be intermediate fields of `Ω / K` and `w` a valuation on `Ω`. If every
nonzero `c ∈ F` has an `a ∈ K` with `w (c - a) < w c`, as for `F / K` immediate, and `L` has a
`K`-basis `b` valuation independent for `w`, then `F` and `L` are linearly disjoint over `K`. -/
theorem ValuationIndependent.linearDisjoint (b : Module.Basis ι K L)
    (hb : w.ValuationIndependent K fun i ↦ (b i : Ω))
    (happrox : ∀ c : F, c ≠ 0 → ∃ a : K, w ((c : Ω) - algebraMap K Ω a) < w c) :
    F.LinearDisjoint L := by
  refine IntermediateField.LinearDisjoint.of_basis_right b ?_
  refine (hb.extendScalars (F := F) fun c hc ↦ happrox c ?_).linearIndependent fun i ↦ ?_
  · rintro rfl; simp at hc
  · simpa using b.ne_zero i

/-- **A valuation basis stays a valuation basis over an immediate extension.** Let `F` and `L` be
intermediate fields of `Ω / K`, with `L / K` algebraic, and `w` a valuation on `Ω`. If every
nonzero `c ∈ F` has an `a ∈ K` with `w (c - a) < w c`, as for `F / K` immediate, then a `K`-basis
`b` of `L` valuation independent for `w` is also an `F`-basis of the compositum `F(L)`, still
valuation independent for `w`. -/
theorem ValuationIndependent.exists_basis_adjoin [Algebra.IsAlgebraic K L]
    (b : Module.Basis ι K L) (hb : w.ValuationIndependent K fun i ↦ (b i : Ω))
    (happrox : ∀ c : F, c ≠ 0 → ∃ a : K, w ((c : Ω) - algebraMap K Ω a) < w c) :
    ∃ b' : Module.Basis ι F (IntermediateField.adjoin F (L : Set Ω)),
      (∀ i, (b' i : Ω) = b i) ∧ w.ValuationIndependent F fun i ↦ (b' i : Ω) := by
  have hF : w.ValuationIndependent F fun i ↦ (b i : Ω) :=
    hb.extendScalars fun c hc ↦ happrox c (by rintro rfl; simp at hc)
  -- The members of `b`, as elements of `F(L)`.
  let v : ι → IntermediateField.adjoin F (L : Set Ω) := fun i ↦
    ⟨b i, IntermediateField.subset_adjoin F _ (b i).property⟩
  have hcomp : ⇑(IntermediateField.adjoin F (L : Set Ω)).val.toLinearMap ∘ v =
      fun i ↦ (b i : Ω) := by
    ext i; simp [v]
  have hli : LinearIndependent F v :=
    LinearIndependent.of_comp _ (hcomp ▸ hF.linearIndependent fun i ↦ by simpa using b.ne_zero i)
  -- As `L / K` is algebraic, `F(L)` is the `F`-algebra generated by `L`, spanned by `b`.
  have hsp : Submodule.span F (Set.range fun i ↦ (b i : Ω)) =
      Subalgebra.toSubmodule (IntermediateField.adjoin F (L : Set Ω)).toSubalgebra := by
    rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun x hx ↦
      ((Algebra.IsAlgebraic.isAlgebraic (R := K) (⟨x, hx⟩ : L)).algebraMap).extendScalars
        (algebraMap K F).injective]
    exact (L.toSubalgebra.adjoin_eq_span_basis F b).symm
  have hsp' : ⊤ ≤ Submodule.span F (Set.range v) := by
    rintro ⟨x, hx⟩ -
    have hx' : x ∈ (Submodule.span F (Set.range v)).map
        (IntermediateField.adjoin F (L : Set Ω)).val.toLinearMap := by
      rw [Submodule.map_span, ← Set.range_comp, hcomp, hsp, Subalgebra.mem_toSubmodule,
        IntermediateField.mem_toSubalgebra]
      exact hx
    obtain ⟨y, hy, rfl⟩ := hx'
    exact hy
  exact ⟨Module.Basis.mk hli hsp', fun i ↦ by simp [v], by simpa [v] using hF⟩

end IntermediateField

end Valuation
