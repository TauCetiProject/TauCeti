/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.IntermediateField.LinearDisjoint
public import TauCeti.RingTheory.LaurentSeries.CoeffSubfield

/-!
# Laurent series over a subfield are linearly disjoint from the constants

Let `K` be a subfield of a field `L`. The Laurent series over `L` with coefficients in `K` form the
subfield `TauCeti.LaurentSeries.coeffSubfield K` of `L⸨X⸩`. This file proves that this subfield and
the constants `L` are linearly disjoint over `K`
(`TauCeti.LaurentSeries.linearDisjoint_coeffIntermediateField`), and draws the consequences for a
field `C` of Laurent series with coefficients in `K` that contains the constants of `K`, and its
compositum `L(C)` with the constants of `L`:

* series with coefficients in `K` that are linearly independent over `C` are linearly independent
  over `L(C)` (`TauCeti.LaurentSeries.linearIndependent_adjoin_of_mem_coeffSubfield`);
* a series with coefficients in `K` that is algebraic over `L(C)` is algebraic over `C`
  (`TauCeti.LaurentSeries.isAlgebraic_of_isAlgebraic_adjoin`).

So relations between `q`-expansions with rational coefficients, found with the help of complex
function theory, descend to relations with rational coefficients.

The proof of linear disjointness is coefficientwise: a relation `∑ Fᵢ bᵢ = 0` between a basis `bᵢ`
of `L` over `K` and series `Fᵢ` with coefficients in `K` gives, at every exponent, a relation over
`K` between the `bᵢ`.
-/

public section

open scoped LaurentSeries

namespace TauCeti.LaurentSeries

variable {L : Type*} [Field L] {K : Subfield L}

variable (K) in
/-- The Laurent series over `L` with coefficients in the subfield `K`, as an intermediate field of
`L⸨X⸩ / K`. Its underlying subfield is `TauCeti.LaurentSeries.coeffSubfield K`. -/
noncomputable def coeffIntermediateField : IntermediateField K L⸨X⸩ :=
  (coeffSubfield K).toIntermediateField fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K L, LaurentSeries.algebraMap_apply]
    exact C_mem_coeffSubfield.mpr c.property

/-- A Laurent series lies in `coeffIntermediateField K` exactly when it lies in
`coeffSubfield K`. -/
@[simp]
theorem mem_coeffIntermediateField {F : L⸨X⸩} :
    F ∈ coeffIntermediateField K ↔ F ∈ coeffSubfield K :=
  Iff.rfl

variable (K) in
/-- The underlying subfield of `coeffIntermediateField K` is `coeffSubfield K`. -/
@[simp]
theorem toSubfield_coeffIntermediateField :
    (coeffIntermediateField K).toSubfield = coeffSubfield K :=
  Subfield.ext fun _ ↦ mem_coeffIntermediateField

variable (K) in
/-- **Linear disjointness from the constants.** The Laurent series with coefficients in `K` and the
constants `L` are linearly disjoint over `K`. -/
theorem linearDisjoint_coeffIntermediateField : (coeffIntermediateField K).LinearDisjoint L := by
  let b := Module.Basis.ofVectorSpace K L
  refine .of_basis_right' b (linearIndependent_iff'.mpr fun s F hF i hi ↦ Subtype.ext ?_)
  ext n
  -- the coefficients at `n` of the relation `∑ Fᵢ bᵢ = 0` form a relation over `K` between the `bᵢ`
  have hn : ∑ j ∈ s, (⟨_, mem_coeffSubfield.mp
      (mem_coeffIntermediateField.mp (F j).property) n⟩ : K) • b j = 0 := by
    simpa [IntermediateField.smul_def, Subfield.smul_def, LaurentSeries.algebraMap_apply,
      HahnSeries.coeff_sum] using congrArg (fun G : L⸨X⸩ ↦ G.coeff n) hF
  exact congrArg Subtype.val (linearIndependent_iff'.mp b.linearIndependent s _ hn i hi)

variable (K) in
/-- **Linear disjointness from the constants**, in the form taken by the lemmas on linearly
disjoint extensions of constants. -/
theorem linearDisjoint_fieldRange_coeffIntermediateField :
    (IsScalarTower.toAlgHom K L L⸨X⸩).fieldRange.LinearDisjoint (coeffIntermediateField K) :=
  (linearDisjoint_coeffIntermediateField K).fieldRange_toAlgHom

section Compositum

variable {C : Type*} [Field C] [Algebra C L⸨X⸩]

/-- **Linear independence over a compositum with the constants.** Let `C` be a field of Laurent
series with coefficients in `K` that contains the constants of `K`. Laurent series with coefficients
in `K` that are linearly independent over `C` are linearly independent over the field `L(C)`. -/
theorem linearIndependent_adjoin_of_mem_coeffSubfield
    (hC : ∀ c : C, algebraMap C L⸨X⸩ c ∈ coeffSubfield K)
    (hK : ∀ k ∈ K, HahnSeries.C k ∈ Set.range (algebraMap C L⸨X⸩)) {ι : Type*} {v : ι → L⸨X⸩}
    (hv : ∀ i, v i ∈ coeffSubfield K) (hli : LinearIndependent C v) :
    LinearIndependent (IntermediateField.adjoin L (Set.range (algebraMap C L⸨X⸩))) v := by
  -- the image of `C`, as an intermediate field of the series with coefficients in `K`
  let C' : IntermediateField K (coeffIntermediateField K) :=
    ((algebraMap C L⸨X⸩).fieldRange.comap
      (algebraMap (coeffIntermediateField K) L⸨X⸩)).toIntermediateField fun k ↦ by
        rw [Subfield.mem_comap, ← IsScalarTower.algebraMap_apply,
          IsScalarTower.algebraMap_apply K L, LaurentSeries.algebraMap_apply]
        exact hK k k.property
  have hC' {y : coeffIntermediateField K} :
      y ∈ C' ↔ ∃ c, algebraMap C L⸨X⸩ c = algebraMap (coeffIntermediateField K) L⸨X⸩ y := by
    rw [← SetLike.mem_coe, Subfield.coe_toIntermediateField, SetLike.mem_coe, Subfield.mem_comap,
      RingHom.mem_fieldRange]
  let v' (i : ι) : coeffIntermediateField K := ⟨v i, mem_coeffIntermediateField.mpr (hv i)⟩
  have hv' : LinearIndependent C' v' := by
    choose c hc using fun x : C' ↦ hC'.mp x.property
    refine .of_comp (IsScalarTower.toAlgHom C' _ L⸨X⸩).toLinearMap
      (hli.map_of_injective_injectiveₛ c (.id _) (fun x y h ↦ ?_) Function.injective_id
        fun x F ↦ ?_)
    · exact Subtype.ext ((algebraMap (coeffIntermediateField K) L⸨X⸩).injective
        ((hc x).symm.trans ((congrArg _ h).trans (hc y))))
    · simp [Algebra.smul_def, hc,
        IsScalarTower.algebraMap_apply C' (coeffIntermediateField K) L⸨X⸩]
  have hrange : Set.range (algebraMap C' L⸨X⸩) = Set.range (algebraMap C L⸨X⸩) := by
    ext x
    have hC'x (y : C') : algebraMap C' L⸨X⸩ y = algebraMap (coeffIntermediateField K) L⸨X⸩ y := by
      rw [IsScalarTower.algebraMap_apply C' (coeffIntermediateField K) L⸨X⸩,
        IntermediateField.algebraMap_apply C' y]
    refine ⟨fun ⟨y, hy⟩ ↦ hy ▸ hC'x y ▸ hC'.mp y.property, fun ⟨c, hc⟩ ↦ ?_⟩
    let y : coeffIntermediateField K := ⟨x, mem_coeffIntermediateField.mpr (hc ▸ hC c)⟩
    have hy : algebraMap (coeffIntermediateField K) L⸨X⸩ y = x :=
      IntermediateField.algebraMap_apply _ y
    exact ⟨⟨y, hC'.mpr ⟨c, hc.trans hy.symm⟩⟩, (hC'x _).trans hy⟩
  have h := (linearDisjoint_fieldRange_coeffIntermediateField
    K).linearIndependent_adjoin_algebraMap_comp _ hv'
  rw [hrange] at h
  exact h

/-- **Algebraicity over a compositum with the constants.** Let `C` be a field of Laurent series with
coefficients in `K` that contains the constants of `K`. A Laurent series with coefficients in `K`
that is algebraic over the field `L(C)` is algebraic over `C`. -/
theorem isAlgebraic_of_isAlgebraic_adjoin
    (hC : ∀ c : C, algebraMap C L⸨X⸩ c ∈ coeffSubfield K)
    (hK : ∀ k ∈ K, HahnSeries.C k ∈ Set.range (algebraMap C L⸨X⸩)) {x : L⸨X⸩}
    (hx : x ∈ coeffSubfield K)
    (h : IsAlgebraic (IntermediateField.adjoin L (Set.range (algebraMap C L⸨X⸩))) x) :
    IsAlgebraic C x := by
  by_contra hx'
  obtain ⟨d, hd⟩ := h.exists_card_le_of_linearIndependent_pow
  have hbound := hd (fun i : Fin (d + 1) ↦ (i : ℕ))
    ((linearIndependent_adjoin_of_mem_coeffSubfield hC hK (fun n : ℕ ↦ pow_mem hx n)
      (Transcendental.linearIndependent_pow hx')).comp _ Fin.val_injective)
  simp at hbound

end Compositum

end TauCeti.LaurentSeries
