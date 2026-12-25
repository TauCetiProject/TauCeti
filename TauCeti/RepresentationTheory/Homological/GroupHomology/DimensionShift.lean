/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupHomology.LongExactSequence
public import TauCeti.RepresentationTheory.Induction.DimensionShift
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality
import TauCeti.RepresentationTheory.Homological.GroupHomology.Induced.Basic

/-!
# Dimension shifting in group homology

For a representation `A` of a group `G`, the downward dimension-shifting sequence

`0 ⟶ dimensionShiftDown A ⟶ Ind_⊥^G A ⟶ A ⟶ 0`

has a middle term whose homology over any subgroup `S` vanishes in every positive degree
(`groupHomology.isZero_res_indBot_succ`). Its connecting homomorphism is therefore an isomorphism
`Hₙ₊₂(S, A) ≅ Hₙ₊₁(S, dimensionShiftDown A)`, so a vanishing hypothesis on `S` can be moved
between degrees. This is the homological counterpart of
`TauCeti.groupCohomology.dimensionShiftUpResIso`.

The isomorphism has Mathlib's `groupHomology.δ` as its forward map, so its naturality is the
existing naturality of `δ` and no abstract choice of isomorphism enters.

The file also shifts dimension along an exact complex `⋯ ⟶ C₂ ⟶ C₁ ⟶ C₀` of representations, by
cutting it into the short exact sequences `0 ⟶ Z_{p+1} ⟶ C_{p+1} ⟶ Z_p ⟶ 0` of its cycles. When
the complexes `H_j(G, C)` for `j < q` are exact near the degree `q - j + 1`, the map
`H_q(G, C₁) ⟶ H_q(G, C₀)` is onto, and it is injective under the same hypothesis one degree
higher and the vanishing of `H_q(G, C₂) ⟶ H_q(G, C₁)`. These are the edge statements of the
spectral sequence `E¹_(p,q) = H_q(G, C_p)` of the exact complex `C`.

## Main definitions

* `TauCeti.groupHomology.dimensionShiftDownResIso`: the shift after restriction to a subgroup, as
  an isomorphism.

## Main statements

* `TauCeti.groupHomology.dimensionShiftDownResIso_hom`: the shift is Mathlib's connecting
  homomorphism `groupHomology.δ` of `Rep.dimensionShiftDownSES` restricted to `S`.
* `TauCeti.groupHomology.isZero_res_dimensionShiftDown_iff`: the shift moves a vanishing
  hypothesis between degrees.
* `TauCeti.groupHomology.epi_map_d_one_zero`, `TauCeti.groupHomology.mono_map_d_one_zero`: for an
  exact complex `C` of representations, conditions on the complexes `H_j(G, C)`, `j < q`, for
  `H_q(G, C₁) ⟶ H_q(G, C₀)` to be onto and to be injective.

## References

* K. S. Brown, *Cohomology of Groups*, III §7.
-/

public noncomputable section

universe u

open CategoryTheory Limits Rep

namespace TauCeti.groupHomology

open _root_.groupHomology

variable {k G : Type u} [CommRing k] [Group G] (A : Rep k G) (S : Subgroup G)

/-- Dimension shifting after restriction to a subgroup, as an isomorphism:
`Hₙ₊₂(S, A) ≅ Hₙ₊₁(S, dimensionShiftDown A)`. The forward map is Mathlib's `δ`, so naturality is
free; in degree `1` the connecting map is only a monomorphism, hence the indexing starts at
`n + 2`. -/
def dimensionShiftDownResIso (n : ℕ) :
    groupHomology (res S.subtype A) (n + 2) ≅
      groupHomology (res S.subtype (dimensionShiftDown A)) (n + 1) :=
  (map_chainsFunctor_shortExact (dimensionShiftDownSES_res_shortExact A S.subtype)).δIso
    (n + 2) (n + 1) rfl (isZero_res_indBot_succ S A.V (n + 1)) (isZero_res_indBot_succ S A.V n)

/-- The restricted dimension-shifting isomorphism is the connecting homomorphism. -/
@[simp]
theorem dimensionShiftDownResIso_hom (n : ℕ) :
    (dimensionShiftDownResIso A S n).hom =
      δ (dimensionShiftDownSES_res_shortExact A S.subtype) (n + 2) (n + 1) rfl := (rfl)

/-- After restriction to a subgroup, vanishing in degree `n + 1` of a downward shift is vanishing
in degree `n + 2` of the original module. -/
@[simp]
theorem isZero_res_dimensionShiftDown_iff (n : ℕ) :
    IsZero (groupHomology (res S.subtype (dimensionShiftDown A)) (n + 1)) ↔
      IsZero (groupHomology (res S.subtype A) (n + 2)) :=
  (dimensionShiftDownResIso A S n).isZero_iff.symm

/-! ### Shifting along an exact complex -/

section ExactComplex

variable {C : ChainComplex (Rep.{u} k G) ℕ}

/-- If `C` is exact in degree `p`, the map induced on `H_q` by the corestriction `C_{p+1} ⟶ Z_p` of
the differential is onto as soon as `Z_{p+1} ⟶ C_{p+1}` is injective on `H_{q-1}`, by the long
exact sequence of `0 ⟶ Z_{p+1} ⟶ C_{p+1} ⟶ Z_p ⟶ 0`. -/
private theorem epi_functor_map_toCycles_of_mono {p q : ℕ} (hp : C.ExactAt p)
    (h : ∀ j, j + 1 = q → Mono ((functor k G j).map (C.iCycles (p + 1)))) :
    Epi ((functor k G q).map (C.toCycles (p + 1) p)) := by
  have hS := C.shortExact_mk_iCycles_toCycles (p + 1) p (by simp) hp
  cases q with
  | zero =>
    have := hS.epi_g
    exact epi_map_0_of_epi (C.toCycles (p + 1) p)
  | succ q =>
    have := h q rfl
    have hδ : δ hS (q + 1) q rfl = 0 := by
      rw [← cancel_mono ((functor k G q).map (C.iCycles (p + 1))), zero_comp]
      exact (mapShortComplex₁ hS (i := q + 1) (j := q) rfl).zero
    exact (mapShortComplex₃_exact hS (i := q + 1) (j := q) rfl).epi_f hδ

/-- If `C` is exact in the degrees `p, …, p + q` and the complexes `H_j(G, C)` are exact in degree
`p + i + 1` for `i + j = q`, then `Z_p ⟶ C_p` is injective on `H_q`. -/
private theorem mono_functor_map_iCycles {q : ℕ} : ∀ {p : ℕ},
    (∀ j, p ≤ j → j ≤ p + q → C.ExactAt j) →
    (∀ i j, i + j = q → ((C.sc' (p + i + 2) (p + i + 1) (p + i)).map (functor k G j)).Exact) →
    Mono ((functor k G q).map (C.iCycles p)) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
  intro p hC hrow
  have hepi := epi_functor_map_toCycles_of_mono (q := q) (hC p le_rfl (by omega)) fun j hj ↦
    ih j (by omega) (fun i _ _ ↦ hC i (by omega) (by omega)) fun i l hl ↦ by
      simpa only [Nat.add_right_comm p 1 i, Nat.add_assoc] using hrow (i + 1) l (by omega)
  refine (ModuleCat.mono_iff_injective _).2 ((injective_iff_map_eq_zero _).2 fun x hx ↦ ?_)
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective _).1 hepi x
  have hd (i : ℕ) : (functor k G q).map (C.d i p) =
      (functor k G q).map (C.toCycles i p) ≫ (functor k G q).map (C.iCycles p) := by
    rw [← Functor.map_comp, C.toCycles_i]
  obtain ⟨z, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).1 (hrow 0 q (zero_add q)) y
    ((congr($(hd (p + 1)) y)).trans hx)
  have h0 : (functor k G q).map (C.d (p + 2) (p + 1)) ≫
      (functor k G q).map (C.toCycles (p + 1) p) = 0 := by
    rw [← Functor.map_comp, C.d_toCycles, Functor.map_zero]
  exact congr($h0 z)

/-- **Dimension shifting along an exact complex, surjectivity.** Let `C` be a complex of
representations of `G`, exact in the degrees `≤ q`. If for all `i + j = q - 1` the complex
`H_j(G, C)` of `k`-modules is exact in degree `i + 2`, then `H_q(G, C₁) ⟶ H_q(G, C₀)` is onto. -/
theorem epi_map_d_one_zero {q : ℕ} (hC : ∀ j ≤ q, C.ExactAt j)
    (hrow : ∀ i j, i + j + 1 = q →
      ((C.sc' (i + 3) (i + 2) (i + 1)).map (functor k G j)).Exact) :
    Epi ((functor k G q).map (C.d 1 0)) := by
  have := epi_functor_map_toCycles_of_mono (q := q) (hC 0 (by omega)) fun j hj ↦
    mono_functor_map_iCycles (p := 1) (fun i _ _ ↦ hC i (by omega)) fun i l hl ↦ by
      simpa only [Nat.add_comm 1 i] using hrow i l (by omega)
  rw [← C.toCycles_i, Functor.map_comp]
  infer_instance

/-- **Dimension shifting along an exact complex, injectivity.** Let `C` be a complex of
representations of `G`, exact in the degrees `≤ q + 1`. If for all `i + j = q - 1` the complex
`H_j(G, C)` of `k`-modules is exact in degree `i + 3`, and `C₂ ⟶ C₁` induces zero on `H_q`, then
`H_q(G, C₁) ⟶ H_q(G, C₀)` is injective. -/
theorem mono_map_d_one_zero {q : ℕ} (hC : ∀ j ≤ q + 1, C.ExactAt j)
    (hrow : ∀ i j, i + j + 1 = q →
      ((C.sc' (i + 4) (i + 3) (i + 2)).map (functor k G j)).Exact)
    (hd : (functor k G q).map (C.d 2 1) = 0) :
    Mono ((functor k G q).map (C.d 1 0)) := by
  have := epi_functor_map_toCycles_of_mono (q := q) (hC 1 (by omega)) fun j hj ↦
    mono_functor_map_iCycles (p := 2) (fun i _ _ ↦ hC i (by omega)) fun i l hl ↦ by
      simpa only [Nat.add_comm 2 i] using hrow i l (by omega)
  have hi : (functor k G q).map (C.iCycles 1) = 0 := by
    rw [← cancel_epi ((functor k G q).map (C.toCycles 2 1)), ← Functor.map_comp, C.toCycles_i, hd,
      comp_zero]
  have hS := C.shortExact_mk_iCycles_toCycles 1 0 (by simp) (hC 0 (by omega))
  have : Mono ((functor k G q).map (C.toCycles 1 0)) := (mapShortComplex₂_exact hS q).mono_g hi
  rw [← C.toCycles_i, Functor.map_comp]
  exact mono_comp _ _

end ExactComplex

end TauCeti.groupHomology
