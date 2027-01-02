/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupHomology.LongExactSequence
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.RepresentationTheory.Induction.DimensionShift
import TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality
import TauCeti.RepresentationTheory.Homological.GroupHomology.Induced.Basic
import TauCeti.RepresentationTheory.Homological.GroupHomology.LongExactSequence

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

If `C` is exact in the degrees `< p`, the connecting homomorphisms of the first `p` of these
sequences compose to a homomorphism `H_{j+p}(G, C₀) ⟶ H_j(G, H_p(C))`, the iterated connecting
homomorphism `TauCeti.groupHomology.iteratedδ`. It kills the image of `H_{j+p}(G, C₁)` if `p ≠ 0`,
it is natural in the group and the complex, and for `p ≤ 2` and `j = 0` it is computed by lifting
chains.

## Main definitions

* `TauCeti.groupHomology.dimensionShiftDownResIso`: the shift after restriction to a subgroup, as
  an isomorphism.
* `TauCeti.groupHomology.cyclesδ`, `TauCeti.groupHomology.iteratedδ`: for a complex `C` of
  representations which is exact in the degrees `< p`, the iterated connecting homomorphisms
  `H_{j+p}(G, Z₀) ⟶ H_j(G, Z_p)` and `H_{j+p}(G, C₀) ⟶ H_j(G, H_p(C))`.

## Main statements

* `TauCeti.groupHomology.dimensionShiftDownResIso_hom`: the shift is Mathlib's connecting
  homomorphism `groupHomology.δ` of `Rep.dimensionShiftDownSES` restricted to `S`.
* `TauCeti.groupHomology.isZero_res_dimensionShiftDown_iff`: the shift moves a vanishing
  hypothesis between degrees.
* `TauCeti.groupHomology.epi_map_d_one_zero`, `TauCeti.groupHomology.mono_map_d_one_zero`: for an
  exact complex `C` of representations, conditions on the complexes `H_j(G, C)`, `j < q`, for
  `H_q(G, C₁) ⟶ H_q(G, C₀)` to be onto and to be injective.
* `TauCeti.groupHomology.map_d_comp_iteratedδ`: the iterated connecting homomorphism vanishes on the
  image of `H_{j+p}(G, C₁)` for `p ≠ 0`.
* `TauCeti.groupHomology.iteratedδ_naturality`: it commutes with the change-of-group maps.
* `TauCeti.groupHomology.iteratedδ_H0π`, `TauCeti.groupHomology.iteratedδ_H1π`,
  `TauCeti.groupHomology.iteratedδ_H2π`: its values on the classes of cycles in degrees `0`, `1` and
  `2`, for `j = 0`.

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

/-! ### The iterated connecting homomorphism -/

/-- The iterated connecting homomorphism on cycles: if the complex `C` of representations is exact
in the degrees `< p`, the composite `H_{j+p}(G, Z₀) ⟶ H_{j+p-1}(G, Z₁) ⟶ ⋯ ⟶ H_j(G, Z_p)` of the
connecting homomorphisms of `0 ⟶ Z_{q+1} ⟶ C_{q+1} ⟶ Z_q ⟶ 0` for `q < p`. -/
def cyclesδ (C : ChainComplex (Rep.{u} k G) ℕ) : ∀ (p : ℕ) {i j : ℕ}, j + p = i →
    (∀ q < p, C.ExactAt q) → (groupHomology (C.cycles 0) i ⟶ groupHomology (C.cycles p) j)
  | 0, _, _, h, _ => eqToHom (by rw [← h, Nat.add_zero])
  | p + 1, i, j, h, hC =>
    cyclesδ C p (i := i) (j := j + 1) (by omega) (fun q hq ↦ hC q (by omega)) ≫
      δ (C.shortExact_mk_iCycles_toCycles (p + 1) p (by simp) (hC p (by omega))) (j + 1) j rfl

@[simp]
theorem cyclesδ_zero (j : ℕ) (hC : ∀ q < 0, C.ExactAt q) :
    cyclesδ C 0 (Nat.add_zero j) hC = 𝟙 _ := (rfl)

/-- The last step of the iterated connecting homomorphism on cycles. -/
theorem cyclesδ_succ {p i j : ℕ} (h : j + (p + 1) = i) (hC : ∀ q < p + 1, C.ExactAt q) :
    cyclesδ C (p + 1) h hC =
      cyclesδ C p (by omega : j + 1 + p = i) (fun q hq ↦ hC q (by omega)) ≫
        δ (C.shortExact_mk_iCycles_toCycles (p + 1) p (by simp) (hC p (by omega))) (j + 1) j rfl :=
  (rfl)

/-- **The iterated connecting homomorphism** `H_{j+p}(G, C₀) ⟶ H_j(G, H_p(C))` of a complex `C` of
representations of `G` which is exact in the degrees `< p`: the composite of the connecting
homomorphisms of `0 ⟶ Z_{q+1} ⟶ C_{q+1} ⟶ Z_q ⟶ 0` for `q < p`, where `Z₀ = C₀`, followed by the
map induced by `Z_p ⟶ H_p(C)`. No sign is inserted. -/
def iteratedδ (C : ChainComplex (Rep.{u} k G) ℕ) (p : ℕ) {i j : ℕ} (h : j + p = i)
    (hC : ∀ q < p, C.ExactAt q) : groupHomology (C.X 0) i ⟶ groupHomology (C.homology p) j :=
  (functor k G i).map (C.liftCycles (𝟙 (C.X 0)) 0 (by simp) (by simp)) ≫ cyclesδ C p h hC ≫
    (functor k G j).map (C.homologyπ p)

/-- The iterated connecting homomorphism in terms of the one on cycles. -/
theorem iteratedδ_eq {p i j : ℕ} (h : j + p = i) (hC : ∀ q < p, C.ExactAt q) :
    iteratedδ C p h hC =
      (functor k G i).map (C.liftCycles (𝟙 (C.X 0)) 0 (by simp) (by simp)) ≫ cyclesδ C p h hC ≫
        (functor k G j).map (C.homologyπ p) :=
  (rfl)

/-- For `p ≠ 0` the iterated connecting homomorphism on cycles vanishes on the image of the
homology of `C₁`. -/
@[reassoc]
theorem map_toCycles_comp_cyclesδ {p i j : ℕ} (h : j + (p + 1) = i)
    (hC : ∀ q < p + 1, C.ExactAt q) :
    (functor k G i).map (C.toCycles 1 0) ≫ cyclesδ C (p + 1) h hC = 0 := by
  induction p generalizing j with
  | zero =>
    subst h
    rw [cyclesδ_succ, cyclesδ_zero, Category.id_comp]
    exact (mapShortComplex₃ (C.shortExact_mk_iCycles_toCycles 1 0 (by simp) (hC 0 (by omega)))
      (i := j + 1) (j := j) rfl).zero
  | succ p ih => rw [cyclesδ_succ, reassoc_of% ih, zero_comp]

/-- **Vanishing of the iterated connecting homomorphism.** For `p ≠ 0` the iterated connecting
homomorphism `H_{j+p}(G, C₀) ⟶ H_j(G, H_p(C))` vanishes on the image of `H_{j+p}(G, C₁)`. -/
@[reassoc]
theorem map_d_comp_iteratedδ {p i j : ℕ} (h : j + (p + 1) = i) (hC : ∀ q < p + 1, C.ExactAt q) :
    (functor k G i).map (C.d 1 0) ≫ iteratedδ C (p + 1) h hC = 0 := by
  have hd : C.d 1 0 ≫ C.liftCycles (𝟙 (C.X 0)) 0 (by simp) (by simp) = C.toCycles 1 0 := by
    simp [← cancel_mono (C.iCycles 0)]
  rw [iteratedδ, ← Functor.map_comp_assoc, hd, map_toCycles_comp_cyclesδ_assoc, zero_comp]

section Naturality

variable {H : Type u} [Group H] (f : G →* H) {D : ChainComplex (Rep.{u} k H) ℕ}
  (Φ : C ⟶ ((resFunctor f).mapHomologicalComplex _).obj D)

/-- The iterated connecting homomorphism on cycles is natural with respect to a homomorphism
`f : G →* H` and a chain map `C ⟶ Res_f D`. -/
@[reassoc]
theorem cyclesδ_naturality {p i j : ℕ} (h : j + p = i) (hC : ∀ q < p, C.ExactAt q)
    (hD : ∀ q < p, D.ExactAt q) :
    cyclesδ C p h hC ≫ map f (HomologicalComplex.cyclesMap Φ p ≫
        ((D.sc p).mapCyclesIso (resFunctor f)).hom) j =
      map f (HomologicalComplex.cyclesMap Φ 0 ≫ ((D.sc 0).mapCyclesIso (resFunctor f)).hom) i ≫
        cyclesδ D p h hD := by
  induction p generalizing j with
  | zero =>
    subst h
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  | succ p ih =>
    rw [cyclesδ_succ, cyclesδ_succ, Category.assoc]
    have key := δ_naturality f
      (C.shortExact_mk_iCycles_toCycles (p + 1) p (by simp) (hC p (by omega)))
      (D.shortExact_mk_iCycles_toCycles (p + 1) p (by simp) (hD p (by omega)))
      { τ₁ := HomologicalComplex.cyclesMap Φ (p + 1) ≫
          ((D.sc (p + 1)).mapCyclesIso (resFunctor f)).hom
        τ₂ := Φ.f (p + 1)
        τ₃ := HomologicalComplex.cyclesMap Φ p ≫ ((D.sc p).mapCyclesIso (resFunctor f)).hom
        comm₁₂ := by
          have h := (resFunctor f).mapCyclesIso_hom_comp_map_iCycles (.down ℕ) (p + 1) D
          simp only [ShortComplex.map_X₁, ShortComplex.map_X₂, ShortComplex.map_f, Category.assoc]
          rw [h, HomologicalComplex.cyclesMap_i]
        comm₂₃ := by
          have h := (resFunctor f).mapCyclesIso_hom_comp_map_iCycles (.down ℕ) p D
          have hd : (resFunctor f).map (D.toCycles (p + 1) p) ≫ (resFunctor f).map (D.iCycles p) =
              (resFunctor f).map (D.d (p + 1) p) := by rw [← Functor.map_comp, D.toCycles_i]
          have := (resFunctor f).map_mono (D.iCycles p)
          rw [← cancel_mono ((resFunctor f).map (D.iCycles p))]
          simp only [ShortComplex.map_X₂, ShortComplex.map_X₃, ShortComplex.map_g, Category.assoc]
          rw [h, HomologicalComplex.cyclesMap_i, C.toCycles_i_assoc]
          exact (congrArg (Φ.f (p + 1) ≫ ·) hd).trans (Φ.comm _ _) } (j + 1) j rfl
    rw [key, ← Category.assoc, ih, Category.assoc]

/-- **The iterated connecting homomorphism is natural** with respect to a homomorphism `f : G →* H`
and a chain map `C ⟶ Res_f D`. -/
@[reassoc]
theorem iteratedδ_naturality {p i j : ℕ} (h : j + p = i) (hC : ∀ q < p, C.ExactAt q)
    (hD : ∀ q < p, D.ExactAt q) :
    iteratedδ C p h hC ≫ map f (HomologicalComplex.homologyMap Φ p ≫
        ((resFunctor.{u} (k := k) f).mapHomologicalComplexCompHomologyFunctorIso
          (.down ℕ) p).hom.app D) j =
      map f (Φ.f 0) i ≫ iteratedδ D p h hD := by
  -- `Φ` commutes with the identifications `C₀ = Z₀`
  have h0 : C.liftCycles (𝟙 (C.X 0)) 0 (by simp) (by simp) ≫ HomologicalComplex.cyclesMap Φ 0 ≫
      ((D.sc 0).mapCyclesIso (resFunctor f)).hom =
        Φ.f 0 ≫ (resFunctor f).map (D.liftCycles (𝟙 (D.X 0)) 0 (by simp) (by simp)) := by
    have h := (resFunctor f).mapCyclesIso_hom_comp_map_iCycles (.down ℕ) 0 D
    have hl : (resFunctor f).map (D.liftCycles (𝟙 (D.X 0)) 0 (by simp) (by simp)) ≫
        (resFunctor f).map (D.iCycles 0) = 𝟙 _ := by
      rw [← Functor.map_comp, D.liftCycles_i, CategoryTheory.Functor.map_id]
    have := (resFunctor f).map_mono (D.iCycles 0)
    rw [← cancel_mono ((resFunctor f).map (D.iCycles 0))]
    simp only [Category.assoc]
    rw [h, hl, HomologicalComplex.cyclesMap_i, HomologicalComplex.liftCycles_i_assoc,
      Category.id_comp]
    exact (Category.comp_id _).symm
  -- and with the projections `Z_p ⟶ H_p`
  have hp : C.homologyπ p ≫ HomologicalComplex.homologyMap Φ p ≫
      ((resFunctor.{u} (k := k) f).mapHomologicalComplexCompHomologyFunctorIso
        (.down ℕ) p).hom.app D =
        (HomologicalComplex.cyclesMap Φ p ≫ ((D.sc p).mapCyclesIso (resFunctor f)).hom) ≫
          (resFunctor f).map (D.homologyπ p) := by
    rw [HomologicalComplex.homologyπ_naturality_assoc, Category.assoc,
      Functor.homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app]
  rw [iteratedδ, iteratedδ, Category.assoc, Category.assoc, functor_map_comp_map, hp,
    ← map_comp_functor_map, cyclesδ_naturality_assoc f Φ h hC hD, ← Category.assoc,
    functor_map_comp_map, h0, ← map_comp_functor_map, Category.assoc]

end Naturality

section LowDegree

open Finsupp

/-- If `i ∘ e = 𝟙`, applying `i` to the coefficients of the image of a `1`-cycle `z` under `e` gives
back `z`. -/
private theorem mapRange_mapCycles₁_of_comp_eq_id {A B : Rep.{u} k G} {e : A ⟶ B} {i : B ⟶ A}
    (h : e ≫ i = 𝟙 A) (z : cycles₁ A) :
    mapRange.linearMap i.hom.toLinearMap (mapCycles₁ (MonoidHom.id G) e z).val = z.val := by
  rw [coe_mapCycles₁]
  ext g
  simpa using congr(($h).hom (z.val g))

/-- If `i ∘ e = 𝟙`, applying `i` to the coefficients of the image of a `2`-cycle `z` under `e` gives
back `z`. -/
private theorem mapRange_mapCycles₂_of_comp_eq_id {A B : Rep.{u} k G} {e : A ⟶ B} {i : B ⟶ A}
    (h : e ≫ i = 𝟙 A) (z : cycles₂ A) :
    mapRange.linearMap i.hom.toLinearMap (mapCycles₂ (MonoidHom.id G) e z).val = z.val := by
  rw [coe_mapCycles₂]
  ext g
  simpa using congr(($h).hom (z.val g))

/-- A chain `w` with values in the cycles is the image of a chain `y` under the differential as soon
as this holds after the inclusion of the cycles. -/
private theorem mapRange_toCycles_eq {α : Type*} {p : ℕ} (y : α →₀ C.X (p + 1))
    (w : α →₀ C.cycles p) (h : mapRange.linearMap (C.iCycles p).hom.toLinearMap w =
      mapRange.linearMap (C.d (p + 1) p).hom.toLinearMap y) :
    mapRange.linearMap (C.toCycles (p + 1) p).hom.toLinearMap y = w := by
  ext a
  exact (Rep.mono_iff_injective (C.iCycles p)).1 inferInstance
    ((congr(($(C.toCycles_i (p + 1) p)).hom (y a))).trans congr($h a).symm)

/-- For `p = 0` the iterated connecting homomorphism `H₀(G, C₀) ⟶ H₀(G, H₀(C))` is induced by the
projection of `C₀`, all of whose elements are cycles, onto `H₀(C)`. -/
theorem iteratedδ_H0π (hC : ∀ q < 0, C.ExactAt q) (z : C.X 0) (x : C.cycles 0)
    (hx : (C.iCycles 0).hom x = z) :
    iteratedδ C 0 (Nat.zero_add 0) hC (H0π _ z) = H0π _ ((C.homologyπ 0).hom x) := by
  have h : (C.liftCycles (𝟙 (C.X 0)) 0 (by simp) (by simp)).hom z = x :=
    (Rep.mono_iff_injective (C.iCycles 0)).1 inferInstance
      (congr(($(C.liftCycles_i (𝟙 (C.X 0)) 0 (by simp) (by simp))).hom z).trans hx.symm)
  simp only [iteratedδ, cyclesδ_zero, ModuleCat.hom_comp, LinearMap.comp_apply, functor_map]
  rw [H0π_comp_map_apply]
  -- the identity of `H₀(G, Z₀)` in the middle disappears by unfolding its application
  exact (congrArg (fun y ↦ map (MonoidHom.id G) (C.homologyπ 0) 0 (H0π _ y)) h).trans
    (H0π_comp_map_apply ..)

/-- **The iterated connecting homomorphism `H₁(G, C₀) ⟶ H₀(G, H₁(C))`.** Let `z` be a `1`-cycle with
values in `C₀`, `y` a `1`-chain with values in `C₁` lifting it, and `x ∈ Z₁` equal to the boundary
of `y` in `C₁`. Then the class of `z` is sent to that of `x`. -/
theorem iteratedδ_H1π (hC : ∀ q < 1, C.ExactAt q) (z : cycles₁ (C.X 0)) (y : G →₀ C.X 1)
    (hy : mapRange.linearMap (C.d 1 0).hom.toLinearMap y = z.val) (x : C.cycles 1)
    (hx : (C.iCycles 1).hom x = d₁₀ (C.X 1) y) :
    iteratedδ C 1 (Nat.zero_add 1) hC (H1π _ z) = H0π _ ((C.homologyπ 1).hom x) := by
  have hS := C.shortExact_mk_iCycles_toCycles 1 0 (by simp) (hC 0 (by omega))
  let e : C.X 0 ⟶ C.cycles 0 := C.liftCycles (𝟙 (C.X 0)) 0 (by simp) (by simp)
  have h1 := δ₀_apply hS (mapCycles₁ (MonoidHom.id G) e z) y (mapRange_toCycles_eq _ _ (by
    rw [hy]
    exact mapRange_mapCycles₁_of_comp_eq_id (C.liftCycles_i _ _ _ _) z)) x hx
  simp only [iteratedδ, cyclesδ_succ, cyclesδ_zero, Category.id_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, functor_map]
  rw [H1π_comp_map_apply]
  -- the terms of the short exact sequence are `Z₁`, `C₁` and `Z₀` after unfolding its projections
  erw [h1]
  rw [H0π_comp_map_apply]

/-- **The iterated connecting homomorphism `H₂(G, C₀) ⟶ H₀(G, H₂(C))`.** Let `z` be a `2`-cycle with
values in `C₀`, `y₁` a `2`-chain with values in `C₁` lifting it, `y₂` a `1`-chain with values in
`C₂` lifting the boundary of `y₁`, and `x ∈ Z₂` equal to the boundary of `y₂` in `C₂`. Then the
class of `z` is sent to that of `x`. -/
theorem iteratedδ_H2π (hC : ∀ q < 2, C.ExactAt q) (z : cycles₂ (C.X 0)) (y₁ : G × G →₀ C.X 1)
    (hy₁ : mapRange.linearMap (C.d 1 0).hom.toLinearMap y₁ = z.val) (y₂ : G →₀ C.X 2)
    (hy₂ : mapRange.linearMap (C.d 2 1).hom.toLinearMap y₂ = d₂₁ (C.X 1) y₁) (x : C.cycles 2)
    (hx : (C.iCycles 2).hom x = d₁₀ (C.X 2) y₂) :
    iteratedδ C 2 (Nat.zero_add 2) hC (H2π _ z) = H0π _ ((C.homologyπ 2).hom x) := by
  have hS := C.shortExact_mk_iCycles_toCycles 1 0 (by simp) (hC 0 (by omega))
  have hS' := C.shortExact_mk_iCycles_toCycles 2 1 (by simp) (hC 1 (by omega))
  let e : C.X 0 ⟶ C.cycles 0 := C.liftCycles (𝟙 (C.X 0)) 0 (by simp) (by simp)
  -- the boundary of `y₁`, as a chain with values in `Z₁`
  let x₁ : G →₀ C.cycles 1 := mapRange.linearMap (C.toCycles 2 1).hom.toLinearMap y₂
  have hx₁ : mapRange.linearMap (C.iCycles 1).hom.toLinearMap x₁ = d₂₁ (C.X 1) y₁ := by
    rw [← hy₂]
    ext g
    exact congr(($(C.toCycles_i 2 1)).hom (y₂ g))
  have h1 := δ₁_apply hS (mapCycles₂ (MonoidHom.id G) e z) y₁ (mapRange_toCycles_eq _ _ (by
    rw [hy₁]
    exact mapRange_mapCycles₂_of_comp_eq_id (C.liftCycles_i _ _ _ _) z)) x₁ hx₁
  have h2 := δ₀_apply hS' ⟨x₁, mem_cycles₁_of_comp_eq_d₂₁ hS hx₁⟩ y₂ rfl x hx
  simp only [iteratedδ, cyclesδ_succ, cyclesδ_zero, Category.id_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, functor_map]
  rw [H2π_comp_map_apply]
  -- the terms of the two short exact sequences are unfolded as in `iteratedδ_H1π`
  erw [h1, h2]
  rw [H0π_comp_map_apply]

end LowDegree

end ExactComplex

end TauCeti.groupHomology
