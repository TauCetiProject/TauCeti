/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.GradedPair.Window
public import TauCeti.RepresentationTheory.Quiver.GradedPair.Reconstruction
public import TauCeti.RepresentationTheory.Quiver.TypeA.Classification
public import TauCeti.RepresentationTheory.Quiver.Representation.KrullSchmidt

/-!
# The interval type of a raising or lowering pair

Every raising or lowering pair `P` on a finite graded coordinate space is graded-isomorphic to
the standard pair of a unique multisegment, its interval type `P.pairType`. Two pairs in the same
direction are therefore graded-isomorphic exactly when their interval types agree, and the type is
read off from the path ranks of `P` by the alternating-sum formula of
`TauCeti.Multisegment.count_eq_containCount_sub`. In particular a pair is determined up to
isomorphism by its grade dimensions together with its image, which is the reconstruction
statement of Atobe–Kondo–Yasuda.

Existence is the classification of finite-dimensional representations of a linearly oriented
type-`A` quiver, transported along the finite-window equivalence
`TauCeti.WindowPair.representationEquivalence`. Restricted to a supporting window, a pair is a
representation of a finite path. By the Krull–Schmidt theorem
`TauCeti.QuiverRep.exists_indecomposable_iso_biproduct` and the classification
`TauCeti.LineQuiver.exists_iso_intervalRep` it is a biproduct of interval representations, and
the standard pair of the multisegment of their degree intervals restricts to the same biproduct
(`TauCeti.Multisegment.nonempty_representation_iso_biproduct`).

## Main definitions

* `TauCeti.LineQuiver.windowInterval`: the integer interval of degrees between two vertices of a
  window.
* `TauCeti.GradedPair.pairType`: the interval type of a raising or lowering pair.

## Main results

* `TauCeti.Multisegment.nonempty_representation_iso_biproduct`: restricted to a supporting
  window, the standard pair of a multisegment is the biproduct of the interval representations
  of its occurrences.
* `TauCeti.GradedPair.exists_isomorphic_standardPair`: every pair is isomorphic to a standard
  pair.
* `TauCeti.GradedPair.isomorphic_iff_pairType_eq`: two pairs in the same direction are
  isomorphic if and only if their interval types are equal.
* `TauCeti.GradedPair.degreeDimension_pairType`: the intervals of the type containing `a` are as
  many as the dimension of the degree-`a` grade.
* `TauCeti.GradedPair.isomorphic_iff_pathRank_eq`: two pairs in the same direction are
  isomorphic if and only if they have the same path ranks.
* `TauCeti.GradedPair.count_pairType_up`, `TauCeti.GradedPair.count_pairType_down`: the
  multiplicities of the type as alternating sums of path ranks.
* `TauCeti.GradedPair.isomorphic_of_range_linearEquiv`: two pairs with grades of equal dimensions
  and graded-isomorphic actual ranges are isomorphic.

## References

* H. Atobe, S. Kondo, S. Yasuda, *Local newforms for the general linear groups over a
  non-archimedean local field*, Forum of Mathematics, Pi 10 (2022), e24, §3.1 and Lemma 3.1.
* A. Zelevinsky, *Multisegment duality, canonical bases and total positivity*, Doc. Math. Extra
  Vol. ICM 1998, III, 409–417, §3, formula (2).
* P. Gabriel, *Unzerlegbare Darstellungen I*, Manuscripta Math. **6** (1972), 71--103.
-/

public section

open CategoryTheory CategoryTheory.Limits Module

namespace TauCeti

namespace LineQuiver

open DoubledQuiver

variable {n : ℕ}

/-! ### Degree intervals of window vertices -/

/-- The integer interval of degrees between the degrees of two vertices of a window. -/
def windowInterval (a : ℤ) (d : StepDirection) (v w : LineQuiver n) : IntInterval :=
  ⟨(min (v.windowDegree a d) (w.windowDegree a d), max (v.windowDegree a d) (w.windowDegree a d)),
    min_le_max⟩

/-- Membership in the degree interval of two window vertices compares with the smaller and the
larger of their degrees. -/
theorem mem_windowInterval_iff (a : ℤ) (d : StepDirection) (v w : LineQuiver n) (b : ℤ) :
    b ∈ windowInterval a d v w ↔
      min (v.windowDegree a d) (w.windowDegree a d) ≤ b ∧
        b ≤ max (v.windowDegree a d) (w.windowDegree a d) :=
  NonemptyInterval.mem_def

/-- For vertices `v ≤ w` of a window, the degree of a vertex lies in their degree interval
exactly when the vertex lies between them, in either direction of the window. -/
theorem windowDegree_mem_windowInterval_iff (a : ℤ) (d : StepDirection) {v w : LineQuiver n}
    (hvw : v ≤ w) (u : LineQuiver n) :
    u.windowDegree a d ∈ windowInterval a d v w ↔ v ≤ u ∧ u ≤ w := by
  rw [mem_windowInterval_iff, le_iff, le_iff]
  rw [le_iff] at hvw
  simp only [windowDegree_def, Fin.le_def] at hvw ⊢
  cases d <;> simp only [StepDirection.step_up, StepDirection.step_down] <;> omega

/-- Every degree in the degree interval of two window vertices is the degree of a vertex of the
window. -/
theorem exists_windowDegree_eq_of_mem_windowInterval {a : ℤ} {d : StepDirection}
    {v w : LineQuiver n} {b : ℤ} (hb : b ∈ windowInterval a d v w) :
    ∃ u : LineQuiver n, u.windowDegree a d = b := by
  obtain ⟨u, hu⟩ := (mem_range_windowDegree_iff (n := n) a d b).2 (by
    rw [mem_windowInterval_iff] at hb
    have hv := ((OrientedQuiver.vertexEquiv _ _).symm v : Fin n).isLt
    have hw := ((OrientedQuiver.vertexEquiv _ _).symm w : Fin n).isLt
    simp only [windowDegree_def] at hb
    rw [Set.mem_Ico]
    cases d <;> simp only [StepDirection.step_up, StepDirection.step_down] at hb ⊢ <;> omega)
  exact ⟨u, hu⟩

end LineQuiver

namespace Multisegment

open LineQuiver

variable {m : Multisegment}

/-! ### Coordinates of the standard space -/

variable (m) in
/-- The coefficient of the standard vector of `(i, b)` in the standard basis, or zero for an
invalid label. -/
private noncomputable def standardCoord (i : Fin m.card) (b : ℤ) :
    (standardSpace m).Carrier →ₗ[ℂ] ℂ :=
  if h : b ∈ occurrenceInterval m i then (standardBasis m).coord (StandardIndex.mk i b h) else 0

private theorem standardCoord_of_notMem {i : Fin m.card} {b : ℤ}
    (h : b ∉ occurrenceInterval m i) : standardCoord m i b = 0 := by
  simp [standardCoord, h]

private theorem standardCoord_standardVector (i j : Fin m.card) (b c : ℤ) :
    standardCoord m i b (standardVector m j c) =
      if j = i ∧ c = b ∧ b ∈ occurrenceInterval m i then 1 else 0 := by
  by_cases hb : b ∈ occurrenceInterval m i
  · simp only [standardCoord, hb, dite_true, Basis.coord_apply, standardBasis_repr_apply,
      standardVector_standardIndexEquiv, StandardIndex.fst_mk, StandardIndex.coe_snd_mk, and_true]
  · simp [standardCoord_of_notMem hb, hb]

private theorem standardCoord_comp_operator (d : StepDirection) (i : Fin m.card) (b : ℤ) :
    standardCoord m i (b + d.step) ∘ₗ (standardPair m d).operator =
      if b + d.step ∈ occurrenceInterval m i then standardCoord m i b else 0 := by
  apply (standardBasis m).ext
  intro z
  rw [LinearMap.comp_apply, standardPair_operator_standardBasis, standardCoord_standardVector,
    standardBasis_eq_standardVector]
  have hz := z.mem_occurrenceInterval
  split_ifs with h₁ h₂ h₂
  · obtain ⟨rfl, h₃, -⟩ := h₁
    have h₄ : (z.2 : ℤ) = b := by omega
    rw [standardCoord_standardVector, ite_eq_left_iff.2 fun h ↦ (h ⟨rfl, h₄, h₄ ▸ hz⟩).elim]
  · exact (h₂ h₁.2.2).elim
  · rw [standardCoord_standardVector, ite_eq_right_iff.2 fun h ↦ (h₁ ⟨h.1, by omega, h₂⟩).elim]
  · rfl

private theorem sum_standardCoord_smul_standardVector {b : ℤ} {x : (standardSpace m).Carrier}
    (hx : x ∈ (standardSpace m).grade b) :
    ∑ i, standardCoord m i b x • standardVector m i b = x := by
  ext k
  obtain ⟨z, rfl⟩ := (standardIndexEquiv m).surjective k
  rw [mem_grade_standardSpace_iff] at hx
  simp only [Finset.sum_apply, Pi.smul_apply, standardVector_standardIndexEquiv, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  by_cases hb : (z.2 : ℤ) = b
  · subst hb
    simp only [and_true, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [standardCoord, z.mem_occurrenceInterval]
  · rw [← standardBasis_repr_apply m x z, hx z hb]
    exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.2 fun h ↦ (hb h.2.symm).elim

/-! ### The standard pair in a window -/

variable {a : ℤ} {n : ℕ} {d : StepDirection}

variable (d) in
/-- The standard pair of `m` regarded as a pair in a window supporting its standard space. -/
private noncomputable abbrev standardWindowPair (hm : (standardSpace m).SupportedIn a n d) :
    WindowPair a n d :=
  ⟨standardSpace m, standardPair m d, hm⟩

variable (hm : (standardSpace m).SupportedIn a n d) {lo hi : Fin m.card → LineQuiver n}

/-- The component at a vertex of the inclusion of the `i`-th interval summand. -/
private noncomputable def intervalInclusionApp (i : Fin m.card) (v : LineQuiver n) :
    (intervalRep ℂ (lo i) (hi i)).obj v ⟶ (standardWindowPair d hm).representation.obj v :=
  ModuleCat.ofHom <| LinearMap.codRestrict _
    ((intervalRepCoord ℂ (lo i) (hi i) v).smulRight (standardVector m i (v.windowDegree a d)))
    fun _ ↦ Submodule.smul_mem _ _ (standardVector_mem_grade i _)

private theorem coe_intervalInclusionApp_apply (i : Fin m.card) (v : LineQuiver n)
    (x : (intervalRep ℂ (lo i) (hi i)).obj v) :
    Subtype.val (α := (standardSpace m).Carrier)
        (p := (· ∈ (standardWindowPair d hm).vertexGrade v)) ((intervalInclusionApp hm i v).hom x) =
      intervalRepCoord ℂ (lo i) (hi i) v x • standardVector m i (v.windowDegree a d) :=
  rfl

/-- The component at a vertex of the projection onto the `i`-th interval summand. -/
private noncomputable def intervalProjectionApp (i : Fin m.card) (v : LineQuiver n) :
    (standardWindowPair d hm).representation.obj v ⟶ (intervalRep ℂ (lo i) (hi i)).obj v :=
  ModuleCat.ofHom <| (standardCoord m i (v.windowDegree a d) ∘ₗ
    ((standardSpace m).grade (v.windowDegree a d)).subtype).smulRight
      (intervalRepGenerator ℂ (lo i) (hi i) v)

variable (hI : ∀ i (v : LineQuiver n),
  v.windowDegree a d ∈ occurrenceInterval m i ↔ lo i ≤ v ∧ v ≤ hi i)
include hI

/-- The scalar form of the naturality of the inclusion of the `i`-th interval summand. -/
private theorem intervalRepCoord_map_smul_standardVector (i : Fin m.card) {v w : LineQuiver n}
    (e : v ⟶ w) (x : (intervalRep ℂ (lo i) (hi i)).obj v) :
    intervalRepCoord ℂ (lo i) (hi i) w ((intervalRep ℂ (lo i) (hi i)).map e.toPath x) •
        standardVector m i (w.windowDegree a d) =
      (standardPair m d).operator
        (intervalRepCoord ℂ (lo i) (hi i) v x • standardVector m i (v.windowDegree a d)) := by
  rw [intervalRepCoord_map, map_smul]
  by_cases hv : v.windowDegree a d ∈ occurrenceInterval m i
  · rw [standardPair_operator_standardVector d hv, ← windowDegree_target a d e]
    split_ifs with hw
    · rfl
    · rw [standardVector_of_notMem fun h ↦ hw ((hI i w).1 h).2, smul_zero, smul_zero]
  · rw [intervalRepCoord_eq_zero ℂ (lo i) (hi i) (mt (hI i v).2 hv)]
    simp

private theorem intervalInclusionApp_naturality (i : Fin m.card) {v w : LineQuiver n}
    (e : v ⟶ w) :
    (intervalRep ℂ (lo i) (hi i)).map e.toPath ≫ intervalInclusionApp hm i w =
      intervalInclusionApp hm i v ≫ (standardWindowPair d hm).representation.map e.toPath := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  refine (intervalRepCoord_map_smul_standardVector hI i e x).trans ?_
  rw [← coe_intervalInclusionApp_apply hm]
  exact (WindowPair.coe_arrowMap_apply (standardWindowPair d hm) e _).symm

omit hI in
private theorem intervalProjectionApp_apply (i : Fin m.card) (v : LineQuiver n)
    (x : (standardWindowPair d hm).representation.obj v) :
    (intervalProjectionApp hm i v).hom x =
      standardCoord m i (v.windowDegree a d)
          (Subtype.val (α := (standardSpace m).Carrier)
            (p := (· ∈ (standardWindowPair d hm).vertexGrade v)) x) •
        intervalRepGenerator ℂ (lo i) (hi i) v :=
  rfl

/-- The scalar form of the naturality of the projection onto the `i`-th interval summand. -/
private theorem standardCoord_operator_smul_intervalRepGenerator (i : Fin m.card)
    {v w : LineQuiver n} (e : v ⟶ w) (y : (standardSpace m).Carrier) :
    standardCoord m i (w.windowDegree a d) ((standardPair m d).operator y) •
        intervalRepGenerator ℂ (lo i) (hi i) w =
      (intervalRep ℂ (lo i) (hi i)).map e.toPath
        (standardCoord m i (v.windowDegree a d) y • intervalRepGenerator ℂ (lo i) (hi i) v) := by
  rw [map_smul, intervalRep_map_intervalRepGenerator]
  by_cases hw : lo i ≤ w ∧ w ≤ hi i
  · have h := LinearMap.congr_fun (standardCoord_comp_operator d i (v.windowDegree a d)) y
    rw [LinearMap.comp_apply, ← windowDegree_target a d e, ite_eq_left ((hI i w).2 hw)] at h
    by_cases hv : lo i ≤ v
    · rw [h, ite_eq_left ⟨hv, hw.2⟩]
    · rw [h, standardCoord_of_notMem fun h' ↦ hv ((hI i v).1 h').1]
      simp
  · rw [intervalRepGenerator_eq_zero ℂ (lo i) (hi i) hw]
    simp

private theorem intervalProjectionApp_naturality (i : Fin m.card) {v w : LineQuiver n}
    (e : v ⟶ w) :
    (standardWindowPair d hm).representation.map e.toPath ≫ intervalProjectionApp hm i w =
      intervalProjectionApp hm i v ≫ (intervalRep ℂ (lo i) (hi i)).map e.toPath := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have h := standardCoord_operator_smul_intervalRepGenerator hI i e
    (Subtype.val (α := (standardSpace m).Carrier)
      (p := (· ∈ (standardWindowPair d hm).vertexGrade v)) x)
  rw [← WindowPair.coe_arrowMap_apply (standardWindowPair d hm) e x,
    ← intervalProjectionApp_apply] at h
  exact h

/-- The inclusion of the `i`-th interval summand into the restricted standard pair. -/
private noncomputable def intervalInclusion (i : Fin m.card) :
    intervalRep ℂ (lo i) (hi i) ⟶ (standardWindowPair d hm).representation :=
  Paths.liftNatTrans (intervalInclusionApp hm i) (intervalInclusionApp_naturality hm hI i)

/-- The projection of the restricted standard pair onto its `i`-th interval summand. -/
private noncomputable def intervalProjection (i : Fin m.card) :
    (standardWindowPair d hm).representation ⟶ intervalRep ℂ (lo i) (hi i) :=
  Paths.liftNatTrans (intervalProjectionApp hm i) (intervalProjectionApp_naturality hm hI i)

private theorem intervalProjection_intervalInclusion_self (i : Fin m.card) (v : LineQuiver n)
    (x : (intervalRep ℂ (lo i) (hi i)).obj v) :
    standardCoord m i (v.windowDegree a d)
        (intervalRepCoord ℂ (lo i) (hi i) v x • standardVector m i (v.windowDegree a d)) •
      intervalRepGenerator ℂ (lo i) (hi i) v = x := by
  rw [map_smul, standardCoord_standardVector, smul_eq_mul]
  by_cases hv : v.windowDegree a d ∈ occurrenceInterval m i
  · rw [ite_eq_left ⟨rfl, rfl, hv⟩, mul_one, intervalRepCoord_smul_intervalRepGenerator]
  · rw [intervalRepCoord_eq_zero ℂ (lo i) (hi i) (mt (hI i v).2 hv), zero_mul, zero_smul]
    rw [← intervalRepCoord_smul_intervalRepGenerator ℂ (lo i) (hi i) v x,
      intervalRepCoord_eq_zero ℂ (lo i) (hi i) (mt (hI i v).2 hv), zero_smul]

omit hI in
private theorem intervalProjection_intervalInclusion_of_ne {i j : Fin m.card} (h : i ≠ j)
    (v : LineQuiver n) (c : ℂ) :
    standardCoord m j (v.windowDegree a d) (c • standardVector m i (v.windowDegree a d)) •
      intervalRepGenerator ℂ (lo j) (hi j) v = 0 := by
  rw [map_smul, standardCoord_standardVector, ite_eq_right_iff.2 fun h' ↦ (h h'.1).elim,
    smul_zero, zero_smul]

private theorem intervalRepCoord_smul_intervalRepGenerator_smul (i : Fin m.card)
    (v : LineQuiver n) (c : ℂ) :
    intervalRepCoord ℂ (lo i) (hi i) v (c • intervalRepGenerator ℂ (lo i) (hi i) v) •
        standardVector m i (v.windowDegree a d) =
      c • standardVector m i (v.windowDegree a d) := by
  rw [map_smul, intervalRepCoord_intervalRepGenerator, smul_eq_mul]
  split_ifs with hv
  · rw [mul_one]
  · rw [standardVector_of_notMem (mt (hI i v).1 hv), smul_zero, smul_zero]

/-- The restricted standard pair is the biproduct of its interval summands. -/
private noncomputable def intervalBicone :
    Bicone fun i : Fin m.card ↦ intervalRep ℂ (lo i) (hi i) where
  pt := (standardWindowPair d hm).representation
  ι := intervalInclusion hm hI
  π := intervalProjection hm hI
  ι_π i j := by
    apply NatTrans.ext
    funext v
    rw [NatTrans.comp_app]
    split_ifs with h
    · subst h
      rw [eqToHom_refl, NatTrans.id_app]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact intervalProjection_intervalInclusion_self hI i v x
    · rw [NatTrans.app_zero]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact intervalProjection_intervalInclusion_of_ne h v _

private theorem intervalBicone_total :
    ∑ i, (intervalBicone hm hI).π i ≫ (intervalBicone hm hI).ι i =
      𝟙 (intervalBicone hm hI).pt := by
  apply NatTrans.ext
  funext v
  rw [NatTrans.app_sum, NatTrans.id_app]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  -- The vertex object is the grade submodule; take the sum of the underlying vectors.
  refine (Submodule.coe_sum (p := (standardWindowPair d hm).vertexGrade v)
    (fun i ↦ (intervalInclusionApp hm i v).hom ((intervalProjectionApp hm i v).hom x))
    Finset.univ).trans ?_
  exact (Finset.sum_congr rfl fun i _ ↦
    intervalRepCoord_smul_intervalRepGenerator_smul hI i v _).trans
      (sum_standardCoord_smul_standardVector x.property)

omit hI in
/-- The standard space of `m` is supported in a window containing every degree of every
interval of `m`. -/
theorem supportedIn_standardSpace
    (h : ∀ i, ∀ b ∈ occurrenceInterval m i, ∃ v : LineQuiver n, v.windowDegree a d = b) :
    (standardSpace m).SupportedIn a n d := by
  rw [GradedCoordSpace.supportedIn_iff]
  intro k
  obtain ⟨x, rfl⟩ := (standardIndexEquiv m).surjective k
  obtain ⟨v, hv⟩ := h x.1 x.2 x.mem_occurrenceInterval
  exact ⟨v, (degree_standardSpace_standardIndexEquiv m x).trans hv.symm⟩

/-- Restricted to a supporting window, the standard pair of `m` is the biproduct of the interval
representations of the occurrences of `m`, the `i`-th occurrence spanning the vertices from
`lo i` to `hi i`. -/
theorem nonempty_representation_iso_biproduct :
    Nonempty ((⟨standardSpace m, standardPair m d, hm⟩ : WindowPair a n d).representation ≅
      ⨁ fun i : Fin m.card ↦ intervalRep ℂ (lo i) (hi i)) :=
  ⟨biproduct.uniqueUpToIso _ (isBilimitOfTotal _ (intervalBicone_total hm hI))⟩

end Multisegment

namespace GradedPair

open Multisegment

variable {S T : GradedCoordSpace} {d : StepDirection}

/-- **Existence of the interval type.** Every raising or lowering pair is isomorphic to the
standard pair of some multisegment. -/
theorem exists_isomorphic_standardPair (P : GradedPair S d) :
    ∃ m : Multisegment, P.Isomorphic (m.standardPair d) := by
  classical
  obtain ⟨a, n, hS, -⟩ := S.exists_common_window S d
  let W : WindowPair a n d := ⟨S, P, hS⟩
  -- Decompose the restricted representation into interval representations.
  obtain ⟨k, F, hF, hFd, ⟨eF⟩⟩ :=
    QuiverRep.exists_indecomposable_iso_biproduct W.representation W.isFinDim_representation
  choose lo hi hlh e using fun i ↦ LineQuiver.exists_iso_intervalRep (hF i) (hFd i)
  -- The multisegment of the degree intervals of the summands.
  let g : Fin k → IntInterval := fun i ↦ LineQuiver.windowInterval a d (lo i) (hi i)
  let m : Multisegment := Finset.univ.val.map g
  have hfib (s : IntInterval) :
      Fintype.card {j : Fin m.card // occurrenceInterval m j = s} =
        Fintype.card {i : Fin k // g i = s} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, Multisegment.card_filter_occurrenceInterval_eq,
      Multiset.count, Multiset.countP_map, Finset.card_def, Finset.filter_val]
    exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)
  -- Match the occurrence labels of `m` with the summands.
  let σ : Fin m.card ≃ Fin k := Equiv.ofFiberEquiv fun s ↦ Fintype.equivOfCardEq (hfib s)
  have hσ (j : Fin m.card) : g (σ j) = occurrenceInterval m j := Equiv.ofFiberEquiv_map _ j
  have hI (j : Fin m.card) (v : LineQuiver n) :
      v.windowDegree a d ∈ occurrenceInterval m j ↔ lo (σ j) ≤ v ∧ v ≤ hi (σ j) := by
    rw [← hσ]
    exact LineQuiver.windowDegree_mem_windowInterval_iff a d (hlh _) v
  have hm : (Multisegment.standardSpace m).SupportedIn a n d :=
    Multisegment.supportedIn_standardSpace fun j b hb ↦
      LineQuiver.exists_windowDegree_eq_of_mem_windowInterval ((hσ j).symm ▸ hb)
  obtain ⟨eS⟩ := Multisegment.nonempty_representation_iso_biproduct hm hI
  refine ⟨m, (WindowPair.isomorphic_iff_nonempty_representation_iso W ⟨_, _, hm⟩).2 ⟨?_⟩⟩
  exact eF ≪≫ biproduct.mapIso (fun i ↦ (e i).some) ≪≫
    (biproduct.whiskerEquiv σ fun _ ↦ Iso.refl _).symm ≪≫ eS.symm

/-! ### The interval type -/

/-- The interval type of a raising or lowering pair: the multisegment whose standard pair in the
same direction is isomorphic to it. It is unique by
`TauCeti.Multisegment.standardPair_isomorphic_standardPair_iff`. -/
noncomputable def pairType (P : GradedPair S d) : Multisegment :=
  (exists_isomorphic_standardPair P).choose

/-- A pair is isomorphic to the standard pair of its interval type. -/
theorem isomorphic_standardPair_pairType (P : GradedPair S d) :
    P.Isomorphic (P.pairType.standardPair d) :=
  (exists_isomorphic_standardPair P).choose_spec

/-- A pair is isomorphic to the standard pair of `m` exactly when its interval type is `m`. -/
theorem isomorphic_standardPair_iff {P : GradedPair S d} {m : Multisegment} :
    P.Isomorphic (m.standardPair d) ↔ P.pairType = m := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ P.isomorphic_standardPair_pairType⟩
  exact standardPair_isomorphic_standardPair_iff.1 (P.isomorphic_standardPair_pairType.symm.trans h)

/-- The standard pair of `m` has interval type `m`, in either direction. -/
@[simp]
theorem pairType_standardPair (m : Multisegment) (d : StepDirection) :
    (m.standardPair d).pairType = m :=
  isomorphic_standardPair_iff.1 (.refl _)

/-- **Classification of raising and lowering pairs.** Two pairs in the same direction are
graded-isomorphic if and only if they have the same interval type. -/
theorem isomorphic_iff_pairType_eq {P : GradedPair S d} {Q : GradedPair T d} :
    P.Isomorphic Q ↔ P.pairType = Q.pairType := by
  rw [← isomorphic_standardPair_iff]
  exact ⟨fun h ↦ h.trans Q.isomorphic_standardPair_pairType,
    fun h ↦ h.trans Q.isomorphic_standardPair_pairType.symm⟩

/-- Isomorphic pairs have the same interval type. -/
theorem Isomorphic.pairType_eq {P : GradedPair S d} {Q : GradedPair T d} (h : P.Isomorphic Q) :
    P.pairType = Q.pairType :=
  isomorphic_iff_pairType_eq.1 h

/-- The number of intervals of the type containing `a` is the dimension of the degree-`a`
grade. -/
@[simp]
theorem degreeDimension_pairType (P : GradedPair S d) (a : ℤ) :
    P.pairType.degreeDimension a = finrank ℂ (S.grade a) := by
  rw [← finrank_grade_standardSpace, P.isomorphic_standardPair_pairType.finrank_grade_eq]

/-- The path rank from degree `a` in `k` steps counts the intervals of the type containing both
`a` and `a + k * d.step`. -/
theorem pathRank_eq_containCount (P : GradedPair S d) (a : ℤ) (k : ℕ) :
    P.pathRank a k = P.pairType.containCount a (a + k * d.step) := by
  rw [P.isomorphic_standardPair_pairType.pathRank_eq, pathRank_standardPair]

/-- Two pairs in the same direction have the same interval type if and only if they have the
same path ranks. -/
theorem pairType_eq_iff_pathRank_eq {P : GradedPair S d} {Q : GradedPair T d} :
    P.pairType = Q.pairType ↔ ∀ a k, P.pathRank a k = Q.pathRank a k := by
  refine ⟨fun h a k ↦ by rw [pathRank_eq_containCount, pathRank_eq_containCount, h],
    fun h ↦ eq_of_pathRank_standardPair_eq (d := d) fun a k ↦ ?_⟩
  rw [← P.isomorphic_standardPair_pairType.pathRank_eq,
    ← Q.isomorphic_standardPair_pairType.pathRank_eq, h]

/-- Two pairs in the same direction are graded-isomorphic if and only if they have the same path
ranks. -/
theorem isomorphic_iff_pathRank_eq {P : GradedPair S d} {Q : GradedPair T d} :
    P.Isomorphic Q ↔ ∀ a k, P.pathRank a k = Q.pathRank a k :=
  isomorphic_iff_pairType_eq.trans pairType_eq_iff_pathRank_eq

/-- The multiplicity of `[i, i + k]` in the interval type of a raising pair is
`R(i, i + k) - R(i - 1, i + k) - R(i, i + k + 1) + R(i - 1, i + k + 1)`, where `R(i, j)` is the
rank of the component `Vᵢ → Vⱼ` of the `(j - i)`-th power of the operator. -/
theorem count_pairType_up (P : GradedPair S .up) (i : ℤ) (k : ℕ) :
    (P.pairType.count ⟨(i, i + k), by omega⟩ : ℤ) = P.pathRank i k -
      P.pathRank (i - 1) (k + 1) - P.pathRank i (k + 1) + P.pathRank (i - 1) (k + 2) :=
  P.isomorphic_standardPair_pairType.count_eq_pathRank_up i k

/-- The multiplicity of `[j - k, j]` in the interval type of a lowering pair is
`R(j - k, j) - R(j - k - 1, j) - R(j - k, j + 1) + R(j - k - 1, j + 1)`, where `R(i, j)` is the
rank of the component `Vⱼ → Vᵢ` of the `(j - i)`-th power of the operator. -/
theorem count_pairType_down (P : GradedPair S .down) (j : ℤ) (k : ℕ) :
    (P.pairType.count ⟨(j - k, j), by omega⟩ : ℤ) = P.pathRank j k -
      P.pathRank j (k + 1) - P.pathRank (j + 1) (k + 1) + P.pathRank (j + 1) (k + 2) :=
  P.isomorphic_standardPair_pairType.count_eq_pathRank_down j k

/-! ### Reconstruction from the image -/

/-- **Reconstruction from the image.** Two pairs in the same direction with grades of equal
dimensions and graded-isomorphic image models are graded-isomorphic. -/
theorem isomorphic_of_isomorphic_imageModel {P : GradedPair S d} {Q : GradedPair T d}
    (M : P.ImageModel) (N : Q.ImageModel)
    (hdim : ∀ a, finrank ℂ (S.grade a) = finrank ℂ (T.grade a)) (h : M.pair.Isomorphic N.pair) :
    P.Isomorphic Q :=
  isomorphic_iff_pathRank_eq.2 (pathRank_eq_of_isomorphic_imageModel M N hdim h)

/-- **Reconstruction from the actual range.** Two pairs in the same direction with grades of
equal dimensions are graded-isomorphic as soon as their actual ranges are related by a linear
equivalence preserving grade membership in both directions and intertwining the restricted
operators. -/
theorem isomorphic_of_range_linearEquiv {P : GradedPair S d} {Q : GradedPair T d}
    (hdim : ∀ a, finrank ℂ (S.grade a) = finrank ℂ (T.grade a))
    (e : LinearMap.range P.operator ≃ₗ[ℂ] LinearMap.range Q.operator)
    (hgrade : ∀ (a : ℤ) (v : LinearMap.range P.operator),
      (v : S.Carrier) ∈ S.grade a ↔ (e v : T.Carrier) ∈ T.grade a)
    (hoperator : ∀ v : LinearMap.range P.operator,
      e (P.operator.rangeRestrict (v : S.Carrier)) = Q.operator.rangeRestrict (e v : T.Carrier)) :
    P.Isomorphic Q :=
  isomorphic_iff_pathRank_eq.2 (pathRank_eq_of_range_linearEquiv hdim e hgrade hoperator)

end GradedPair

end TauCeti
