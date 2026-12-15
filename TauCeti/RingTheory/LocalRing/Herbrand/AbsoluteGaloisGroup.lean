/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import TauCeti.RingTheory.LocalRing.Herbrand.Basic
public import Mathlib.RingTheory.Henselian
public import TauCeti.RingTheory.Valuation.Ramification.Group
import TauCeti.FieldTheory.Galois.FiniteLevel
import TauCeti.RingTheory.Valuation.Henselian

/-!
# The absolute upper ramification filtration relative to a valuation subring

Let `K` be a field, `G_K = Field.absoluteGaloisGroup K` the group of `K`-automorphisms of
`AlgebraicClosure K`, and `O` a valuation subring of `AlgebraicClosure K`. For each finite Galois
intermediate field `M`, the valuation subring `O ∩ M = O.comap (algebraMap M _)` of `M` is a local
ring, on which its decomposition group `D_M ≤ Gal(M/K)` acts, so it carries the upper ramification
filtration `D_M^u = TauCeti.IsLocalRing.upperRamificationGroup D_M (O ∩ M) u`. The **absolute upper
ramification group**

`TauCeti.absoluteUpperRamificationGroup K O u`

is the set of `σ ∈ G_K` whose restriction to every finite Galois `M` lies in `D_M^u`, read in
`Gal(M/K)`. When `O ∩ K` is a complete discrete valuation ring, `O` is the only valuation subring
of `AlgebraicClosure K` over it, every `D_M` is all of `Gal(M/K)`, and `G_K^u` is the classical
upper filtration of the absolute Galois group: the `σ` whose restriction to every finite Galois
`M/K` lies in `Gal(M/K)^u`. The definition itself needs no completeness, no discreteness and no
condition on the residue field, and neither do the results here, the last few of which only ask
the base `O ∩ K` to be henselian.

The decomposition and inertia groups of `O` are determined at the finite Galois levels
(`ValuationSubring.decompositionSubgroup_eq_iInf_comap_restrictNormalHom` and
`ValuationSubring.map_inertiaSubgroup_eq_iInf_comap_restrictNormalHom`). At each level the upper
group at `0` is the lower group `G_0`, which is the inertia group of `O ∩ M`
(`TauCeti.IsLocalRing.ramificationGroup_zero_eq_inertiaSubgroup`), and below `-1` it is all of
`D_M`. Hence `G_K^0` is Mathlib's inertia group `ValuationSubring.inertiaSubgroup K O`, read in
`G_K`, and `G_K^u` is the decomposition group of `O` for `u ≤ -1`; for every `u`, `G_K^u` is a
closed subgroup of the decomposition group of `O`, decreasing in `u`, and it contains the closure
`G_K^(u+)` of the union of the `G_K^w` with `w > u`. For `w > 0` the upper group at every level
lies in the first lower group `G_1`, so `G_K^(0+)` lies in the **absolute first ramification
group** `TauCeti.absoluteFirstRamificationGroup K O`, the set of elements restricting into `G_1` at
every finite Galois level, which itself lies in `G_K^0`.

When `O ∩ K` is a henselian discrete valuation ring with perfect residue field, the absolute first
ramification group is wild inertia `P_K`, the inverse limit of the finite groups `G_1`, and it
equals `G_K^(0+)` (`TauCeti.topologicalClosure_iSup_absoluteUpperRamificationGroup`). In general it
is only the intersection of the conditions at the finite levels: over an imperfect residue field
`G_1` can be smaller than the wild inertia group of a finite level, and restriction need not carry
the group `G_1` of one level into that of a lower one.

Over a henselian base `O ∩ K`, every `K`-automorphism of `AlgebraicClosure K` preserves `O`, so
`G_K^u = G_K` for `u ≤ -1`, and every `G_K^u` and the absolute first ramification group are normal
in `G_K`.

## Main definitions

* `TauCeti.absoluteUpperRamificationGroup K O u`: the absolute upper ramification group `G_K^u`
  relative to `O`.
* `TauCeti.absoluteFirstRamificationGroup K O`: the absolute first ramification group relative to
  `O`, the elements restricting into the first lower ramification group at every finite Galois
  level.

## Main results

* `ValuationSubring.absoluteFirstRamificationGroup_def`,
  `ValuationSubring.mem_absoluteFirstRamificationGroup_iff`: the absolute first ramification group
  is cut out by its conditions at the finite Galois levels.
* `TauCeti.mem_absoluteUpperRamificationGroup_iff`: membership is decided by the restrictions to
  the finite Galois intermediate fields.
* `TauCeti.isClosed_absoluteUpperRamificationGroup`: `G_K^u` is closed in the Krull topology.
* `TauCeti.absoluteUpperRamificationGroup_antitone`: `G_K^u` decreases in `u`.
* `TauCeti.conj_mem_absoluteUpperRamificationGroup`: the decomposition subgroup normalizes
  `G_K^u`.
* `TauCeti.normal_absoluteUpperRamificationGroup`: `G_K^u` is normal when every
  `K`-automorphism of `AlgebraicClosure K` preserves `O`.
* `TauCeti.absoluteUpperRamificationGroup_le_decompositionSubgroup`: `G_K^u` lies in the
  decomposition group of `O`.
* `TauCeti.absoluteUpperRamificationGroup_eq_decompositionSubgroup_of_le_neg_one`: for `u ≤ -1`,
  `G_K^u` is the decomposition group of `O`.
* `TauCeti.absoluteUpperRamificationGroup_zero`: `G_K^0` is the inertia group of `O`.
* `ValuationSubring.topologicalClosure_iSup_absoluteUpperRamificationGroup_le_self`:
  `G_K^(u+) ≤ G_K^u`.
* `ValuationSubring.absoluteFirstRamificationGroup_le_absoluteUpperRamificationGroup_zero`: the
  absolute first ramification group lies in `G_K^0`.
* `TauCeti.topologicalClosure_iSup_absoluteUpperRamificationGroup_le`: `G_K^(0+)` lies in the
  absolute first ramification group.
* `ValuationSubring.absoluteUpperRamificationGroup_eq_top_of_le_neg_one`: over a henselian base,
  `G_K^u = G_K` for `u ≤ -1`.
* `ValuationSubring.normal_absoluteUpperRamificationGroup_of_henselianRing`,
  `ValuationSubring.normal_absoluteFirstRamificationGroup_of_henselianRing`: over a henselian base,
  every `G_K^u` and the absolute first ramification group are normal in `G_K`.

## References

* J.-P. Serre, *Sur les corps locaux à corps résiduel algébriquement clos*, Bull. Soc. Math.
  France 89 (1961), n° 3.1, the paragraph after Proposition 3, for the upper filtration of an
  infinite Galois extension as the limit of the finite ones.
* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter IV, §3.
-/

public section

noncomputable section

open TauCeti.IsLocalRing

namespace TauCeti

variable (K : Type*) [Field K]

/-- The **absolute upper ramification group** `G_K^u` of `G_K = Field.absoluteGaloisGroup K`
relative to a valuation subring `O` of `AlgebraicClosure K`: the elements `σ` whose restriction to
every finite Galois intermediate field `M` lies in the image in `Gal(M/K)` of the upper
ramification group `D_M^u` of the decomposition group `D_M` of the valuation subring `O ∩ M` of `M`,
acting on `O ∩ M`. When `O ∩ K` is a complete discrete valuation ring, every `D_M` is all of
`Gal(M/K)` and this is the classical upper filtration of the absolute Galois group. -/
def absoluteUpperRamificationGroup (O : ValuationSubring (AlgebraicClosure K)) (u : ℝ) :
    Subgroup (Field.absoluteGaloisGroup K) :=
  ⨅ M : FiniteGaloisIntermediateField K (AlgebraicClosure K),
    ((upperRamificationGroup
          ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K)
          (O.comap (algebraMap M (AlgebraicClosure K))) u).map
        ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K).subtype).comap
      (AlgEquiv.restrictNormalHom M.toIntermediateField)

variable {K} (O : ValuationSubring (AlgebraicClosure K))

/-- **Membership in `G_K^u`**: `σ ∈ G_K^u` exactly when, for every finite Galois intermediate field
`M`, the restriction of `σ` to `M` lies in the image of the upper ramification group `D_M^u` of the
decomposition group of `O ∩ M`. -/
theorem mem_absoluteUpperRamificationGroup_iff {u : ℝ} {σ : Field.absoluteGaloisGroup K} :
    σ ∈ absoluteUpperRamificationGroup K O u ↔
      ∀ M : FiniteGaloisIntermediateField K (AlgebraicClosure K),
        AlgEquiv.restrictNormalHom M.toIntermediateField σ ∈
          (upperRamificationGroup
              ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K)
              (O.comap (algebraMap M (AlgebraicClosure K))) u).map
            ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K).subtype := by
  rw [absoluteUpperRamificationGroup, Subgroup.mem_iInf]
  -- membership in a `comap` is membership of the image (`Subgroup.mem_comap`), read after
  -- unfolding `Field.absoluteGaloisGroup K` to `AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K`
  rfl

/-- **`G_K^u` is closed** in the Krull topology, being cut out by conditions on the restrictions to
finite Galois intermediate fields. -/
theorem isClosed_absoluteUpperRamificationGroup (u : ℝ) :
    IsClosed (absoluteUpperRamificationGroup K O u : Set (Field.absoluteGaloisGroup K)) :=
  isClosed_iInf_comap_restrictNormalHom (K := K) (L := AlgebraicClosure K) fun M ↦
    (upperRamificationGroup
        ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K)
        (O.comap (algebraMap M (AlgebraicClosure K))) u).map
      ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K).subtype

/-- **The absolute upper filtration is decreasing**, since it is so at every finite Galois
level. -/
theorem absoluteUpperRamificationGroup_antitone :
    Antitone (absoluteUpperRamificationGroup K O) := fun _ _ huv ↦
  iInf_mono fun _ ↦ Subgroup.comap_mono <| Subgroup.map_mono <|
    upperRamificationGroup_antitone _ _ huv

/-- **`G_K^u` lies in the decomposition group of `O`**, because at every finite Galois level the
upper ramification groups lie in the decomposition group of `O ∩ M`, and the decomposition group of
`O` is determined at the finite Galois levels. -/
theorem absoluteUpperRamificationGroup_le_decompositionSubgroup (u : ℝ) :
    absoluteUpperRamificationGroup K O u ≤ O.decompositionSubgroup K := by
  rw [O.decompositionSubgroup_eq_iInf_comap_restrictNormalHom]
  exact iInf_mono fun _ ↦ Subgroup.comap_mono <| Subgroup.map_le_range _ _ |>.trans
    (Subgroup.range_subtype _).le

/-- Conjugation by an element of the decomposition subgroup preserves the absolute upper
ramification group. -/
theorem conj_mem_absoluteUpperRamificationGroup {u : ℝ} {τ σ : Field.absoluteGaloisGroup K}
    (hτ : τ ∈ O.decompositionSubgroup K) (hσ : σ ∈ absoluteUpperRamificationGroup K O u) :
    τ * σ * τ⁻¹ ∈ absoluteUpperRamificationGroup K O u := by
  rw [mem_absoluteUpperRamificationGroup_iff] at hσ ⊢
  intro M
  obtain ⟨σM, hσM, hσeq⟩ := Subgroup.mem_map.mp (hσ M)
  let τM : (O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K :=
    ⟨AlgEquiv.restrictNormalHom M.toIntermediateField τ,
      O.restrictNormalHom_mem_decompositionSubgroup M.toIntermediateField hτ⟩
  refine Subgroup.mem_map.mpr ⟨τM * σM * τM⁻¹,
    (inferInstance : (upperRamificationGroup _ _ u).Normal).conj_mem σM hσM τM, ?_⟩
  calc
    _ = AlgEquiv.restrictNormalHom M.toIntermediateField τ *
        AlgEquiv.restrictNormalHom M.toIntermediateField σ *
        (AlgEquiv.restrictNormalHom M.toIntermediateField τ)⁻¹ := by
      simp only [map_mul, map_inv, hσeq, τM, Subgroup.subtype_apply]
    _ = AlgEquiv.restrictNormalHom M.toIntermediateField (τ * σ * τ⁻¹) := by
      -- Use the absolute Galois group as the domain so the homomorphism laws match its operations.
      symm
      refine (map_mul (M := Field.absoluteGaloisGroup K)
        (AlgEquiv.restrictNormalHom M.toIntermediateField) (τ * σ) τ⁻¹).trans ?_
      exact congrArg₂ (· * ·)
        (map_mul (M := Field.absoluteGaloisGroup K)
          (AlgEquiv.restrictNormalHom M.toIntermediateField) τ σ)
        (map_inv (G := Field.absoluteGaloisGroup K)
          (AlgEquiv.restrictNormalHom M.toIntermediateField) τ)

/-- The absolute upper ramification group is normal if every `K`-automorphism of
`AlgebraicClosure K` preserves `O`, as when `O` is the unique extension of its restriction to
`K`. -/
theorem normal_absoluteUpperRamificationGroup (hO : O.decompositionSubgroup K = ⊤) (u : ℝ) :
    (absoluteUpperRamificationGroup K O u).Normal := by
  constructor
  intro σ hσ τ
  exact conj_mem_absoluteUpperRamificationGroup O (hO.ge (Subgroup.mem_top τ)) hσ

/-- **Below `-1` the absolute upper filtration is the decomposition group of `O`**: at every
finite Galois level the upper ramification group at `u ≤ -1` is the whole decomposition group of
`O ∩ M`. -/
theorem absoluteUpperRamificationGroup_eq_decompositionSubgroup_of_le_neg_one {u : ℝ}
    (hu : u ≤ -1) :
    absoluteUpperRamificationGroup K O u = O.decompositionSubgroup K := by
  rw [O.decompositionSubgroup_eq_iInf_comap_restrictNormalHom, absoluteUpperRamificationGroup]
  refine iInf_congr fun M ↦ ?_
  rw [upperRamificationGroup_eq_top_of_le_neg_one _ _ hu, ← MonoidHom.range_eq_map,
    Subgroup.range_subtype]
  -- the two sides differ only in reading `Field.absoluteGaloisGroup K` as its definition
  -- `AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K`, in which the finite-level lemma is stated
  rfl

/-- At `-1` the absolute upper filtration is the decomposition group of `O`. -/
@[simp]
theorem absoluteUpperRamificationGroup_neg_one :
    absoluteUpperRamificationGroup K O (-1) = O.decompositionSubgroup K :=
  absoluteUpperRamificationGroup_eq_decompositionSubgroup_of_le_neg_one O le_rfl

/-- **Inertia as the term at `0`.** For every field `K` and every valuation subring `O` of
`AlgebraicClosure K`, the absolute upper ramification group `G_K^0` is Mathlib's inertia group of
`O`, the elements of the decomposition group of `O` acting trivially on its residue field, read in
`G_K`. At each finite Galois level the upper group at `0` is the lower group `G_0`, the inertia
group of `O ∩ M`, and the inertia group of `O` is determined at the finite Galois levels. -/
theorem absoluteUpperRamificationGroup_zero :
    absoluteUpperRamificationGroup K O 0 =
      (O.inertiaSubgroup K).map (O.decompositionSubgroup K).subtype := by
  rw [O.map_inertiaSubgroup_eq_iInf_comap_restrictNormalHom, absoluteUpperRamificationGroup]
  refine iInf_congr fun M ↦ ?_
  rw [upperRamificationGroup_zero, ramificationGroup_zero_eq_inertiaSubgroup]
  -- the two sides differ only in reading `Field.absoluteGaloisGroup K` as its definition
  -- `AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K`, in which the finite-level lemma is stated
  rfl

/-- The **absolute first ramification group** relative to a valuation subring `O` of
`AlgebraicClosure K`: the elements `σ` of `G_K` whose restriction to every finite Galois
intermediate field `M` lies in the image in `Gal(M/K)` of the first lower ramification group `G_1`
of the decomposition group `D_M` of the valuation subring `O ∩ M` of `M`, acting on `O ∩ M`.

When `O ∩ K` is a henselian discrete valuation ring with perfect residue field, this is the wild
inertia group `P_K`, the inverse limit of the finite groups `G_1`. Over an imperfect residue field
it need not be: `G_1` can then be smaller than the wild inertia group of a finite level, and the
groups `G_1` need not be compatible under restriction. -/
def absoluteFirstRamificationGroup (K : Type*) [Field K]
    (O : ValuationSubring (AlgebraicClosure K)) : Subgroup (Field.absoluteGaloisGroup K) :=
  ⨅ M : FiniteGaloisIntermediateField K (AlgebraicClosure K),
    ((ramificationGroup
          ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K)
          (O.comap (algebraMap M (AlgebraicClosure K))) 1).map
        ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K).subtype).comap
      (AlgEquiv.restrictNormalHom M.toIntermediateField)

/-- The absolute first ramification group is cut out by its conditions at the finite Galois
levels. -/
theorem _root_.ValuationSubring.absoluteFirstRamificationGroup_def :
    absoluteFirstRamificationGroup K O =
      ⨅ M : FiniteGaloisIntermediateField K (AlgebraicClosure K),
        ((ramificationGroup
              ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K)
              (O.comap (algebraMap M (AlgebraicClosure K))) 1).map
            ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K).subtype).comap
          (AlgEquiv.restrictNormalHom M.toIntermediateField) :=
  -- `(rfl)`, not `rfl`: the body of `absoluteFirstRamificationGroup` is not exposed
  (rfl)

/-- **Membership in the absolute first ramification group**: `σ` lies in it exactly when, for every
finite Galois intermediate field `M`, its restriction to `M` lies in the image of the first lower
ramification group of the decomposition group of `O ∩ M`. -/
theorem _root_.ValuationSubring.mem_absoluteFirstRamificationGroup_iff
    {σ : Field.absoluteGaloisGroup K} :
    σ ∈ absoluteFirstRamificationGroup K O ↔
      ∀ M : FiniteGaloisIntermediateField K (AlgebraicClosure K),
        AlgEquiv.restrictNormalHom M.toIntermediateField σ ∈
          (ramificationGroup
              ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K)
              (O.comap (algebraMap M (AlgebraicClosure K))) 1).map
            ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K).subtype := by
  rw [absoluteFirstRamificationGroup, Subgroup.mem_iInf]
  -- membership in a `comap` is membership of the image (`Subgroup.mem_comap`), read after
  -- unfolding `Field.absoluteGaloisGroup K` to `AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K`
  rfl

/-- **The absolute first ramification group is closed** in the Krull topology, being cut out by
conditions on the restrictions to finite Galois intermediate fields. -/
theorem _root_.ValuationSubring.isClosed_absoluteFirstRamificationGroup :
    IsClosed (absoluteFirstRamificationGroup K O : Set (Field.absoluteGaloisGroup K)) :=
  isClosed_iInf_comap_restrictNormalHom (K := K) (L := AlgebraicClosure K) fun M ↦
    (ramificationGroup
        ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K)
        (O.comap (algebraMap M (AlgebraicClosure K))) 1).map
      ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K).subtype

/-- **The absolute first ramification group lies in inertia** `G_K^0`, since at every finite Galois
level the first lower ramification group lies in the inertia group `G_0`, which is the upper group
at `0`. -/
theorem
    _root_.ValuationSubring.absoluteFirstRamificationGroup_le_absoluteUpperRamificationGroup_zero :
    absoluteFirstRamificationGroup K O ≤ absoluteUpperRamificationGroup K O 0 :=
  iInf_mono fun _ ↦ Subgroup.comap_mono <| Subgroup.map_mono <| by
    rw [upperRamificationGroup_zero]
    exact ramificationGroup_antitone _ _ zero_le_one

/-- **Above `0` the absolute upper filtration lies in the absolute first ramification group**: for
`w > 0`, every element of `G_K^w` restricts, at every finite Galois intermediate field `M`, into the
image of the first lower ramification group `G_1` of the decomposition group of `O ∩ M`. -/
theorem _root_.ValuationSubring.absoluteUpperRamificationGroup_le_absoluteFirstRamificationGroup
    {w : ℝ} (hw : 0 < w) :
    absoluteUpperRamificationGroup K O w ≤ absoluteFirstRamificationGroup K O :=
  iInf_mono fun _ ↦ Subgroup.comap_mono <| Subgroup.map_mono <|
    upperRamificationGroup_le_ramificationGroup_one _ _ hw

/-- **`G_K^(u+)` lies in `G_K^u`.** For every real `u`, the closure in the Krull topology of the
union of the `G_K^w` with `w > u` lies in `G_K^u`, which is closed and contains each of them. -/
theorem _root_.ValuationSubring.topologicalClosure_iSup_absoluteUpperRamificationGroup_le_self
    (u : ℝ) :
    (⨆ w : Set.Ioi u, absoluteUpperRamificationGroup K O w).topologicalClosure ≤
      absoluteUpperRamificationGroup K O u :=
  Subgroup.topologicalClosure_minimal _
    (iSup_le fun w ↦ absoluteUpperRamificationGroup_antitone O (le_of_lt w.property))
    (isClosed_absoluteUpperRamificationGroup O u)

/-- **`G_K^(0+)` lies in the absolute first ramification group.** For every field `K` and every
valuation subring `O` of `AlgebraicClosure K`, the closure in the Krull topology of the union of the
`G_K^w` with `w > 0` lies in the absolute first ramification group: the latter is closed and
contains every `G_K^w` with `w > 0`. -/
theorem topologicalClosure_iSup_absoluteUpperRamificationGroup_le :
    (⨆ w : Set.Ioi (0 : ℝ), absoluteUpperRamificationGroup K O w).topologicalClosure ≤
      absoluteFirstRamificationGroup K O :=
  Subgroup.topologicalClosure_minimal _
    (iSup_le fun w ↦ O.absoluteUpperRamificationGroup_le_absoluteFirstRamificationGroup w.property)
    O.isClosed_absoluteFirstRamificationGroup

section Henselian

variable [HenselianRing (O.comap (algebraMap K (AlgebraicClosure K)))
    (IsLocalRing.maximalIdeal (O.comap (algebraMap K (AlgebraicClosure K))))]

/-- **Over a henselian base the absolute upper filtration starts at `G_K`.** If the trace of `O` on
`K` is henselian, every `K`-automorphism of `AlgebraicClosure K` preserves `O`, so for `u ≤ -1` the
absolute upper ramification group `G_K^u`, the decomposition group of `O`, is all of `G_K`. -/
theorem _root_.ValuationSubring.absoluteUpperRamificationGroup_eq_top_of_le_neg_one {u : ℝ}
    (hu : u ≤ -1) : absoluteUpperRamificationGroup K O u = ⊤ := by
  rw [absoluteUpperRamificationGroup_eq_decompositionSubgroup_of_le_neg_one O hu]
  exact O.decompositionSubgroup_eq_top_of_comap_eq rfl

/-- **Over a henselian base the absolute upper ramification groups are normal** in `G_K`: every
`K`-automorphism of `AlgebraicClosure K` preserves `O`. -/
instance _root_.ValuationSubring.normal_absoluteUpperRamificationGroup_of_henselianRing (u : ℝ) :
    (absoluteUpperRamificationGroup K O u).Normal :=
  normal_absoluteUpperRamificationGroup O (O.decompositionSubgroup_eq_top_of_comap_eq rfl) u

/-- **Over a henselian base the absolute first ramification group is normal** in `G_K`: at every
finite Galois level `M` the decomposition group of `O ∩ M` is all of `Gal(M/K)`, in which the
first lower ramification group `G_1` is therefore normal. -/
instance _root_.ValuationSubring.normal_absoluteFirstRamificationGroup_of_henselianRing :
    (absoluteFirstRamificationGroup K O).Normal := by
  rw [O.absoluteFirstRamificationGroup_def]
  refine Subgroup.normal_iInf_normal fun M ↦ Subgroup.Normal.comap ?_ _
  set B := O.comap (algebraMap M (AlgebraicClosure K))
  have hD : B.decompositionSubgroup K = ⊤ := B.decompositionSubgroup_eq_top_of_comap_eq <| by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  refine Subgroup.Normal.map inferInstance _ fun τ ↦ ⟨⟨τ, hD ▸ Subgroup.mem_top τ⟩, rfl⟩

end Henselian

end TauCeti
