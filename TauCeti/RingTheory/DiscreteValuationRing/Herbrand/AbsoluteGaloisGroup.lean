/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Henselian
public import TauCeti.FieldTheory.Galois.Restriction
public import TauCeti.RingTheory.LocalRing.Herbrand.AbsoluteGaloisGroup
public import TauCeti.RingTheory.DiscreteValuationRing.Herbrand.IntegralClosure
import TauCeti.FieldTheory.Galois.FiniteLevel
import TauCeti.RingTheory.DiscreteValuationRing.IntegralClosure.Basic
import TauCeti.RingTheory.IntegralClosure.Action.Basic
import TauCeti.RingTheory.Valuation.Henselian

/-!
# Finite projections of the absolute upper ramification filtration

Let `K` be a field and `O` a valuation subring of `AlgebraicClosure K` whose trace
`A = O ∩ K` is a henselian discrete valuation ring with perfect residue field; a complete discrete
valuation ring is henselian (Mathlib's instance for `IsAdicComplete`), so this covers every field
complete for a discrete valuation with perfect residue field. Write `G_K^u` for the absolute upper
ramification group `TauCeti.absoluteUpperRamificationGroup K O u`, defined through the upper groups
`D_M^u` of the decomposition groups `D_M` of the valuation subrings `O ∩ M` at the finite Galois
levels `M`.

Over a henselian base `O ∩ M` is the integral closure of `A` in `M` and every `D_M` is all of
`Gal(M/K)` (`ValuationSubring.toSubring_eq_integralClosure_of_comap_eq`,
`ValuationSubring.decompositionSubgroup_eq_top_of_comap_eq`), so `D_M` acting on `O ∩ M` has the
lower and upper filtrations of `Gal(M/K)` acting on that integral closure
(`ValuationSubring.map_subtype_upperRamificationGroup_decompositionSubgroup`). That integral closure
is a discrete valuation ring whose residue extension is separable, the residue field of `A` being
perfect, so Herbrand's theorem for the normal subextension `M` of a finite Galois `N ⊇ M`
(`TauCeti.IsLocalRing.map_restrictNormalHom_upperRamificationGroup_integralClosure`) says that
restriction maps `D_N^u` onto `D_M^u`
(`TauCeti.map_restrictNormalHom_upperRamificationGroup_decompositionSubgroup`). Compactness of the
absolute Galois group (`TauCeti.map_restrictNormalHom_iInf_comap`) turns this compatible family into
the **finite projections**: restriction maps `G_K^u` onto `D_M^u` at every finite Galois level and
for every real `u`.

At each finite Galois level the Galois group acts faithfully on the discrete valuation ring
`O ∩ M`, so its upper ramification groups vanish from some index on. Hence `G_K^u` fixes every
finite Galois level for large `u`, and, every neighbourhood of `1` in the Krull topology containing
the fixing subgroup of such a level, **`G_K^u` converges to `1`**; in particular the absolute upper
filtration is separated. These two statements need no condition on the residue field.

Lifting an element of the first lower group `G_1` of a finite level, which is the upper group at
`φ(1) > 0`, through the finite projections, and detecting the Krull closure at the finite levels
(`TauCeti.mem_topologicalClosure_iff_forall_restrictNormalHom`), shows that the closure `G_K^(0+)`
of the union of the `G_K^w` with `w > 0` is **wild inertia**: the set of `σ` whose restriction to
every finite Galois level lies in `G_1`.

## Main results

* `ValuationSubring.map_subtype_upperRamificationGroup_decompositionSubgroup`: over a henselian
  base, the upper filtration of the decomposition group of the prolongation is that of the Galois
  group acting on the integral closure.
* `TauCeti.map_restrictNormalHom_upperRamificationGroup_decompositionSubgroup`: Herbrand's theorem
  between two finite Galois levels.
* `TauCeti.map_restrictNormalHom_absoluteUpperRamificationGroup`: restriction maps `G_K^u` onto the
  upper group of every finite Galois level.
* `TauCeti.topologicalClosure_iSup_absoluteUpperRamificationGroup`: `G_K^(0+)` is wild inertia.
* `TauCeti.eventually_absoluteUpperRamificationGroup_subset`: every neighbourhood of `1` contains
  `G_K^u` for all large `u`.
* `TauCeti.iInf_absoluteUpperRamificationGroup_eq_bot`: the intersection of all `G_K^u` is trivial.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter IV, §3, Proposition 14.
* J.-P. Serre, *Sur les corps locaux à corps résiduel algébriquement clos*, Bull. Soc. Math.
  France 89 (1961), n° 3.1, the paragraph after Proposition 3, for the upper filtration of an
  infinite Galois extension as the limit of the finite ones.
-/

public section

noncomputable section

open IsLocalRing TauCeti.IsLocalRing IntermediateField

namespace ValuationSubring

variable {K N : Type*} [Field K] [Field N] [Algebra K N] [Algebra.IsAlgebraic K N]
  {A : ValuationSubring K} [HenselianRing A (maximalIdeal A)] {B : ValuationSubring N}

/-- Over a henselian valuation subring `A` of `K`, the lower ramification groups of the
decomposition group of a prolongation `B` of `A` to an algebraic extension `N`, acting on `B`, are
those of `N ≃ₐ[K] N` acting on the integral closure of `A` in `N`, which is `B`. -/
theorem ramificationGroup_decompositionSubgroup_eq_comap [IsLocalRing (integralClosure A N)]
    (hB : B.comap (algebraMap K N) = A) (i : ℤ) :
    ramificationGroup (B.decompositionSubgroup K) B i =
      (ramificationGroup (N ≃ₐ[K] N) (integralClosure A N) i).comap
        (B.decompositionSubgroup K).subtype :=
  ramificationGroup_eq_comap_of_ringEquiv (S := B) (T := integralClosure A N)
    (e := (RingEquiv.subringCongr (B.toSubring_eq_integralClosure_of_comap_eq hB) :
      B ≃+* integralClosure A N))
    -- both sides apply the same automorphism of `N` to the same element of `N`
    (fun _ _ ↦ rfl) i

/-- Over a henselian valuation subring `A` of `K`, the upper ramification groups of the
decomposition group of a prolongation `B` of `A` to an algebraic extension `N`, acting on `B` and
read in `N ≃ₐ[K] N`, are those of `N ≃ₐ[K] N` acting on the integral closure of `A` in `N`: the
decomposition group is everything, and the integral closure is `B`. -/
theorem map_subtype_upperRamificationGroup_decompositionSubgroup
    [IsLocalRing (integralClosure A N)] (hB : B.comap (algebraMap K N) = A) (u : ℝ) :
    (upperRamificationGroup (B.decompositionSubgroup K) B u).map
        (B.decompositionSubgroup K).subtype =
      upperRamificationGroup (N ≃ₐ[K] N) (integralClosure A N) u := by
  have hD := B.decompositionSubgroup_eq_top_of_comap_eq hB
  rw [upperRamificationGroup_eq_comap_of_ramificationGroup_eq_comap
      ⟨Subtype.val_injective, fun σ ↦ ⟨⟨σ, hD ▸ Subgroup.mem_top σ⟩, rfl⟩⟩
      (ramificationGroup_decompositionSubgroup_eq_comap hB) u,
    Subgroup.map_comap_eq, Subgroup.range_subtype, hD, top_inf_eq]

end ValuationSubring

namespace TauCeti

section FiniteLevel

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (O : ValuationSubring Ω)
  [IsDiscreteValuationRing (O.comap (algebraMap K Ω))]
  [HenselianRing (O.comap (algebraMap K Ω)) (maximalIdeal (O.comap (algebraMap K Ω)))]
  [PerfectField (ResidueField (O.comap (algebraMap K Ω)))]

/-- **Herbrand's theorem between finite Galois levels.** Let `O` be a valuation subring of a field
`Ω` over `K` whose trace on `K` is a henselian discrete valuation ring with perfect residue field.
For finite Galois intermediate fields `M ≤ N`, restriction maps the upper ramification group `D_N^u`
of the decomposition group of `O ∩ N` onto that of `O ∩ M`, for every real `u` (Serre, *Local
Fields*, IV §3, Proposition 14). -/
theorem map_restrictNormalHom_upperRamificationGroup_decompositionSubgroup
    {M N : FiniteGaloisIntermediateField K Ω} (hMN : M ≤ N) (u : ℝ) :
    ((upperRamificationGroup ((O.comap (algebraMap N Ω)).decompositionSubgroup K)
          (O.comap (algebraMap N Ω)) u).map
        ((O.comap (algebraMap N Ω)).decompositionSubgroup K).subtype).map
      (inclusion ((FiniteGaloisIntermediateField.le_iff M N).mp hMN)).restrictNormalHom =
    (upperRamificationGroup ((O.comap (algebraMap M Ω)).decompositionSubgroup K)
          (O.comap (algebraMap M Ω)) u).map
        ((O.comap (algebraMap M Ω)).decompositionSubgroup K).subtype := by
  set A := O.comap (algebraMap K Ω)
  have hcomap (P : FiniteGaloisIntermediateField K Ω) :
      (O.comap (algebraMap P Ω)).comap (algebraMap K P) = A := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  have := TauCeti.integralClosure.isDiscreteValuationRing A K M
  have := TauCeti.integralClosure.isDiscreteValuationRing A K N
  rw [ValuationSubring.map_subtype_upperRamificationGroup_decompositionSubgroup (hcomap N),
    ValuationSubring.map_subtype_upperRamificationGroup_decompositionSubgroup (hcomap M)]
  -- read `N` as an `M`-algebra through the inclusion, as Herbrand's theorem for field towers needs
  let ι : M.toIntermediateField →ₐ[K] N.toIntermediateField :=
    inclusion ((FiniteGaloisIntermediateField.le_iff M N).1 hMN)
  let _ : Algebra M.toIntermediateField N.toIntermediateField := ι.toRingHom.toAlgebra
  have : IsScalarTower K M.toIntermediateField N.toIntermediateField :=
    .of_algebraMap_eq fun x ↦ (ι.commutes x).symm
  have hι : inclusion ((FiniteGaloisIntermediateField.le_iff M N).1 hMN) =
      IsScalarTower.toAlgHom K M.toIntermediateField N.toIntermediateField :=
    AlgHom.ext fun _ ↦ rfl
  -- the residue extension of the integral closure is finite, hence separable over a perfect field
  have : FaithfulSMul A N := .trans A K N
  have : FaithfulSMul A (integralClosure A N) := .tower_bot A _ N
  have : Module.Finite A (integralClosure A N) :=
    IsIntegralClosure.finite A K N (integralClosure A N)
  rw [hι, AlgHom.restrictNormalHom_toAlgHom]
  exact map_restrictNormalHom_upperRamificationGroup_integralClosure A M.toIntermediateField u

end FiniteLevel

variable {K : Type*} [Field K] (O : ValuationSubring (AlgebraicClosure K))
  [IsDiscreteValuationRing (O.comap (algebraMap K (AlgebraicClosure K)))]
  [HenselianRing (O.comap (algebraMap K (AlgebraicClosure K)))
    (maximalIdeal (O.comap (algebraMap K (AlgebraicClosure K))))]

section Perfect

variable [PerfectField (ResidueField (O.comap (algebraMap K (AlgebraicClosure K))))]

/-- **The finite projections of the absolute upper filtration.** Let `O` be a valuation subring of
`AlgebraicClosure K` whose trace on `K` is a henselian (for instance complete) discrete valuation
ring with perfect residue field. Then for every finite Galois intermediate field `M` and every real
`u`, restriction maps `G_K^u` onto the upper ramification group of `M`, the upper group of the
decomposition group of `O ∩ M` (here all of `Gal(M/K)`) acting on `O ∩ M`. -/
@[simp]
theorem map_restrictNormalHom_absoluteUpperRamificationGroup
    (M : FiniteGaloisIntermediateField K (AlgebraicClosure K)) (u : ℝ) :
    (absoluteUpperRamificationGroup K O u).map
        (AlgEquiv.restrictNormalHom (F := K) (K₁ := AlgebraicClosure K) M.toIntermediateField) =
      (upperRamificationGroup
          ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K)
          (O.comap (algebraMap M (AlgebraicClosure K))) u).map
        ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K).subtype := by
  rw [← map_restrictNormalHom_iInf_comap _
    (fun _ _ h ↦ map_restrictNormalHom_upperRamificationGroup_decompositionSubgroup O h u) M]
  ext τ
  simp only [Subgroup.mem_map]
  -- `G_K^u` is cut out by its finite-level conditions; `Field.absoluteGaloisGroup K` is
  -- `Gal(AlgebraicClosure K/K)`, the domain of the restriction maps
  exact exists_congr fun σ ↦ and_congr_left' <|
    (mem_absoluteUpperRamificationGroup_iff O).trans
      (Subgroup.mem_iInf.trans (forall_congr' fun _ ↦ Subgroup.mem_comap)).symm

/-- **`G_K^(0+)` is wild inertia.** Let `O` be a valuation subring of `AlgebraicClosure K` whose
trace on `K` is a henselian (for instance complete) discrete valuation ring with perfect residue
field. Then the closure in the Krull topology of the union of the `G_K^w` with `w > 0` is the set of
`σ` whose restriction to every finite Galois intermediate field `M` lies in the image of the first
lower ramification group `G_1` of the decomposition group of `O ∩ M`. -/
theorem topologicalClosure_iSup_absoluteUpperRamificationGroup :
    (⨆ w : Set.Ioi (0 : ℝ), absoluteUpperRamificationGroup K O w).topologicalClosure =
      ⨅ M : FiniteGaloisIntermediateField K (AlgebraicClosure K),
        ((ramificationGroup
              ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K)
              (O.comap (algebraMap M (AlgebraicClosure K))) 1).map
            ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K).subtype).comap
          (AlgEquiv.restrictNormalHom M.toIntermediateField) := by
  refine le_antisymm (topologicalClosure_iSup_absoluteUpperRamificationGroup_le O) fun σ hσ ↦ ?_
  refine mem_topologicalClosure_iff_forall_restrictNormalHom.mpr fun M ↦ ?_
  set D := (O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K
  set B := O.comap (algebraMap M (AlgebraicClosure K))
  -- at this level the first lower group is the upper group at `w = φ(1) > 0`, and every element of
  -- it is the restriction of an element of `G_K^w`
  set w := herbrandFun D B 1
  have hw : 0 < w := herbrandFun_zero D B ▸ herbrandFun_strictMono D B zero_lt_one
  have hσM : AlgEquiv.restrictNormalHom M.toIntermediateField σ ∈
      (upperRamificationGroup D B w).map D.subtype := by
    rw [upperRamificationGroup_herbrandFun, ramificationGroupReal_def, Int.ceil_one]
    exact Subgroup.mem_iInf.mp hσ M
  rw [← map_restrictNormalHom_absoluteUpperRamificationGroup O M w] at hσM
  exact Subgroup.map_mono (le_iSup_of_le (⟨w, hw⟩ : Set.Ioi (0 : ℝ)) le_rfl) hσM

end Perfect

open Filter Topology

/-- **`G_K^u` eventually fixes every finite Galois level.** Let `O` be a valuation subring of
`AlgebraicClosure K` whose trace on `K` is a henselian (for instance complete) discrete valuation
ring. For every finite Galois intermediate field `M`, the group `G_K^u` fixes `M` pointwise for all
large `u`: at that level `Gal(M/K)` acts faithfully on the discrete valuation ring `O ∩ M`, so its
upper ramification groups vanish from some index on. -/
theorem eventually_absoluteUpperRamificationGroup_le_fixingSubgroup
    (M : FiniteGaloisIntermediateField K (AlgebraicClosure K)) :
    ∀ᶠ u in atTop,
      absoluteUpperRamificationGroup K O u ≤ M.toIntermediateField.fixingSubgroup := by
  set A := O.comap (algebraMap K (AlgebraicClosure K))
  have hcomap : (O.comap (algebraMap M (AlgebraicClosure K))).comap (algebraMap K M) = A := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  have := TauCeti.integralClosure.isDiscreteValuationRing A K M
  obtain ⟨v, hv⟩ := exists_forall_upperRamificationGroup_eq_bot (M ≃ₐ[K] M) (integralClosure A M)
  refine eventually_atTop.2 ⟨v, fun u hu σ hσ ↦ ?_⟩
  have hσM := (mem_absoluteUpperRamificationGroup_iff O).1 hσ M
  rw [ValuationSubring.map_subtype_upperRamificationGroup_decompositionSubgroup hcomap] at hσM
  have hker : σ ∈ (AlgEquiv.restrictNormalHom (F := K) (K₁ := AlgebraicClosure K)
      M.toIntermediateField).ker := Subgroup.mem_bot.1 ((hv u hu).le hσM)
  rwa [M.toIntermediateField.restrictNormalHom_ker] at hker

/-- **The absolute upper filtration converges to `1`.** Let `O` be a valuation subring of
`AlgebraicClosure K` whose trace on `K` is a henselian (for instance complete) discrete valuation
ring. Every neighbourhood of `1` in the Krull topology contains `G_K^u` for all large `u`. -/
theorem eventually_absoluteUpperRamificationGroup_subset {U : Set (Field.absoluteGaloisGroup K)}
    (hU : U ∈ 𝓝 1) :
    ∀ᶠ u in atTop,
      (absoluteUpperRamificationGroup K O u : Set (Field.absoluteGaloisGroup K)) ⊆ U := by
  obtain ⟨M, hMU⟩ := exists_fixingSubgroup_subset_of_mem_nhds_one hU
  filter_upwards [eventually_absoluteUpperRamificationGroup_le_fixingSubgroup O M] with u hu
  exact fun σ hσ ↦ hMU (hu hσ)

/-- **The absolute upper filtration is separated**: when the trace of `O` on `K` is a henselian (for
instance complete) discrete valuation ring, the intersection of all `G_K^u` is trivial. -/
theorem iInf_absoluteUpperRamificationGroup_eq_bot :
    ⨅ u : ℝ, absoluteUpperRamificationGroup K O u = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun σ hσ ↦ ?_
  by_contra hne
  obtain ⟨u, hu⟩ := (eventually_absoluteUpperRamificationGroup_subset O
    (isOpen_compl_singleton.mem_nhds (Ne.symm hne))).exists
  exact hu (Subgroup.mem_iInf.1 hσ u) rfl

end TauCeti
