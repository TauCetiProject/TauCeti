/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Henselian
public import TauCeti.FieldTheory.Galois.Restriction
public import TauCeti.RingTheory.LocalRing.Herbrand.AbsoluteGaloisGroup
public import TauCeti.RingTheory.LocalRing.Herbrand.TransitionFunction
public import TauCeti.RingTheory.DiscreteValuationRing.Herbrand.IntegralClosure
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
import TauCeti.FieldTheory.Galois.FiniteLevel
import TauCeti.GroupTheory.Index.Basic
import TauCeti.RingTheory.DiscreteValuationRing.IntegralClosure.Basic
import TauCeti.RingTheory.IntegralClosure.Action.Basic
import TauCeti.RingTheory.LocalRing.FixedPoints.ResidueField
import TauCeti.RingTheory.LocalRing.RamificationGroup.Graded
import TauCeti.RingTheory.Valuation.Henselian
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# The absolute upper ramification filtration over a henselian discrete valuation ring

Let `K` be a field and `O` a valuation subring of `AlgebraicClosure K` whose trace `A = O ∩ K` is a
henselian discrete valuation ring with perfect residue field; a complete discrete valuation ring is
henselian (Mathlib's instance for `IsAdicComplete`), so this covers every field complete for a
discrete valuation with perfect residue field. Write `G_K^u` for the absolute upper ramification
group `ValuationSubring.absoluteUpperRamificationGroup K O u`, defined through the upper groups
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
(`ValuationSubring.map_restrictNormalHom_upperRamificationGroup_decompositionSubgroup`). Compactness
of the absolute Galois group (`TauCeti.map_restrictNormalHom_iInf_comap`) turns this compatible
family into the **finite projections**: restriction maps `G_K^u` onto `D_M^u` at every finite Galois
level and for every real `u`.

Lifting an element of the first lower group `G_1` of a finite level, which is the upper group at
`φ(1) > 0`, through the finite projections, and detecting the Krull closure at the finite levels
(`TauCeti.mem_topologicalClosure_iff_forall_restrictNormalHom`), shows that the closure `G_K^(0+)`
of the union of the `G_K^w` with `w > 0` is the absolute first ramification group
`ValuationSubring.absoluteFirstRamificationGroup K O`, the set of `σ` whose restriction to every
finite Galois level lies in `G_1`, and that restriction maps it onto every `G_1`. The residue field
being perfect, this is **wild inertia** `P_K`.

The following separation and pro-`p` results need no perfect residue field. Over a henselian
discrete valuation ring each finite level, Galois or not, is a faithful action on a discrete
valuation ring, the integral closure of `A`: its upper groups vanish eventually. Hence `G_K^u` fixes
every finite Galois level for large `u`. Since every neighbourhood of `1` in the Krull topology
contains the restriction kernel of such a level, **`G_K^u` converges to `1`**, and in particular the
`G_K^u` have trivial intersection. Moreover, at each finite level the first lower group `G_1` is a
`p`-group for `p` the residue characteristic, trivial in residue characteristic zero. Hence the
absolute first ramification group is **pro-`p`**, and trivial in residue characteristic zero; when
the residue field is perfect these are statements about wild inertia `P_K`. Over an imperfect
residue field they concern only the elements restricting into every `G_1`, which need not be all of
wild inertia.

Suppose again that the residue field of `A` is perfect. For a field `L` between `K` and a finite
Galois level `M`, the transition function `ψ_{L/K} = φ_{M/L} ∘ ψ_{M/K}` satisfies Serre's
integral formula `ψ_{L/K}(u) = (1 / f) ∫_0^u [Gal(M/K) : Gal(M/K)^t Gal(M/L)] dt`
(`TauCeti.IsLocalRing.herbrandFun_inverseHerbrandFun_eq_integral_div_finrank`). Restriction to `M`
is surjective with kernel inside the subgroup `G_L` of `G_K` fixing `L`, and it maps `G_K^t` onto
`Gal(M/K)^t`, so the preimage of `Gal(M/K)^t Gal(M/L)` is `G_K^t G_L` and the two indices agree
(`ValuationSubring.index_absoluteUpperRamificationGroup_sup_fixingSubgroup`). This gives the
**absolute form of the integral formula**, `ψ_{L/K}(u) = (1 / f) ∫_0^u [G_K : G_K^t G_L] dt`, whose
integrand no longer refers to `M`; at `t = 0` the index `[G_K : G_K^0 G_L]` is the residue degree
`f = f(L/K)`.

## Main results

* `ValuationSubring.map_subtype_upperRamificationGroup_decompositionSubgroup`: over a henselian
  base, the upper filtration of the decomposition group of the prolongation is that of the Galois
  group acting on the integral closure.
* `ValuationSubring.inverseHerbrandFun_decompositionSubgroup` and
  `ValuationSubring.herbrandFun_embeddingSubgroup_subgroupOf`: over a henselian base, the inverse
  Herbrand function of the decomposition group, and the Herbrand function of its subgroup fixing a
  subextension, are those of the Galois groups acting on the integral closure.
* `ValuationSubring.map_restrictNormalHom_upperRamificationGroup_decompositionSubgroup`: Herbrand's
  theorem between two finite Galois levels.
* `ValuationSubring.isPGroup_ramificationGroup_decompositionSubgroup`,
  `ValuationSubring.ramificationGroup_decompositionSubgroup_eq_bot_of_charZero` and
  `ValuationSubring.exists_forall_upperRamificationGroup_decompositionSubgroup_eq_bot`: at a finite
  level the lower groups `G_i` with `i > 0` are `p`-groups, trivial in residue characteristic zero,
  and the upper groups vanish eventually.
* `ValuationSubring.map_restrictNormalHom_absoluteUpperRamificationGroup`: restriction maps `G_K^u`
  onto the upper group of every finite Galois level.
* `ValuationSubring.map_restrictNormalHom_absoluteFirstRamificationGroup`: over a perfect residue
  field, restriction maps the absolute first ramification group onto `G_1` at every finite Galois
  level.
* `ValuationSubring.topologicalClosure_iSup_absoluteUpperRamificationGroup`: over a perfect residue
  field, `G_K^(0+)` is the absolute first ramification group, that is wild inertia.
* `ValuationSubring.mem_absoluteUpperRamificationGroup_iff_of_cofinal`: membership in `G_K^u` is
  decided on any cofinal family of finite Galois levels.
* `ValuationSubring.eventually_absoluteUpperRamificationGroup_subset`: every neighbourhood of `1`
  contains `G_K^u` for all large `u`.
* `ValuationSubring.iInf_absoluteUpperRamificationGroup_eq_bot`: the `G_K^u` have trivial
  intersection.
* `ValuationSubring.isProP_absoluteFirstRamificationGroup`: the absolute first ramification group is
  pro-`p`, for `p` the residue characteristic.
* `ValuationSubring.absoluteFirstRamificationGroup_eq_bot_of_charZero`: the absolute first
  ramification group is trivial in residue characteristic zero.
* `ValuationSubring.index_absoluteUpperRamificationGroup_sup_fixingSubgroup`: over a perfect
  residue field, `[G_K : G_K^t G_L]` is the corresponding index at any finite Galois level
  containing `L`.
* `ValuationSubring.index_absoluteUpperRamificationGroup_zero_sup_fixingSubgroup_eq_finrank`: over
  a perfect residue field, `[G_K : G_K^0 G_L]` is the residue degree `f(L/K)`.
* `ValuationSubring.herbrandFun_inverseHerbrandFun_eq_integral_index_sup_fixingSubgroup` and its
  `_div_finrank` form: over a perfect residue field, the absolute form of Serre's integral formula
  for `ψ_{L/K}`.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter IV, §3, Proposition 14, and Chapter IV, §1,
  Proposition 2, for the lower numbering of a subgroup, `H_i = G_i ∩ H`, used in the integral
  formula for `ψ_{L/K}`.
* J.-P. Serre, *Sur les corps locaux à corps résiduel algébriquement clos*, Bull. Soc. Math.
  France 89 (1961), n° 3.1, the paragraph after Proposition 3, for the upper filtration of an
  infinite Galois extension as the limit of the finite ones, and n° 3.1, Proposition 4 and the
  remark after it (p. 128), for the integral formula for `ψ_{L/K}`, stated there for totally
  ramified extensions.
-/

public section

noncomputable section

open IsLocalRing TauCeti TauCeti.IsLocalRing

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

/-- Over a henselian valuation subring `A` of `K`, the inverse Herbrand function of the
decomposition group of a prolongation `B` of `A` to an algebraic extension `N`, acting on `B`, is
that of `N ≃ₐ[K] N` acting on the integral closure of `A` in `N`. -/
theorem inverseHerbrandFun_decompositionSubgroup [IsLocalRing (integralClosure A N)]
    (hB : B.comap (algebraMap K N) = A) (u : ℝ) :
    inverseHerbrandFun (B.decompositionSubgroup K) B u =
      inverseHerbrandFun (N ≃ₐ[K] N) (integralClosure A N) u :=
  have hD := B.decompositionSubgroup_eq_top_of_comap_eq hB
  inverseHerbrandFun_eq_of_ramificationGroup_eq_comap
    ⟨Subtype.val_injective, fun σ ↦ ⟨⟨σ, hD ▸ Subgroup.mem_top σ⟩, rfl⟩⟩
    (ramificationGroup_decompositionSubgroup_eq_comap hB) u

/-- Over a henselian valuation subring `A` of `K`, the Herbrand function of the subgroup of the
decomposition group of a prolongation `B` of `A` to an algebraic extension `N` fixing a subextension
`F`, acting on `B`, is that of `N ≃ₐ[F] N` acting on the integral closure of `A` in `N`. -/
theorem herbrandFun_embeddingSubgroup_subgroupOf [IsLocalRing (integralClosure A N)]
    (hB : B.comap (algebraMap K N) = A)
    (F : Type*) [Field F] [Algebra K F] [Algebra F N] [IsScalarTower K F N] [Algebra A F]
    [IsScalarTower A F N] (v : ℝ) :
    herbrandFun ((embeddingSubgroup K F N).subgroupOf (B.decompositionSubgroup K)) B v =
      herbrandFun (N ≃ₐ[F] N) (integralClosure A N) v := by
  have hD : embeddingSubgroup K F N ≤ B.decompositionSubgroup K := by
    rw [B.decompositionSubgroup_eq_top_of_comap_eq hB]
    exact fun _ _ ↦ Subgroup.mem_top _
  let e := (algEquivEquivEmbeddingSubgroup K F N).trans (Subgroup.subgroupOfEquivOfLe hD).symm
  refine (herbrandFun_eq_of_ramificationGroup_eq_comap (φ := e.toMonoidHom) e.bijective
    (ramificationGroup_eq_comap_of_ringEquiv (S := integralClosure A N) (T := B)
      (e := (RingEquiv.subringCongr (B.toSubring_eq_integralClosure_of_comap_eq hB) :
        B ≃+* integralClosure A N).symm) fun g x ↦ Subtype.ext ?_) v).symm
  -- both sides apply `g` to the same element of `N`
  exact (DFunLike.congr_fun (coe_algEquivEquivEmbeddingSubgroup_apply K F N g) (x : N)).symm

section FiniteLevel

variable [FiniteDimensional K N] [IsDiscreteValuationRing A]

/-- **At a finite level the lower groups `G_i` with `i > 0` are `p`-groups.** Let `A` be a
henselian discrete valuation subring of `K` whose residue field has characteristic `p`, and `B` a
prolongation of `A` to a finite extension `N`. For `i > 0`, the lower ramification group `G_i` of
the decomposition group of `B`, acting on `B`, is a `p`-group. No hypothesis on the residue
extension is needed, and `N / K` need not be normal or separable. -/
theorem isPGroup_ramificationGroup_decompositionSubgroup (hB : B.comap (algebraMap K N) = A)
    (p : ℕ) [CharP (ResidueField A) p] {i : ℤ} (hi : 0 < i) :
    IsPGroup p (ramificationGroup (B.decompositionSubgroup K) B i) := by
  have := TauCeti.integralClosure.isDiscreteValuationRing A K N
  have : FaithfulSMul A N := .trans A K N
  have : FaithfulSMul A (integralClosure A N) := .tower_bot A _ N
  have : CharP (ResidueField (integralClosure A N)) p :=
    charP_of_injective_algebraMap (algebraMap (ResidueField A) _).injective p
  rw [ramificationGroup_decompositionSubgroup_eq_comap hB]
  exact (isPGroup_ramificationGroup (N ≃ₐ[K] N) (integralClosure A N) p hi).comap_subtype

/-- **At a finite level `G_i` is trivial for `i > 0` in residue characteristic zero.** Let `A` be a
henselian discrete valuation subring of `K` whose residue field has characteristic zero, and `B` a
prolongation of `A` to a finite extension `N`. For `i > 0`, the lower ramification group `G_i` of
the decomposition group of `B`, acting on `B`, is trivial. -/
theorem ramificationGroup_decompositionSubgroup_eq_bot_of_charZero
    (hB : B.comap (algebraMap K N) = A) [CharZero (ResidueField A)] {i : ℤ} (hi : 0 < i) :
    ramificationGroup (B.decompositionSubgroup K) B i = ⊥ := by
  have := TauCeti.integralClosure.isDiscreteValuationRing A K N
  have : FaithfulSMul A N := .trans A K N
  have : FaithfulSMul A (integralClosure A N) := .tower_bot A _ N
  have : CharZero (ResidueField (integralClosure A N)) :=
    charZero_of_injective_algebraMap (algebraMap (ResidueField A) _).injective
  rw [ramificationGroup_decompositionSubgroup_eq_comap hB,
    ramificationGroup_eq_bot_of_charZero hi
      (iInf_ramificationGroup_eq_bot (N ≃ₐ[K] N) (integralClosure A N)),
    MonoidHom.comap_bot, Subgroup.ker_subtype]

/-- **At a finite level the upper ramification groups vanish eventually.** Let `A` be a henselian
discrete valuation subring of `K`, and `B` a prolongation of `A` to a finite extension `N`. The
upper ramification groups of the decomposition group of `B`, acting on `B`, are trivial from some
index on. -/
theorem exists_forall_upperRamificationGroup_decompositionSubgroup_eq_bot
    (hB : B.comap (algebraMap K N) = A) :
    ∃ v : ℝ, ∀ w : ℝ, v ≤ w → upperRamificationGroup (B.decompositionSubgroup K) B w = ⊥ := by
  have := TauCeti.integralClosure.isDiscreteValuationRing A K N
  obtain ⟨v, hv⟩ := exists_forall_upperRamificationGroup_eq_bot (N ≃ₐ[K] N) (integralClosure A N)
  refine ⟨v, fun w hw ↦ ?_⟩
  rw [← Subgroup.map_eq_bot_iff_of_injective _ (Subgroup.subtype_injective _),
    map_subtype_upperRamificationGroup_decompositionSubgroup hB, hv w hw]

end FiniteLevel

section FiniteGaloisLevels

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
      (IntermediateField.inclusion
        ((FiniteGaloisIntermediateField.le_iff M N).mp hMN)).restrictNormalHom =
    (upperRamificationGroup ((O.comap (algebraMap M Ω)).decompositionSubgroup K)
          (O.comap (algebraMap M Ω)) u).map
        ((O.comap (algebraMap M Ω)).decompositionSubgroup K).subtype := by
  set A := O.comap (algebraMap K Ω)
  have := TauCeti.integralClosure.isDiscreteValuationRing A K M
  have := TauCeti.integralClosure.isDiscreteValuationRing A K N
  rw [map_subtype_upperRamificationGroup_decompositionSubgroup (A := A) O.comap_comap_algebraMap,
    map_subtype_upperRamificationGroup_decompositionSubgroup (A := A) O.comap_comap_algebraMap]
  -- read `N` as an `M`-algebra through the inclusion, as Herbrand's theorem for field towers needs
  let ι : M.toIntermediateField →ₐ[K] N.toIntermediateField :=
    IntermediateField.inclusion ((FiniteGaloisIntermediateField.le_iff M N).1 hMN)
  let _ : Algebra M.toIntermediateField N.toIntermediateField := ι.toRingHom.toAlgebra
  have : IsScalarTower K M.toIntermediateField N.toIntermediateField :=
    .of_algebraMap_eq fun x ↦ (ι.commutes x).symm
  have hι : IntermediateField.inclusion ((FiniteGaloisIntermediateField.le_iff M N).1 hMN) =
      IsScalarTower.toAlgHom K M.toIntermediateField N.toIntermediateField :=
    AlgHom.ext fun _ ↦ rfl
  -- the residue extension of the integral closure is finite, hence separable over a perfect field
  have : FaithfulSMul A N := .trans A K N
  have : FaithfulSMul A (integralClosure A N) := .tower_bot A _ N
  have : Module.Finite A (integralClosure A N) :=
    IsIntegralClosure.finite A K N (integralClosure A N)
  rw [hι, AlgHom.restrictNormalHom_toAlgHom]
  exact map_restrictNormalHom_upperRamificationGroup_integralClosure A M.toIntermediateField u

end FiniteGaloisLevels

section Separation

variable {K : Type*} [Field K] (O : ValuationSubring (AlgebraicClosure K))
  [IsDiscreteValuationRing (O.comap (algebraMap K (AlgebraicClosure K)))]
  [HenselianRing (O.comap (algebraMap K (AlgebraicClosure K)))
    (maximalIdeal (O.comap (algebraMap K (AlgebraicClosure K))))]

/-- **`G_K^u` eventually fixes every finite Galois level.** If the trace of `O` on `K` is a
henselian (for instance complete) discrete valuation ring, then for every finite Galois
intermediate field `M` the group `G_K^u` lies in the kernel of restriction to `M` for all large
`u`: at that level the upper ramification groups vanish from some index on. -/
theorem eventually_absoluteUpperRamificationGroup_le_ker_restrictNormalHom
    (M : FiniteGaloisIntermediateField K (AlgebraicClosure K)) :
    ∀ᶠ u in Filter.atTop, absoluteUpperRamificationGroup K O u ≤
      (AlgEquiv.restrictNormalHom M : Field.absoluteGaloisGroup K →* Gal(M/K)).ker := by
  obtain ⟨v, hv⟩ := exists_forall_upperRamificationGroup_decompositionSubgroup_eq_bot
    (O.comap_comap_algebraMap (K := K) (M := M))
  refine Filter.eventually_atTop.mpr ⟨v, fun u hu σ hσ ↦ ?_⟩
  have hσM := (mem_absoluteUpperRamificationGroup_iff O).mp hσ M
  rwa [hv u hu, Subgroup.map_bot, Subgroup.mem_bot] at hσM

/-- **The absolute upper filtration converges to `1`.** If the trace of `O` on `K` is a henselian
(for instance complete) discrete valuation ring, every neighbourhood of `1` in the Krull topology
contains `G_K^u` for all large `u`: it contains the restriction kernel of some finite Galois level,
which `G_K^u` eventually lies in. -/
theorem eventually_absoluteUpperRamificationGroup_subset {U : Set (Field.absoluteGaloisGroup K)}
    (hU : U ∈ nhds 1) :
    ∀ᶠ u in Filter.atTop,
      (absoluteUpperRamificationGroup K O u : Set (Field.absoluteGaloisGroup K)) ⊆ U := by
  obtain ⟨M, hMU⟩ := exists_ker_restrictNormalHom_subset (L := AlgebraicClosure K) hU
  filter_upwards [eventually_absoluteUpperRamificationGroup_le_ker_restrictNormalHom O M]
    with u hu
  exact fun σ hσ ↦ hMU (hu hσ)

/-- **The absolute upper filtration has trivial intersection.** If the trace of `O` on `K` is a
henselian (for instance complete) discrete valuation ring, the intersection of all the absolute
upper ramification groups `G_K^u` is trivial: an element in all of them restricts trivially to
every finite Galois level, where the upper groups vanish eventually. -/
theorem iInf_absoluteUpperRamificationGroup_eq_bot :
    ⨅ u : ℝ, absoluteUpperRamificationGroup K O u = ⊥ := by
  refine eq_bot_iff.mpr fun σ hσ ↦ Subgroup.mem_bot.mpr <|
    eq_one_of_forall_restrictNormalHom_eq_one fun M ↦ ?_
  obtain ⟨u, hu⟩ := (eventually_absoluteUpperRamificationGroup_le_ker_restrictNormalHom O M).exists
  exact hu (Subgroup.mem_iInf.mp hσ u)

/-- **The absolute first ramification group is pro-`p`.** If the trace of `O` on `K` is a henselian
(for instance complete) discrete valuation ring whose residue field has characteristic `p`, then the
absolute first ramification group is pro-`p` in the Krull topology: its image at every finite Galois
level lies in the first lower ramification group `G_1`, a `p`-group. When the residue field is
perfect, this says that wild inertia `P_K` is pro-`p`. For `p = 0` the predicate is vacuous;
see `ValuationSubring.absoluteFirstRamificationGroup_eq_bot_of_charZero` for the content in that
case. -/
theorem isProP_absoluteFirstRamificationGroup (p : ℕ)
    [CharP (ResidueField (O.comap (algebraMap K (AlgebraicClosure K)))) p] :
    IsProP p (absoluteFirstRamificationGroup K O) := by
  rw [O.absoluteFirstRamificationGroup_def]
  exact isProP_iInf_comap_restrictNormalHom (L := AlgebraicClosure K) _ fun M ↦
    (isPGroup_ramificationGroup_decompositionSubgroup O.comap_comap_algebraMap p zero_lt_one).map _

/-- **The absolute first ramification group is trivial in residue characteristic zero.** If the
trace of `O` on `K` is a henselian (for instance complete) discrete valuation ring whose residue
field has characteristic zero, then the absolute first ramification group, here wild inertia `P_K`,
is trivial: every finite Galois level has trivial first lower ramification group `G_1`. -/
theorem absoluteFirstRamificationGroup_eq_bot_of_charZero
    [CharZero (ResidueField (O.comap (algebraMap K (AlgebraicClosure K))))] :
    absoluteFirstRamificationGroup K O = ⊥ := by
  refine eq_bot_iff.mpr fun σ hσ ↦ Subgroup.mem_bot.mpr <|
    eq_one_of_forall_restrictNormalHom_eq_one fun M ↦ ?_
  have hσM := O.mem_absoluteFirstRamificationGroup_iff.mp hσ M
  rwa [ramificationGroup_decompositionSubgroup_eq_bot_of_charZero O.comap_comap_algebraMap
      zero_lt_one, Subgroup.map_bot, Subgroup.mem_bot] at hσM

end Separation

variable {K : Type*} [Field K] (O : ValuationSubring (AlgebraicClosure K))
  [IsDiscreteValuationRing (O.comap (algebraMap K (AlgebraicClosure K)))]
  [HenselianRing (O.comap (algebraMap K (AlgebraicClosure K)))
    (maximalIdeal (O.comap (algebraMap K (AlgebraicClosure K))))]
  [PerfectField (ResidueField (O.comap (algebraMap K (AlgebraicClosure K))))]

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

/-- **The finite projections of the absolute first ramification group.** Let `O` be a valuation
subring of `AlgebraicClosure K` whose trace on `K` is a henselian (for instance complete) discrete
valuation ring with perfect residue field. Then for every finite Galois intermediate field `M`,
restriction maps the absolute first ramification group onto the first lower ramification group
`G_1` of the decomposition group of `O ∩ M` (here all of `Gal(M/K)`) acting on `O ∩ M`: that group
is the upper group at `φ(1) > 0`, the image of `G_K^(φ(1))`. -/
@[simp]
theorem map_restrictNormalHom_absoluteFirstRamificationGroup
    (M : FiniteGaloisIntermediateField K (AlgebraicClosure K)) :
    (absoluteFirstRamificationGroup K O).map
        (AlgEquiv.restrictNormalHom (F := K) (K₁ := AlgebraicClosure K) M.toIntermediateField) =
      (ramificationGroup
          ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K)
          (O.comap (algebraMap M (AlgebraicClosure K))) 1).map
        ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K).subtype := by
  set D := (O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K
  set B := O.comap (algebraMap M (AlgebraicClosure K))
  have hw : 0 < herbrandFun D B 1 := (herbrandFun_pos_iff D B).2 one_pos
  refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr fun σ hσ ↦
    O.mem_absoluteFirstRamificationGroup_iff.mp hσ M) ?_
  have hG₁ := map_restrictNormalHom_absoluteUpperRamificationGroup O M (herbrandFun D B 1)
  rw [upperRamificationGroup_herbrandFun_one] at hG₁
  exact hG₁ ▸
    Subgroup.map_mono (O.absoluteUpperRamificationGroup_le_absoluteFirstRamificationGroup hw)

/-- **`G_K^(0+)` is wild inertia.** Let `O` be a valuation subring of `AlgebraicClosure K` whose
trace on `K` is a henselian (for instance complete) discrete valuation ring with perfect residue
field. Then the closure in the Krull topology of the union of the `G_K^w` with `w > 0` is the
absolute first ramification group, which over a perfect residue field is wild inertia: the set of
`σ` whose restriction to every finite Galois intermediate field `M` lies in the image of the first
lower ramification group `G_1` of the decomposition group of `O ∩ M`. -/
theorem topologicalClosure_iSup_absoluteUpperRamificationGroup :
    (⨆ w : Set.Ioi (0 : ℝ), absoluteUpperRamificationGroup K O w).topologicalClosure =
      absoluteFirstRamificationGroup K O := by
  refine le_antisymm (topologicalClosure_iSup_absoluteUpperRamificationGroup_le O) fun σ hσ ↦ ?_
  refine mem_topologicalClosure_iff_forall_restrictNormalHom.mpr fun M ↦ ?_
  set D := (O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K
  set B := O.comap (algebraMap M (AlgebraicClosure K))
  -- at this level the first lower group is the upper group at `w = φ(1) > 0`, and every element of
  -- it is the restriction of an element of `G_K^w`
  set w := herbrandFun D B 1
  have hw : 0 < w := (herbrandFun_pos_iff D B).2 one_pos
  have hσM : AlgEquiv.restrictNormalHom M.toIntermediateField σ ∈
      (upperRamificationGroup D B w).map D.subtype := by
    rw [upperRamificationGroup_herbrandFun_one]
    exact O.mem_absoluteFirstRamificationGroup_iff.mp hσ M
  rw [← map_restrictNormalHom_absoluteUpperRamificationGroup O M w] at hσM
  exact Subgroup.map_mono (le_iSup_of_le (⟨w, hw⟩ : Set.Ioi (0 : ℝ)) le_rfl) hσM

/-- **Membership in `G_K^u` is decided on a cofinal family of finite Galois levels.** Let `O` be a
valuation subring of `Kᵃˡᵍ` whose trace on `K` is a henselian discrete valuation ring with perfect
residue field. If every finite Galois level lies in some member of the family `F`, then `σ` lies
in `G_K^u` if and only if, for every `i`, its restriction to `F i` lies in the upper ramification
group `D^u` of the decomposition group `D` of `O ∩ F i`. -/
theorem mem_absoluteUpperRamificationGroup_iff_of_cofinal {ι : Type*}
    (F : ι → FiniteGaloisIntermediateField K (AlgebraicClosure K)) (hF : ∀ M, ∃ i, M ≤ F i)
    {u : ℝ} {σ : Field.absoluteGaloisGroup K} :
    σ ∈ absoluteUpperRamificationGroup K O u ↔
      ∀ i, AlgEquiv.restrictNormalHom (F i) σ ∈
        (upperRamificationGroup
            ((O.comap (algebraMap (F i) (AlgebraicClosure K))).decompositionSubgroup K)
            (O.comap (algebraMap (F i) (AlgebraicClosure K))) u).map
          ((O.comap (algebraMap (F i) (AlgebraicClosure K))).decompositionSubgroup K).subtype := by
  rw [mem_absoluteUpperRamificationGroup_iff]
  refine ⟨fun h i ↦ h (F i), fun h M ↦ ?_⟩
  obtain ⟨i, hi⟩ := hF M
  -- by Herbrand's theorem, restriction carries the upper group at `F i ⊇ M` onto the one at `M`
  rw [← map_restrictNormalHom_upperRamificationGroup_decompositionSubgroup O hi u,
    ← IntermediateField.restrictNormalHom_inclusion
      ((FiniteGaloisIntermediateField.le_iff M (F i)).mp hi) σ]
  exact Subgroup.mem_map_of_mem _ (h i)

section IntegralFormula

variable (M : FiniteGaloisIntermediateField K (AlgebraicClosure K))
  {L : IntermediateField K (AlgebraicClosure K)} (hLM : L ≤ M.toIntermediateField)

/-- **`[G_K : G_K^t G_L]` is computed at any finite Galois level containing `L`.** Let `O` be a
valuation subring of `AlgebraicClosure K` whose trace on `K` is a henselian (for instance complete)
discrete valuation ring with perfect residue field, and let `L ≤ M` with `M` finite Galois. Then for
every real `t`, the index in `G_K` of the join of `G_K^t` with the subgroup `G_L` fixing `L` is the
index of the join of the upper ramification group `D_M^t` with the subgroup `Gal(M/L)` fixing `L`,
in the decomposition group `D_M` of `O ∩ M` (here all of `Gal(M/K)`) acting on `O ∩ M`. -/
theorem index_absoluteUpperRamificationGroup_sup_fixingSubgroup (t : ℝ) :
    (absoluteUpperRamificationGroup K O t ⊔ L.fixingSubgroup).index =
      (upperRamificationGroup
          ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K)
          (O.comap (algebraMap M (AlgebraicClosure K))) t ⊔
        (IntermediateField.restrict hLM).fixingSubgroup.subgroupOf
          ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K)).index := by
  set D := (O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K
  have hD : D = ⊤ := decompositionSubgroup_eq_top_of_comap_eq O.comap_comap_algebraMap
  -- `G_L` is the preimage of `Gal(M/L)` under the surjective restriction to `M`
  have hL : L.fixingSubgroup = (IntermediateField.restrict hLM).fixingSubgroup.comap
      (AlgEquiv.restrictNormalHom (F := K) (K₁ := AlgebraicClosure K) M.toIntermediateField) := by
    rw [← IntermediateField.fixingSubgroup_lift, IntermediateField.lift_restrict]
  -- `G_K = Field.absoluteGaloisGroup K` is a `def` wrapping `Gal(AlgebraicClosure K/K)`, and `hL`,
  -- the surjectivity of restriction and the finite projection are stated on the latter: `rw` with
  -- them fails its motive check at that unfolding, so the steps are chained by `congrArg`, with the
  -- domain of the restriction forced to `G_K` in `Subgroup.index_sup_comap_of_surjective`
  refine (congrArg (fun H ↦ (absoluteUpperRamificationGroup K O t ⊔ H).index) hL).trans <|
    (Subgroup.index_sup_comap_of_surjective (G := Field.absoluteGaloisGroup K)
      (AlgEquiv.restrictNormalHom_surjective _) _ _).trans <|
    (congrArg (fun H ↦ (H ⊔ (IntermediateField.restrict hLM).fixingSubgroup).index)
      (map_restrictNormalHom_absoluteUpperRamificationGroup O M t)).trans ?_
  -- `D = ⊤`, so a subgroup of `D` has the same index as its image in `Gal(M/K)`
  symm
  rw [← mul_one (Subgroup.index _), ← Subgroup.index_eq_one.mpr hD, ← Subgroup.index_map_subtype,
    Subgroup.map_sup, Subgroup.subgroupOf_map_subtype,
    inf_of_le_left (_root_.le_top.trans_eq hD.symm)]

/-- The index in `G_K` of the join of the inertia group `G_K^0` with `G_L` is the index of the join
of the lower ramification group `D_0` with `Gal(M/L)` in the decomposition group `D_M` of
`O ∩ M`. -/
private theorem index_absoluteUpperRamificationGroup_zero_sup_fixingSubgroup :
    (absoluteUpperRamificationGroup K O 0 ⊔ L.fixingSubgroup).index =
      (ramificationGroup ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K)
          (O.comap (algebraMap M (AlgebraicClosure K))) 0 ⊔
        (IntermediateField.restrict hLM).fixingSubgroup.subgroupOf
          ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K)).index := by
  rw [index_absoluteUpperRamificationGroup_sup_fixingSubgroup O M hLM, upperRamificationGroup_zero]

/-- **The normalizing index is the residue degree.** In the setting of
`ValuationSubring.index_absoluteUpperRamificationGroup_sup_fixingSubgroup`, the index in `G_K` of
the join of the inertia group `G_K^0` with `G_L` is the residue degree `f(L/K)`: the degree over the
residue field of `O ∩ K` of the residue field of the integer ring of `L`, read as the fixed ring of
`Gal(M/L)` in `O ∩ M`. -/
theorem index_absoluteUpperRamificationGroup_zero_sup_fixingSubgroup_eq_finrank :
    (absoluteUpperRamificationGroup K O 0 ⊔ L.fixingSubgroup).index =
      Module.finrank
        (ResidueField ((O.comap (algebraMap M (AlgebraicClosure K))).comap (algebraMap K M)))
        (ResidueField (FixedPoints.subalgebra
          ((O.comap (algebraMap M (AlgebraicClosure K))).comap (algebraMap K M))
          (O.comap (algebraMap M (AlgebraicClosure K)))
          ((IntermediateField.restrict hLM).fixingSubgroup.subgroupOf
            ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K)))) := by
  set B := O.comap (algebraMap M (AlgebraicClosure K))
  set A := B.comap (algebraMap K M)
  set D := B.decompositionSubgroup K
  have hA : A = O.comap (algebraMap K (AlgebraicClosure K)) := O.comap_comap_algebraMap
  have hD : D = ⊤ := decompositionSubgroup_eq_top_of_comap_eq hA
  have : PerfectField (ResidueField A) := hA ▸ inferInstance
  -- the `D`-invariants of `M` are `K`, as `D` is all of `Gal(M/K)`, so those of `O ∩ M` are `O ∩ K`
  have : Algebra.IsInvariant K M D :=
    ⟨fun x hx ↦ Algebra.IsInvariant.isInvariant (G := Gal(M/K)) x fun σ ↦
      (Subgroup.smul_def _ x).symm.trans (hx ⟨σ, hD ▸ Subgroup.mem_top σ⟩)⟩
  have : Algebra.IsInvariant A B D := isInvariant_comap_of_coe_smul B fun g x ↦ by
    rw [coe_decompositionSubgroup_smul, Subgroup.smul_def, AlgEquiv.smul_def]
  have : Algebra.IsIntegral A B := Algebra.IsInvariant.isIntegral A B D
  have := isSeparable_residueField_fixedPoints_subalgebra_of_perfectField A B
    ((IntermediateField.restrict hLM).fixingSubgroup.subgroupOf D)
  rw [index_absoluteUpperRamificationGroup_zero_sup_fixingSubgroup O M hLM,
    index_ramificationGroup_zero_sup_eq_finrank A]

/-- **The integral formula for `ψ_{L/K}`, normalized absolute form.** Let `O` be a valuation
subring of `AlgebraicClosure K` whose trace on `K` is a henselian (for instance complete) discrete
valuation ring with perfect residue field, let `L ≤ M` with `M` finite Galois, and let
`ψ_{L/K} = φ_{M/L} ∘ ψ_{M/K}` be the transition function of `L/K` computed at `M`, for
`Gal(M/L) ≤ D_M` with `D_M` the decomposition group of `O ∩ M` (here all of `Gal(M/K)`) acting on
`O ∩ M`. Then

`ψ_{L/K}(u) = ∫_0^u [G_K : G_K^t G_L] / [G_K : G_K^0 G_L] dt`

for every real `u`, where `G_L` is the subgroup of `G_K` fixing `L`: the integrand does not depend
on `M`. The normalizing index is the residue degree `f(L/K)`
(`ValuationSubring.index_absoluteUpperRamificationGroup_zero_sup_fixingSubgroup_eq_finrank`), which
gives Serre's form
`ValuationSubring.herbrandFun_inverseHerbrandFun_eq_integral_index_sup_fixingSubgroup_div_finrank`.
-/
theorem herbrandFun_inverseHerbrandFun_eq_integral_index_sup_fixingSubgroup (u : ℝ) :
    herbrandFun ((IntermediateField.restrict hLM).fixingSubgroup.subgroupOf
          ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K))
        (O.comap (algebraMap M (AlgebraicClosure K)))
        (inverseHerbrandFun ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K)
          (O.comap (algebraMap M (AlgebraicClosure K))) u) =
      ∫ t in (0 : ℝ)..u, ((absoluteUpperRamificationGroup K O t ⊔ L.fixingSubgroup).index : ℝ) /
        (absoluteUpperRamificationGroup K O 0 ⊔ L.fixingSubgroup).index := by
  rw [herbrandFun_inverseHerbrandFun_eq_integral,
    index_absoluteUpperRamificationGroup_zero_sup_fixingSubgroup O M hLM]
  simp only [index_absoluteUpperRamificationGroup_sup_fixingSubgroup O M hLM]

/-- **Serre's integral formula for `ψ_{L/K}`, absolute form.** Let `O` be a valuation subring of
`AlgebraicClosure K` whose trace on `K` is a henselian (for instance complete) discrete valuation
ring with perfect residue field, let `L ≤ M` with `M` finite Galois, and let
`ψ_{L/K} = φ_{M/L} ∘ ψ_{M/K}` be the transition function of `L/K` computed at `M`, for
`Gal(M/L) ≤ D_M` with `D_M` the decomposition group of `O ∩ M` (here all of `Gal(M/K)`) acting on
`O ∩ M`. Then

`ψ_{L/K}(u) = (1 / f) ∫_0^u [G_K : G_K^t G_L] dt`

for every real `u`, where `G_L` is the subgroup of `G_K` fixing `L` and `f = f(L/K)` is the degree
over the residue field of `O ∩ K` of the residue field of the integer ring of `L`, read as the fixed
ring of `Gal(M/L)` in `O ∩ M`.

See Serre, *Sur les corps locaux à corps résiduel algébriquement clos*, n° 3.1, Proposition 4 and
the remark after it (p. 128), where the formula is stated for totally ramified extensions. -/
theorem herbrandFun_inverseHerbrandFun_eq_integral_index_sup_fixingSubgroup_div_finrank (u : ℝ) :
    herbrandFun ((IntermediateField.restrict hLM).fixingSubgroup.subgroupOf
          ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K))
        (O.comap (algebraMap M (AlgebraicClosure K)))
        (inverseHerbrandFun ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K)
          (O.comap (algebraMap M (AlgebraicClosure K))) u) =
      ∫ t in (0 : ℝ)..u, ((absoluteUpperRamificationGroup K O t ⊔ L.fixingSubgroup).index : ℝ) /
        Module.finrank
          (ResidueField ((O.comap (algebraMap M (AlgebraicClosure K))).comap (algebraMap K M)))
          (ResidueField (FixedPoints.subalgebra
            ((O.comap (algebraMap M (AlgebraicClosure K))).comap (algebraMap K M))
            (O.comap (algebraMap M (AlgebraicClosure K)))
            ((IntermediateField.restrict hLM).fixingSubgroup.subgroupOf
              ((O.comap (algebraMap M (AlgebraicClosure K))).decompositionSubgroup K)))) := by
  rw [herbrandFun_inverseHerbrandFun_eq_integral_index_sup_fixingSubgroup O M hLM,
    index_absoluteUpperRamificationGroup_zero_sup_fixingSubgroup_eq_finrank O M hLM]

end IntegralFormula

end ValuationSubring
