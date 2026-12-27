/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.CrossedModule.FixedPoints
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.CrossedModule.Braided
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.CrossedModule.HNegOne
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Inflation
public import TauCeti.Topology.Algebra.Group.Basic
public import TauCeti.Topology.Algebra.GroupAction.FixedPoints

/-!
# Inflation and restriction for the cohomology of a crossed module

Let a topological group `G` act compatibly on a crossed module `M : T → H` with `T` discrete.

* **Restriction** to a subgroup `S` of `G` is the map `H^i(G, T → H) → H^i(S, T → H)` induced by
  the inclusion `S → G` and the identity of `M`.
* **Inflation** from the quotient by a normal subgroup `N` is the map
  `H^i(G ⧸ N, Tᴺ → Hᴺ) → H^i(G, T → H)` induced by the projection `G → G ⧸ N` and the inclusion of
  the crossed module of fixed points `Mᴺ → M` (`TauCeti.CrossedModule.fixedPoints`).

Both are defined for `i = -1, 0, 1`, as instances of the functoriality along compatible pairs
(`TauCeti.CrossedModule.hNegOneMap`, `TauCeti.CrossedModule.H0.map`,
`TauCeti.CrossedModule.H1.map`).
They are compatible with the exact sequence

`H⁻¹(G, T → H) → Tᴳ → Hᴳ → H⁰(G, T → H) → H¹(G, T) → H¹(G, H) → H¹(G, T → H)`,

where the maps on the nonabelian terms are the inflation `TauCeti.NonabelianH1.infl` and the
restriction `TauCeti.NonabelianH1.res`. On the fixed points, inflation is the identification
`(Tᴺ)^(G ⧸ N) = Tᴳ` of `FixedPoints.subgroupQuotientEquiv`, and restriction is the inclusion
`Tᴳ ≤ Tˢ` of `FixedPoints.subgroupRes` (and likewise for `H`). For each
of the two maps, a commuting square is proved for every map of the sequence except `Tᴳ → Hᴳ`: that
map is the restriction of the boundary `∂`, so its square holds by definition of the maps on fixed
points and is not stated separately. Inflation in degree `-1` is a
bijection, an inflated class of `H¹(G, T → H)` restricts to the base point of `H¹(N, T → H)`, and
for a symmetric braiding both maps on `H¹` are homomorphisms for the group structures of
`TauCeti.CrossedModule.H1.commGroupOfBraiding`.

For a profinite Galois group `G` these are the inflation and restriction maps of Galois cohomology
with coefficients in a crossed module, such as `[G_sc → G]` for a connected reductive group.

## Main definitions

* `TauCeti.CrossedModule.hNegOneRes`, `TauCeti.CrossedModule.H0.res`,
  `TauCeti.CrossedModule.H1.res`: restriction in degrees `-1`, `0` and `1`.
* `TauCeti.CrossedModule.hNegOneInfl`, `TauCeti.CrossedModule.H0.infl`,
  `TauCeti.CrossedModule.H1.infl`: inflation in degrees `-1`, `0` and `1`.

## Main results

* `TauCeti.CrossedModule.hNegOneInfl_bijective`: inflation in degree `-1` is a bijection.
* `TauCeti.CrossedModule.hNegOneToFixedPoints_hNegOneInfl`,
  `TauCeti.CrossedModule.H0.infl_ofFixedPoints`, `TauCeti.CrossedModule.H0.toH1_infl`,
  `TauCeti.CrossedModule.infl_map_continuousBoundary`, `TauCeti.CrossedModule.H1.infl_ofH1`:
  inflation commutes with the maps of the exact sequence.
* `TauCeti.CrossedModule.hNegOneToFixedPoints_hNegOneRes`,
  `TauCeti.CrossedModule.H0.res_ofFixedPoints`, `TauCeti.CrossedModule.H0.toH1_res`,
  `TauCeti.CrossedModule.res_map_continuousBoundary`, `TauCeti.CrossedModule.H1.res_ofH1`:
  restriction commutes with the maps of the exact sequence.
* `TauCeti.CrossedModule.H1.res_infl`: the restriction to `N` of an inflated class is the base
  point.
* `TauCeti.CrossedModule.H1.res_mul`, `TauCeti.CrossedModule.H1.infl_mul`: for a symmetric
  braiding, restriction and inflation on `H¹` are homomorphisms.

## References

* J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque 257 (1999),
  §1.1–1.2.
* M. Borovoi, *Abelian Galois cohomology of reductive groups*, Mem. Amer. Math. Soc. 626 (1998),
  §3.
* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.2.2 and I.5.8.
-/

public section

namespace TauCeti

open NonabelianH1

namespace CrossedModule

variable {G T H : Type*} [Group G] [Group T] [Group H] [MulDistribMulAction G T]
  {M : CrossedModule T H} (S N : Subgroup G) [N.Normal]

section HNegOne

/-- **Restriction** `H⁻¹(G, T → H) →* H⁻¹(S, T → H)` to a subgroup `S` of `G`. -/
def hNegOneRes : hNegOne G M →* hNegOne S M :=
  hNegOneMap S.subtype (Hom.id M) fun _ _ ↦ by simp [Subgroup.smul_def]

@[simp]
theorem coe_hNegOneRes_apply (t : hNegOne G M) : (hNegOneRes S t : T) = t := by
  simp [hNegOneRes]

/-- Restriction in degree `-1` commutes with the maps `H⁻¹(G, T → H) →* Tᴳ` and
`H⁻¹(S, T → H) →* Tˢ`, restriction on fixed points being the inclusion `Tᴳ ≤ Tˢ`
(`FixedPoints.subgroupRes`). -/
@[simp]
theorem hNegOneToFixedPoints_hNegOneRes (t : hNegOne G M) :
    hNegOneToFixedPoints S M (hNegOneRes S t) =
      FixedPoints.subgroupRes S (hNegOneToFixedPoints G M t) :=
  Subtype.ext (by simp)

variable [MulDistribMulAction G H] [M.IsEquivariant G]

/-- **Inflation** `H⁻¹(G ⧸ N, Tᴺ → Hᴺ) →* H⁻¹(G, T → H)` from the quotient by a normal subgroup
`N`. -/
def hNegOneInfl : hNegOne (G ⧸ N) (fixedPoints N M) →* hNegOne G M :=
  hNegOneMap (QuotientGroup.mk' N) (fixedPointsHom N M) fun _ _ ↦ by simp

@[simp]
theorem coe_hNegOneInfl_apply (t : hNegOne (G ⧸ N) (fixedPoints N M)) :
    (hNegOneInfl N t : T) = ((t : FixedPoints.subgroup N T) : T) := by
  rw [hNegOneInfl, coe_hNegOneMap_apply, fixedPointsHom_left, Subgroup.coe_subtype]

/-- Inflation in degree `-1` is a bijection: both sides are the `G`-fixed points of the kernel of
the boundary. -/
theorem hNegOneInfl_bijective : Function.Bijective (hNegOneInfl (M := M) N) := by
  refine ⟨fun s t hst ↦ Subtype.ext <| Subtype.ext <| by simpa using congrArg Subtype.val hst,
    fun t ↦ ?_⟩
  obtain ⟨ht, hg⟩ := mem_hNegOne_iff.mp t.property
  refine ⟨⟨⟨t, (FixedPoints.mem_subgroup N T _).mpr fun n ↦ (Subgroup.smul_def n _).trans (hg n)⟩,
    mem_hNegOne_iff.mpr ⟨Subtype.ext (by simpa using ht), fun q ↦ ?_⟩⟩,
    Subtype.ext (by simp)⟩
  induction q using QuotientGroup.induction_on with | H g =>
  exact Subtype.ext (by simpa using hg g)

/-- Inflation in degree `-1` commutes with the maps `H⁻¹ →* Tᴳ`, the fixed points of the quotient
action on `Tᴺ` being identified with `Tᴳ`. -/
@[simp]
theorem hNegOneToFixedPoints_hNegOneInfl (t : hNegOne (G ⧸ N) (fixedPoints N M)) :
    hNegOneToFixedPoints G M (hNegOneInfl N t) =
      FixedPoints.subgroupQuotientEquiv (hNegOneToFixedPoints (G ⧸ N) (fixedPoints N M) t) :=
  Subtype.ext (by simp)

end HNegOne

variable [MulDistribMulAction G H] [M.IsEquivariant G] [TopologicalSpace G] [TopologicalSpace T]
  [DiscreteTopology T]

namespace H0

variable [ContinuousSMul G T]

section Res

/-- **Restriction** `H⁰(G, T → H) →* H⁰(S, T → H)` to a subgroup `S` of `G`. -/
def res : H0 G M →* H0 S M :=
  map (ContinuousMonoidHom.subgroupSubtype S) (Hom.id M) (fun _ _ ↦ by simp [Subgroup.smul_def])
    (fun _ _ ↦ by simp [Subgroup.smul_def])

/-- Restriction restricts a representing `0`-cocycle. -/
theorem res_mk (z : ZeroCocycle G M) :
    res S (mk z) =
      mk (ZeroCocycle.map (ContinuousMonoidHom.subgroupSubtype S) (Hom.id M)
        (fun _ _ ↦ by simp [Subgroup.smul_def]) (fun _ _ ↦ by simp [Subgroup.smul_def]) z) :=
  map_mk _ _ _ _ z

/-- Restriction commutes with the maps `Hᴳ →* H⁰(G, T → H)` and `Hˢ →* H⁰(S, T → H)`,
restriction on fixed points being the inclusion `Hᴳ ≤ Hˢ` (`FixedPoints.subgroupRes`). -/
@[simp]
theorem res_ofFixedPoints (h : FixedPoints.subgroup G H) :
    res S (ofFixedPoints G M h) = ofFixedPoints S M (FixedPoints.subgroupRes S h) :=
  map_ofFixedPoints _ _ _ _ h _ (by simp)

/-- Restriction commutes with the maps `H⁰(G, T → H) → H¹(G, T)` and `H⁰(S, T → H) → H¹(S, T)`. -/
@[simp]
theorem toH1_res (x : H0 G M) : toH1 (res S x) = NonabelianH1.res S (toH1 x) := by
  induction x using induction_on with | mk z =>
  rw [res_mk, toH1_mk, toH1_mk, NonabelianH1.res_mk]
  exact congrArg NonabelianH1.mk (Cocycle.ext fun _ ↦ by simp)

end Res

section Infl

/-- **Inflation** `H⁰(G ⧸ N, Tᴺ → Hᴺ) →* H⁰(G, T → H)` from the quotient by a normal subgroup
`N`. -/
def infl : H0 (G ⧸ N) (fixedPoints N M) →* H0 G M :=
  map (QuotientTopGroup.mk N) (fixedPointsHom N M) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

/-- Inflation composes a representing `0`-cocycle with the projection `G → G ⧸ N`. -/
theorem infl_mk (z : ZeroCocycle (G ⧸ N) (fixedPoints N M)) :
    infl N (mk z) =
      mk (ZeroCocycle.map (QuotientTopGroup.mk N) (fixedPointsHom N M)
        (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) z) :=
  map_mk _ _ _ _ z

/-- Inflation commutes with the maps `(Hᴺ)^(G ⧸ N) →* H⁰(G ⧸ N, Tᴺ → Hᴺ)` and `Hᴳ →* H⁰(G, T → H)`,
the fixed points of the quotient action on `Hᴺ` being identified with `Hᴳ`. -/
@[simp]
theorem infl_ofFixedPoints (h : FixedPoints.subgroup (G ⧸ N) (FixedPoints.subgroup N H)) :
    infl N (ofFixedPoints (G ⧸ N) (fixedPoints N M) h) =
      ofFixedPoints G M (FixedPoints.subgroupQuotientEquiv h) :=
  map_ofFixedPoints _ _ _ _ h _ (by simp)

/-- Inflation commutes with the maps `H⁰(G ⧸ N, Tᴺ → Hᴺ) → H¹(G ⧸ N, Tᴺ)` and
`H⁰(G, T → H) → H¹(G, T)`. -/
@[simp]
theorem toH1_infl (x : H0 (G ⧸ N) (fixedPoints N M)) :
    toH1 (infl N x) = NonabelianH1.infl N (toH1 x) := by
  induction x using induction_on with | mk z =>
  rw [infl_mk, toH1_mk, toH1_mk, NonabelianH1.infl_mk]
  exact congrArg NonabelianH1.mk (Cocycle.ext fun _ ↦ by simp)

end Infl

end H0

section Degree1

variable [TopologicalSpace H]

/-- Restriction commutes with the maps `H¹(G, T) → H¹(G, H)` and `H¹(S, T) → H¹(S, H)` given by
the boundary. -/
@[simp]
theorem res_map_continuousBoundary (c : NonabelianH1 G T) :
    NonabelianH1.res S
        (NonabelianH1.map (ContinuousMonoidHom.id G) M.continuousBoundary
          M.continuousBoundary_smul c) =
      NonabelianH1.map (ContinuousMonoidHom.id S) M.continuousBoundary
        M.continuousBoundary_smul (NonabelianH1.res S c) := by
  induction c using NonabelianH1.induction_on with | mk u =>
  simp only [NonabelianH1.res_mk, NonabelianH1.map_mk]
  exact congrArg NonabelianH1.mk (Cocycle.ext fun _ ↦ by simp)

/-- Inflation commutes with the maps `H¹(G ⧸ N, Tᴺ) → H¹(G ⧸ N, Hᴺ)` and `H¹(G, T) → H¹(G, H)`
given by the boundaries. -/
@[simp]
theorem infl_map_continuousBoundary (c : NonabelianH1 (G ⧸ N) (FixedPoints.subgroup N T)) :
    NonabelianH1.infl N
        (NonabelianH1.map (ContinuousMonoidHom.id (G ⧸ N)) (fixedPoints N M).continuousBoundary
          (fixedPoints N M).continuousBoundary_smul c) =
      NonabelianH1.map (ContinuousMonoidHom.id G) M.continuousBoundary
        M.continuousBoundary_smul (NonabelianH1.infl N c) := by
  induction c using NonabelianH1.induction_on with | mk u =>
  simp only [NonabelianH1.infl_mk, NonabelianH1.map_mk]
  exact congrArg NonabelianH1.mk (Cocycle.ext fun _ ↦ by simp)

namespace H1

section Res

/-- **Restriction** `H¹(G, T → H) → H¹(S, T → H)` to a subgroup `S` of `G`. -/
def res : H1 G M → H1 S M :=
  map (ContinuousMonoidHom.subgroupSubtype S) (Hom.id M) (fun _ _ ↦ by simp [Subgroup.smul_def])
    (fun _ _ ↦ by simp [Subgroup.smul_def]) (by simpa using continuous_id)

/-- Restriction restricts a representing `1`-cocycle. -/
theorem res_mk (z : OneCocycle G M) :
    res S (mk z) =
      mk (z.map (ContinuousMonoidHom.subgroupSubtype S) (Hom.id M)
        (fun _ _ ↦ by simp [Subgroup.smul_def]) (fun _ _ ↦ by simp [Subgroup.smul_def])
        (by simpa using continuous_id)) :=
  map_mk _ _ _ _ _ z

/-- Restriction preserves the base point. -/
@[simp]
theorem res_one : res S (1 : H1 G M) = 1 :=
  map_one _ _ _ _ _

/-- Restriction commutes with the maps `H¹(G, H) → H¹(G, T → H)` and `H¹(S, H) → H¹(S, T → H)`. -/
@[simp]
theorem res_ofH1 (c : NonabelianH1 G H) :
    res S (ofH1 c : H1 G M) = ofH1 (NonabelianH1.res S c) := by
  induction c using NonabelianH1.induction_on with | mk f =>
  rw [NonabelianH1.res_mk, ofH1_mk, ofH1_mk, res_mk]
  exact congrArg mk (by ext <;> simp)

end Res

section Infl

/-- **Inflation** `H¹(G ⧸ N, Tᴺ → Hᴺ) → H¹(G, T → H)` from the quotient by a normal subgroup
`N`. -/
def infl : H1 (G ⧸ N) (fixedPoints N M) → H1 G M :=
  map (QuotientTopGroup.mk N) (fixedPointsHom N M) (fun _ _ ↦ by simp)
    (fun _ _ ↦ by simp) (by simpa using continuous_subtypeVal)

/-- Inflation composes a representing `1`-cocycle with the projection `G → G ⧸ N`. -/
theorem infl_mk (z : OneCocycle (G ⧸ N) (fixedPoints N M)) :
    infl N (mk z) =
      mk (z.map (QuotientTopGroup.mk N) (fixedPointsHom N M)
        (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
        (by simpa using continuous_subtypeVal)) :=
  map_mk _ _ _ _ _ z

/-- Inflation preserves the base point. -/
@[simp]
theorem infl_one : infl N (1 : H1 (G ⧸ N) (fixedPoints N M)) = 1 :=
  map_one _ _ _ _ _

/-- Inflation commutes with the maps `H¹(G ⧸ N, Hᴺ) → H¹(G ⧸ N, Tᴺ → Hᴺ)` and
`H¹(G, H) → H¹(G, T → H)`. -/
@[simp]
theorem infl_ofH1 (c : NonabelianH1 (G ⧸ N) (FixedPoints.subgroup N H)) :
    infl N (ofH1 c : H1 (G ⧸ N) (fixedPoints N M)) = ofH1 (NonabelianH1.infl N c) := by
  induction c using NonabelianH1.induction_on with | mk f =>
  rw [NonabelianH1.infl_mk, ofH1_mk, ofH1_mk, infl_mk]
  exact congrArg mk (by ext <;> simp)

/-- The restriction to `N` of a class inflated from `H¹(G ⧸ N, Tᴺ → Hᴺ)` is the base point of
`H¹(N, T → H)`. -/
@[simp]
theorem res_infl (x : H1 (G ⧸ N) (fixedPoints N M)) : res N (infl N x) = 1 := by
  induction x using induction_on with | mk z =>
  rw [infl_mk, res_mk, mk_eq_one_iff]
  -- On `N` the restricted cocycle is the constant pair `(p, u) = (z.cochain 1, z.defect 1 1)`,
  -- with `∂ u = p`; the gauge by the constant map `u⁻¹` trivializes it.
  have hn (n : N) : ((n : G) : G ⧸ N) = 1 := (QuotientGroup.eq_one_iff _).mpr n.property
  have hu : ∀ n : N, (n : G) • (z.defect 1 1 : T) = z.defect 1 1 := fun n ↦
    (Subgroup.smul_def n _).symm.trans
      ((FixedPoints.mem_subgroup N T _).mp (z.defect 1 1).property n)
  have hp : M.boundary (z.defect 1 1) = z.cochain 1 := by
    simpa using congrArg Subtype.val (z.boundary_defect 1 1)
  refine ⟨1, ContinuousMap.const _ (z.defect 1 1 : T)⁻¹, fun n ↦ ?_, fun n m ↦ ?_⟩
  · simp [hn, ← hp]
  · simp [hn, Subgroup.smul_def, hu, ← hp]

end Infl

section Braided

variable [DiscreteTopology H] [ContinuousMul G] [ContinuousSMul G H] (B : M.Braiding)
  [B.IsEquivariant G] [B.IsSymmetric]

/-- For a symmetric braiding, restriction on `H¹` is a homomorphism for the group structures of
`TauCeti.CrossedModule.H1.commGroupOfBraiding`. -/
theorem res_mul (x y : H1 G M) :
    letI := commGroupOfBraiding (G := G) B
    letI := commGroupOfBraiding (G := S) B
    res S (x * y) = res S x * res S y :=
  H1.map_mul B B _ _ _ _ _ (fun _ _ ↦ by simp) x y

/-- For a symmetric braiding, inflation on `H¹` is a homomorphism for the group structures of
`TauCeti.CrossedModule.H1.commGroupOfBraiding`, the braiding of `Mᴺ` being the restriction of
that of `M`. -/
theorem infl_mul (x y : H1 (G ⧸ N) (fixedPoints N M)) :
    letI := commGroupOfBraiding (G := G ⧸ N) (B.fixedPoints N)
    letI := commGroupOfBraiding (G := G) B
    infl N (x * y) = infl N x * infl N y :=
  H1.map_mul (B.fixedPoints N) B _ _ _ _ _ (fun _ _ ↦ by simp) x y

end Braided

end H1

end Degree1

end CrossedModule

end TauCeti
