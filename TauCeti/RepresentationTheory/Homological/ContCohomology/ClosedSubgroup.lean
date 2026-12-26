/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Topology.FilteredColimits
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CompactDiscrete
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Functoriality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialGroup
public import TauCeti.Topology.Algebra.Group.Profinite.Basic
public import TauCeti.Topology.Separation.ZeroDimensional
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
import Mathlib.Topology.Separation.Connected

/-!
# The cohomology of a closed subgroup as a colimit over the open subgroups containing it

Let `G` be a profinite group, `X` a smooth discrete representation of `G` (a discrete module with
continuous action), and `H ≤ G` a closed subgroup. Then `H` is the intersection of the open
subgroups `V` containing it, and the continuous cohomology of `H` is the filtered colimit of the
cohomology of those `V`:

```text
Hⁿ(H, X) = colim_{H ≤ V open} Hⁿ(V, X).
```

This file proves that description in every degree, on Mathlib's canonical carrier
`continuousCohomology n`, first elementwise:

* **surjectivity**: every class of `Hⁿ(H, X)` is the restriction of a class of `Hⁿ(V, X)` for some
  open `V ⊇ H`;
* **injectivity**: a class of `Hⁿ(G, X)` restricting to zero on `H` restricts to zero on some open
  `V ⊇ H`. Applied with an open subgroup in place of `G`, this says that two classes of `Hⁿ(V, X)`
  with the same restriction to `H` agree after restriction to some open `V' ⊆ V` containing `H`.

Together they identify `Hⁿ(H, X)` with the colimit in `TopModuleCat k` of the groups `Hⁿ(V, X)`
along the restriction maps `resLE`, over the open subgroups `V ⊇ H` ordered by reverse inclusion. In
particular any question about a class of `Hⁿ(H, X)` — whether it vanishes, whether two classes
agree — can be settled at some open, hence finite-index, subgroup of `G`. The results are stated
for smooth discrete `X`, so the action of `G` on `X` is required to be continuous.

## Main results

* `TauCeti.ContinuousCohomology.resolutionMap_subgroupSubtype_eq_zero_iff`,
  `TauCeti.ContinuousCohomology.exists_openSubgroup_le_resolutionMap_subgroupSubtype_eq_zero`:
  on the coinduced resolution, restriction to a subgroup vanishes exactly when the cochain vanishes
  on tuples from the subgroup, and vanishing on a subgroup spreads to an open subgroup.
* `TauCeti.ContinuousCohomology.resolutionMap_subgroupSubtype_surjective`,
  `TauCeti.ContinuousCohomology.exists_mem_invariants_resolutionMap_subgroupSubtype_eq`: on the
  coinduced resolution, restriction to a closed subgroup is surjective in every degree, and in
  every positive degree also on invariant elements.
* `TauCeti.ContinuousCohomology.exists_openSubgroup_le_res_eq_zero`: a class restricting to zero
  on a closed subgroup restricts to zero on an open subgroup containing it.
* `TauCeti.ContinuousCohomology.exists_openSubgroup_res_eq_zero`: a class of positive degree
  restricts to zero on some open subgroup.
* `TauCeti.ContinuousCohomology.exists_openSubgroup_le_resLE_eq`: every class of a closed subgroup
  is restricted from an open subgroup containing it.
* `TauCeti.ContinuousCohomology.exists_openSubgroup_resLE_eq_resLE`: classes of two open subgroups
  with the same restriction to a closed subgroup agree on a smaller open subgroup containing it.
* `TauCeti.ContinuousCohomology.openSubgroupSystem`,
  `TauCeti.ContinuousCohomology.closedSubgroupCocone` and
  `TauCeti.ContinuousCohomology.isColimitClosedSubgroupCocone`: the system of the `Hⁿ(V, X)`, its
  cocone with point `Hⁿ(H, X)`, and the theorem that this cocone is a colimit.

## References

* J.-P. Serre, *Galois Cohomology*, Ch. I, §2.2, Proposition 8.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (1.5.1).
* L. Ribes and P. Zalesskii, *Profinite Groups*, 2nd ed., Section 6.5.
-/

public section

open CategoryTheory TopRep Topology

namespace TauCeti

universe u v

variable {k : Type u} {G : Type v} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

namespace ContinuousCohomology

open _root_.ContinuousCohomology

variable {X : TopRep k G}

/-! ### Restriction on the coinduced resolution

The restriction of a homogeneous cochain to a subgroup `S` is, on the coinduced resolution,
`TauCeti.ContinuousCohomology.resolutionResMap` along the inclusion of `S` with the identity of
the coefficients: it reads the iterated map `C(G, C(G, …, X))` on tuples from `S`, so it vanishes
exactly when the cochain does (`ResolutionVanishesOn`). -/

/-- The restriction of an element of the coinduced resolution to a subgroup `S` is zero exactly
when the element vanishes on `S`. -/
@[simp]
theorem resolutionMap_subgroupSubtype_eq_zero_iff (S : Subgroup G) :
    ∀ (n : ℕ) (F : (TopRep.resolutionX X n).V),
      (resolutionResMap (ContinuousMonoidHom.subgroupSubtype S)
          (𝟙 (TopRep.res (S.subtype : S →* G) X)) n).hom F = 0 ↔
        ResolutionVanishesOn X S n F
  | 0, F => (resolutionVanishesOn_zero X S F).symm
  | n + 1, F => by
    rw [resolutionVanishesOn_succ, ContinuousMap.ext_iff]
    -- at a point `s : S` the restriction is, by definition, the restriction of `F s`, so both
    -- sides are the degree-`n` statement at the values of `F` on `S`
    exact ⟨fun h g hg ↦ (resolutionMap_subgroupSubtype_eq_zero_iff S n _).1 (h ⟨g, hg⟩),
      fun h s ↦ (resolutionMap_subgroupSubtype_eq_zero_iff S n _).2 (h s s.property)⟩

variable [CompactSpace G] [DiscreteTopology X.V] [TotallyDisconnectedSpace G]

/-- **Vanishing on a subgroup spreads to an open subgroup.** An element of the coinduced
resolution of a discrete representation of a profinite group whose restriction to a subgroup `H`
vanishes has vanishing restriction to some open subgroup containing `H`. -/
theorem exists_openSubgroup_le_resolutionMap_subgroupSubtype_eq_zero {H : Subgroup G}
    {n : ℕ} {F : (TopRep.resolutionX X n).V}
    (hF : (resolutionResMap (ContinuousMonoidHom.subgroupSubtype H)
      (𝟙 (TopRep.res (H.subtype : H →* G) X)) n).hom F = 0) :
    ∃ V : OpenSubgroup G, H ≤ V ∧ (resolutionResMap (ContinuousMonoidHom.subgroupSubtype
      (V : Subgroup G)) (𝟙 (TopRep.res ((V : Subgroup G).subtype : V →* G) X)) n).hom F = 0 := by
  -- the element, being continuous with discrete values, vanishes on the closure of `H`, which is
  -- a closed subgroup
  have hF' : ResolutionVanishesOn X (H.topologicalClosure : Set G) n F := by
    rw [Subgroup.topologicalClosure_coe]
    exact ((resolutionMap_subgroupSubtype_eq_zero_iff H n F).1 hF).closure n
  obtain ⟨W, hWopen, hHW, hW⟩ := hF'.exists_isOpen
    (H.isClosed_topologicalClosure.isCompact) n
  obtain ⟨V, hHV, hVW⟩ := H.topologicalClosure.exists_openSubgroup_le_subset_of_isClosed
    H.isClosed_topologicalClosure hWopen hHW
  exact ⟨V, H.le_topologicalClosure.trans hHV,
    (resolutionMap_subgroupSubtype_eq_zero_iff (V : Subgroup G) n F).2 (hW.mono hVW n)⟩

/-! ### Extension from a closed subgroup -/

variable (X) in
/-- **Restriction of the coinduced resolution to a closed subgroup is surjective.** Over a
profinite group, every element of the coinduced resolution of the restriction of a discrete
representation to a closed subgroup `H` is the restriction of an element of the resolution of
`G`. -/
theorem resolutionMap_subgroupSubtype_surjective {H : Subgroup G} (hH : IsClosed (H : Set G))
    (n : ℕ) :
    Function.Surjective (resolutionResMap (ContinuousMonoidHom.subgroupSubtype H)
      (𝟙 (TopRep.res (H.subtype : H →* G) X)) n).hom := by
  -- A continuous map from the closed subspace `H` of the profinite space `G` into a discrete space
  -- extends continuously to `G`; induct on the degree.
  induction n with
  | zero => exact fun w ↦ ⟨w, rfl⟩
  | succ n ih =>
    intro w
    have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
    set w' : C(H, (TopRep.resolutionX (TopRep.res (H.subtype : H →* G) X) n).V) := w
    -- lift the values of `w` through the surjection in degree `n`, then extend to `G`
    obtain ⟨W, hW⟩ := ContinuousMap.exists_extension_of_discrete IsEmbedding.subtypeVal
      (⟨fun s ↦ Function.surjInv ih (w' s),
        (continuous_of_discreteTopology (f := Function.surjInv ih)).comp w'.continuous⟩ :
        C(H, (TopRep.resolutionX X n).V))
    refine ⟨W, ContinuousMap.ext fun s ↦ ?_⟩
    have hWs : W (s : G) = Function.surjInv ih (w' s) := congr($(hW) s)
    -- the left-hand side is, by definition, the restriction of `W s`
    exact (congrArg (resolutionResMap (ContinuousMonoidHom.subgroupSubtype H)
      (𝟙 (TopRep.res (H.subtype : H →* G) X)) n).hom hWs).trans (Function.surjInv_eq ih (w' s))

section Invariants

attribute [local instance] TopRep.distribMulAction

omit [DiscreteTopology X.V] in
/-- **An invariant cochain of a closed subgroup extends to an invariant cochain of the group.**
Over a profinite group and for a smooth discrete representation `X`, every `H`-invariant element
`w` of the coinduced resolution, in positive degree `n + 1`, of the restriction of `X` to a closed
subgroup `H` is the restriction of a `G`-invariant element of the resolution of `X`. In degree
zero the resolution is `X` itself, whose `H`-invariants need not be `G`-invariant. -/
theorem exists_mem_invariants_resolutionMap_subgroupSubtype_eq (hX : IsSmoothDiscrete k X)
    {H : Subgroup G} (hH : IsClosed (H : Set G)) (n : ℕ)
    {w : (TopRep.resolutionX (TopRep.res (H.subtype : H →* G) X) (n + 1)).V}
    (hw : w ∈ (TopRep.resolutionX (TopRep.res (H.subtype : H →* G) X) (n + 1)).ρ.invariants) :
    ∃ W ∈ (TopRep.resolutionX X (n + 1)).ρ.invariants,
      (resolutionResMap (ContinuousMonoidHom.subgroupSubtype H)
        (𝟙 (TopRep.res (H.subtype : H →* G) X)) (n + 1)).hom W = w := by
  -- An invariant element is determined by its value `v` at `1` as `g ↦ g • v`; lift `w 1` to `G`
  -- by `resolutionMap_subgroupSubtype_surjective` and take the orbit map of the lift, which is
  -- continuous because the resolution is smooth.
  have := hX.discreteTopology
  set w' : C(H, (TopRep.resolutionX (TopRep.res (H.subtype : H →* G) X) n).V) := w
  obtain ⟨u, hu⟩ : ∃ u : (TopRep.resolutionX X n).V,
      (resolutionResMap (ContinuousMonoidHom.subgroupSubtype H)
        (𝟙 (TopRep.res (H.subtype : H →* G) X)) n).hom u = w' 1 :=
    resolutionMap_subgroupSubtype_surjective X hH n (w' 1)
  -- the orbit map of `u` is continuous because the resolution is smooth
  have hcont : Continuous fun g : G ↦ (TopRep.resolutionX X n).ρ g u := by
    have : ContinuousSMul G (TopRep.resolutionX X n).V := (hX.resolutionX n).continuousSMul
    have h : Continuous fun g : G ↦ g • u := continuous_id.smul continuous_const
    simpa only [TopRep.distribMulAction_smul] using h
  -- the invariant element with value `u` at `1`
  let W : C(G, (TopRep.resolutionX X n).V) := ⟨fun g ↦ (TopRep.resolutionX X n).ρ g u, hcont⟩
  refine ⟨W, fun g ↦ ContinuousMap.ext fun x ↦ ?_, ContinuousMap.ext fun s ↦ ?_⟩
  · -- invariance: `ρ g (ρ (g⁻¹ * x) u) = ρ x u`
    simp only [ContRepresentation.coind₁_apply_apply, W, ContinuousMap.coe_mk,
      ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
  · -- the left-hand side is, by definition, the restriction of `W s = ρ s u`; restriction is
    -- equivariant, and `w` is invariant with value `w' 1` at `1`
    have h₁ := TopRep.hom_comm_apply (resolutionResMap (ContinuousMonoidHom.subgroupSubtype H)
      (𝟙 (TopRep.res (H.subtype : H →* G) X)) n) s u
    have h₂ := congr($(hw s) s)
    simp only [ContRepresentation.coind₁_apply_apply, inv_mul_cancel] at h₂
    exact (h₁.trans (by rw [hu])).trans h₂

end Invariants

/-! ### The colimit description -/

variable {n : ℕ}

omit [DiscreteTopology X.V] in
/-- **A class restricting to zero on a closed subgroup restricts to zero on an open subgroup
containing it.** For a profinite group `G`, a smooth discrete representation `X` and a closed
subgroup `H`, a class of `Hⁿ(G, X)` whose restriction to `H` vanishes has vanishing restriction
to some open subgroup `V ⊇ H`. This is the injectivity half of the description of `Hⁿ(H, X)` as
the filtered colimit of the `Hⁿ(V, X)` over the open subgroups `V ⊇ H`; applied to an open
subgroup in place of `G`, it says that two classes of `Hⁿ(V, X)` with the same restriction to `H`
agree after restriction to some open subgroup between `H` and `V`. -/
theorem exists_openSubgroup_le_res_eq_zero (hX : IsSmoothDiscrete k X) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) {x : continuousCohomology n X} (hx : (res H X n).hom x = 0) :
    ∃ V : OpenSubgroup G, H ≤ V ∧ (res (V : Subgroup G) X n).hom x = 0 := by
  have := hX.discreteTopology
  set K := TopRep.homogeneousCochains X
  set KH := TopRep.homogeneousCochains (TopRep.res (H.subtype : H →* G) X)
  set φH := cochainsResMap (ContinuousMonoidHom.subgroupSubtype H)
    (𝟙 (TopRep.res (H.subtype : H →* G) X))
  obtain ⟨z, rfl⟩ := K.homologyπ_surjective n x
  obtain ⟨m, hm⟩ : ∃ m, (ComplexShape.up ℕ).prev n = m := ⟨_, rfl⟩
  -- the restricted cocycle is a boundary `d w`
  have hz : KH.homologyπ n (HomologicalComplex.cyclesMap φH n z) = 0 := by
    have h := ConcreteCategory.congr_hom (π_resMap (ContinuousMonoidHom.subgroupSubtype H)
      (𝟙 (TopRep.res (H.subtype : H →* G) X)) n) z
    simp only [ConcreteCategory.comp_apply] at h
    rw [res_def] at hx
    exact h.symm.trans hx
  obtain ⟨w, hw⟩ := (KH.homologyπ_eq_zero_iff n hm).1 hz
  -- extend the primitive `w` to an invariant cochain `W` of `G`
  obtain ⟨W, hWinv, hW⟩ :=
    exists_mem_invariants_resolutionMap_subgroupSubtype_eq hX hH m w.property
  let Wc : K.X m := ⟨W, hWinv⟩
  have hWc : φH.f m Wc = w := Subtype.ext hW
  -- `F = z - d W` restricts to zero on `H`
  set F : K.X n := K.iCycles n z - K.d m n Wc with hFdef
  have hF : φH.f n F = 0 := by
    have h₁ := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φH n) z
    have h₂ := ConcreteCategory.congr_hom (φH.comm m n) Wc
    simp only [ConcreteCategory.comp_apply] at h₁ h₂
    rw [hFdef, map_sub, sub_eq_zero]
    refine (h₁.symm.trans (congrArg (KH.iCycles n).hom hw.symm)).trans ?_
    rw [← hWc]
    exact (KH.iCycles_toCycles_apply m _).trans h₂
  have hF' : (resolutionResMap (ContinuousMonoidHom.subgroupSubtype H)
      (𝟙 (TopRep.res (H.subtype : H →* G) X)) (n + 1)).hom F.val = 0 :=
    congrArg Subtype.val hF
  -- so it restricts to zero on some open subgroup `V ⊇ H`
  obtain ⟨V, hHV, hV⟩ := exists_openSubgroup_le_resolutionMap_subgroupSubtype_eq_zero (X := X)
    (n := n + 1) (F := F.val) hF'
  set KV := TopRep.homogeneousCochains (TopRep.res ((V : Subgroup G).subtype : V →* G) X)
  set φV := cochainsResMap (ContinuousMonoidHom.subgroupSubtype (V : Subgroup G))
    (𝟙 (TopRep.res ((V : Subgroup G).subtype : V →* G) X))
  have hFV : φV.f n F = 0 := Subtype.ext hV
  refine ⟨V, hHV, ?_⟩
  -- on `V` the restricted cocycle is the boundary of the restriction of `W`
  have h := ConcreteCategory.congr_hom (π_resMap (ContinuousMonoidHom.subgroupSubtype
    (V : Subgroup G)) (𝟙 (TopRep.res ((V : Subgroup G).subtype : V →* G) X)) n) z
  have h₁ := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φV n) z
  have h₂ := ConcreteCategory.congr_hom (φV.comm m n) Wc
  simp only [ConcreteCategory.comp_apply] at h h₁ h₂
  rw [res_def]
  refine h.trans ((KV.homologyπ_eq_zero_iff n hm).2 ⟨φV.f m Wc, KV.iCycles_injective n ?_⟩)
  refine ((KV.iCycles_toCycles_apply m _).trans h₂).trans (Eq.trans ?_ h₁.symm)
  calc φV.f n (K.d m n Wc) = φV.f n (F + K.d m n Wc) := by rw [map_add, hFV, zero_add]
    _ = φV.f n (K.iCycles n z) := by rw [hFdef, sub_add_cancel]

omit [DiscreteTopology X.V] in
/-- **Every class of positive degree dies on some open subgroup.** For a profinite group `G` and a
smooth discrete representation `X`, every class of `Hⁿ⁺¹(G, X)` restricts to zero on some open
subgroup of `G`: it restricts to zero on the closed trivial subgroup, which has no cohomology in
positive degrees, hence on an open subgroup containing it. -/
theorem exists_openSubgroup_res_eq_zero (hX : IsSmoothDiscrete k X)
    (x : continuousCohomology (n + 1) X) :
    ∃ V : OpenSubgroup G, (res (V : Subgroup G) X (n + 1)).hom x = 0 := by
  -- the trivial subgroup is a subsingleton, so its positive-degree cohomology vanishes
  obtain ⟨V, -, hV⟩ := exists_openSubgroup_le_res_eq_zero hX
    (H := ⊥) (Subgroup.coe_bot (G := G) ▸ isClosed_singleton) (x := x) (Subsingleton.elim _ _)
  exact ⟨V, hV⟩

omit [DiscreteTopology X.V] in
/-- **Every class of a closed subgroup is restricted from an open subgroup containing it.** For a
profinite group `G`, a smooth discrete representation `X` and a closed subgroup `H`, every class
of `Hⁿ(H, X)` is the restriction of a class of `Hⁿ(V, X)` for some open subgroup `V ⊇ H`. This is
the surjectivity half of the description of `Hⁿ(H, X)` as the filtered colimit of the `Hⁿ(V, X)`
over the open subgroups `V ⊇ H`. -/
theorem exists_openSubgroup_le_resLE_eq (hX : IsSmoothDiscrete k X) {H : Subgroup G}
    (hH : IsClosed (H : Set G))
    (y : continuousCohomology n (TopRep.res (H.subtype : H →* G) X)) :
    ∃ (V : OpenSubgroup G) (hHV : H ≤ V)
      (x : continuousCohomology n (TopRep.res ((V : Subgroup G).subtype : V →* G) X)),
        (resLE hHV X n).hom x = y := by
  have := hX.discreteTopology
  set K := TopRep.homogeneousCochains X
  set KH := TopRep.homogeneousCochains (TopRep.res (H.subtype : H →* G) X)
  set φH := cochainsResMap (ContinuousMonoidHom.subgroupSubtype H)
    (𝟙 (TopRep.res (H.subtype : H →* G) X))
  obtain ⟨z, rfl⟩ := KH.homologyπ_surjective n y
  -- extend the cocycle `z` to an invariant cochain `C` of `G`
  obtain ⟨C, hCinv, hC⟩ :=
    exists_mem_invariants_resolutionMap_subgroupSubtype_eq hX hH n (KH.iCycles n z).property
  let Cc : K.X n := ⟨C, hCinv⟩
  have hCc : φH.f n Cc = KH.iCycles n z := Subtype.ext hC
  -- the differential of `C` restricts to zero on `H`, hence on some open subgroup `V ⊇ H`
  have h₀ := ConcreteCategory.congr_hom (φH.comm n (n + 1)) Cc
  simp only [ConcreteCategory.comp_apply] at h₀
  have hD₀ : φH.f (n + 1) (K.d n (n + 1) Cc) = 0 := by
    rw [← h₀, hCc]
    exact KH.d_iCycles_apply (n + 1) z
  have hD : (resolutionResMap (ContinuousMonoidHom.subgroupSubtype H)
      (𝟙 (TopRep.res (H.subtype : H →* G) X)) (n + 1 + 1)).hom (K.d n (n + 1) Cc).val = 0 :=
    congrArg Subtype.val hD₀
  obtain ⟨V, hHV, hV⟩ := exists_openSubgroup_le_resolutionMap_subgroupSubtype_eq_zero (X := X)
    (n := n + 1 + 1) (F := (K.d n (n + 1) Cc).val) hD
  set KV := TopRep.homogeneousCochains (TopRep.res ((V : Subgroup G).subtype : V →* G) X)
  set φV := cochainsResMap (ContinuousMonoidHom.subgroupSubtype (V : Subgroup G))
    (𝟙 (TopRep.res ((V : Subgroup G).subtype : V →* G) X))
  set φHV := cochainsResMap (X := TopRep.res ((V : Subgroup G).subtype : V →* G) X)
    (ContinuousMonoidHom.subgroupInclusion hHV) (𝟙 (TopRep.res (H.subtype : H →* G) X))
  -- the restriction of `C` to `V` is a cocycle of `V`
  have hdV : (KV.d n (n + 1)).hom (φV.f n Cc) = 0 := by
    have h := ConcreteCategory.congr_hom (φV.comm n (n + 1)) Cc
    simp only [ConcreteCategory.comp_apply] at h
    exact h.trans (Subtype.ext hV)
  let zV : KV.cycles n := KV.cyclesMkOfEq (φV.f n Cc) (n + 1) (CochainComplex.next ℕ n) hdV
  refine ⟨V, hHV, KV.homologyπ n zV, ?_⟩
  -- its class restricts to the class of `z`, since the underlying cochains agree
  have h := ConcreteCategory.congr_hom
    (π_resMap (X := TopRep.res ((V : Subgroup G).subtype : V →* G) X)
      (ContinuousMonoidHom.subgroupInclusion hHV) (𝟙 (TopRep.res (H.subtype : H →* G) X)) n) zV
  have h₁ := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φHV n) zV
  simp only [ConcreteCategory.comp_apply] at h h₁
  rw [resLE_def]
  refine h.trans (congrArg (KH.homologyπ n).hom (KH.iCycles_injective n ?_))
  refine (h₁.trans (congrArg (φHV.f n).hom
    (KV.iCycles_cyclesMkOfEq (φV.f n Cc) (n + 1) (CochainComplex.next ℕ n) hdV))).trans ?_
  rw [← hCc]
  -- restricting to `V` and then to `H` is restricting to `H`: `cochainsResMap_comp` for the pairs
  -- `(subgroupSubtype V, 𝟙)` and `(subgroupInclusion hHV, 𝟙)`, whose composite pair is by
  -- definition `(subgroupSubtype H, 𝟙)` (`subgroupSubtype_comp_subgroupInclusion` is `rfl`)
  have h₂ := ConcreteCategory.congr_hom (congr($(cochainsResMap_comp (X := X)
    (ContinuousMonoidHom.subgroupSubtype (V : Subgroup G))
    (ContinuousMonoidHom.subgroupInclusion hHV) (𝟙 _) (𝟙 _)).f n)) Cc
  simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply] at h₂
  exact h₂.symm

omit [CompactSpace G] [DiscreteTopology X.V] [TotallyDisconnectedSpace G] in
/-- For subgroups `T ≤ S` of `G`, a class of `Hⁿ(S, X)` vanishes on `T` exactly when it vanishes on
`T` as a subgroup of `S`. -/
theorem res_subgroupOf_eq_zero_iff {S T : Subgroup G} (hTS : T ≤ S)
    {x : continuousCohomology n (TopRep.res (S.subtype : S →* G) X)} :
    (res (T.subgroupOf S) (TopRep.res (S.subtype : S →* G) X) n).hom x = 0 ↔
      (resLE hTS X n).hom x = 0 := by
  -- the two groups are isomorphic over `S`, and each restriction factors through the other
  let e := Subgroup.subgroupOfContinuousMulEquivOfLe hTS
  let a : T →ₜ* T.subgroupOf S := ⟨e.symm.toMonoidHom, e.symm.continuous⟩
  let b : T.subgroupOf S →ₜ* T := ⟨e.toMonoidHom, e.continuous⟩
  have ha := _root_.ContinuousCohomology.resMap_comp (X := TopRep.res (S.subtype : S →* G) X)
    (ContinuousMonoidHom.subgroupSubtype (T.subgroupOf S)) a (𝟙 _) (𝟙 _) n
  have hb := _root_.ContinuousCohomology.resMap_comp (X := TopRep.res (S.subtype : S →* G) X)
    (ContinuousMonoidHom.subgroupInclusion hTS) b (𝟙 _) (𝟙 _) n
  rw [res_def, resLE_def]
  constructor <;> intro hx
  · refine (ConcreteCategory.congr_hom ((map_congr rfl (heq_of_eq rfl) n).trans ha) x).trans ?_
    exact (congrArg (_root_.ContinuousCohomology.resMap a (𝟙 _) n).hom hx).trans (map_zero _)
  · refine (ConcreteCategory.congr_hom ((map_congr rfl (heq_of_eq rfl) n).trans hb) x).trans ?_
    exact (congrArg (_root_.ContinuousCohomology.resMap b (𝟙 _) n).hom hx).trans (map_zero _)

omit [DiscreteTopology X.V] in
/-- **Classes with the same restriction to a closed subgroup agree on an open one.** For a profinite
group `G`, a smooth discrete representation `X` and a closed subgroup `H`, let `x` and `y` be
classes of two open subgroups `U` and `W` that contain `H`. If they have the same restriction to
`H`, they have the same restriction to some open subgroup `V ⊇ H` of `U ⊓ W`. -/
theorem exists_openSubgroup_resLE_eq_resLE (hX : IsSmoothDiscrete k X) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) {U W : OpenSubgroup G} (hHU : H ≤ U) (hHW : H ≤ W)
    (x : continuousCohomology n (TopRep.res ((U : Subgroup G).subtype : U →* G) X))
    (y : continuousCohomology n (TopRep.res ((W : Subgroup G).subtype : W →* G) X))
    (hxy : (resLE hHU X n).hom x = (resLE hHW X n).hom y) :
    ∃ (V : OpenSubgroup G) (_ : H ≤ V) (hVU : (V : Subgroup G) ≤ U) (hVW : (V : Subgroup G) ≤ W),
      (resLE hVU X n).hom x = (resLE hVW X n).hom y := by
  have := hX.discreteTopology
  -- the difference `d` of the two classes on `S = U ⊓ W` restricts to zero on `H`
  let S : OpenSubgroup G := U ⊓ W
  have hHS : H ≤ S := le_inf hHU hHW
  have hSU : (S : Subgroup G) ≤ U := inf_le_left
  have hSW : (S : Subgroup G) ≤ W := inf_le_right
  have comp {A B C : Subgroup G} (hAB : A ≤ B) (hBC : B ≤ C)
      (z : continuousCohomology n (TopRep.res (C.subtype : C →* G) X)) :
      (resLE hAB X n).hom ((resLE hBC X n).hom z) = (resLE (hAB.trans hBC) X n).hom z :=
    ConcreteCategory.congr_hom (resLE_comp_resLE hAB hBC X n) z
  set d := (resLE hSU X n).hom x - (resLE hSW X n).hom y with hd
  have hdH : (resLE hHS X n).hom d = 0 := by
    rw [hd, map_sub, comp, comp, hxy, sub_self]
  -- so it vanishes on an open subgroup `V` of `S` that contains `H`
  have hS : CompactSpace S := isCompact_iff_compactSpace.1 S.isClosed.isCompact
  obtain ⟨V, hHV, hV⟩ := exists_openSubgroup_le_res_eq_zero (n := n)
    (hX.res continuous_subtypeVal) (H := H.subgroupOf S)
    (hH.preimage continuous_subtypeVal) (x := d) ((res_subgroupOf_eq_zero_iff hHS).2 hdH)
  let V' : OpenSubgroup G :=
    ⟨(V : Subgroup S).map (S : Subgroup G).subtype,
      S.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ V.isOpen⟩
  have hV'S : (V' : Subgroup G) ≤ S := Subgroup.map_subtype_le _
  have hHV' : H ≤ V' := fun h hh ↦ ⟨⟨h, hHS hh⟩, hHV hh, rfl⟩
  have hVV' : (V : Subgroup S) = (V' : Subgroup G).subgroupOf S :=
    (Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _) _).symm
  rw [hVV'] at hV
  have key := (res_subgroupOf_eq_zero_iff hV'S).1 hV
  refine ⟨V', hHV', hV'S.trans hSU, hV'S.trans hSW, ?_⟩
  rwa [hd, map_sub, comp, comp, sub_eq_zero] at key

/-! ### The colimit -/

section Colimit

variable (X) (n) (H : Subgroup G)

omit [CompactSpace G] [DiscreteTopology X.V] [TotallyDisconnectedSpace G] in
/-- The system of the cohomology groups `Hⁿ(V, X)` of the open subgroups `V` that contain `H`,
ordered by reverse inclusion. The transition maps are the restrictions `resLE`. -/
-- Exposed, so that its objects and those of the cocone below reduce in other modules.
@[expose, simps]
noncomputable def openSubgroupSystem : {V : OpenSubgroup G // H ≤ V}ᵒᵖ ⥤ TopModuleCat k where
  obj V :=
    continuousCohomology n (TopRep.res ((V.unop.val : Subgroup G).subtype : V.unop.val →* G) X)
  map f := resLE (leOfHom f.unop) X n
  map_id _ := resLE_refl X n
  map_comp f g := (resLE_comp_resLE (leOfHom g.unop) (leOfHom f.unop) X n).symm

/-- The cocone over `openSubgroupSystem X n H` with point `Hⁿ(H, X)`, given by restriction to
`H`. -/
-- Exposed for the same reason as `openSubgroupSystem`.
@[expose, simps]
noncomputable def closedSubgroupCocone : Limits.Cocone (openSubgroupSystem X n H) where
  pt := continuousCohomology n (TopRep.res (H.subtype : H →* G) X)
  ι :=
    { app V := resLE V.unop.property X n
      naturality _ V f :=
        (resLE_comp_resLE V.unop.property (leOfHom f.unop) X n).trans (Category.comp_id _).symm }

variable {X H}

omit [DiscreteTopology X.V] in
/-- **The cohomology of a closed subgroup is the colimit of the cohomology of the open subgroups
containing it.** For a profinite group `G`, a smooth discrete representation `X` and a closed
subgroup `H`, the restriction maps exhibit `Hⁿ(H, X)` as the colimit in `TopModuleCat k` of the
`Hⁿ(V, X)` over the open subgroups `V ⊇ H`. -/
noncomputable def isColimitClosedSubgroupCocone (hX : IsSmoothDiscrete k X)
    (hH : IsClosed (H : Set G)) : Limits.IsColimit (closedSubgroupCocone X n H) := by
  have := hX.discreteTopology
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  have : DiscreteTopology (closedSubgroupCocone X n H).pt :=
    inferInstanceAs (DiscreteTopology (continuousCohomology n (TopRep.res (H.subtype : H →* G) X)))
  refine TopModuleCat.isColimitOfJointlySurjective _ (fun y ↦ ?_) fun U W x y hxy ↦ ?_
  · obtain ⟨V, hHV, x, hx⟩ := exists_openSubgroup_le_resLE_eq hX hH y
    exact ⟨.op ⟨V, hHV⟩, x, hx⟩
  · obtain ⟨V, hHV, hVU, hVW, h⟩ :=
      exists_openSubgroup_resLE_eq_resLE hX hH U.unop.property W.unop.property x y hxy
    exact ⟨.op ⟨V, hHV⟩, (homOfLE hVU).op, (homOfLE hVW).op, h⟩

end Colimit

end ContinuousCohomology

end TauCeti
