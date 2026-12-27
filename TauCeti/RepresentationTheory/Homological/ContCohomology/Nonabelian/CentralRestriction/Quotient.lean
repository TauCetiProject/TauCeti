/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Central.Action
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.CentralRestriction
import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Central.Obstruction

/-!
# Classes with a central restriction, modulo the central subgroup

Let `1 → M → B → C → 1` be an extension of topological `G`-groups with `M` central in `B`, and let
`N` be a normal subgroup of `G` that acts trivially on `B`. A class of `H¹(G, B)` is in
`H¹(N → G, M → B)`, so its cocycles map `N` to `M`, exactly when its image in `H¹(G, C)` is inflated
from `G ⧸ N`. This gives a map

`H¹(N → G, M → B) → H¹(G ⧸ N, C)`.

This file proves that its fibres are the orbits of `H¹(G, M)`, and that it is surjective if the
inflation `H²(G ⧸ N, M) → H²(G, M)` is zero and `B → C` has a continuous section.

The example is Kaletha's cohomology set for rigid inner twists. There `G` is an extension of the
absolute Galois group of a local field by the profinite group `N = u`, `M` is a finite central
subgroup `Z` of an algebraic group `B`, and `C = B/Z`. Surjectivity lifts classes in
`H¹(G ⧸ N, B/Z)`. To rigidify every inner twist one also needs surjectivity of the map from
this set to `H¹(G ⧸ N, B_ad)`, as in §1.7 for `Z = Z(B_der)`. The finiteness of the set follows
from the finiteness of `H¹(G ⧸ N, C)` and
`H¹(G, M)`.

## Main definitions

* `TauCeti.NonabelianH1.IsGroupExtension.centralRestrictionQuotient`: the map above.

## Main results

* `TauCeti.NonabelianH1.IsGroupExtension.mem_centralRestriction_iff`: the description of
  `H¹(N → G, M → B)` by the image in `H¹(G, C)`.
* `TauCeti.NonabelianH1.IsGroupExtension.centralRestrictionQuotient_eq_iff`: the fibres.
* `TauCeti.NonabelianH1.IsGroupExtension.finite_centralRestriction`: the finiteness.
* `TauCeti.NonabelianH1.IsGroupExtension.centralRestrictionQuotient_surjective`: the surjectivity.

## References

* T. Kaletha, *Rigid inner forms of real and p-adic groups*, §3.2, Fact 3.4 and Corollary 3.8.
-/

public section

open Multiplicative

namespace TauCeti.NonabelianH1.IsGroupExtension

variable {G B C M : Type*} [Group G] [TopologicalSpace G]
  [Group B] [TopologicalSpace B] [MulDistribMulAction G B]
  [Group C] [TopologicalSpace C] [MulDistribMulAction G C]
  [AddCommGroup M] [TopologicalSpace M] [DistribMulAction G M]
  {i : Multiplicative M →ₜ* B} {p : B →ₜ* C} (hE : IsGroupExtension G i p)
  (hcent : i.toMonoidHom.range ≤ Subgroup.center B)
  {N : Subgroup G} [N.Normal] (hN : ∀ n ∈ N, ∀ b : B, n • b = b)

include hcent hN in
/-- **Classes with a central restriction and inflated classes.** Let `M` be the kernel of `B → C`. A
class of `H¹(G, B)` has a cocycle that maps `N` to `M` exactly when its image in `H¹(G, C)` is
inflated from `G ⧸ N`. -/
theorem mem_centralRestriction_iff {x : NonabelianH1 G B} :
    x ∈ centralRestriction N i.toMonoidHom.range ↔
      map (ContinuousMonoidHom.id G) p hE.compatible_right x ∈ Set.range (infl N) := by
  have hNC : ∀ n ∈ N, ∀ c : C, n • c = c := fun n hn c ↦ by
    obtain ⟨b, rfl⟩ := hE.surjective c
    rw [← hE.map_smul_right, hN n hn]
  induction x using induction_on with | mk f =>
  rw [← centralRestriction_bot, map_mk, mk_mem_centralRestriction_iff hN hcent,
    mk_mem_centralRestriction_iff hNC bot_le]
  refine forall₂_congr fun n _ ↦ (hE.mulExact (f n)).symm.trans ?_
  simp [Subgroup.mem_bot]

/-- The map `H¹(N → G, M → B) → H¹(G ⧸ N, C)` for a central extension `1 → M → B → C → 1`, if `N`
acts trivially on `B`. -/
noncomputable def centralRestrictionQuotient
    (x : (centralRestriction N i.toMonoidHom.range : Set (NonabelianH1 G B))) :
    NonabelianH1 (G ⧸ N) (FixedPoints.subgroup N C) :=
  ((hE.mem_centralRestriction_iff hcent hN).1 x.property).choose

/-- The inflation of the image of a class in `H¹(G ⧸ N, C)` is its image in `H¹(G, C)`. -/
@[simp]
theorem infl_centralRestrictionQuotient
    (x : (centralRestriction N i.toMonoidHom.range : Set (NonabelianH1 G B))) :
    infl N (hE.centralRestrictionQuotient hcent hN x) =
      map (ContinuousMonoidHom.id G) p hE.compatible_right x :=
  ((hE.mem_centralRestriction_iff hcent hN).1 x.property).choose_spec

/-- A class of `H¹(G ⧸ N, C)` is in the image of `H¹(N → G, M → B)` exactly when its inflation lifts
to `H¹(G, B)`. -/
theorem mem_range_centralRestrictionQuotient_iff
    {y : NonabelianH1 (G ⧸ N) (FixedPoints.subgroup N C)} :
    y ∈ Set.range (hE.centralRestrictionQuotient hcent hN) ↔
      infl N y ∈ Set.range (map (ContinuousMonoidHom.id G) p hE.compatible_right) := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, (hE.infl_centralRestrictionQuotient hcent hN x).symm⟩
  · rintro ⟨x, hx⟩
    refine ⟨⟨x, (hE.mem_centralRestriction_iff hcent hN).2 ⟨y, hx.symm⟩⟩, infl_injective N ?_⟩
    rw [infl_centralRestrictionQuotient, hx]

/-- The base point goes to the base point. -/
@[simp]
theorem centralRestrictionQuotient_one :
    hE.centralRestrictionQuotient hcent hN ⟨1, one_mem_centralRestriction⟩ = 1 := by
  apply infl_injective N
  rw [infl_centralRestrictionQuotient, map_one, infl_one]

variable [IsTopologicalGroup B] [ContinuousSMul G B] [IsTopologicalAddGroup M] [ContinuousSMul G M]

/-- **The fibres are the orbits of `H¹(G, M)`.** Two classes of `H¹(N → G, M → B)` have the same
image in `H¹(G ⧸ N, C)` exactly when a class of `H¹(G, M)` maps one to the other. -/
theorem centralRestrictionQuotient_eq_iff
    {x y : (centralRestriction N i.toMonoidHom.range : Set (NonabelianH1 G B))} :
    hE.centralRestrictionQuotient hcent hN x = hE.centralRestrictionQuotient hcent hN y ↔
      ∃ z : ContCohomology.H1 G M,
        centralVAdd hE.map_smul_left hcent z (x : NonabelianH1 G B) = y := by
  rw [← (infl_injective N).eq_iff, infl_centralRestrictionQuotient,
    infl_centralRestrictionQuotient, hE.map_eq_map_iff_exists_centralVAdd hcent]

include hE hcent hN in
/-- **Finiteness.** If `H¹(G ⧸ N, C)` and `H¹(G, M)` are finite, then `H¹(N → G, M → B)` is finite:
it is a finite union of orbits of a finite group. -/
theorem finite_centralRestriction [Finite (NonabelianH1 (G ⧸ N) (FixedPoints.subgroup N C))]
    [Finite (ContCohomology.H1 G M)] :
    (centralRestriction N i.toMonoidHom.range : Set (NonabelianH1 G B)).Finite := by
  refine Set.finite_coe_iff.1 (Set.finite_univ_iff.1 (Set.Finite.of_finite_fibers
    (hE.centralRestrictionQuotient hcent hN) (Set.toFinite _) ?_))
  rintro _ ⟨x, -, rfl⟩
  refine Set.Finite.of_finite_image ((Set.finite_range fun z : ContCohomology.H1 G M ↦
    centralVAdd hE.map_smul_left hcent z (x : NonabelianH1 G B)).subset ?_)
    Subtype.val_injective.injOn
  rintro _ ⟨x', hx', rfl⟩
  exact (hE.centralRestrictionQuotient_eq_iff hcent hN).1 (Eq.symm hx'.2)

variable [ContinuousMul G] [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)]

/-- **Surjectivity.** If the inflation `H²(G ⧸ N, M) → H²(G, M)` is zero and `B → C` has a
continuous section, then each class of `H¹(G ⧸ N, C)` comes from `H¹(N → G, M → B)`. -/
theorem centralRestrictionQuotient_surjective {s : C → B} (hs : Continuous s)
    (hps : Function.RightInverse s p) (hinfl : ContCohomology.explicitInfl2 G M N = 0) :
    Function.Surjective (hE.centralRestrictionQuotient hcent hN) := by
  intro y
  apply (hE.mem_range_centralRestrictionQuotient_iff hcent hN).2
  have hlift := Cocycle.exists_continuous_lift_of_rightInverse (G := G) hs hps
  rw [← hE.obstruction_eq_zero_iff hcent hlift]
  induction y using induction_on with | mk f =>
  rw [infl_mk]
  set c := f.map (QuotientTopGroup.mk N) (ContinuousMonoidHom.subgroupSubtype _)
    (subgroupSubtype_quotientMk_smul N) with hc
  have hb : Continuous (s ∘ c) := hs.comp c.continuous
  have hbc (g : G) : p ((s ∘ c) g) = c g := hps (c g)
  -- The lift `s ∘ c` depends only on the coset, so its defect is a 2-cocycle of `G ⧸ N`.
  have hcoset {g h : G} (hgh : (g : G ⧸ N) = h) : (s ∘ c) g = (s ∘ c) h := by
    simp [hc, hgh]
  obtain ⟨z, hz⟩ := hE.exists_Z2_eq_defect hcent hb hbc
  have hinj {m m' : M} (h : i (ofAdd m) = i (ofAdd m')) : m = m' :=
    ofAdd.injective (hE.isEmbedding.injective h)
  have hright (g h : G) (n n' : N) :
      (z : G × G → M) (g * n, h * n') = (z : G × G → M) (g, h) := by
    apply hinj
    rw [hz, hz, defect_apply, defect_apply, hcoset (g := g * n) (h := g) (by simp),
      hcoset (g := h * n') (h := h) (by simp),
      hcoset (g := g * n * (h * n')) (h := g * h) (by simp), mul_smul, hN n n.property]
  have hfixed (n : N) (g h : G) : n • (z : G × G → M) (g, h) = (z : G × G → M) (g, h) :=
    hinj <| (hE.map_smul_left (n : G) (ofAdd ((z : G × G → M) (g, h)))).trans (hN n n.property _)
  rw [hE.obstruction_mk_eq hcent hlift hb hbc hz,
    ← ContCohomology.explicitInfl2_descendZ2 z hright hfixed, hinfl]
  rfl

end TauCeti.NonabelianH1.IsGroupExtension
