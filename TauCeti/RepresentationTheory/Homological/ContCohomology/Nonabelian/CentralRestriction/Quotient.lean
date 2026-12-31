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
# Classes with a central restriction and cohomology of the quotient

Let `1 → K → B → C → 1` be an extension of topological `G`-groups, and let `N` be a normal subgroup
of `G`. A class in `H¹(N → G, K → B)` has a representative that maps `N` into `K`. Its projection
to `C` descends to a class on `G ⧸ N` with values in the fixed subgroup `Cᴺ`.

The kernel `K` need not be abelian. For the fibre and lifting results, write `M` for a central
kernel in additive notation.

In Kaletha's example, `G` is an extension of the absolute Galois group of a local field by
`N = u`, and `M = Z` is a finite central subgroup of an algebraic group `B`. Surjectivity lifts
classes in `H¹(G ⧸ N, B/Z)`. To rigidify every inner twist one also needs surjectivity of
the map from this set to `H¹(G ⧸ N, B_ad)`, as in Kaletha, Corollary 3.8 for `Z = Z(B_der)`.

## Main definitions

* `TauCeti.NonabelianH1.IsGroupExtension.centralRestrictionQuotient`:
  the map `H¹(N → G, K → B) → H¹(G ⧸ N, Cᴺ)`.

## Main results

* `TauCeti.NonabelianH1.IsGroupExtension.mem_centralRestriction_iff`: if `N` acts trivially on
  `C`, a class belongs to the source exactly when its projection to `H¹(G, C)` is inflated.
* `TauCeti.NonabelianH1.IsGroupExtension.centralRestrictionQuotient_eq_iff`: for central `M`,
  the fibres are the orbits of `H¹(G, M)`.
* `TauCeti.NonabelianH1.IsGroupExtension.finite_centralRestriction`: for central `M`, the source
  is finite if `H¹(G ⧸ N, Cᴺ)` and `H¹(G, M)` are finite.
* `TauCeti.NonabelianH1.IsGroupExtension.centralRestrictionQuotient_surjective`: assume that
  `M` is central, `N` acts trivially on `B`, and inflation `H²(G ⧸ N, Mᴺ) → H²(G, M)` is zero.
  The map is surjective if each quotient cocycle with values in `Cᴺ` lifts continuously to `B`
  as a function. A continuous section of `B → C` suffices.

## References

* T. Kaletha, *Rigid inner forms of real and p-adic groups*, §3.2, Fact 3.4 and Corollary 3.8.
-/

public section

open Multiplicative

namespace TauCeti.NonabelianH1.IsGroupExtension

variable {G B C : Type*} [Group G] [TopologicalSpace G]
  [Group B] [TopologicalSpace B] [MulDistribMulAction G B]
  [Group C] [TopologicalSpace C] [MulDistribMulAction G C]
  {N : Subgroup G} [N.Normal]

section

variable {K : Type*} [Group K] [TopologicalSpace K] [MulDistribMulAction G K]
  {i : K →ₜ* B} {p : B →ₜ* C} (hE : IsGroupExtension G i p)

/-- Projection to `C` followed by descent gives a map
`H¹(N → G, K → B) → H¹(G ⧸ N, Cᴺ)` for the extension `1 → K → B → C → 1`. -/
noncomputable def centralRestrictionQuotient
    (x : (centralRestriction N i.toMonoidHom.range : Set (NonabelianH1 G B))) :
    NonabelianH1 (G ⧸ N) (FixedPoints.subgroup N C) :=
  centralRestrictionBotEquiv.symm
    ⟨map (ContinuousMonoidHom.id G) p hE.compatible_right x,
      map_mem_centralRestriction (Z := i.toMonoidHom.range) (ContinuousMonoidHom.id G) p
        hE.compatible_right (fun _ hn ↦ hn)
        (fun z hz ↦ Subgroup.mem_bot.2 ((hE.mulExact z).2 hz)) x.property⟩

/-- Inflating the descended class gives its projection to `H¹(G, C)`. -/
@[simp]
theorem infl_centralRestrictionQuotient
    (x : (centralRestriction N i.toMonoidHom.range : Set (NonabelianH1 G B))) :
    infl N (hE.centralRestrictionQuotient x) =
      map (ContinuousMonoidHom.id G) p hE.compatible_right x := by
  rw [centralRestrictionQuotient, infl_centralRestrictionBotEquiv_symm_apply]

/-- If `N` acts trivially on `C`, a class of `H¹(G, B)` has a representative mapping `N` to `K`
exactly when its projection to `H¹(G, C)` is inflated from `G ⧸ N`. -/
theorem mem_centralRestriction_iff (hNC : ∀ n ∈ N, ∀ c : C, n • c = c)
    {x : NonabelianH1 G B} :
    x ∈ centralRestriction N i.toMonoidHom.range ↔
      map (ContinuousMonoidHom.id G) p hE.compatible_right x ∈ Set.range (infl N) := by
  constructor
  · intro hx
    exact ⟨_, hE.infl_centralRestrictionQuotient ⟨x, hx⟩⟩
  · induction x using induction_on with | mk f =>
    rw [← centralRestriction_bot, map_mk, mk_mem_centralRestriction_iff hNC bot_le]
    intro hf
    exact NonabelianH1.mem_centralRestriction_iff.mpr
      ⟨f, fun n hn ↦ (hE.mulExact (f n)).1 (by simpa [Subgroup.mem_bot] using hf n hn), rfl⟩

/-- If `N` acts trivially on `C`, a class of `H¹(G ⧸ N, Cᴺ)` is in the image of
`H¹(N → G, K → B)` exactly when its inflation lifts to `H¹(G, B)`. -/
theorem mem_range_centralRestrictionQuotient_iff (hNC : ∀ n ∈ N, ∀ c : C, n • c = c)
    {y : NonabelianH1 (G ⧸ N) (FixedPoints.subgroup N C)} :
    y ∈ Set.range (hE.centralRestrictionQuotient (N := N)) ↔
      infl N y ∈ Set.range (map (ContinuousMonoidHom.id G) p hE.compatible_right) := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, (hE.infl_centralRestrictionQuotient x).symm⟩
  · rintro ⟨x, hx⟩
    refine ⟨⟨x, (hE.mem_centralRestriction_iff hNC).2 ⟨y, hx.symm⟩⟩, infl_injective N ?_⟩
    rw [infl_centralRestrictionQuotient, hx]

/-- The base point goes to the base point. -/
@[simp]
theorem centralRestrictionQuotient_one :
    hE.centralRestrictionQuotient (N := N) ⟨1, one_mem_centralRestriction⟩ = 1 := by
  apply infl_injective N
  rw [infl_centralRestrictionQuotient, map_one, infl_one]

end

variable {M : Type*} [AddCommGroup M] [TopologicalSpace M] [DistribMulAction G M]
  {i : Multiplicative M →ₜ* B} {p : B →ₜ* C} (hE : IsGroupExtension G i p)
  (hcent : i.toMonoidHom.range ≤ Subgroup.center B)
variable [IsTopologicalGroup B] [ContinuousSMul G B] [IsTopologicalAddGroup M] [ContinuousSMul G M]

/-- **Fibres.** For central `M`, two classes of `H¹(N → G, M → B)` have the same
image in `H¹(G ⧸ N, Cᴺ)` exactly when a class of `H¹(G, M)` maps one to the other. -/
theorem centralRestrictionQuotient_eq_iff
    {x y : (centralRestriction N i.toMonoidHom.range : Set (NonabelianH1 G B))} :
    hE.centralRestrictionQuotient x = hE.centralRestrictionQuotient y ↔
      ∃ z : ContCohomology.H1 G M,
        centralVAdd hE.map_smul_left hcent z (x : NonabelianH1 G B) = y := by
  rw [← (infl_injective N).eq_iff, infl_centralRestrictionQuotient,
    infl_centralRestrictionQuotient, hE.map_eq_map_iff_exists_centralVAdd hcent]

include hE hcent in
/-- **Finiteness.** For central `M`, if `H¹(G ⧸ N, Cᴺ)` and `H¹(G, M)` are finite,
then `H¹(N → G, M → B)` is finite. -/
theorem finite_centralRestriction [Finite (NonabelianH1 (G ⧸ N) (FixedPoints.subgroup N C))]
    [Finite (ContCohomology.H1 G M)] :
    (centralRestriction N i.toMonoidHom.range : Set (NonabelianH1 G B)).Finite := by
  refine Set.finite_coe_iff.1 (Set.finite_univ_iff.1 (Set.Finite.of_finite_fibers
    (hE.centralRestrictionQuotient (N := N)) (Set.toFinite _) ?_))
  rintro _ ⟨x, -, rfl⟩
  refine Set.Finite.of_finite_image ((Set.finite_range fun z : ContCohomology.H1 G M ↦
    centralVAdd hE.map_smul_left hcent z (x : NonabelianH1 G B)).subset ?_)
    Subtype.val_injective.injOn
  rintro _ ⟨x', hx', rfl⟩
  exact (hE.centralRestrictionQuotient_eq_iff (N := N) hcent).1 (Eq.symm hx'.2)

variable [ContinuousMul G] [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)]

variable (hN : ∀ n ∈ N, ∀ b : B, n • b = b)

include hcent hN in
/-- **Surjectivity.** Suppose `M` is central, `N` acts trivially on `B`, and inflation
`H²(G ⧸ N, Mᴺ) → H²(G, M)` is zero. If each cocycle on `G ⧸ N` with values in `Cᴺ` lifts
continuously to a function with values in `B`, every quotient class lifts. -/
theorem centralRestrictionQuotient_surjective
    (hlift : ∀ f : Cocycle (G ⧸ N) (FixedPoints.subgroup N C),
      ∃ b : G ⧸ N → B, Continuous b ∧ ∀ q, p (b q) = f q)
    (hinfl : ContCohomology.explicitInfl2 G M N = 0) :
    Function.Surjective (hE.centralRestrictionQuotient (N := N)) := by
  intro y
  have hNC : ∀ n ∈ N, ∀ c : C, n • c = c := fun n hn c ↦ by
    obtain ⟨b, rfl⟩ := hE.surjective c
    rw [← hE.map_smul_right, hN n hn]
  apply (hE.mem_range_centralRestrictionQuotient_iff hNC).2
  induction y using induction_on with | mk f =>
  rw [infl_mk]
  obtain ⟨b, hb, hbf⟩ := hlift f
  let c := f.map (QuotientTopGroup.mk N) (ContinuousMonoidHom.subgroupSubtype _)
    (subgroupSubtype_quotientMk_smul N)
  have hb' : Continuous (b ∘ QuotientTopGroup.mk N) := hb.comp (QuotientTopGroup.mk N).continuous
  have hbc (g : G) : p ((b ∘ QuotientTopGroup.mk N) g) = c g := by
    simpa [c] using hbf (g : G ⧸ N)
  -- Both descent and the lifting criterion concern the defect of this particular lift.
  obtain ⟨z, hz⟩ := hE.exists_Z2_eq_defect hcent hb' hbc
  have hinj {m m' : M} (h : i (ofAdd m) = i (ofAdd m')) : m = m' :=
    ofAdd.injective (hE.isEmbedding.injective h)
  have hright (g h : G) (n n' : N) :
      (z : G × G → M) (g * n, h * n') = (z : G × G → M) (g, h) := by
    apply hinj
    simp [hz, mul_smul, hN n n.property]
  have hfixed (n : N) (g h : G) : n • (z : G × G → M) (g, h) = (z : G × G → M) (g, h) :=
    hinj <| (hE.map_smul_left (n : G) (ofAdd ((z : G × G → M) (g, h)))).trans (hN n n.property _)
  have hz0 : (z : ContCohomology.H2 G M) = 0 := by
    rw [← ContCohomology.explicitInfl2_descendZ2 z hright hfixed, hinfl, zero_apply]
  obtain ⟨a, ha⟩ := (H2pi_eq_zero_iff_exists_cocycle_lift (i := i.toMonoidHom)
    (q := p.toMonoidHom) hE.isEmbedding hE.mulExact hE.map_smul_left hcent hb' hbc hz).1 hz0
  refine ⟨NonabelianH1.mk a, ?_⟩
  rw [map_mk]
  exact congrArg _ (Cocycle.ext fun g ↦ by simpa [c, Cocycle.map_apply] using ha g)

include hcent hN in
/-- For central `M`, trivial action of `N` on `B` and zero inflation in degree two, a continuous
section of `B → C` suffices for surjectivity. -/
theorem centralRestrictionQuotient_surjective_of_rightInverse {s : C → B} (hs : Continuous s)
    (hps : Function.RightInverse s p) (hinfl : ContCohomology.explicitInfl2 G M N = 0) :
    Function.Surjective (hE.centralRestrictionQuotient (N := N)) :=
  hE.centralRestrictionQuotient_surjective hcent hN (fun f ↦
    ⟨fun q ↦ s (f q), hs.comp (continuous_subtypeVal.comp f.continuous), fun q ↦ hps (f q)⟩)
    hinfl

end TauCeti.NonabelianH1.IsGroupExtension
