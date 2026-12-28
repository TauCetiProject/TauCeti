/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.InjectiveMap
public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.RealProjective
public import TauCeti.Topology.VectorBundle.MayerVietoris.DirectedUnion
public import TauCeti.Topology.VectorBundle.Projectivization.Tautological
import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.Restriction
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.Data.ZMod.Two
import TauCeti.LinearAlgebra.Projectivization.Basic
import TauCeti.Topology.VectorBundle.Projectivization.NonzeroVector

/-!
# The line class of a real projective bundle

Let `E → B` be a real vector bundle of rank `N + 1` with fibre inner products, `P(E)` its
projectivization, with projection `π : P(E) → B`, and `H → P(E)` its tautological line bundle, whose
fibre over a line of `E_b` is that line (`TauCeti.ProjectiveBundle.TautologicalBundle`). Every real
vector bundle has a unique Thom class with coefficients in `𝔽₂`
(`TauCeti.existsUnique_isThomClass_of_subsingleton_units`). The **line class**
`a ∈ H¹(P(E); 𝔽₂)` (`TauCeti.ProjectiveBundle.modTwoLineClass`) is the Euler class of the mod `2`
Thom class of `H`: the mod `2` Euler class of the tautological line bundle, its first
Stiefel–Whitney class.

The line class restricts on every fibre `π⁻¹(x) ≅ RPᴺ` to the generator of `H¹(RPᴺ; 𝔽₂)`
(`TauCeti.ProjectiveBundle.span_singularCohomologyMap_fiberι_modTwoLineClass_eq_top`). This is the
hypothesis of the Leray–Hirsch theorem for `P(E)`, so over a compact base the classes
`1, a, …, aᴺ` are a basis of `H*(P(E); 𝔽₂)` over `H*(B; 𝔽₂)`
(`TauCeti.ProjectiveBundle.lerayHirsch_singularCohomologyPow_modTwoLineClass_bijective`). Writing
`a^(N + 1)` in this basis defines the Stiefel–Whitney classes of `E` (Hatcher, *Vector Bundles and
K-Theory*, §3.1). In particular the projection `π` is injective on mod `2` cohomology when `E` has
positive rank (`TauCeti.ProjectiveBundle.singularCohomologyInjective_projHom`).

The restriction is computed by naturality of the Euler class: on the fibre over `x` it is the Euler
class of the mod `2` Thom class of `H` pulled back to `π⁻¹(x)`. For `N ≥ 1` the nonzero vectors of
that line bundle form a path-connected space, the image of `E_x ∖ {0}` under `v ↦ (ℝ v, v)`, so its
Euler class map is injective (`TauCeti.injective_eulerClass_of_pathConnectedSpace`), and the Thom
class is not zero (`TauCeti.IsThomClass.ne_zero`). Since `H¹(RPᴺ; 𝔽₂)` is one-dimensional, the
nonzero restriction spans it. For `N = 0` the fibre is a point, and for a bundle of rank zero it is
empty; both have vanishing `H¹`. The rank matters in the connectivity step: over a fibre of `P(E)`
the nonzero vectors of `H` are the nonzero vectors of `E_x`, which form two components when `E_x` is
a line.

For a line bundle `E` the tautological line of every point of `P(E)` is the whole fibre of `E`, so a
nowhere-vanishing section of `E` gives one of the tautological line bundle, and the line class
vanishes (`TauCeti.ProjectiveBundle.modTwoLineClass_eq_zero_of_forall_ne_zero`).

## Main definitions

* `TauCeti.ProjectiveBundle.modTwoLineClass`: the line class `a ∈ H¹(P(E); 𝔽₂)`, the mod `2`
  Euler class of the tautological line bundle.

## Main results

* `TauCeti.ProjectiveBundle.modTwoLineClass_eq`: the line class is the Euler class of any mod `2`
  Thom class of the tautological line bundle.
* `TauCeti.ProjectiveBundle.singularCohomologyMap_modTwoLineClass`,
  `TauCeti.ProjectiveBundle.singularCohomologyMap_modTwoLineClass_eq_zero_iff`: so are its
  pull-backs, and they vanish exactly when those of the Euler class do.
* `TauCeti.ProjectiveBundle.span_singularCohomologyMap_fiberι_modTwoLineClass_eq_top`: the line
  class restricts on every fibre to a generator of its first cohomology.
* `TauCeti.ProjectiveBundle.lerayHirsch_singularCohomologyPow_modTwoLineClass_bijective`: over a
  compact base, `1, a, …, aᴺ` is a basis of `H*(P(E); 𝔽₂)` over `H*(B; 𝔽₂)`.
* `TauCeti.ProjectiveBundle.eq_singularCohomologyPow_modTwoLineClass_of_ne_zero`: over a point,
  every nonzero class of `P(E)` is a power of the line class.
* `TauCeti.ProjectiveBundle.singularCohomologyInjective_projHom`: over a compact base, the
  projection `P(E) → B` is injective on mod `2` cohomology in positive rank.
* `TauCeti.ProjectiveBundle.modTwoLineClass_eq_zero_of_forall_ne_zero`: the line class of a line
  bundle with a nowhere-vanishing section vanishes.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §4 and §9 (the top Stiefel–Whitney class is the mod `2` Euler class).
* A. Hatcher, [*Vector Bundles and K-Theory*](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf),
  Section 3.1 (the projective bundle, the class of its tautological line and the definition of the
  Stiefel–Whitney classes).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Bundle Set Module
open scoped LinearAlgebra.Projectivization

namespace TauCeti.ProjectiveBundle

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] [FiniteDimensional ℝ F]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [FiniteDimensional ℝ V] [Fact (finrank ℝ V = finrank ℝ F)]

/-! ### The fibres of the projectivization -/

variable (F E V) in
/-- The fibre of the real projectivization `P(E)` over `x` is homeomorphic to `RPᴺ` when `E` has
rank `N + 1`: it is the projective space of the model fibre `V`, through the preferred
trivialization of `P(E)` at `x`. -/
private def fiberHomeomorphRealProjectiveSpace {N : ℕ} (hN : finrank ℝ F = N + 1) (x : B) :
    (projHom ℝ F E V).fiber x ≃ₜ RealProjectiveSpace N :=
  ((trivializationAt (ℙ ℝ V) (ProjectiveBundle ℝ F E V) x).preimageSingletonHomeomorph
    (FiberBundle.mem_baseSet_trivializationAt' x)).trans
    (RealProjectiveSpace.homeomorphProjectivizationOfFinrankEq
      ((Fact.out : finrank ℝ V = finrank ℝ F).trans hN)).symm

/-- The fibres of the projectivization of a bundle of rank zero are empty. -/
private theorem isEmpty_fiber (hF : finrank ℝ F = 0) (x : B) :
    IsEmpty ((projHom ℝ F E V).fiber x) :=
  have := isEmpty_totalSpace_of_finrank_eq_zero (E := E) (V := V) hF
  ⟨fun y ↦ isEmptyElim (α := TotalSpace (ℙ ℝ V) (ProjectiveBundle ℝ F E V)) y.val⟩

/-! ### The nonzero vectors of the tautological line over a fibre -/

variable (F E V) in
/-- The inclusion of the fibre of `P(E)` over `x`, as a continuous map; as a morphism of `TopCat`
it is `TopCat.Hom.fiberι` (`TauCeti.ProjectiveBundle.ofHom_fiberVal`). -/
private def fiberVal (x : B) :
    C((projHom ℝ F E V).fiber x, TotalSpace (ℙ ℝ V) (ProjectiveBundle ℝ F E V)) :=
  ⟨Subtype.val, continuous_subtypeVal⟩

private theorem ofHom_fiberVal (x : B) :
    TopCat.ofHom (fiberVal F E V x) = (projHom ℝ F E V).fiberι x :=
  TopCat.ext fun y ↦ (TopCat.Hom.fiberι_apply _ _ y).symm

/-- The point of the fibre of `P(E)` over `x` given by the line of a nonzero vector of `E x`. -/
private def fiberPoint (x : B) (v : {v : E x // v ≠ 0}) : (projHom ℝ F E V).fiber x :=
  ⟨lineOf V (⟨x, v.val⟩ : TotalSpace F E) v.property, rfl⟩

private theorem continuous_fiberPoint (x : B) :
    Continuous (fiberPoint (F := F) (E := E) (V := V) x) :=
  ((FiberBundle.continuous_totalSpaceMk (ℙ ℝ V) (ProjectiveBundle ℝ F E V) x).comp
    ((fiberHomeomorph x).symm.continuous.comp Projectivization.continuous_mk')).subtype_mk _

private theorem mem_pullbackTautologicalLine_fiberPoint (x : B) (v : {v : E x // v ≠ 0}) :
    v.val ∈ pullbackTautologicalLine ℝ F E V
      (lineOf V (⟨x, v.val⟩ : TotalSpace F E) v.property) := by
  rw [mem_pullbackTautologicalLine_iff, tautologicalLine_lineOf]
  exact Submodule.mem_span_singleton_self _

/-- A nonzero vector `v` of `E x`, as a nonzero vector of the tautological line bundle pulled back
to the fibre of `P(E)` over `x`, at the point `ℝ v`. -/
private def fiberZeroSectionComplOf (x : B) (v : {v : E x // v ≠ 0}) :
    zeroSectionCompl (Fin 1 → ℝ)
      ((⇑(fiberVal F E V x)) *ᵖ (TautologicalBundle ℝ F E V)) :=
  ⟨⟨fiberPoint x v, ⟨v.val, mem_pullbackTautologicalLine_fiberPoint x v⟩⟩,
    mem_zeroSectionCompl.2 fun h ↦ v.property (congrArg Subtype.val h)⟩

private theorem continuous_fiberZeroSectionComplOf (x : B) :
    Continuous (fiberZeroSectionComplOf (F := F) (E := E) (V := V) x) := by
  -- The total spaces of the pullback to the fibre and of the tautological line carry the
  -- topologies induced from the base and from the total space of `E`.
  refine Continuous.subtype_mk ?_ _
  refine (inducing_pullbackTotalSpaceEmbedding (Fin 1 → ℝ) (TautologicalBundle ℝ F E V)
    _).continuous_iff.2 ((continuous_fiberPoint x).prodMk ?_)
  refine (isEmbedding_totalSpace_subbundle F (Fin 1 → ℝ)
    (pullbackTautologicalLine ℝ F E V)).continuous_iff.2 ?_
  refine (inducing_pullbackTotalSpaceEmbedding F E _).continuous_iff.2
    ((continuous_subtypeVal.comp (continuous_fiberPoint x)).prodMk ?_)
  exact (FiberBundle.continuous_totalSpaceMk F E x).comp continuous_subtypeVal

private theorem surjective_fiberZeroSectionComplOf (x : B) :
    Function.Surjective (fiberZeroSectionComplOf (F := F) (E := E) (V := V) x) := by
  rintro ⟨⟨⟨⟨b, z⟩, hb⟩, w⟩, hw⟩
  obtain rfl : b = x := hb
  -- The fibre of the pulled-back bundle at `⟨b, z⟩` is the tautological line of `⟨b, z⟩`.
  let w' : pullbackTautologicalLine ℝ F E V ⟨b, z⟩ := w
  have hw₀ : (w'.val : E b) ≠ 0 := fun h ↦ mem_zeroSectionCompl.1 hw (Subtype.ext h)
  -- The line of `w` is the point `z` of the fibre.
  have hmem := mem_pullbackTautologicalLine_iff.1 w'.property
  rw [tautologicalLine_def] at hmem
  have hz : (fiberHomeomorph b).symm (Projectivization.mk ℝ (w'.val : E b) hw₀) = z :=
    (Homeomorph.symm_apply_eq _).2 (Projectivization.mem_submodule_iff.1 hmem hw₀)
  refine ⟨⟨(w'.val : E b), hw₀⟩, Subtype.ext (TotalSpace.ext (Subtype.ext ?_) ?_)⟩
  · exact congrArg (TotalSpace.mk b) hz
  · exact (Subtype.heq_iff_coe_eq fun a ↦ Iff.of_eq
      (congrArg (fun y ↦ (a : E b) ∈ pullbackTautologicalLine ℝ F E V ⟨b, y⟩) hz)).2 rfl

/-- For `E` of rank at least two, the nonzero vectors of the tautological line bundle pulled back
to a fibre of `P(E)` form a path-connected space: they are the nonzero vectors of `E x`. -/
private theorem pathConnectedSpace_zeroSectionCompl_fiber (hF : 1 < finrank ℝ F) (x : B) :
    PathConnectedSpace (zeroSectionCompl (Fin 1 → ℝ)
      ((⇑(fiberVal F E V x)) *ᵖ (TautologicalBundle ℝ F E V))) := by
  let e := (trivializationAt F E x).continuousLinearEquivAt ℝ x
    (FiberBundle.mem_baseSet_trivializationAt' x)
  have hrank : 1 < Module.rank ℝ (E x) := by
    rw [e.toLinearEquiv.rank_eq, ← Module.finrank_eq_rank]
    exact_mod_cast hF
  have : PathConnectedSpace {v : E x // v ≠ 0} :=
    isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_compl_singleton_of_one_lt_rank hrank 0)
  exact (surjective_fiberZeroSectionComplOf x).pathConnectedSpace
    (continuous_fiberZeroSectionComplOf x)

/-! ### The line class -/

variable (F E V) in
/-- The **line class** `a ∈ H¹(P(E); 𝔽₂)` of the real projectivization `P(E)`: the Euler class of
the mod `2` Thom class of the tautological line bundle, read in degree
`1 = finrank ℝ (Fin 1 → ℝ)`. It is characterized by
`TauCeti.ProjectiveBundle.modTwoLineClass_eq`. -/
def modTwoLineClass :
    (TopCat.of (TotalSpace (ℙ ℝ V) (ProjectiveBundle ℝ F E V))).singularCohomology
      (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) 1 :=
  (finrank_fin_fun ℝ : finrank ℝ (Fin 1 → ℝ) = 1) ▸
    eulerClass (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
      (Fin 1 → ℝ) (TautologicalBundle ℝ F E V) _
      (existsUnique_isThomClass_of_subsingleton_units (F := Fin 1 → ℝ)
        (E := TautologicalBundle ℝ F E V) (ZMod 2)).exists.choose

/-- The line class is the Euler class of any mod `2` Thom class of the tautological line bundle,
read in degree `1`: that Thom class is unique. -/
theorem modTwoLineClass_eq
    {u : (thomPair (Fin 1 → ℝ) (TautologicalBundle ℝ F E V)).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
      (finrank ℝ (Fin 1 → ℝ))}
    (hu : IsThomClass (Fin 1 → ℝ) (TautologicalBundle ℝ F E V) u) :
    modTwoLineClass F E V = (finrank_fin_fun ℝ : finrank ℝ (Fin 1 → ℝ) = 1) ▸
      eulerClass (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
        (Fin 1 → ℝ) (TautologicalBundle ℝ F E V) _ u := by
  rw [modTwoLineClass, (existsUnique_isThomClass_of_subsingleton_units (ZMod 2)).unique
    (existsUnique_isThomClass_of_subsingleton_units (ZMod 2)).exists.choose_spec hu]

/-- The pull-back of the line class along a map `f` is the pull-back of the Euler class of any mod
`2` Thom class of the tautological line bundle, read in degree `1`. -/
theorem singularCohomologyMap_modTwoLineClass {Y : TopCat.{0}}
    (f : Y ⟶ TopCat.of (TotalSpace (ℙ ℝ V) (ProjectiveBundle ℝ F E V)))
    {u : (thomPair (Fin 1 → ℝ) (TautologicalBundle ℝ F E V)).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
      (finrank ℝ (Fin 1 → ℝ))}
    (hu : IsThomClass (Fin 1 → ℝ) (TautologicalBundle ℝ F E V) u) :
    TopCat.singularCohomologyMap f 1 (modTwoLineClass F E V) =
      (finrank_fin_fun ℝ : finrank ℝ (Fin 1 → ℝ) = 1) ▸ TopCat.singularCohomologyMap f _
        (eulerClass (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
          (Fin 1 → ℝ) (TautologicalBundle ℝ F E V) _ u) := by
  rw [modTwoLineClass_eq hu, TopCat.singularCohomologyMap_cast]

/-- The pull-back of the line class along a map `f` vanishes exactly when the pull-back of the
Euler class of a mod `2` Thom class of the tautological line bundle does. -/
theorem singularCohomologyMap_modTwoLineClass_eq_zero_iff {Y : TopCat.{0}}
    (f : Y ⟶ TopCat.of (TotalSpace (ℙ ℝ V) (ProjectiveBundle ℝ F E V)))
    {u : (thomPair (Fin 1 → ℝ) (TautologicalBundle ℝ F E V)).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
      (finrank ℝ (Fin 1 → ℝ))}
    (hu : IsThomClass (Fin 1 → ℝ) (TautologicalBundle ℝ F E V) u) :
    TopCat.singularCohomologyMap f 1 (modTwoLineClass F E V) = 0 ↔
      TopCat.singularCohomologyMap f _
        (eulerClass (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
          (Fin 1 → ℝ) (TautologicalBundle ℝ F E V) _ u) = 0 := by
  rw [singularCohomologyMap_modTwoLineClass f hu, TopCat.singularCohomology_cast_eq_zero_iff]
  exact Iff.rfl

/-- For `E` of rank at least two, the Euler class of a mod `2` Thom class of the tautological line
bundle restricts to a nonzero class on the fibre of `P(E)` over `x`. -/
private theorem singularCohomologyMap_fiberι_eulerClass_ne_zero (hF : 1 < finrank ℝ F) (x : B)
    {u : (thomPair (Fin 1 → ℝ) (TautologicalBundle ℝ F E V)).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
      (finrank ℝ (Fin 1 → ℝ))}
    (hu : IsThomClass (Fin 1 → ℝ) (TautologicalBundle ℝ F E V) u) :
    TopCat.singularCohomologyMap ((projHom ℝ F E V).fiberι x) _
      (eulerClass (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
        (Fin 1 → ℝ) (TautologicalBundle ℝ F E V) _ u) ≠ 0 := by
  have := pathConnectedSpace_zeroSectionCompl_fiber (F := F) (E := E) (V := V) hF x
  have : Nonempty ((projHom ℝ F E V).fiber x) :=
    ⟨(Classical.arbitrary (zeroSectionCompl (Fin 1 → ℝ)
      ((⇑(fiberVal F E V x)) *ᵖ (TautologicalBundle ℝ F E V)))).val.proj⟩
  rw [← ofHom_fiberVal]
  intro h0
  -- By naturality the restriction is the Euler class of the pulled-back Thom class, which is
  -- injective on the nonzero Thom class of the pullback. Term-mode steps: the zero of the fibres of
  -- the pullback enters its Thom pair through `pullbackThomPairMap` and through its vector bundle
  -- structure as two instances that agree only up to unfolding, so the composite is not rewritten.
  refine (hu.pullback (fiberVal F E V x)).ne_zero
    (injective_eulerClass_of_pathConnectedSpace _ _ _ _ _ (finrank_fin_fun ℝ)
      (((ConcreteCategory.comp_apply _ _ _).symm.trans
        ((ConcreteCategory.congr_hom (eulerClass_pullback (R := ModuleCat.of (ZMod 2) (ZMod 2))
          (k := ZMod 2) (M := ModuleCat.of (ZMod 2) (ZMod 2)) (Fin 1 → ℝ)
          (TautologicalBundle ℝ F E V) (fiberVal F E V x)
          (finrank ℝ (Fin 1 → ℝ))) u).trans (ConcreteCategory.comp_apply _ _ _))).trans
        (h0.trans (map_zero _).symm)))

/-- **The line class generates the cohomology of every fibre**: its restriction to the fibre
`π⁻¹(x)` of `P(E)`, which is `RPᴺ` for `E` of rank `N + 1`, spans `H¹(π⁻¹(x); 𝔽₂)`. -/
theorem span_singularCohomologyMap_fiberι_modTwoLineClass_eq_top (x : B) :
    Submodule.span (ZMod 2)
      {TopCat.singularCohomologyMap ((projHom ℝ F E V).fiberι x) 1 (modTwoLineClass F E V)} =
        ⊤ := by
  rcases (finrank ℝ F).eq_zero_or_pos with hF | hF
  · -- For a bundle of rank zero the fibre is empty.
    have := isEmpty_fiber (E := E) (V := V) hF x
    have := ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_isEmpty
      (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2) (M := 𝟙_ (ModuleCat.{0} (ZMod 2)))
      ((projHom ℝ F E V).fiber x) 1)
    exact Subsingleton.elim _ _
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_one_of_ne_zero hF.ne'
  let L := (asIso (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2)
    (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) (TopCat.isoOfHomeo (X := (projHom ℝ F E V).fiber x)
      (Y := TopCat.of (RealProjectiveSpace N))
      (fiberHomeomorphRealProjectiveSpace F E V hN x)).hom 1)).toLinearEquiv
  rcases Nat.eq_zero_or_pos N with rfl | hN1
  · -- For a line bundle the fibre is a point, whose `H¹` vanishes.
    have : Subsingleton (RealProjectiveSpace.ModTwoCohomology 0 1) :=
      ⟨fun a b ↦ (RealProjectiveSpace.ModTwoCohomology.eq_zero_of_lt one_pos a).trans
        (RealProjectiveSpace.ModTwoCohomology.eq_zero_of_lt one_pos b).symm⟩
    have := L.symm.injective.subsingleton
    exact Subsingleton.elim _ _
  -- For `N ≥ 1`, `H¹(RPᴺ; 𝔽₂)` is one-dimensional, so it suffices that the restriction is nonzero.
  have hu := (existsUnique_isThomClass_of_subsingleton_units (F := Fin 1 → ℝ)
    (E := TautologicalBundle ℝ F E V) (ZMod 2)).exists.choose_spec
  rw [← L.apply_symm_apply (TopCat.singularCohomologyMap _ 1 _),
    L.span_singleton_apply_eq_top_iff, RealProjectiveSpace.span_singleton_eq_top_iff hN1,
    L.symm.map_ne_zero_iff, ne_eq, singularCohomologyMap_modTwoLineClass_eq_zero_iff _ hu]
  exact singularCohomologyMap_fiberι_eulerClass_ne_zero (by lia) x hu

/-- **The Leray–Hirsch theorem for the line class.** Let `E` be a real vector bundle of rank
`N + 1` with fibre inner products over a compact base `B`, and `a` the line class of its
projectivization `P(E)`. Then every class of `P(E)` is uniquely a sum `∑_{d ≤ N} π^* b_d ⌣ aᵈ` with
`b_d ∈ H^{n - d}(B; 𝔽₂)`: the Leray–Hirsch map of the classes `1, a, …, aᴺ` is bijective in every
degree `n`. -/
theorem lerayHirsch_singularCohomologyPow_modTwoLineClass_bijective [CompactSpace B] {N : ℕ}
    (hN : finrank ℝ F = N + 1) (n : ℕ) :
    Function.Bijective (TopCat.lerayHirsch (projHom ℝ F E V) n
      fun d (_ : {_u : Unit // d ≤ N}) ↦
        TopCat.singularCohomologyPow (modTwoLineClass F E V) d (mul_one d)) :=
  lerayHirsch_singularCohomologyPow_bijective hN (modTwoLineClass F E V)
    (span_singularCohomologyMap_fiberι_modTwoLineClass_eq_top) n

/-- Over a point, every nonzero mod `2` class of degree `n` of a real projective bundle is the
`n`-th power of the line class. -/
theorem eq_singularCohomologyPow_modTwoLineClass_of_ne_zero [Unique B] {n : ℕ}
    {c : (TopCat.of (TotalSpace (ℙ ℝ V) (ProjectiveBundle ℝ F E V))).singularCohomology
      (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) n} (hc : c ≠ 0) :
    c = TopCat.singularCohomologyPow (modTwoLineClass F E V) n (mul_one n) := by
  have hF : finrank ℝ F ≠ 0 := by
    intro h
    have := isEmpty_totalSpace_of_finrank_eq_zero (E := E) (V := V) h
    exact hc ((ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_isEmpty
      (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) _ n)).elim _ _)
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_one_of_ne_zero hF
  obtain ⟨ξ, rfl⟩ :=
    (lerayHirsch_singularCohomologyPow_modTwoLineClass_bijective (E := E) (V := V) hN n).2 c
  -- The whole space is the fibre over the point, so `c` is a combination of the powers of degree
  -- `n`, of which there is at most one.
  have h := TopCat.singularCohomologyMap_lerayHirsch_of_comp_eq_const (projHom ℝ F E V) (𝟙 _)
    default (TopCat.ext fun _ ↦ Subsingleton.elim (α := B) _ _) n
    (fun d (_ : {_u : Unit // d ≤ N}) ↦
      TopCat.singularCohomologyPow (modTwoLineClass F E V) d (mul_one d)) ξ
  simp only [TopCat.singularCohomologyMap_id, ModuleCat.id_apply] at h
  rw [h] at hc ⊢
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  rw [Fintype.sum_subsingleton _ i]
  obtain ⟨s, hs⟩ : ∃ s : ZMod 2, singularCohomologyZeroEval (X := TopCat.of B) default
    (ξ ⟨⟨(n, 0), add_zero n⟩, i⟩) = s := ⟨_, rfl⟩
  rw [hs] at hi ⊢
  rw [ZMod.ne_zero_iff_eq_one.1 (left_ne_zero_of_smul hi), one_smul]

/-- **The projection of a projectivization is injective on mod `2` cohomology.** For a real vector
bundle `E` of positive rank over a compact base `B`, the projection `P(E) → B` induces injective
maps `Hⁿ(B; 𝔽₂) → Hⁿ(P(E); 𝔽₂)` in every degree, by the Leray–Hirsch theorem for the line class. -/
theorem singularCohomologyInjective_projHom [CompactSpace B] (h : 0 < finrank ℝ F) :
    TopCat.singularCohomologyInjective (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) (projHom ℝ F E V) :=
  (TopCat.singularCohomologyInjective_iff _).2 <|
    injective_singularCohomologyMap_projHom (Nat.succ_pred_eq_of_pos h).symm
      (modTwoLineClass F E V) span_singularCohomologyMap_fiberι_modTwoLineClass_eq_top

/-! ### Line bundles with a nowhere-vanishing section -/

/-- **The line class of a line bundle with a nowhere-vanishing section vanishes.** For a line
bundle `E` the tautological line of every point of `P(E)` is the whole fibre of `E`, so a section
`s` of `E` without zeros gives the section `y ↦ s (π y)` of the tautological line bundle without
zeros, which kills its Euler class. -/
theorem modTwoLineClass_eq_zero_of_forall_ne_zero (h : finrank ℝ F = 1) {s : ∀ b, E b}
    (hs : Continuous fun b ↦ TotalSpace.mk' F b (s b)) (hs₀ : ∀ b, s b ≠ 0) :
    modTwoLineClass F E V = 0 := by
  -- The section `y ↦ s (π y)` of the tautological line bundle, through its tautological lines.
  let t : ∀ y, TautologicalBundle ℝ F E V y := fun y ↦
    ⟨s y.proj, mem_pullbackTautologicalLine_iff.2 <| by
      rw [tautologicalLine_eq_top_of_finrank_eq_one h]
      exact Submodule.mem_top⟩
  have ht : Continuous fun y ↦ TotalSpace.mk' (Fin 1 → ℝ) y (t y) := by
    -- The total space of the tautological line bundle has the topology of a subspace of `π^* E`.
    refine (isEmbedding_totalSpace_subbundle F (Fin 1 → ℝ)
      (pullbackTautologicalLine ℝ F E V)).continuous_iff.2 ?_
    exact (inducing_pullbackTotalSpaceEmbedding F E _).continuous_iff.2
      (continuous_id.prodMk (hs.comp (FiberBundle.continuous_proj (ℙ ℝ V) _)))
  have hu := (existsUnique_isThomClass_of_subsingleton_units (F := Fin 1 → ℝ)
    (E := TautologicalBundle ℝ F E V) (ZMod 2)).exists.choose_spec
  have h0 := singularCohomologyMap_modTwoLineClass_eq_zero_iff (E := E) (V := V) (𝟙 _) hu
  rw [TopCat.singularCohomologyMap_id, TopCat.singularCohomologyMap_id] at h0
  refine h0.2 ?_
  rw [eulerClass_eq_zero_of_forall_ne_zero (Fin 1 → ℝ) (TautologicalBundle ℝ F E V) ht
    (fun y h' ↦ hs₀ y.proj (congrArg Subtype.val h'))]
  simp

end TauCeti.ProjectiveBundle
