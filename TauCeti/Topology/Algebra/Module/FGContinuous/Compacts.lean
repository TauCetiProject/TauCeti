/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.Topology.Algebra.Module.FGContinuous.Basic
import TauCeti.Topology.Maps.OpenQuotient

/-!
# Functions that are FG-continuous on compact subsets

Let `R` be a topological ring, for instance `ℤ_ℓ`, and `M` an `R`-module without a topology. On a
space `X` that is not compact, FG-continuity (`TauCeti.FGContinuous`) is too strong: it asks for one
finitely generated submodule that contains all values. For example, an unramified character of the
Weil group of a local field, with values in `ℚ_ℓˣ`, usually has values in no finitely generated
`ℤ_ℓ`-submodule of `ℚ_ℓ`. This file studies the functions `X → M` whose restriction to each compact
subset of `X` is FG-continuous.

For a Hausdorff space `X`, these are the functions `f` such that `f ∘ g` is FG-continuous for all
continuous maps `g : S → X` from a compact Hausdorff space
(`TauCeti.fgContinuousOnCompacts_iff_forall_comp`). So, for an algebra `M`, they are the maps of
condensed sets from `X` to the relatively discrete condensed algebra `TauCeti.relativelyDiscrete`.

As for `TauCeti.FGContinuous`, the closure properties are `fun_prop` lemmas.

## Main definitions

* `TauCeti.FGContinuousOnCompacts R f`: the function `f` is FG-continuous on each compact subset.

## Main results

* `TauCeti.fgContinuousOnCompacts_iff_fgContinuous`: on a compact space, this is FG-continuity.
* `TauCeti.FGContinuousOnCompacts.of_isClopen_cover`: the condition can be tested on the members of
  a cover by open and closed sets.
* `TauCeti.fgContinuousOnCompacts_iff_openSubgroup`: on a topological group, it can be tested on
  the left cosets of an open subgroup.
* `IsOpenQuotientMap.fgContinuousOnCompacts_iff`: it can be tested after an open quotient map from a
  weakly locally compact space.
* `TauCeti.fgContinuousOnCompacts_comp_iff_of_injective`: over a noetherian profinite ring, it can
  be tested after an injective linear map.
* `TauCeti.fgContinuousOnCompacts_iff_isLocallyConstant_of_isOpen_torsionOf`: on a weakly locally
  compact space, the functions to a module whose elements have open annihilators that satisfy the
  condition are the locally constant functions.
* `TauCeti.FGContinuousOnCompacts.isClosed_eq`: over a noetherian compact Hausdorff ring, two
  functions on a weakly locally compact space that satisfy the condition agree on a closed set.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.1.
-/

public section

universe u

open Topology

namespace TauCeti

section Defs

variable (R : Type*) {X M : Type*} [Semiring R] [TopologicalSpace R] [TopologicalSpace X]
  [AddCommMonoid M] [Module R M]

/-- A function `f : X → M` from a topological space to a module over a topological ring `R` is
*FG-continuous on compact subsets* if its restriction to each compact subset of `X` takes values in
a finitely generated submodule and is continuous for the module topology of that submodule. -/
@[fun_prop]
def FGContinuousOnCompacts (f : X → M) : Prop :=
  ∀ K : Set X, IsCompact K → FGContinuous R fun x : K ↦ f x

variable {R} in
/-- A function is FG-continuous on compact subsets exactly when its restriction to each compact
subset is FG-continuous. -/
theorem fgContinuousOnCompacts_iff {f : X → M} : FGContinuousOnCompacts R f ↔
    ∀ K : Set X, IsCompact K → FGContinuous R fun x : K ↦ f x := .rfl

end Defs

section Semiring

variable {R X Y S M M' : Type*} [Semiring R] [TopologicalSpace R] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace S] [AddCommMonoid M] [Module R M]
  [AddCommMonoid M'] [Module R M'] {f f' : X → M}

/-- An FG-continuous function is FG-continuous on compact subsets. -/
theorem FGContinuous.fgContinuousOnCompacts (hf : FGContinuous R f) :
    FGContinuousOnCompacts R f :=
  fun _ _ ↦ hf.comp continuous_subtypeVal

namespace FGContinuousOnCompacts

/-- The composition with a continuous map from a compact space is FG-continuous. -/
theorem fgContinuous_comp [CompactSpace S] (hf : FGContinuousOnCompacts R f) {g : S → X}
    (hg : Continuous g) : FGContinuous R fun s ↦ f (g s) :=
  (hf _ (isCompact_range hg)).comp (hg.subtype_mk Set.mem_range_self)

/-- FG-continuity on compact subsets is preserved by continuous changes of the source. -/
@[fun_prop]
theorem comp (hf : FGContinuousOnCompacts R f) {g : Y → X} (hg : Continuous g) :
    FGContinuousOnCompacts R fun y ↦ f (g y) := fun _ hK ↦
  have := isCompact_iff_compactSpace.1 hK
  hf.fgContinuous_comp (hg.comp continuous_subtypeVal)

/-- Constant functions are FG-continuous on compact subsets. -/
@[fun_prop]
theorem const (m : M) : FGContinuousOnCompacts R fun _ : X ↦ m :=
  (FGContinuous.const m).fgContinuousOnCompacts

/-- The zero function is FG-continuous on compact subsets. -/
theorem zero : FGContinuousOnCompacts R fun _ : X ↦ (0 : M) := .const 0

/-- A linear map preserves FG-continuity on compact subsets. -/
@[fun_prop]
theorem map (hf : FGContinuousOnCompacts R f) (φ : M →ₗ[R] M') :
    FGContinuousOnCompacts R fun x ↦ φ (f x) :=
  fun K hK ↦ (hf K hK).map φ

/-- Multiplication with a scalar preserves FG-continuity on compact subsets. -/
@[fun_prop]
theorem const_smul (hf : FGContinuousOnCompacts R f) (r : R) :
    FGContinuousOnCompacts R fun x ↦ r • f x :=
  fun K hK ↦ (hf K hK).const_smul r

/-- The negative of a function that is FG-continuous on compact subsets is so too. -/
@[fun_prop]
theorem neg {M : Type*} [AddCommGroup M] [Module R M] {f : X → M}
    (hf : FGContinuousOnCompacts R f) : FGContinuousOnCompacts R fun x ↦ -f x :=
  fun K hK ↦ (hf K hK).neg

/-- The sum of two functions that are FG-continuous on compact subsets is so too. -/
@[fun_prop]
theorem add (hf : FGContinuousOnCompacts R f) (hf' : FGContinuousOnCompacts R f') :
    FGContinuousOnCompacts R fun x ↦ f x + f' x :=
  fun K hK ↦ (hf K hK).add (hf' K hK)

/-- The difference of two functions that are FG-continuous on compact subsets is so too. -/
@[fun_prop]
theorem sub {M : Type*} [AddCommGroup M] [Module R M] {f f' : X → M}
    (hf : FGContinuousOnCompacts R f) (hf' : FGContinuousOnCompacts R f') :
    FGContinuousOnCompacts R fun x ↦ f x - f' x :=
  fun K hK ↦ (hf K hK).sub (hf' K hK)

/-- A finite sum of functions that are FG-continuous on compact subsets is so too. -/
@[fun_prop]
theorem sum {ι : Type*} {t : Finset ι} {f : ι → X → M}
    (hf : ∀ i ∈ t, FGContinuousOnCompacts R (f i)) :
    FGContinuousOnCompacts R fun x ↦ ∑ i ∈ t, f i x :=
  fun K hK ↦ .sum fun i hi ↦ hf i hi K hK

/-- A function to a finite product of modules is FG-continuous on compact subsets if its coordinates
are. -/
@[fun_prop]
theorem pi {ι : Type*} [Finite ι] {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    {f : X → ∀ i, M i} (hf : ∀ i, FGContinuousOnCompacts R fun x ↦ f x i) :
    FGContinuousOnCompacts R f :=
  fun K hK ↦ .pi fun i ↦ hf i K hK

/-- FG-continuity on compact subsets can be tested on the members of a cover by open and closed
subsets. -/
theorem of_isClopen_cover {ι : Type*} {U : ι → Set X} (hU : ∀ i, IsClopen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) (hf : ∀ i, FGContinuousOnCompacts R fun x : U i ↦ f x) :
    FGContinuousOnCompacts R f := fun K hK ↦ by
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U (fun i ↦ (hU i).isOpen)
    fun x _ ↦ Set.mem_iUnion.2 (hcover x)
  refine (isOpenQuotientMap_sigma_val_of_isOpen (U := fun i : t ↦ (Subtype.val ⁻¹' U i : Set K))
    (fun i ↦ (hU i).isOpen.preimage continuous_subtypeVal)
    fun x ↦ by simpa using ht x.property).isQuotientMap.fgContinuous_iff.2
      (fgContinuous_sigma_iff.2 fun i ↦ ?_)
  have := isCompact_iff_compactSpace.1 hK
  have := isCompact_iff_compactSpace.1
    ((hU i).isClosed.preimage (continuous_subtypeVal (p := (· ∈ K)))).isCompact
  exact (hf i).fgContinuous_comp
    (g := fun x : (Subtype.val ⁻¹' U i : Set K) ↦ ⟨x.val.val, x.property⟩) (by fun_prop)

end FGContinuousOnCompacts

/-- A function that is chosen by a locally constant index `q` among functions `F i` that are
FG-continuous on compact subsets is FG-continuous on compact subsets. -/
theorem _root_.IsLocallyConstant.fgContinuousOnCompacts_apply {ι : Type*} {q : X → ι}
    (hq : IsLocallyConstant q) {F : ι → X → M} (hF : ∀ i, FGContinuousOnCompacts R (F i)) :
    FGContinuousOnCompacts R fun x ↦ F (q x) x := fun K hK ↦
  have := isCompact_iff_compactSpace.1 hK
  (hq.comp_continuous continuous_subtypeVal).fgContinuous_apply
    (F := fun i (x : K) ↦ F i x) fun i ↦ hF i K hK

/-- A locally constant function is FG-continuous on compact subsets. -/
theorem FGContinuousOnCompacts.of_isLocallyConstant (hf : IsLocallyConstant f) :
    FGContinuousOnCompacts R f :=
  hf.fgContinuousOnCompacts_apply (F := fun m _ ↦ m) .const

/-- On a compact space, FG-continuity on compact subsets is FG-continuity. -/
@[simp]
theorem fgContinuousOnCompacts_iff_fgContinuous [CompactSpace X] :
    FGContinuousOnCompacts R f ↔ FGContinuous R f :=
  ⟨fun hf ↦ hf.fgContinuous_comp continuous_id, FGContinuous.fgContinuousOnCompacts⟩

/-- FG-continuity on compact subsets can be tested after composition with an open quotient map from
a weakly locally compact space. -/
theorem _root_.IsOpenQuotientMap.fgContinuousOnCompacts_iff [WeaklyLocallyCompactSpace X]
    {π : X → Y} (hπ : IsOpenQuotientMap π) {f : Y → M} :
    FGContinuousOnCompacts R f ↔ FGContinuousOnCompacts R fun x ↦ f (π x) := by
  refine ⟨fun hf ↦ hf.comp hπ.continuous, fun hf K hK ↦ ?_⟩
  have := isCompact_iff_compactSpace.1 hK
  choose C hC hCx using fun x : X ↦ exists_compact_mem_nhds x
  -- The images of the interiors of compact neighbourhoods are an open cover of `K`.
  have hU (x : X) : IsOpen (π '' interior (C x)) := hπ.isOpenMap _ isOpen_interior
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x ↦ π '' interior (C x)) hU fun y _ ↦ by
    obtain ⟨x, rfl⟩ := hπ.surjective y
    exact Set.mem_iUnion.2 ⟨x, x, mem_interior_iff_mem_nhds.2 (hCx x), rfl⟩
  refine .of_iUnion_isOpen (U := fun x : t ↦ (Subtype.val ⁻¹' (π '' interior (C x)) : Set K))
    (fun x ↦ (hU x).preimage continuous_subtypeVal)
    (Set.iUnion_eq_univ_iff.2 fun y ↦ by simpa using ht y.property) fun x ↦ ?_
  -- On the image of `interior (C x)` the function is FG-continuous, because it is so on `C x`.
  have hq : IsQuotientMap (Set.imageFactorization π (interior (C x))) :=
    (((hπ.isOpenMap.domRestrict isOpen_interior).subtype_mk _).isQuotientMap
      ((hπ.continuous.comp continuous_subtypeVal).subtype_mk _) Set.imageFactorization_surjective)
  have hx : FGContinuous R fun y : π '' interior (C x) ↦ f y :=
    hq.fgContinuous_iff.2 ((hf _ (hC x)).comp (continuous_inclusion interior_subset))
  exact hx.comp (π := fun y : (Subtype.val ⁻¹' (π '' interior (C x)) : Set K) ↦
    (⟨y.val.val, y.property⟩ : π '' interior (C x))) (by fun_prop)

/-- On a Hausdorff space, FG-continuity on compact subsets can be tested by composition with the
continuous maps from compact Hausdorff spaces in the same universe. -/
theorem fgContinuousOnCompacts_iff_forall_comp {X : Type u} [TopologicalSpace X] [T2Space X]
    {f : X → M} : FGContinuousOnCompacts R f ↔
      ∀ (S : Type u) [TopologicalSpace S] [CompactSpace S] [T2Space S] (g : C(S, X)),
        FGContinuous R fun s ↦ f (g s) :=
  ⟨fun hf _ _ _ _ g ↦ hf.fgContinuous_comp g.continuous, fun hf K hK ↦
    have := isCompact_iff_compactSpace.1 hK
    hf K ⟨_, continuous_subtypeVal⟩⟩

/-- **FG-continuity on compact subsets of a topological group can be tested on the left cosets of an
open subgroup.** -/
theorem fgContinuousOnCompacts_iff_openSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] (U : OpenSubgroup G) {f : G → M} :
    FGContinuousOnCompacts R f ↔ ∀ g : G, FGContinuousOnCompacts R fun u : U ↦ f (g * u) := by
  refine ⟨fun hf g ↦ hf.comp (by fun_prop), fun hf ↦ ?_⟩
  refine .of_isClopen_cover (U := fun g : G ↦ (g⁻¹ * ·) ⁻¹' (U : Set G))
    (fun g ↦ U.isClopen.preimage (by fun_prop)) (fun g ↦ ⟨g, by simp⟩) fun g ↦ ?_
  simpa using (hf g).comp (g := fun x : (g⁻¹ * ·) ⁻¹' (U : Set G) ↦ (⟨g⁻¹ * x, x.property⟩ : U))
    (by fun_prop)

end Semiring

section Ring

variable {R X : Type*} [TopologicalSpace R] [TopologicalSpace X]

/-- On a weakly locally compact space, the functions to a module whose elements have open
annihilators that are FG-continuous on compact subsets are the locally constant functions. -/
theorem fgContinuousOnCompacts_iff_isLocallyConstant_of_isOpen_torsionOf [Ring R]
    [ContinuousAdd R] {M : Type*} [AddCommGroup M] [Module R M] [WeaklyLocallyCompactSpace X]
    (h : ∀ m : M, IsOpen (Ideal.torsionOf R M m : Set R)) {f : X → M} :
    FGContinuousOnCompacts R f ↔ IsLocallyConstant f := by
  refine ⟨fun hf ↦ (IsLocallyConstant.iff_eventually_eq f).2 fun x ↦ ?_, .of_isLocallyConstant⟩
  obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds x
  have := isCompact_iff_compactSpace.1 hK
  have hloc := (fgContinuous_iff_isLocallyConstant_of_isOpen_torsionOf h).1 (hf K hK)
  have := (IsLocallyConstant.iff_eventually_eq _).1 hloc ⟨x, mem_of_mem_nhds hx⟩
  rw [nhds_subtype_eq_comap, Filter.eventually_comap] at this
  filter_upwards [this, hx] with y hy hyK using hy ⟨y, hyK⟩ rfl

/-- Over a noetherian profinite ring, FG-continuity on compact subsets can be tested after an
injective linear map. -/
theorem fgContinuousOnCompacts_comp_iff_of_injective [Ring R] [IsTopologicalRing R]
    [CompactSpace R] [T2Space R] [IsNoetherianRing R] {M M' : Type*} [AddCommMonoid M] [Module R M]
    [AddCommGroup M'] [Module R M'] {f : X → M} (φ : M →ₗ[R] M') (hφ : Function.Injective φ) :
    FGContinuousOnCompacts R (fun x ↦ φ (f x)) ↔ FGContinuousOnCompacts R f :=
  forall₂_congr fun _ _ ↦ fgContinuous_comp_iff_of_injective φ hφ

/-- Let `R` be a noetherian compact Hausdorff ring. On a weakly locally compact space, two functions
that are FG-continuous on compact subsets agree on a closed set. -/
protected theorem FGContinuousOnCompacts.isClosed_eq [Ring R] [IsTopologicalRing R] [CompactSpace R]
    [T2Space R] [IsNoetherianRing R] [WeaklyLocallyCompactSpace X] {M : Type*} [AddCommGroup M]
    [Module R M] {f g : X → M} (hf : FGContinuousOnCompacts R f)
    (hg : FGContinuousOnCompacts R g) : IsClosed {x | f x = g x} := by
  refine isClosed_iff_frequently.2 fun x hx ↦ ?_
  obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
  have hcl := (hf K hK).isClosed_eq (hg K hK)
  refine isClosed_iff_frequently.1 hcl ⟨x, mem_of_mem_nhds hxK⟩ ?_
  rw [nhds_subtype_eq_comap, Filter.frequently_comap]
  exact (hx.and_eventually hxK).mono fun y hy ↦ ⟨⟨y, hy.2⟩, rfl, hy.1⟩

end Ring

namespace FGContinuousOnCompacts

variable {R X : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace X]

/-- A bilinear map applied to two functions that are FG-continuous on compact subsets gives such a
function. -/
@[fun_prop]
theorem map₂ {M M' P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    [AddCommMonoid P] [Module R P] {f : X → M} {f' : X → M'} (hf : FGContinuousOnCompacts R f)
    (hf' : FGContinuousOnCompacts R f') (B : M →ₗ[R] M' →ₗ[R] P) :
    FGContinuousOnCompacts R fun x ↦ B (f x) (f' x) :=
  fun K hK ↦ (hf K hK).map₂ (hf' K hK) B

/-- The scalar product of a function to an `R`-algebra `A` and a function to an `A`-module that are
FG-continuous on compact subsets is so too. -/
@[fun_prop]
theorem smul {A M : Type*} [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] {c : X → A} {f : X → M} (hc : FGContinuousOnCompacts R c)
    (hf : FGContinuousOnCompacts R f) : FGContinuousOnCompacts R fun x ↦ c x • f x :=
  fun K hK ↦ (hc K hK).smul (hf K hK)

/-- The product of two functions to an algebra that are FG-continuous on compact subsets is so
too. -/
@[fun_prop]
theorem mul {A : Type*} [Ring A] [Algebra R A] {f f' : X → A} (hf : FGContinuousOnCompacts R f)
    (hf' : FGContinuousOnCompacts R f') : FGContinuousOnCompacts R fun x ↦ f x * f' x :=
  fun K hK ↦ (hf K hK).mul (hf' K hK)

/-- A power of a function that is FG-continuous on compact subsets is so too. -/
@[fun_prop]
theorem pow {A : Type*} [Ring A] [Algebra R A] {f : X → A} (hf : FGContinuousOnCompacts R f)
    (n : ℕ) : FGContinuousOnCompacts R fun x ↦ f x ^ n :=
  fun K hK ↦ (hf K hK).pow n

/-- A finite product of functions to a commutative algebra that are FG-continuous on compact subsets
is so too. -/
@[fun_prop]
theorem prod {A ι : Type*} [CommRing A] [Algebra R A] {t : Finset ι} {f : ι → X → A}
    (hf : ∀ i ∈ t, FGContinuousOnCompacts R (f i)) :
    FGContinuousOnCompacts R fun x ↦ ∏ i ∈ t, f i x :=
  fun K hK ↦ .prod fun i hi ↦ hf i hi K hK

end FGContinuousOnCompacts

end TauCeti
