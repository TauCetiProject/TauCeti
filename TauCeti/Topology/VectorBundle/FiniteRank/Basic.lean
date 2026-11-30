/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Core.Basic
public import TauCeti.Topology.VectorBundle.Core.Congr
public import TauCeti.Topology.VectorBundle.Descent
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The category of finite-rank point-indexed vector-bundle cores

`FiniteRankBundleCore 𝕜 B` stores a natural-number rank and a Mathlib `VectorBundleCore`
with model `Fin rank → 𝕜`, indexed by the base points, with the chart at `x` labelled by `x`.
Its morphisms are `VectorBundleCore.CoordinateHom`: continuous chart operators satisfying
transition compatibility, hence actual continuous fibrewise linear maps of the reconstructed
bundles. Addition of chart operators makes this category preadditive. Every rank-zero core,
in particular the trivial one, is a zero object. No nonemptiness or separation assumption on
the base is required.

Objects here have constant rank. They provide the constituent categories on the clopen rank
strata of a variable-rank bundle; no boundedness assertion about variable ranks is made.
For real or complex scalars and `B : Type u`, both the objects and the morphisms live in
`Type u`, independently of the universe of any original bundle's fibres.
`ofLinearEquiv` obtains such an object from an actual bundle with model fibre `F` via a
continuous linear equivalence `e : F ≃L[𝕜] (Fin r → 𝕜)`; its reconstruction comparison is
`ofLinearEquivTotalSpaceHomeomorph`.

`fiberFunctor x` evaluates at a base point as a Mathlib module. The family of these functors
jointly detects equality of morphisms. Over a complete scalar field, `isIso_iff_bijective`
characterizes categorical isomorphisms exactly by fibrewise bijectivity: continuous inversion
in finite-dimensional charts supplies the inverse bundle morphism. Consequently a continuous
family of fibrewise linear equivalences between two cores yields an isomorphism
(`isoOfContinuousEquiv`), and `ofLinearEquivIso` together with
`exists_continuousLinearEquiv_of_ofLinearEquiv_iso` relates isomorphisms between
`ofLinearEquiv e₀ E₀` and `ofLinearEquiv e₁ E₁` to continuous families of fibrewise continuous
linear equivalences.

When the chart domains of one core lie in those of a second, a fixed coordinate operator
intertwining their transition maps is a bundle map with that operator on every fibre (`constHom`);
the same holds for maps in the reverse direction, from the second core to the first
(`constHomOfSupset`). A fixed intertwining coordinate equivalence is an isomorphism (`constIso`).

A map into the total space of `trivial 𝕜 B n` is continuous exactly when its base point and its
coordinate vector in `Fin n → 𝕜` are (`continuous_trivial_iff`). Hence bundle maps into a trivial
core are exactly the fibrewise linear maps to `Fin n → 𝕜` that are continuous on the source total
space: `continuous_fiberMap_trivial` gives one direction, and over a complete scalar field
`toTrivial` gives the other.

The construction uses Mathlib's vector-bundle cores and preadditive-category interfaces,
and the coordinate descent and Hom-bundle inversion API in the imported modules.
-/

public section

open Bundle CategoryTheory CategoryTheory.Limits VectorBundleCore

namespace TauCeti

universe u v

variable (𝕜 : Type v) [NontriviallyNormedField 𝕜] (B : Type u) [TopologicalSpace B]

/-- A constant finite-rank vector bundle presented by point-indexed coordinate data.
The selected chart at each base point is the chart with that label. -/
structure FiniteRankBundleCore where
  /-- The dimension of each fibre. -/
  rank : ℕ
  /-- The actual Mathlib coordinate core. -/
  core : VectorBundleCore 𝕜 B (Fin rank → 𝕜) B
  /-- The chosen chart at a point is labelled by that point. -/
  indexAt_eq : ∀ x, core.indexAt x = x

namespace FiniteRankBundleCore

variable {𝕜 B}

/-- To prove a property of point-indexed cores, one may assume the chosen index function
is definitionally the identity. This avoids unpacking the fields of `VectorBundleCore`. -/
@[elab_as_elim] theorem induction_on {motive : FiniteRankBundleCore 𝕜 B → Prop}
    (A : FiniteRankBundleCore 𝕜 B)
    (h : ∀ (n : ℕ) (c : VectorBundleCore 𝕜 B (Fin n → 𝕜) B)
      (hc : ∀ x, c.indexAt x = x),
      motive ⟨n,
        { c with
          indexAt := id
          mem_baseSet_at := fun x => by simpa only [id_eq, hc] using c.mem_baseSet_at x },
        fun _ => rfl⟩) : motive A := by
  rcases A with ⟨n, c, hc⟩
  have hi : c.indexAt = id := funext hc
  have hm := h n c hc
  cases c
  cases hi
  exact hm

/-- The transition from a point's own chart to itself is the identity. -/
@[simp] theorem coordChange_self (A : FiniteRankBundleCore 𝕜 B) (x : B) :
    A.core.coordChange x x x = ContinuousLinearMap.id 𝕜 (Fin A.rank → 𝕜) := by
  apply ContinuousLinearMap.ext
  intro v
  simpa only [A.indexAt_eq, ContinuousLinearMap.id_apply] using
    A.core.coordChange_self (A.core.indexAt x) x (A.core.mem_baseSet_at x) v

/-- The preferred trivialization of `A.core` at `x` is the chart `A.core.localTriv x`. -/
theorem trivializationAt_core (A : FiniteRankBundleCore 𝕜 B) (x : B) :
    trivializationAt (Fin A.rank → 𝕜) A.core.Fiber x = A.core.localTriv x := by
  rw [A.core.trivializationAt, ← A.core.localTrivAt_def, A.indexAt_eq]

/-- Expressing a fibre map between point-indexed cores in charts `i` and `j` conjugates by the
transitions through `x` without mentioning `indexAt`. -/
theorem inChartCoordinates_core (A D : FiniteRankBundleCore 𝕜 B) (i j x : B)
    (ϕ : (Fin A.rank → 𝕜) →L[𝕜] (Fin D.rank → 𝕜)) :
    A.core.inChartCoordinates D.core i j x ϕ =
      (D.core.coordChange x j x).comp (ϕ.comp (A.core.coordChange i x x)) := by
  apply ContinuousLinearMap.ext
  intro u
  rw [inChartCoordinates_apply, A.indexAt_eq, D.indexAt_eq,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]

/-- Pointwise form of `inChartCoordinates_core`. -/
theorem inChartCoordinates_core_apply (A D : FiniteRankBundleCore 𝕜 B) (i j x : B)
    (ϕ : (Fin A.rank → 𝕜) →L[𝕜] (Fin D.rank → 𝕜)) (u : Fin A.rank → 𝕜) :
    A.core.inChartCoordinates D.core i j x ϕ u =
      D.core.coordChange x j x (ϕ (A.core.coordChange i x x u)) := by
  rw [inChartCoordinates_apply, A.indexAt_eq, D.indexAt_eq]

/-- The category of point-indexed finite-rank cores, with genuine coordinate bundle morphisms. -/
instance : Category (FiniteRankBundleCore 𝕜 B) where
  Hom A D := CoordinateHom A.core D.core
  id A := CoordinateHom.id A.core
  comp f g := g.comp f
  id_comp := CoordinateHom.comp_id
  comp_id := CoordinateHom.id_comp
  assoc f g h := (CoordinateHom.comp_assoc h g f).symm

variable {A D C : FiniteRankBundleCore 𝕜 B}

/-- Morphisms are determined by their linear maps on all fibres. -/
@[ext] theorem hom_ext {f g : A ⟶ D} (h : ∀ x, f.fiberMap x = g.fiberMap x) : f = g :=
  CoordinateHom.fiberMap_injective (funext h)

@[simp] theorem fiberMap_id (A : FiniteRankBundleCore 𝕜 B) (x : B) :
    (𝟙 A : A ⟶ A).fiberMap x = ContinuousLinearMap.id 𝕜 (Fin A.rank → 𝕜) :=
  CoordinateHom.fiberMap_id A.core x

@[simp] theorem fiberMap_comp (f : A ⟶ D) (g : D ⟶ C) (x : B) :
    (f ≫ g).fiberMap x = (g.fiberMap x).comp (f.fiberMap x) :=
  CoordinateHom.fiberMap_comp g f x

/-- The inverse of an isomorphism of cores undoes it on every fibre. -/
@[simp] theorem _root_.CategoryTheory.Iso.fiberMap_hom_inv_id_apply (e : A ≅ D) (x : B)
    (v : Fin A.rank → 𝕜) :
    e.inv.fiberMap x (e.hom.fiberMap x v) = v := by
  rw [← ContinuousLinearMap.comp_apply, ← fiberMap_comp, e.hom_inv_id, fiberMap_id,
    ContinuousLinearMap.id_apply]

/-- An isomorphism of cores undoes its inverse on every fibre. -/
@[simp] theorem _root_.CategoryTheory.Iso.fiberMap_inv_hom_id_apply (e : A ≅ D) (x : B)
    (v : Fin D.rank → 𝕜) :
    e.hom.fiberMap x (e.inv.fiberMap x v) = v := by
  rw [← ContinuousLinearMap.comp_apply, ← fiberMap_comp, e.inv_hom_id, fiberMap_id,
    ContinuousLinearMap.id_apply]

/-- Evaluating the fibre map of `eqToHom h` casts the coordinate index along the rank equality. -/
@[simp] theorem fiberMap_eqToHom_apply (h : A = D) (x : B)
    (v : Fin A.rank → 𝕜) (i : Fin D.rank) :
    (eqToHom h).fiberMap x v i = v (Fin.cast (congrArg rank h).symm i) := by
  subst h
  simp only [eqToHom_refl, fiberMap_id, ContinuousLinearMap.id_apply, Fin.cast_refl, id_eq]

/-- Each point lies in the chart labelled by itself. -/
theorem mem_baseSet_self (A : FiniteRankBundleCore 𝕜 B) (x : B) : x ∈ A.core.baseSet x := by
  simpa only [A.indexAt_eq] using A.core.mem_baseSet_at x

/-- At the charts labelled by a point, the chart operator of a morphism is its fibre map. -/
theorem operator_self (f : A ⟶ D) (x : B) :
    f.operator x x ⟨x, A.mem_baseSet_self x, D.mem_baseSet_self x⟩ = f.fiberMap x := by
  rw [CoordinateHom.operator_eq]
  ext v
  simp only [inChartCoordinates_apply, A.indexAt_eq, D.indexAt_eq, coordChange_self,
    ContinuousLinearMap.id_apply]

/-- A map `E.core.TotalSpace → TotalSpace F V` covering `id` whose fibre coordinate in each
`trivializationAt` over `E.core.baseSet b` is `L` applied to `E.core.localTriv b` is continuous. -/
theorem continuous_of_localTriv_snd {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {V : B → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] (E : FiniteRankBundleCore 𝕜 B) (f : E.core.TotalSpace → TotalSpace F V)
    (hf_proj : ∀ p, (f p).proj = p.proj) (L : (Fin E.rank → 𝕜) →L[𝕜] F)
    (hL : ∀ (b : B) (p : E.core.TotalSpace), p.proj ∈ E.core.baseSet b →
      (trivializationAt F V b (f p)).2 = L ((E.core.localTriv b p).2)) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun p₀ ↦ (FiberBundle.continuousAt_totalSpace _ _).2 ?_
  rw [hf_proj p₀]
  refine ⟨((FiberBundle.continuous_proj _ _).congr fun p ↦ (hf_proj p).symm).continuousAt, ?_⟩
  have hU := (E.core.localTriv p₀.proj).open_source.mem_nhds
    ((E.core.mem_localTriv_source p₀.proj p₀).2 (E.mem_baseSet_self p₀.proj))
  refine (L.continuous.continuousAt.comp
    (((E.core.localTriv p₀.proj).continuousOn.continuousAt hU).snd)).congr_of_eventuallyEq ?_
  filter_upwards [hU] with q hq; exact hL p₀.proj q ((E.core.mem_localTriv_source p₀.proj q).1 hq)
/-- A map `TotalSpace F V → E.core.TotalSpace` covering `id` whose `E.core.localTriv b`
coordinate over `(trivializationAt F V b).baseSet` is `L` of `trivializationAt` is continuous. -/
theorem continuous_of_trivializationAt_snd {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {V : B → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] (E : FiniteRankBundleCore 𝕜 B) (f : TotalSpace F V → E.core.TotalSpace)
    (hf_proj : ∀ p, (f p).proj = p.proj) (L : F →L[𝕜] (Fin E.rank → 𝕜))
    (hL : ∀ (b : B) (p : TotalSpace F V), p.proj ∈ (trivializationAt F V b).baseSet →
      (E.core.localTriv b (f p)).2 = L ((trivializationAt F V b p).2)) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun p₀ ↦ (FiberBundle.continuousAt_totalSpace _ _).2 ?_
  rw [hf_proj p₀, E.trivializationAt_core]
  refine ⟨((FiberBundle.continuous_proj _ _).congr fun p ↦ (hf_proj p).symm).continuousAt, ?_⟩
  have hU := (trivializationAt F V p₀.proj).open_source.mem_nhds
    (FiberBundle.mem_trivializationAt_proj_source (x := p₀))
  refine (L.continuous.continuousAt.comp
    (((trivializationAt F V p₀.proj).continuousOn.continuousAt hU).snd)).congr_of_eventuallyEq ?_
  filter_upwards [hU] with q hq; exact hL p₀.proj q ((trivializationAt F V p₀.proj).mem_source.1 hq)

/-- Pointwise addition of coordinate bundle maps makes the category preadditive. -/
instance : Preadditive (FiniteRankBundleCore 𝕜 B) where
  homGroup A D := inferInstanceAs (AddCommGroup (CoordinateHom A.core D.core))
  add_comp _ _ _ f g h := CoordinateHom.comp_add h f g
  comp_add _ _ _ f g h := CoordinateHom.add_comp g h f

@[simp] theorem fiberMap_add (f g : A ⟶ D) (x : B) :
    (f + g).fiberMap x = f.fiberMap x + g.fiberMap x :=
  CoordinateHom.fiberMap_add f g x

@[simp] theorem fiberMap_neg (f : A ⟶ D) (x : B) :
    (-f).fiberMap x = -f.fiberMap x :=
  CoordinateHom.fiberMap_neg f x

/-- Fibre evaluation commutes with finite sums of bundle morphisms. -/
@[simp] theorem fiberMap_sum {ι : Type*} (s : Finset ι) (f : ι → (A ⟶ D)) (x : B) :
    (∑ i ∈ s, f i).fiberMap x = ∑ i ∈ s, (f i).fiberMap x :=
  map_sum
    ({ toFun := fun g : A ⟶ D ↦ g.fiberMap x
       map_zero' := CoordinateHom.fiberMap_zero x
       map_add' := fun g h ↦ fiberMap_add g h x } : (A ⟶ D) →+ _)
    f s

/-- Evaluate a coordinate bundle and its morphisms on the fibre at `x`. -/
@[expose, simps obj]
def fiberFunctor (x : B) : FiniteRankBundleCore 𝕜 B ⥤ ModuleCat 𝕜 where
  obj A := ModuleCat.of 𝕜 (Fin A.rank → 𝕜)
  map f := ModuleCat.ofHom (f.fiberMap x).toLinearMap
  map_id A := by ext v; simp
  map_comp f g := by ext v; simp

@[simp] theorem fiberFunctor_map_apply (x : B) (f : A ⟶ D) (v : Fin A.rank → 𝕜) :
    (fiberFunctor (𝕜 := 𝕜) x).map f v = f.fiberMap x v := (rfl)

/-- Fibre evaluation preserves addition of bundle maps. -/
instance (x : B) : (fiberFunctor (𝕜 := 𝕜) x).Additive where
  map_add {_ _ f g} := by
    apply ModuleCat.hom_ext
    exact congrArg ContinuousLinearMap.toLinearMap (CoordinateHom.fiberMap_add f g x)

/-- Evaluation on all fibres is jointly faithful, including on an empty base. -/
theorem hom_ext_of_fiberFunctor {f g : A ⟶ D}
    (h : ∀ x, (fiberFunctor (𝕜 := 𝕜) x).map f = (fiberFunctor x).map g) : f = g := by
  apply hom_ext
  intro x
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun k => k v) (h x)

/-- Isomorphic finite-rank cores over a nonempty base have the same rank. -/
theorem rank_eq_of_iso [Nonempty B] (e : A ≅ D) : A.rank = D.rank :=
  let ⟨x⟩ := ‹Nonempty B›
  (Module.finrank_fin_fun 𝕜).symm.trans <|
    ((fiberFunctor (𝕜 := 𝕜) x).mapIso e).toLinearEquiv.finrank_eq.trans (Module.finrank_fin_fun 𝕜)

variable (𝕜 B) in
/-- The trivial point-indexed core of rank `n`. This construction also works on the empty base. -/
-- Expose the rank projection so the dependent fibre model reduces to `Fin n → 𝕜`.
@[expose]
def trivial (n : ℕ) : FiniteRankBundleCore 𝕜 B where
  rank := n
  core :=
    { baseSet := fun _ => Set.univ
      isOpen_baseSet := fun _ => isOpen_univ
      indexAt := id
      mem_baseSet_at := fun _ => Set.mem_univ _
      coordChange := fun _ _ _ => ContinuousLinearMap.id 𝕜 _
      coordChange_self := fun _ _ _ _ => rfl
      continuousOn_coordChange := fun _ _ => continuousOn_const
      coordChange_comp := fun _ _ _ _ _ _ => rfl }
  indexAt_eq := fun _ => rfl

@[simp] theorem rank_trivial (n : ℕ) : (trivial 𝕜 B n).rank = n := (rfl)

@[simp] theorem localTriv_baseSet_trivial (n : ℕ) (x : B) :
    ((trivial 𝕜 B n).core.localTriv x).baseSet = Set.univ := (rfl)

@[simp] theorem coordChange_trivial (n : ℕ) (i j x : B) :
    (trivial 𝕜 B n).core.coordChange i j x = ContinuousLinearMap.id 𝕜 (Fin n → 𝕜) := (rfl)

section ToTrivial

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- A map into the total space of a trivial core is continuous exactly when its base point and
its coordinate vector depend continuously on the argument. -/
theorem continuous_trivial_iff {f : X → (trivial 𝕜 B n).core.TotalSpace} :
    Continuous f ↔
      Continuous (fun y ↦ (f y).proj) ∧ Continuous (fun y ↦ ((f y).snd : Fin n → 𝕜)) := by
  refine ⟨fun h ↦ ⟨(FiberBundle.continuous_proj _ _).comp h,
    continuous_iff_continuousAt.2 fun y ↦
      ((FiberBundle.continuousAt_totalSpace _ f).1 h.continuousAt).2⟩, fun h ↦ ?_⟩
  exact continuous_iff_continuousAt.2 fun y ↦
    (FiberBundle.continuousAt_totalSpace _ f).2 ⟨h.1.continuousAt, h.2.continuousAt⟩

/-- The coordinate vector of a point of a trivial core depends continuously on the point. -/
theorem continuous_trivial_snd :
    Continuous fun p : (trivial 𝕜 B n).core.TotalSpace ↦ (p.snd : Fin n → 𝕜) :=
  (continuous_trivial_iff.1 continuous_id).2

/-- The fibre maps of a bundle map into a trivial core form a continuous map from the source total
space to the coordinate space. -/
theorem continuous_fiberMap_trivial (f : A ⟶ trivial 𝕜 B n) :
    Continuous fun p : A.core.TotalSpace ↦ (f.fiberMap p.proj p.snd : Fin n → 𝕜) := by
  have h := f.continuous_totalSpaceMap
  rw [CoordinateHom.totalSpaceMap_def] at h
  exact continuous_trivial_snd.comp h

/-- Multiplying the coordinates of the trivial core by a continuous scalar function is continuous
on its total space. -/
theorem continuous_smul_trivial (f : B → 𝕜) (hf : Continuous f) :
    Continuous fun p : (trivial 𝕜 B n).core.TotalSpace ↦
      (f p.proj • ContinuousLinearMap.id 𝕜 (Fin n → 𝕜)) p.snd := by
  have h : Continuous fun p : (trivial 𝕜 B n).core.TotalSpace ↦ f p.proj • (p.snd : Fin n → 𝕜) :=
    (hf.comp (trivial 𝕜 B n).core.continuous_proj).smul continuous_trivial_snd
  have e (c : 𝕜) (v : Fin n → 𝕜) : c • v = (c • ContinuousLinearMap.id 𝕜 (Fin n → 𝕜)) v := by
    rw [_root_.smul_apply, ContinuousLinearMap.id_apply]
  -- The fibres of the trivial core are `Fin n → 𝕜` (`rank_trivial`).
  exact h.congr fun p ↦ e _ p.snd

variable [CompleteSpace 𝕜]

/-- A family of linear maps from the fibres of a core to `Fin n → 𝕜` which is continuous on the
total space is a bundle map into the trivial core of rank `n`. -/
def toTrivial (f : B → (Fin A.rank → 𝕜) →L[𝕜] (Fin n → 𝕜))
    (hf : Continuous fun p : A.core.TotalSpace ↦ f p.proj p.snd) : A ⟶ trivial 𝕜 B n :=
  CoordinateHom.ofContinuous f <|
    (continuous_hom_bundle_iff (E₁ := A.core.Fiber) (E₂ := (trivial 𝕜 B n).core.Fiber) f).2 <|
      continuous_trivial_iff.2 ⟨A.core.continuous_proj, hf⟩

@[simp] theorem fiberMap_toTrivial (f : B → (Fin A.rank → 𝕜) →L[𝕜] (Fin n → 𝕜))
    (hf : Continuous fun p : A.core.TotalSpace ↦ f p.proj p.snd) (x : B) :
    (toTrivial f hf).fiberMap x = f x :=
  congrFun (CoordinateHom.fiberMap_ofContinuous _ _) x

/-- Multiplication by a continuous scalar function, as a bundle map of the trivial core. -/
def smulTrivial (f : B → 𝕜) (hf : Continuous f) : trivial 𝕜 B n ⟶ trivial 𝕜 B n :=
  toTrivial (fun x ↦ f x • ContinuousLinearMap.id 𝕜 (Fin n → 𝕜)) (continuous_smul_trivial f hf)

@[simp] theorem fiberMap_smulTrivial (f : B → 𝕜) (hf : Continuous f) (x : B) :
    (smulTrivial (n := n) f hf).fiberMap x = f x • ContinuousLinearMap.id 𝕜 (Fin n → 𝕜) :=
  fiberMap_toTrivial _ (continuous_smul_trivial f hf) x

end ToTrivial

/-- A core of rank zero is a zero object: its fibres are zero spaces. -/
theorem isZero_of_rank_eq_zero (A : FiniteRankBundleCore 𝕜 B) (h : A.rank = 0) : IsZero A where
  unique_to D := ⟨⟨⟨0⟩, fun f => by
    apply hom_ext
    intro x
    apply ContinuousLinearMap.ext
    intro v
    let : Subsingleton (Fin A.rank → 𝕜) := by
      rw [h]
      infer_instance
    have hv : v = 0 := Subsingleton.elim _ _
    simp [hv]⟩⟩
  unique_from D := ⟨⟨⟨0⟩, fun f => by
    apply hom_ext
    intro x
    ext v i
    exact (Fin.cast h i).elim0⟩⟩

/-- The trivial rank-zero core is a zero object. -/
theorem isZero_trivial_zero : IsZero (trivial 𝕜 B 0) :=
  isZero_of_rank_eq_zero _ (rank_trivial 0)

/-- A point-indexed rank-zero core supplies the category's zero object. -/
instance : HasZeroObject (FiniteRankBundleCore 𝕜 B) :=
  ⟨⟨trivial 𝕜 B 0, isZero_trivial_zero⟩⟩

section OfLinearEquiv
universe w z
variable {F : Type w} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
/-- Present a vector bundle `V` with model fibre `F` as a point-indexed finite-rank core by
conjugating its preferred chart transitions through `e : F ≃L[𝕜] (Fin r → 𝕜)`. -/
-- Expose the rank projection so dependent coordinate spaces reduce to `Fin r → 𝕜`.
@[expose, implicit_reducible]
noncomputable def ofLinearEquiv {r : ℕ} (e : F ≃L[𝕜] (Fin r → 𝕜)) (V : B → Type z)
    [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V] :
    FiniteRankBundleCore 𝕜 B where
  rank := r
  core := (pointIndexedCore 𝕜 F V).congrModel e
  indexAt_eq := fun x ↦ (VectorBundleCore.indexAt_congrModel (pointIndexedCore 𝕜 F V) e x).trans
    (pointIndexedCore_indexAt 𝕜 F V x)
section Basic
variable {r : ℕ} (e : F ≃L[𝕜] (Fin r → 𝕜)) (V : B → Type z)
  [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V]
@[simp] theorem rank_ofLinearEquiv : (ofLinearEquiv e V).rank = r := (rfl)
/-- The underlying vector-bundle core of `ofLinearEquiv e V` is `pointIndexedCore` conjugated by
`e`. -/
theorem core_ofLinearEquiv :
    (ofLinearEquiv e V).core = (pointIndexedCore 𝕜 F V).congrModel e := (rfl)
theorem baseSet_ofLinearEquiv (b : B) :
    (ofLinearEquiv e V).core.baseSet b = (trivializationAt F V b).baseSet :=
  (VectorBundleCore.baseSet_congrModel _ _ _).trans (pointIndexedCore_localTriv_baseSet 𝕜 F V b)
@[simp] theorem localTriv_baseSet_ofLinearEquiv (b : B) :
    ((ofLinearEquiv e V).core.localTriv b).baseSet = (trivializationAt F V b).baseSet :=
  baseSet_ofLinearEquiv e V b
@[simp] theorem coordChange_ofLinearEquiv (b c x : B) :
    (ofLinearEquiv e V).core.coordChange b c x =
      e.arrowCongr e ((trivializationAt F V b).coordChangeL 𝕜 (trivializationAt F V c) x) :=
  (VectorBundleCore.coordChange_congrModel _ _ _ _ _).trans
    (congrArg (e.arrowCongr e) (pointIndexedCore_coordChange 𝕜 F V b c x))
/-- Fibre equivalence identifying `(ofLinearEquiv e V).core.Fiber x` with `V x`. -/
noncomputable def ofLinearEquivFiberEquiv (x : B) : (ofLinearEquiv e V).core.Fiber x ≃L[𝕜] V x :=
  e.symm.trans (VectorBundle.continuousLinearEquivAt 𝕜 F V x).symm
@[simp] theorem ofLinearEquivFiberEquiv_apply (x : B) (u : Fin r → 𝕜) :
    ofLinearEquivFiberEquiv e V x u = (trivializationAt F V x).symm x (e.symm u) := (rfl)
@[simp] theorem ofLinearEquivFiberEquiv_symm_apply (x : B) (v : V x) :
    (ofLinearEquivFiberEquiv e V x).symm v = e ((trivializationAt F V x ⟨x, v⟩).2) := (rfl)
/-- Homeomorphism identifying `(ofLinearEquiv e V).core.TotalSpace` with `TotalSpace F V` over
`id`, acting fibrewise via `ofLinearEquivFiberEquiv e V`. -/
noncomputable def ofLinearEquivTotalSpaceHomeomorph :
    (ofLinearEquiv e V).core.TotalSpace ≃ₜ TotalSpace F V :=
  ((pointIndexedCore 𝕜 F V).congrModelHomeomorph e).symm.trans (pointIndexedCoreHomeomorph 𝕜 F V)
@[simp] theorem ofLinearEquivTotalSpaceHomeomorph_apply
    (p : (ofLinearEquiv e V).core.TotalSpace) : ofLinearEquivTotalSpaceHomeomorph e V p =
      ⟨p.proj, ofLinearEquivFiberEquiv e V p.proj p.snd⟩ := by
  rw [ofLinearEquivTotalSpaceHomeomorph, Homeomorph.trans_apply,
    VectorBundleCore.congrModelHomeomorph_symm_apply, pointIndexedCoreHomeomorph_apply]
  exact congrArg (TotalSpace.mk' F p.proj)
    ((pointIndexedCoreFiberEquiv_apply 𝕜 F V p.proj (e.symm p.snd)).trans
      (ofLinearEquivFiberEquiv_apply e V p.proj p.snd).symm)
@[simp] theorem ofLinearEquivTotalSpaceHomeomorph_symm_apply (p : TotalSpace F V) :
    (ofLinearEquivTotalSpaceHomeomorph e V).symm p =
      ⟨p.proj, (ofLinearEquivFiberEquiv e V p.proj).symm p.snd⟩ := by
  rw [ofLinearEquivTotalSpaceHomeomorph, Homeomorph.symm_trans_apply, Homeomorph.symm_symm,
    pointIndexedCoreHomeomorph_symm_apply, VectorBundleCore.congrModelHomeomorph_apply,
    pointIndexedCoreFiberEquiv_symm_apply, ofLinearEquivFiberEquiv_symm_apply]
/-- Over `b`'s chart domain, `ofLinearEquivTotalSpaceHomeomorph` sends core chart coordinates to
`trivializationAt F V b` coordinates via `e.symm`. -/
theorem trivializationAt_ofLinearEquivTotalSpaceHomeomorph (b : B)
    (p : (ofLinearEquiv e V).core.TotalSpace) (hp : p.proj ∈ (trivializationAt F V b).baseSet) :
    (trivializationAt F V b) (ofLinearEquivTotalSpaceHomeomorph e V p) =
      (p.proj, e.symm (((ofLinearEquiv e V).core.localTriv b p).2)) := by
  rw [ofLinearEquivTotalSpaceHomeomorph, Homeomorph.trans_apply,
    VectorBundleCore.congrModelHomeomorph_symm_apply,
    trivializationAt_pointIndexedCoreHomeomorph 𝕜 F V b _ hp]
  have h := congrArg (fun z ↦ e.symm z.2)
    ((pointIndexedCore 𝕜 F V).localTriv_congrModel_congrModelHomeomorph e b
      (((pointIndexedCore 𝕜 F V).congrModelHomeomorph e).symm p))
  rw [Homeomorph.apply_symm_apply, VectorBundleCore.congrModelHomeomorph_symm_apply] at h
  dsimp only at h; rw [e.symm_apply_apply] at h; exact Prod.ext rfl h.symm
/-- Over `b`'s chart domain, `(ofLinearEquivTotalSpaceHomeomorph e V).symm` sends
`trivializationAt F V b` coordinates to their `e`-image in `localTriv b`. -/
theorem localTriv_ofLinearEquivTotalSpaceHomeomorph_symm (b : B)
    (q : TotalSpace F V) (hq : q.proj ∈ (trivializationAt F V b).baseSet) :
    ((ofLinearEquiv e V).core.localTriv b ((ofLinearEquivTotalSpaceHomeomorph e V).symm q)).2 =
      e ((trivializationAt F V b q).2) := by
  have htriv := congrArg (fun z ↦ e z.2)
    (trivializationAt_ofLinearEquivTotalSpaceHomeomorph e V b
      ((ofLinearEquivTotalSpaceHomeomorph e V).symm q)
      (by simpa only [ofLinearEquivTotalSpaceHomeomorph_symm_apply] using hq))
  rw [Homeomorph.apply_symm_apply] at htriv; exact (e.apply_symm_apply _).symm.trans htriv.symm
end Basic
end OfLinearEquiv

/-- The bundle map whose coordinate matrix is the same operator `T` at every point, from a core
whose chart domains lie in those of the target, when `T` intertwines the transition maps. In the
charts `i` and `j` it is represented by the target transition from `i` to `j` after `T`. -/
def constHom (hbase : ∀ i, A.core.baseSet i ⊆ D.core.baseSet i)
    (T : (Fin A.rank → 𝕜) →L[𝕜] (Fin D.rank → 𝕜))
    (hT : ∀ i j x, x ∈ A.core.baseSet i → x ∈ A.core.baseSet j →
      T.comp (A.core.coordChange i j x) = (D.core.coordChange i j x).comp T) :
    A ⟶ D where
  operator i j :=
    ⟨fun x => (D.core.coordChange i j x).comp T,
      (continuousOn_iff_continuous_domRestrict.1 ((D.core.continuousOn_coordChange i j).mono
        fun _ (hx : _ ∈ A.core.baseSet i ∩ D.core.baseSet j) =>
          ⟨hbase i hx.1, hx.2⟩)).clm_comp_const T⟩
  compatible i i' j j' x hi hi' hj hj' v := by
    have hDi : x ∈ D.core.baseSet i := hbase i hi
    have hDi' : x ∈ D.core.baseSet i' := hbase i' hi'
    -- Both sides are transitions of `D` applied after `T`; the calculation is stated on the
    -- underlying operators, to which the chart operators reduce.
    calc D.core.coordChange j j' x (D.core.coordChange i j x (T v))
        = D.core.coordChange i j' x (T v) := D.core.coordChange_comp i j j' x ⟨⟨hDi, hj⟩, hj'⟩ _
      _ = D.core.coordChange i' j' x (D.core.coordChange i i' x (T v)) :=
        (D.core.coordChange_comp i i' j' x ⟨⟨hDi, hDi'⟩, hj'⟩ _).symm
      _ = D.core.coordChange i' j' x (T (A.core.coordChange i i' x v)) := by
        rw [← ContinuousLinearMap.comp_apply T, hT i i' x hi hi', ContinuousLinearMap.comp_apply]

/-- In charts `i` and `j`, a constant intertwining map is the target transition after `T`. -/
@[simp] theorem operator_constHom (hbase : ∀ i, A.core.baseSet i ⊆ D.core.baseSet i)
    (T : (Fin A.rank → 𝕜) →L[𝕜] (Fin D.rank → 𝕜))
    (hT : ∀ i j x, x ∈ A.core.baseSet i → x ∈ A.core.baseSet j →
      T.comp (A.core.coordChange i j x) = (D.core.coordChange i j x).comp T)
    (i j : B) :
    (constHom hbase T hT).operator i j =
      ⟨fun x ↦ (D.core.coordChange i j x).comp T,
        (continuousOn_iff_continuous_domRestrict.1 ((D.core.continuousOn_coordChange i j).mono
          fun _ (hx : _ ∈ A.core.baseSet i ∩ D.core.baseSet j) ↦
            ⟨hbase i hx.1, hx.2⟩)).clm_comp_const T⟩ := (rfl)

/-- A bundle map with constant coordinate matrix `T` is `T` on every fibre. -/
@[simp] theorem fiberMap_constHom (hbase : ∀ i, A.core.baseSet i ⊆ D.core.baseSet i)
    (T : (Fin A.rank → 𝕜) →L[𝕜] (Fin D.rank → 𝕜))
    (hT : ∀ i j x, x ∈ A.core.baseSet i → x ∈ A.core.baseSet j →
      T.comp (A.core.coordChange i j x) = (D.core.coordChange i j x).comp T) (x : B) :
    (constHom hbase T hT).fiberMap x = T := by
  ext v : 1
  rw [CoordinateHom.fiberMap_def]
  simp only [constHom, ContinuousMap.coe_mk, ContinuousLinearMap.comp_apply, A.indexAt_eq,
    D.indexAt_eq, coordChange_self, ContinuousLinearMap.id_apply]

/-- An equivalence intertwining two cores' transitions on the chart overlaps of the source also
intertwines them in reverse there. -/
theorem coordChange_intertwines_symm (e : (Fin A.rank → 𝕜) ≃L[𝕜] (Fin D.rank → 𝕜))
    (he : ∀ i j x, x ∈ A.core.baseSet i → x ∈ A.core.baseSet j →
      e.toContinuousLinearMap.comp (A.core.coordChange i j x) =
        (D.core.coordChange i j x).comp e.toContinuousLinearMap)
    (i j : B) (x : B) (hi : x ∈ A.core.baseSet i) (hj : x ∈ A.core.baseSet j) :
    e.symm.toContinuousLinearMap.comp (D.core.coordChange i j x) =
      (A.core.coordChange i j x).comp e.symm.toContinuousLinearMap := by
  ext w : 1
  apply e.injective
  have h := congrArg (fun S => S (e.symm w)) (he i j x hi hj)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at h ⊢
  exact h.symm

/-- The bundle map whose coordinate matrix is the same operator `T` at every point, to a core whose
chart domains lie in those of the source, when `T` intertwines the transition maps on the chart
overlaps of the target. In the charts `i` and `j` it is represented by `T` after the source
transition from `i` to `j`. -/
def constHomOfSupset (hbase : ∀ i, D.core.baseSet i ⊆ A.core.baseSet i)
    (T : (Fin A.rank → 𝕜) →L[𝕜] (Fin D.rank → 𝕜))
    (hT : ∀ i j x, x ∈ D.core.baseSet i → x ∈ D.core.baseSet j →
      T.comp (A.core.coordChange i j x) = (D.core.coordChange i j x).comp T) :
    A ⟶ D where
  operator i j :=
    ⟨fun x => T.comp (A.core.coordChange i j x),
      (continuousOn_iff_continuous_domRestrict.1 ((A.core.continuousOn_coordChange i j).mono
        fun _ (hx : _ ∈ A.core.baseSet i ∩ D.core.baseSet j) =>
          ⟨hx.1, hbase j hx.2⟩)).const_clm_comp T⟩
  compatible i i' j j' x hi hi' hj hj' v := by
    have hAj : x ∈ A.core.baseSet j := hbase j hj
    have hAj' : x ∈ A.core.baseSet j' := hbase j' hj'
    -- Move `T` past the target transition, then compose the source transitions.
    calc D.core.coordChange j j' x (T (A.core.coordChange i j x v))
        = T (A.core.coordChange j j' x (A.core.coordChange i j x v)) := by
          rw [← ContinuousLinearMap.comp_apply (D.core.coordChange j j' x), ← hT j j' x hj hj',
            ContinuousLinearMap.comp_apply]
      _ = T (A.core.coordChange i j' x v) := by
          rw [A.core.coordChange_comp i j j' x ⟨⟨hi, hAj⟩, hAj'⟩]
      _ = T (A.core.coordChange i' j' x (A.core.coordChange i i' x v)) := by
          rw [A.core.coordChange_comp i i' j' x ⟨⟨hi, hi'⟩, hAj'⟩]

/-- A bundle map with constant coordinate matrix `T` into a core with smaller chart domains is `T`
on every fibre. -/
@[simp] theorem fiberMap_constHomOfSupset (hbase : ∀ i, D.core.baseSet i ⊆ A.core.baseSet i)
    (T : (Fin A.rank → 𝕜) →L[𝕜] (Fin D.rank → 𝕜))
    (hT : ∀ i j x, x ∈ D.core.baseSet i → x ∈ D.core.baseSet j →
      T.comp (A.core.coordChange i j x) = (D.core.coordChange i j x).comp T) (x : B) :
    (constHomOfSupset hbase T hT).fiberMap x = T := by
  ext v : 1
  rw [CoordinateHom.fiberMap_def]
  simp only [constHomOfSupset, ContinuousMap.coe_mk, ContinuousLinearMap.comp_apply,
    A.indexAt_eq, D.indexAt_eq, coordChange_self, ContinuousLinearMap.id_apply]

/-- A core whose chart domains lie in those of a second core, with transition maps intertwined by
a fixed coordinate equivalence `e` on its own chart overlaps, is isomorphic to the second core by
`e` on every fibre. -/
def constIso (hbase : ∀ i, A.core.baseSet i ⊆ D.core.baseSet i)
    (e : (Fin A.rank → 𝕜) ≃L[𝕜] (Fin D.rank → 𝕜))
    (he : ∀ i j x, x ∈ A.core.baseSet i → x ∈ A.core.baseSet j →
      (e : (Fin A.rank → 𝕜) →L[𝕜] (Fin D.rank → 𝕜)).comp (A.core.coordChange i j x) =
        (D.core.coordChange i j x).comp (e : (Fin A.rank → 𝕜) →L[𝕜] (Fin D.rank → 𝕜))) :
    A ≅ D where
  hom := constHom hbase e he
  inv := constHomOfSupset hbase e.symm (coordChange_intertwines_symm e he)
  hom_inv_id := hom_ext fun x => by
    rw [fiberMap_comp, fiberMap_constHom, fiberMap_constHomOfSupset, fiberMap_id]
    exact e.coe_symm_comp_coe
  inv_hom_id := hom_ext fun x => by
    rw [fiberMap_comp, fiberMap_constHom, fiberMap_constHomOfSupset, fiberMap_id]
    exact e.coe_comp_coe_symm

@[simp] theorem fiberMap_constIso_hom (hbase : ∀ i, A.core.baseSet i ⊆ D.core.baseSet i)
    (e : (Fin A.rank → 𝕜) ≃L[𝕜] (Fin D.rank → 𝕜))
    (he : ∀ i j x, x ∈ A.core.baseSet i → x ∈ A.core.baseSet j →
      (e : (Fin A.rank → 𝕜) →L[𝕜] (Fin D.rank → 𝕜)).comp (A.core.coordChange i j x) =
        (D.core.coordChange i j x).comp (e : (Fin A.rank → 𝕜) →L[𝕜] (Fin D.rank → 𝕜))) (x : B) :
    (constIso hbase e he).hom.fiberMap x = e :=
  fiberMap_constHom hbase _ he x

@[simp] theorem fiberMap_constIso_inv (hbase : ∀ i, A.core.baseSet i ⊆ D.core.baseSet i)
    (e : (Fin A.rank → 𝕜) ≃L[𝕜] (Fin D.rank → 𝕜))
    (he : ∀ i j x, x ∈ A.core.baseSet i → x ∈ A.core.baseSet j →
      (e : (Fin A.rank → 𝕜) →L[𝕜] (Fin D.rank → 𝕜)).comp (A.core.coordChange i j x) =
        (D.core.coordChange i j x).comp (e : (Fin A.rank → 𝕜) →L[𝕜] (Fin D.rank → 𝕜))) (x : B) :
    (constIso hbase e he).inv.fiberMap x = e.symm := by
  simp only [constIso, fiberMap_constHomOfSupset]

/-- The forward morphism of `constIso hbase e he` is `constHom` with operator `e`. -/
theorem constIso_hom (hbase : ∀ i, A.core.baseSet i ⊆ D.core.baseSet i)
    (e : (Fin A.rank → 𝕜) ≃L[𝕜] (Fin D.rank → 𝕜))
    (he : ∀ i j x, x ∈ A.core.baseSet i → x ∈ A.core.baseSet j →
      (e : (Fin A.rank → 𝕜) →L[𝕜] (Fin D.rank → 𝕜)).comp (A.core.coordChange i j x) =
        (D.core.coordChange i j x).comp (e : (Fin A.rank → 𝕜) →L[𝕜] (Fin D.rank → 𝕜))) :
    (constIso hbase e he).hom = constHom hbase e he := (rfl)

/-- The inverse morphism of `constIso hbase e he` is `constHomOfSupset` with operator `e.symm`. -/
theorem constIso_inv (hbase : ∀ i, A.core.baseSet i ⊆ D.core.baseSet i)
    (e : (Fin A.rank → 𝕜) ≃L[𝕜] (Fin D.rank → 𝕜))
    (he : ∀ i j x, x ∈ A.core.baseSet i → x ∈ A.core.baseSet j →
      (e : (Fin A.rank → 𝕜) →L[𝕜] (Fin D.rank → 𝕜)).comp (A.core.coordChange i j x) =
        (D.core.coordChange i j x).comp (e : (Fin A.rank → 𝕜) →L[𝕜] (Fin D.rank → 𝕜))) :
    (constIso hbase e he).inv =
      constHomOfSupset hbase e.symm.toContinuousLinearMap
        (coordChange_intertwines_symm e he) := (rfl)

section IsoTrivial
variable (A : FiniteRankBundleCore 𝕜 B) {r : ℕ} (e : (Fin A.rank → 𝕜) ≃L[𝕜] (Fin r → 𝕜))
  (h : ∀ i j x, x ∈ A.core.baseSet i → x ∈ A.core.baseSet j →
    A.core.coordChange i j x = ContinuousLinearMap.id 𝕜 (Fin A.rank → 𝕜))
/-- A core whose transition maps on chart overlaps are all the identity, equipped with a continuous
linear equivalence of its model fibre with `Fin r → 𝕜`, is canonically isomorphic to `trivial 𝕜 B r`
even when its chart domains are proper subsets of `B`. -/
def isoTrivialOfCoordChangeEqId : A ≅ trivial 𝕜 B r where
  hom :=
    { operator := fun _ _ ↦ ⟨fun _ ↦ e.toContinuousLinearMap, continuous_const⟩
      compatible := fun i i' _ _ x hi hi' _ _ _ ↦ by
        rw [coordChange_trivial, h i i' x hi hi']; rfl }
  inv :=
    { operator := fun _ _ ↦ ⟨fun _ ↦ e.symm.toContinuousLinearMap, continuous_const⟩
      compatible := fun _ _ j j' x _ _ hj hj' _ ↦ by
        rw [coordChange_trivial, h j j' x hj hj']; rfl }
  hom_inv_id := hom_ext fun x ↦ by
    rw [fiberMap_comp, CoordinateHom.fiberMap_def, CoordinateHom.fiberMap_def, fiberMap_id]
    ext v : 1; exact e.symm_apply_apply v
  inv_hom_id := hom_ext fun x ↦ by
    rw [fiberMap_comp, CoordinateHom.fiberMap_def, CoordinateHom.fiberMap_def, fiberMap_id]
    ext v : 1; exact e.apply_symm_apply v
theorem operator_isoTrivialOfCoordChangeEqId_hom (i j : B)
    (x : ↥(A.core.baseSet i ∩ (trivial 𝕜 B r).core.baseSet j)) :
    (isoTrivialOfCoordChangeEqId A e h).hom.operator i j x = e.toContinuousLinearMap := (rfl)
theorem operator_isoTrivialOfCoordChangeEqId_inv (i j : B)
    (x : ↥((trivial 𝕜 B r).core.baseSet i ∩ A.core.baseSet j)) :
    (isoTrivialOfCoordChangeEqId A e h).inv.operator i j x = e.symm.toContinuousLinearMap := (rfl)
@[simp] theorem fiberMap_isoTrivialOfCoordChangeEqId_hom (x : B) :
    (isoTrivialOfCoordChangeEqId A e h).hom.fiberMap x = e.toContinuousLinearMap :=
  CoordinateHom.fiberMap_def ..
@[simp] theorem fiberMap_isoTrivialOfCoordChangeEqId_inv (x : B) :
    (isoTrivialOfCoordChangeEqId A e h).inv.fiberMap x = e.symm.toContinuousLinearMap :=
  CoordinateHom.fiberMap_def ..
end IsoTrivial

section Isomorphisms

variable [CompleteSpace 𝕜]

/-- A morphism of finite-rank cores is invertible exactly when it is bijective on every fibre.
The inverse is continuous, rather than merely a family of algebraic inverses. -/
theorem isIso_iff_bijective (f : A ⟶ D) :
    IsIso f ↔ ∀ x, Function.Bijective (f.fiberMap x) := by
  constructor
  · intro hf x
    let := hf
    refine ⟨Function.HasLeftInverse.injective ⟨(inv f).fiberMap x, ?_⟩,
      Function.HasRightInverse.surjective ⟨(inv f).fiberMap x, ?_⟩⟩
    · intro v
      have h := congrArg (fun k : A ⟶ A => k.fiberMap x v) (IsIso.hom_inv_id f)
      simpa only [fiberMap_comp, fiberMap_id, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply] using h
    · intro v
      have h := congrArg (fun k : D ⟶ D => k.fiberMap x v) (IsIso.inv_hom_id f)
      simpa only [fiberMap_comp, fiberMap_id, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply] using h
  · intro hf
    let e (x : B) : (Fin A.rank → 𝕜) ≃L[𝕜] (Fin D.rank → 𝕜) :=
      (LinearEquiv.ofBijective (f.fiberMap x).toLinearMap (hf x)).toContinuousLinearEquiv
    have he (x : B) : (f.fiberMap x).IsInvertible := ⟨e x, rfl⟩
    let g : D ⟶ A := CoordinateHom.ofContinuous (fun x => (f.fiberMap x).inverse)
      (f.continuous_fiberMap.clm_bundle_inverse (E₁ := A.core.Fiber) (E₂ := D.core.Fiber)
        (b := fun x => x) he)
    have hg (x : B) : g.fiberMap x = (f.fiberMap x).inverse :=
      congrFun (CoordinateHom.fiberMap_ofContinuous _ _) x
    exact ⟨g, by
      apply hom_ext
      intro x
      simp only [fiberMap_comp, hg, fiberMap_id, (he x).inverse_comp_self], by
      apply hom_ext
      intro x
      simp only [fiberMap_comp, hg, fiberMap_id, (he x).self_comp_inverse]⟩

section IsoEquiv
variable {A D : FiniteRankBundleCore 𝕜 B}
  (ψ : B → (Fin A.rank → 𝕜) ≃L[𝕜] (Fin D.rank → 𝕜))
  (hψ : Continuous fun p : A.core.TotalSpace ↦
    TotalSpace.mk' (Fin D.rank → 𝕜) (E := D.core.Fiber) p.proj (ψ p.proj p.snd))
/-- Fibrewise continuous linear equivalences continuous on total spaces induce a core iso. -/
def isoOfContinuousEquiv : A ≅ D where
  hom := CoordinateHom.ofContinuous (fun x ↦ (ψ x).toContinuousLinearMap)
    ((continuous_hom_bundle_iff (E₁ := A.core.Fiber) (E₂ := D.core.Fiber) _).2 hψ)
  inv := CoordinateHom.ofContinuous (fun x ↦ (ψ x).symm.toContinuousLinearMap)
    ((continuous_hom_bundle_iff (E₁ := D.core.Fiber) (E₂ := A.core.Fiber) _).2
      (continuous_bundle_symm (E₁ := A.core.Fiber) (E₂ := D.core.Fiber) ψ hψ))
  hom_inv_id := hom_ext fun x ↦ by
    simpa only [fiberMap_comp, fiberMap_id, congrFun (CoordinateHom.fiberMap_ofContinuous _ _) x]
      using (ψ x).coe_symm_comp_coe
  inv_hom_id := hom_ext fun x ↦ by
    simpa only [fiberMap_comp, fiberMap_id, congrFun (CoordinateHom.fiberMap_ofContinuous _ _) x]
      using (ψ x).coe_comp_coe_symm
@[simp] theorem fiberMap_isoOfContinuousEquiv_hom (x : B) :
    (isoOfContinuousEquiv ψ hψ).hom.fiberMap x = ψ x :=
  congrFun (CoordinateHom.fiberMap_ofContinuous _ _) x
@[simp] theorem fiberMap_isoOfContinuousEquiv_inv (x : B) :
    (isoOfContinuousEquiv ψ hψ).inv.fiberMap x = (ψ x).symm :=
  congrFun (CoordinateHom.fiberMap_ofContinuous _ _) x
end IsoEquiv

section OfLinearEquivIso
variable {n : ℕ} {F₀ F₁ : Type*} [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] (c₀ : F₀ ≃L[𝕜] (Fin n → 𝕜)) (c₁ : F₁ ≃L[𝕜] (Fin n → 𝕜))
  {E₀ E₁ : B → Type*} [∀ x, AddCommMonoid (E₀ x)] [∀ x, Module 𝕜 (E₀ x)]
  [∀ x, TopologicalSpace (E₀ x)] [TopologicalSpace (TotalSpace F₀ E₀)]
  [FiberBundle F₀ E₀] [VectorBundle 𝕜 F₀ E₀]
  [∀ x, AddCommMonoid (E₁ x)] [∀ x, Module 𝕜 (E₁ x)] [∀ x, TopologicalSpace (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  (Φ : ∀ x, E₀ x ≃L[𝕜] E₁ x)
  (hΦ : Continuous fun p : TotalSpace F₀ E₀ ↦ TotalSpace.mk' F₁ (E := E₁) p.proj (Φ p.proj p.snd))
/-- Continuous fibrewise continuous linear equivalences induce an iso of `ofLinearEquiv` cores. -/
noncomputable def ofLinearEquivIso : ofLinearEquiv c₀ E₀ ≅ ofLinearEquiv c₁ E₁ :=
  isoOfContinuousEquiv (fun x ↦ (ofLinearEquivFiberEquiv c₀ E₀ x).trans
      ((Φ x).trans (ofLinearEquivFiberEquiv c₁ E₁ x).symm)) <|
    ((ofLinearEquivTotalSpaceHomeomorph c₁ E₁).symm.continuous.comp
      (hΦ.comp (ofLinearEquivTotalSpaceHomeomorph c₀ E₀).continuous)).congr fun p ↦ by
      rw [Function.comp_apply, Function.comp_apply, ofLinearEquivTotalSpaceHomeomorph_apply,
        ofLinearEquivTotalSpaceHomeomorph_symm_apply, TotalSpace.mk']
      exact congrArg (TotalSpace.mk p.proj)
        ((ContinuousLinearEquiv.trans_apply _ _ _).trans
          (ContinuousLinearEquiv.trans_apply _ _ _)).symm
@[simp] theorem fiberMap_ofLinearEquivIso_hom (x : B) :
    (ofLinearEquivIso c₀ c₁ Φ hΦ).hom.fiberMap x = ContinuousLinearEquiv.toContinuousLinearMap
      ((ofLinearEquivFiberEquiv c₀ E₀ x).trans
        ((Φ x).trans (ofLinearEquivFiberEquiv c₁ E₁ x).symm)) :=
  fiberMap_isoOfContinuousEquiv_hom _ _ x
@[simp] theorem fiberMap_ofLinearEquivIso_inv (x : B) :
    (ofLinearEquivIso c₀ c₁ Φ hΦ).inv.fiberMap x = ContinuousLinearEquiv.toContinuousLinearMap
      ((ofLinearEquivFiberEquiv c₀ E₀ x).trans
        ((Φ x).trans (ofLinearEquivFiberEquiv c₁ E₁ x).symm)).symm :=
  fiberMap_isoOfContinuousEquiv_inv _ _ x
/-- The continuous fibrewise equivalence inducing an `ofLinearEquivIso` is uniquely determined. -/
theorem ofLinearEquivIso_injective {Φ₁ Φ₂ : ∀ x, E₀ x ≃L[𝕜] E₁ x}
    {hΦ₁ : Continuous fun p : TotalSpace F₀ E₀ ↦
      TotalSpace.mk' F₁ (E := E₁) p.proj (Φ₁ p.proj p.snd)}
    {hΦ₂ : Continuous fun p : TotalSpace F₀ E₀ ↦
      TotalSpace.mk' F₁ (E := E₁) p.proj (Φ₂ p.proj p.snd)}
    (h : ofLinearEquivIso c₀ c₁ Φ₁ hΦ₁ = ofLinearEquivIso c₀ c₁ Φ₂ hΦ₂) : Φ₁ = Φ₂ := by
  funext x; ext v
  have hx := congrArg (fun γ ↦ γ.hom.fiberMap x ((ofLinearEquivFiberEquiv c₀ E₀ x).symm v)) h
  rw [fiberMap_ofLinearEquivIso_hom, fiberMap_ofLinearEquivIso_hom] at hx
  -- `fiberMap_ofLinearEquivIso_hom` coerces across the `VectorBundleCore.Fiber` alias, which
  -- prevents `ContinuousLinearEquiv.coe_coe` from matching; `change` normalizes the coercion.
  change ((ofLinearEquivFiberEquiv c₀ E₀ x).trans
      ((Φ₁ x).trans (ofLinearEquivFiberEquiv c₁ E₁ x).symm))
      ((ofLinearEquivFiberEquiv c₀ E₀ x).symm v) =
    ((ofLinearEquivFiberEquiv c₀ E₀ x).trans ((Φ₂ x).trans (ofLinearEquivFiberEquiv c₁ E₁ x).symm))
      ((ofLinearEquivFiberEquiv c₀ E₀ x).symm v) at hx
  simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply] at hx
  exact (ofLinearEquivFiberEquiv c₁ E₁ x).symm.injective hx
end OfLinearEquivIso
/-- An iso between `ofLinearEquiv` cores yields a continuous family of fibrewise equivalences
inducing it. -/
theorem exists_continuousLinearEquiv_of_ofLinearEquiv_iso {n : ℕ}
    {F₀ F₁ : Type*} [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀]
    [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] (c₀ : F₀ ≃L[𝕜] (Fin n → 𝕜))
    (c₁ : F₁ ≃L[𝕜] (Fin n → 𝕜)) {E₀ E₁ : B → Type*} [∀ x, AddCommMonoid (E₀ x)]
    [∀ x, Module 𝕜 (E₀ x)] [∀ x, TopologicalSpace (E₀ x)] [TopologicalSpace (TotalSpace F₀ E₀)]
    [FiberBundle F₀ E₀] [VectorBundle 𝕜 F₀ E₀] [∀ x, AddCommMonoid (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
    [∀ x, TopologicalSpace (E₁ x)] [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁]
    [VectorBundle 𝕜 F₁ E₁] (β : ofLinearEquiv c₀ E₀ ≅ ofLinearEquiv c₁ E₁) :
    ∃ (Φ : ∀ x, E₀ x ≃L[𝕜] E₁ x)
      (hΦ : Continuous fun p : TotalSpace F₀ E₀ ↦
        TotalSpace.mk' F₁ (E := E₁) p.proj (Φ p.proj p.snd)),
      ofLinearEquivIso c₀ c₁ Φ hΦ = β := by
  let e₀ (x : B) : (Fin n → 𝕜) ≃L[𝕜] E₀ x := ofLinearEquivFiberEquiv c₀ E₀ x
  let e₁ (x : B) : (Fin n → 𝕜) ≃L[𝕜] E₁ x := ofLinearEquivFiberEquiv c₁ E₁ x
  let f x := (e₁ x).toContinuousLinearMap.comp
    ((β.hom.fiberMap x).comp (e₀ x).symm.toContinuousLinearMap)
  let g x := (e₀ x).toContinuousLinearMap.comp
    ((β.inv.fiberMap x).comp (e₁ x).symm.toContinuousLinearMap)
  let Φ x : E₀ x ≃L[𝕜] E₁ x := ContinuousLinearEquiv.ofContinuousLinearMap (f x) (g x)
    (ContinuousLinearMap.ext fun w ↦ by
      simp only [f, g, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
        Iso.fiberMap_inv_hom_id_apply, ContinuousLinearEquiv.apply_symm_apply])
    (ContinuousLinearMap.ext fun v ↦ by
      simp only [f, g, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
        Iso.fiberMap_hom_inv_id_apply, ContinuousLinearEquiv.apply_symm_apply])
  have hΦ : Continuous fun p : TotalSpace F₀ E₀ ↦
      TotalSpace.mk' F₁ (E := E₁) p.proj (Φ p.proj p.snd) :=
    ((ofLinearEquivTotalSpaceHomeomorph c₁ E₁).continuous.comp
      (β.hom.continuous_totalSpaceMap.comp
        (ofLinearEquivTotalSpaceHomeomorph c₀ E₀).symm.continuous)).congr fun p ↦ by
      rw [Function.comp_apply, Function.comp_apply, ofLinearEquivTotalSpaceHomeomorph_symm_apply,
        CoordinateHom.totalSpaceMap_mk, ofLinearEquivTotalSpaceHomeomorph_apply, TotalSpace.mk']
      exact congrArg (TotalSpace.mk p.proj)
        (congrFun (ContinuousLinearEquiv.coe_ofContinuousLinearMap (f p.proj) (g p.proj) _ _)
          p.snd).symm
  refine ⟨Φ, hΦ, Iso.ext <| hom_ext fun x ↦ ContinuousLinearMap.ext fun w ↦ ?_⟩
  rw [fiberMap_ofLinearEquivIso_hom]
  -- Normalize the `VectorBundleCore.Fiber` and `ofLinearEquiv.rank` aliases before `simp`.
  change ((e₀ x).trans ((Φ x).trans (e₁ x).symm)) w = β.hom.fiberMap x w
  simp only [Φ, f, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.coe_ofContinuousLinearMap, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.symm_apply_apply]
end Isomorphisms
end FiniteRankBundleCore
end TauCeti
