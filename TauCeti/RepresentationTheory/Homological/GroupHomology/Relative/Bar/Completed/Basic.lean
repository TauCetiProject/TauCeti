/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Topology.Algebra.Group.OpenNormalSubgroup
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Relative.Bar.Completed.Level
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Module
import TauCeti.Topology.Discrete

/-!
# The completed relative homology `H₁(Γ, H; M)`

Let `Γ` be a topological group, `H` a subgroup, `I` an ideal of a commutative ring `R` and `M` an
`R`-linear representation of `Γ`. The **completed relative homology** of the pair with
coefficients in `M` is the inverse limit

`lim_(U, n) H₁(Γ ⧸ U, HU ⧸ U; (M ⧸ Iⁿ M)_U)`

over the open normal subgroups `U` of `Γ` and the powers of `I`, along the maps induced by the
quotient maps of pairs and of coefficients. The case of interest is that of a profinite group
`Γ`, the ideal `(p)` of `ℤ_p` and a finitely generated `ℤ_p`-module `M`, where every level is
finite. Relative homology is used through its left-coefficient bar presentation
`TauCeti.RelativeBarH1`, which is identified with the homology of relative chains in
`TauCeti.RepresentationTheory.Homological.GroupHomology.Relative.Bar.Complex`.

An element of `TauCeti.CompletedRelativeBarH1 I H M` is determined by its projections `proj U n` to
the levels. The homology `H₁(Γ, H; M)` of the abstract groups maps to it, by `of`, and `of` maps
onto every level. The completed homology carries the inverse limit topology of the discrete
levels: it is a Hausdorff topological `R`-module, compact when all levels are finite, in which the
image of `of` is dense, and the class `[g] ⊗ m` is a continuous function of `g` and `m` for the
`I`-adic topology of `M`.

If `Γ` is discrete and a power of `I` kills `M`, there is nothing to complete: `of` is bijective.

## Main definitions

* `TauCeti.CompletedRelativeBarH1 I H M`: the completed relative homology.
* `TauCeti.CompletedRelativeBarH1.proj`: the projection to a level.
* `TauCeti.CompletedRelativeBarH1.mk`: an element from a compatible family.
* `TauCeti.CompletedRelativeBarH1.of`: the map from `H₁(Γ, H; M)`.
* `TauCeti.CompletedRelativeBarH1.map`: the map induced by a continuous map of pairs and a map of
  coefficients.

## Main results

* `TauCeti.CompletedRelativeBarH1.hasBasis_nhds_zero`: the kernels of the projections are a
  neighbourhood basis of `0`.
* `TauCeti.CompletedRelativeBarH1.denseRange_of`: the classes from `H₁(Γ, H; M)` are dense.
* `TauCeti.CompletedRelativeBarH1.continuousLinearMap_ext`: continuous linear maps out of the
  completed homology are determined by their values on the classes `[g] ⊗ m`.
* `TauCeti.CompletedRelativeBarH1.continuous_of_mk`: `[g] ⊗ m` is jointly continuous.
* `TauCeti.CompletedRelativeBarH1.of_bijective`: the discrete case.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*, Invent. Math.
  230 (2022), 225–319, §7.4.
-/

public noncomputable section

open CategoryTheory Topology

universe u v w

namespace TauCeti

open RelativeBarH1

variable {R : Type u} {Γ : Type v} [CommRing R] [Group Γ] [TopologicalSpace Γ]
  (I : Ideal R) (H : Subgroup Γ) (M : Rep.{w} R Γ)

/-- The families of elements of the levels `H₁(Γ ⧸ U, HU ⧸ U; (M ⧸ Iⁿ M)_U)` which are compatible
along the transition maps, as a submodule of the product. This is the implementation of
`CompletedRelativeBarH1`; the public interface is `proj`, `mk` and `ext`. -/
private def compatibleFamilies :
    Submodule R (∀ (U : OpenNormalSubgroup Γ) (n : ℕ), Level (I ^ n) U.toSubgroup H M) where
  carrier := {x | ∀ ⦃U V : OpenNormalSubgroup Γ⦄ (hUV : U ≤ V) ⦃m n : ℕ⦄ (hmn : m ≤ n),
    transitionMap (Ideal.pow_le_pow_right hmn) hUV (x U n) = x V m}
  zero_mem' _ _ _ _ _ _ := map_zero _
  add_mem' {x y} hx hy _ _ hUV _ _ hmn := by
    simp only [Pi.add_apply, map_add, hx hUV hmn, hy hUV hmn]
  smul_mem' r x hx _ _ hUV _ _ hmn := by
    simp only [Pi.smul_apply, map_smul, hx hUV hmn]

/-- **The completed relative homology `H₁(Γ, H; M)`**: the inverse limit of the relative homology
groups `H₁(Γ ⧸ U, HU ⧸ U; (M ⧸ Iⁿ M)_U)`, in their bar presentation, over the open normal
subgroups `U` of `Γ` and the natural numbers `n`, along the maps induced by the quotient maps. -/
def CompletedRelativeBarH1 : Type (max v w) := compatibleFamilies I H M

namespace CompletedRelativeBarH1

@[no_expose] instance : AddCommGroup (CompletedRelativeBarH1 I H M) :=
  inferInstanceAs (AddCommGroup (compatibleFamilies I H M))

@[no_expose] instance : Module R (CompletedRelativeBarH1 I H M) :=
  inferInstanceAs (Module R (compatibleFamilies I H M))

/-- The projection of the completed relative homology to the level
`H₁(Γ ⧸ U, HU ⧸ U; (M ⧸ Iⁿ M)_U)`. -/
def proj (U : OpenNormalSubgroup Γ) (n : ℕ) :
    CompletedRelativeBarH1 I H M →ₗ[R] Level (I ^ n) U.toSubgroup H M :=
  LinearMap.proj n ∘ₗ LinearMap.proj U ∘ₗ (compatibleFamilies I H M).subtype

/-- The element of the completed relative homology with a prescribed compatible family of
projections. -/
def mk (x : ∀ (U : OpenNormalSubgroup Γ) (n : ℕ), Level (I ^ n) U.toSubgroup H M)
    (hx : ∀ ⦃U V : OpenNormalSubgroup Γ⦄ (hUV : U ≤ V) ⦃m n : ℕ⦄ (hmn : m ≤ n),
      transitionMap (Ideal.pow_le_pow_right hmn) hUV (x U n) = x V m) :
    CompletedRelativeBarH1 I H M :=
  ⟨x, hx⟩

@[simp]
lemma proj_mk (x : ∀ (U : OpenNormalSubgroup Γ) (n : ℕ), Level (I ^ n) U.toSubgroup H M)
    (hx : ∀ ⦃U V : OpenNormalSubgroup Γ⦄ (hUV : U ≤ V) ⦃m n : ℕ⦄ (hmn : m ≤ n),
      transitionMap (Ideal.pow_le_pow_right hmn) hUV (x U n) = x V m) (U : OpenNormalSubgroup Γ)
    (n : ℕ) : proj I H M U n (mk I H M x hx) = x U n :=
  (rfl)

variable {I H M}

/-- The projections to the levels are compatible with the transition maps. -/
@[simp]
lemma transitionMap_proj {U V : OpenNormalSubgroup Γ} (hUV : U ≤ V) {m n : ℕ} (hmn : m ≤ n)
    (x : CompletedRelativeBarH1 I H M) :
    transitionMap (Ideal.pow_le_pow_right hmn) hUV (proj I H M U n x) = proj I H M V m x :=
  x.property hUV hmn

/-- An element of the completed relative homology is determined by its projections. -/
@[ext]
lemma ext {x y : CompletedRelativeBarH1 I H M}
    (h : ∀ U n, proj I H M U n x = proj I H M U n y) : x = y :=
  Subtype.ext (funext₂ h)

/-- Two elements with the same projection to a level have the same projection to every coarser
level. -/
lemma proj_eq_proj_of_le {U V : OpenNormalSubgroup Γ} (hUV : U ≤ V) {m n : ℕ} (hmn : m ≤ n)
    {x y : CompletedRelativeBarH1 I H M} (h : proj I H M U n x = proj I H M U n y) :
    proj I H M V m x = proj I H M V m y := by
  rw [← transitionMap_proj hUV hmn, h, transitionMap_proj hUV hmn]

variable (I H M) in
/-- The map from the relative homology `H₁(Γ, H; M)` of the abstract groups to the completed
relative homology. -/
def of : RelativeBarH1 H M →ₗ[R] CompletedRelativeBarH1 I H M where
  toFun x := mk I H M (fun U n ↦ toLevel (I ^ n) U.toSubgroup H M x)
    fun _ _ hUV _ _ hmn ↦ transitionMap_toLevel (Ideal.pow_le_pow_right hmn) hUV x
  map_add' x y := ext fun U n ↦ by simp
  map_smul' r x := ext fun U n ↦ by simp

@[simp]
lemma proj_of (U : OpenNormalSubgroup Γ) (n : ℕ) (x : RelativeBarH1 H M) :
    proj I H M U n (of I H M x) = toLevel (I ^ n) U.toSubgroup H M x :=
  proj_mk ..

/-- Every element of the completed homology agrees at a given level with an element of
`H₁(Γ, H; M)`. -/
lemma exists_proj_of_eq (x : CompletedRelativeBarH1 I H M) (U : OpenNormalSubgroup Γ) (n : ℕ) :
    ∃ y : RelativeBarH1 H M, proj I H M U n (of I H M y) = proj I H M U n x := by
  obtain ⟨y, hy⟩ := toLevel_surjective (I ^ n) U.toSubgroup (proj I H M U n x)
  exact ⟨y, (proj_of U n y).trans hy⟩

lemma proj_surjective (U : OpenNormalSubgroup Γ) (n : ℕ) :
    Function.Surjective (proj I H M U n) := fun x ↦ by
  obtain ⟨y, rfl⟩ := toLevel_surjective (I ^ n) U.toSubgroup x
  exact ⟨of I H M y, proj_of U n y⟩

/-! ### The inverse limit topology -/

/-- The inverse limit topology on the completed relative homology, for the discrete topology on
the levels. -/
instance : TopologicalSpace (CompletedRelativeBarH1 I H M) :=
  ⨅ p : OpenNormalSubgroup Γ × ℕ, .induced (proj I H M p.1 p.2) ⊥

/-- A map into the completed relative homology is continuous if and only if its projections to the
discrete levels are locally constant. -/
lemma continuous_iff {X : Type*} [TopologicalSpace X] {f : X → CompletedRelativeBarH1 I H M} :
    Continuous f ↔ ∀ U n, IsLocallyConstant fun x ↦ proj I H M U n (f x) := by
  refine (continuous_iInf_rng.trans Prod.forall).trans <| forall₂_congr fun U n ↦ ?_
  rw [continuous_induced_rng]
  let : TopologicalSpace (Level (I ^ n) U.toSubgroup H M) := ⊥
  have : DiscreteTopology (Level (I ^ n) U.toSubgroup H M) := ⟨rfl⟩
  exact (IsLocallyConstant.iff_continuous _).symm

/-- The projections to the levels are locally constant. -/
lemma isLocallyConstant_proj (U : OpenNormalSubgroup Γ) (n : ℕ) :
    IsLocallyConstant (proj I H M U n) :=
  continuous_iff.1 continuous_id U n

/-- The fibres of the projections to the levels through a point are a neighbourhood basis of it. -/
theorem hasBasis_nhds (x : CompletedRelativeBarH1 I H M) :
    (𝓝 x).HasBasis (fun _ : OpenNormalSubgroup Γ × ℕ ↦ True)
      fun p ↦ {y | proj I H M p.1 p.2 y = proj I H M p.1 p.2 x} := by
  rw [nhds_iInf]
  simp only [nhds_induced_bot]
  exact Filter.hasBasis_iInf_principal fun p q ↦ ⟨(p.1 ⊓ q.1, max p.2 q.2),
    fun _ hy ↦ proj_eq_proj_of_le inf_le_left (le_max_left _ _) hy,
    fun _ hy ↦ proj_eq_proj_of_le inf_le_right (le_max_right _ _) hy⟩

/-- The kernels of the projections to the levels are a neighbourhood basis of `0`. -/
theorem hasBasis_nhds_zero :
    (𝓝 (0 : CompletedRelativeBarH1 I H M)).HasBasis (fun _ : OpenNormalSubgroup Γ × ℕ ↦ True)
      fun p ↦ (proj I H M p.1 p.2).ker :=
  (hasBasis_nhds 0).congr (fun _ ↦ Iff.rfl) fun p _ ↦ Set.ext fun y ↦ by
    simp only [Set.mem_ofPred_eq, map_zero, SetLike.mem_coe, LinearMap.mem_ker]

instance : IsTopologicalAddGroup (CompletedRelativeBarH1 I H M) :=
  isTopologicalAddGroup_iInf fun p ↦
    letI : TopologicalSpace (Level (I ^ p.2) p.1.toSubgroup H M) := ⊥
    haveI : DiscreteTopology (Level (I ^ p.2) p.1.toSubgroup H M) := ⟨rfl⟩
    isTopologicalAddGroup_induced (proj I H M p.1 p.2)

instance : ContinuousConstSMul R (CompletedRelativeBarH1 I H M) where
  continuous_const_smul r := continuous_iff.2 fun U n ↦ by
    simpa only [map_smul, Function.comp_def] using (isLocallyConstant_proj U n).comp (r • ·)

instance : T2Space (CompletedRelativeBarH1 I H M) where
  t2 x y hxy := by
    obtain ⟨U, n, h⟩ : ∃ U n, proj I H M U n x ≠ proj I H M U n y := by
      contrapose! hxy
      exact ext hxy
    exact ⟨{z | proj I H M U n z = proj I H M U n x}, {z | proj I H M U n z = proj I H M U n y},
      (isLocallyConstant_proj U n).isOpen_fiber _, (isLocallyConstant_proj U n).isOpen_fiber _,
      rfl, rfl, Set.disjoint_left.2 fun z hz hz' ↦ h (hz.symm.trans hz')⟩

/-- The completed relative homology is compact when all of its levels are finite, for instance for
a compact group `Γ` and coefficients with finite reductions `M ⧸ Iⁿ M`. -/
instance [∀ (U : OpenNormalSubgroup Γ) (n : ℕ), Finite (Level (I ^ n) U.toSubgroup H M)] :
    CompactSpace (CompletedRelativeBarH1 I H M) where
  isCompact_univ := isCompact_iff_ultrafilter_le_nhds.2 fun F _ ↦ by
    -- The projection of an ultrafilter to a finite level is principal.
    have h (U : OpenNormalSubgroup Γ) (n : ℕ) : ∃ a, ∀ᶠ x in F, proj I H M U n x = a := by
      obtain ⟨a, ha⟩ := (F.map (proj I H M U n)).eq_pure_of_finite
      refine ⟨a, (Filter.eventually_map (P := (· = a))).1 ?_⟩
      rw [← Ultrafilter.coe_map, ha, Ultrafilter.coe_pure, Filter.eventually_pure]
    choose a ha using h
    refine ⟨mk I H M a fun U V hUV m n hmn ↦ ?_, Set.mem_univ _,
      (hasBasis_nhds _).ge_iff.2 fun p _ ↦ by
        simp only [proj_mk]
        exact ha p.1 p.2⟩
    obtain ⟨x, hx, hx'⟩ := ((ha U n).and (ha V m)).exists
    rw [← hx, transitionMap_proj hUV hmn, hx']

/-! ### The classes from the homology of the abstract groups -/

/-- The image of `H₁(Γ, H; M)` is dense in the completed relative homology. -/
theorem denseRange_of : DenseRange (of I H M) := fun x ↦
  (mem_closure_iff_nhds_basis (hasBasis_nhds x)).2 fun p _ ↦ by
    obtain ⟨y, hy⟩ := exists_proj_of_eq x p.1 p.2
    exact ⟨_, ⟨y, rfl⟩, hy⟩

/-- Two continuous linear maps from the completed relative homology to a Hausdorff module agree as
soon as they agree on the classes `[g] ⊗ m`. -/
lemma continuousLinearMap_ext {T : Type*} [AddCommGroup T] [Module R T] [TopologicalSpace T]
    [T2Space T] {f f' : CompletedRelativeBarH1 I H M →L[R] T}
    (h : ∀ g m, f (of I H M (RelativeBarH1.mk H M g m)) =
      f' (of I H M (RelativeBarH1.mk H M g m))) : f = f' := by
  have h' : f.toLinearMap ∘ₗ of I H M = f'.toLinearMap ∘ₗ of I H M :=
    RelativeBarH1.hom_ext fun g ↦ LinearMap.ext (h g)
  exact DFunLike.coe_injective <|
    denseRange_of.equalizer f.continuous f'.continuous (funext (LinearMap.congr_fun h'))

/-- **Joint continuity of the classes `[g] ⊗ m`** in the completed relative homology, for the
`I`-adic topology on `M` or a finer one. -/
theorem continuous_of_mk [SeparatelyContinuousMul Γ] [TopologicalSpace M.V]
    (hM : ‹TopologicalSpace M.V› ≤ I.adicModuleTopology M.V) :
    Continuous fun p : Γ × M.V ↦ of I H M (RelativeBarH1.mk H M p.1 p.2) := by
  refine continuous_iff.2 fun U n ↦ (IsLocallyConstant.iff_eventually_eq _).2 fun p ↦ ?_
  have hU : ∀ᶠ g : Γ in 𝓝 p.1, (g : Γ ⧸ U.toSubgroup) = (p.1 : Γ ⧸ U.toSubgroup) :=
    (QuotientGroup.continuous_mk.tendsto p.1).eventually_mem
      ((isOpen_discrete {(p.1 : Γ ⧸ U.toSubgroup)}).mem_nhds rfl)
  have hn : ∀ᶠ m in 𝓝 p.2, m - p.2 ∈ I ^ n • (⊤ : Submodule R M.V) := by
    refine nhds_mono hM ((I.hasBasis_nhds_adicModule p.2).mem_iff.2 ⟨n, trivial, ?_⟩)
    rintro _ ⟨m, hm, rfl⟩
    simpa using hm
  filter_upwards [hU.prod_nhds hn] with q hq
  have hq' := levelCoefficients.toLevelCoefficients_eq_zero (I ^ n) U.toSubgroup hq.2
  rw [map_sub, sub_eq_zero] at hq'
  rw [proj_of, proj_of, toLevel_mk, toLevel_mk, hq.1, hq']

/-- **The discrete case**: if `Γ` is discrete and a power of `I` kills `M`, then the completed
relative homology is `H₁(Γ, H; M)`. -/
theorem of_bijective [DiscreteTopology Γ] {n : ℕ} (hn : I ^ n • (⊤ : Submodule R M.V) = ⊥) :
    Function.Bijective (of I H M) := by
  let U : OpenNormalSubgroup Γ := ⊥
  have hinj {m : ℕ} (hm : n ≤ m) : Function.Injective (toLevel (I ^ m) U.toSubgroup H M) :=
    toLevel_bot_injective H M <| eq_bot_mono
      (Submodule.smul_mono_left (Ideal.pow_le_pow_right hm)) hn
  refine ⟨fun x y h ↦ hinj le_rfl ?_, fun x ↦ ?_⟩
  · rw [← proj_of, h, proj_of]
  · obtain ⟨y, hy⟩ := exists_proj_of_eq x U n
    refine ⟨y, ext fun V m ↦ ?_⟩
    obtain ⟨z, hz⟩ := exists_proj_of_eq x U (max m n)
    have hzy : z = y := hinj le_rfl <| by
      rw [← proj_of, ← proj_of, hy]
      exact proj_eq_proj_of_le le_rfl (le_max_right m n) hz
    exact hzy ▸ proj_eq_proj_of_le (bot_le : U ≤ V) (le_max_left m n) hz

/-! ### Functoriality -/

section Functoriality

variable {Γ' Γ'' : Type*} [Group Γ'] [TopologicalSpace Γ'] [Group Γ''] [TopologicalSpace Γ'']
  {H' : Subgroup Γ'} {H'' : Subgroup Γ''} {M' : Rep.{w} R Γ'} {M'' : Rep.{w} R Γ''}

variable (I) in
/-- **Functoriality of the completed relative homology**: a continuous homomorphism `f : Γ →* Γ'`
with `f(H) ≤ H'` and a coefficient map `u : M ⟶ Res_f M'` induce a continuous linear map, which
sends `[g] ⊗ m` to `[f g] ⊗ u m`. Its projection to the level at `U` factors through the level at
the open normal subgroup `f⁻¹(U)`. -/
def map (f : Γ →* Γ') (hf : Continuous f) (hH : H ≤ H'.comap f) (u : M ⟶ Rep.res f M') :
    CompletedRelativeBarH1 I H M →L[R] CompletedRelativeBarH1 I H' M' where
  toFun x := mk I H' M'
    (fun U n ↦ mapLevel le_rfl f hH (U.toSubgroup_comap f hf).le u
      (proj I H M (U.comap f hf) n x))
    fun U V hUV m n hmn ↦ by
      obtain ⟨y, hy⟩ := exists_proj_of_eq x (U.comap f hf) n
      rw [← proj_eq_proj_of_le (OpenNormalSubgroup.comap_mono f hf hUV) hmn hy, ← hy, proj_of,
        proj_of, mapLevel_toLevel, mapLevel_toLevel, transitionMap_toLevel]
  map_add' x y := ext fun U n ↦ by simp
  map_smul' r x := ext fun U n ↦ by simp
  cont := continuous_iff.2 fun U n ↦ by
    simpa only [proj_mk, Function.comp_def] using (isLocallyConstant_proj (U.comap f hf) n).comp _

@[simp]
lemma proj_map (f : Γ →* Γ') (hf : Continuous f) (hH : H ≤ H'.comap f) (u : M ⟶ Rep.res f M')
    (U : OpenNormalSubgroup Γ') (n : ℕ) (x : CompletedRelativeBarH1 I H M) :
    proj I H' M' U n (map I f hf hH u x) =
      mapLevel le_rfl f hH (U.toSubgroup_comap f hf).le u
        (proj I H M (U.comap f hf) n x) :=
  proj_mk ..

@[simp]
lemma map_of (f : Γ →* Γ') (hf : Continuous f) (hH : H ≤ H'.comap f) (u : M ⟶ Rep.res f M')
    (x : RelativeBarH1 H M) :
    map I f hf hH u (of I H M x) = of I H' M' (RelativeBarH1.map f hH u x) :=
  ext fun U n ↦ by rw [proj_map, proj_of, mapLevel_toLevel, proj_of]

@[simp]
lemma map_id : map I (.id Γ) continuous_id H.comap_id.ge (𝟙 M) = .id R _ :=
  continuousLinearMap_ext fun g m ↦ by simp

lemma map_comp_map (f : Γ →* Γ') (hf : Continuous f) (hH : H ≤ H'.comap f) (u : M ⟶ Rep.res f M')
    (f' : Γ' →* Γ'') (hf' : Continuous f') (hH' : H' ≤ H''.comap f') (u' : M' ⟶ Rep.res f' M'') :
    (map I f' hf' hH' u').comp (map I f hf hH u) =
      map (H' := H'') I (f'.comp f) (hf'.comp hf)
        (by rw [← Subgroup.comap_comap]; exact hH.trans (Subgroup.comap_mono hH'))
        (u ≫ (Rep.resFunctor f).map u') :=
  continuousLinearMap_ext fun g m ↦ by simp

end Functoriality

end CompletedRelativeBarH1

end TauCeti
