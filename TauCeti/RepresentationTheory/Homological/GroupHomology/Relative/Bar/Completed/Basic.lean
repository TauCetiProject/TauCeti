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
import Mathlib.Data.Fintype.Order
import Mathlib.RingTheory.Ideal.Quotient.Index
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Nilpotent
import TauCeti.Topology.InverseSystem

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
`TauCeti.RepresentationTheory.Homological.GroupHomology.Relative.Bar.Complex`. If `Γ` is compact
with separately continuous multiplication, for example profinite, and every `M ⧸ Iⁿ M` is finite,
the inverse limit is itself the first homology of a complex, the inverse limit of the relative
chains of the pairs `(Γ ⧸ U, HU ⧸ U)`
(`TauCeti.RepresentationTheory.Homological.GroupHomology.Relative.Bar.Completed.Chains`).

An element of `TauCeti.CompletedRelativeBarH1 I H M` is determined by its projections `proj U n` to
the levels. The homology `H₁(Γ, H; M)` of the abstract groups maps to it, by `of`, and `of` maps
onto every level. The completed homology carries the inverse limit topology of the discrete
levels: it is a Hausdorff topological `R`-module, compact when all levels are finite, in which the
image of `of` is dense, and the class `[g] ⊗ m` is a continuous function of `g` and `m` for the
`I`-adic topology of `M`.

The inverse limit topology is coarser than the `I`-adic one. If the rings `R ⧸ Iⁿ` are finite, the
two are equal as soon as the completed homology is a finitely generated module.

If `Γ` is discrete and `H₁(Γ, H; M)` is `I`-adically complete, there is nothing to complete: `of` is
bijective.

## Main definitions

* `TauCeti.CompletedRelativeBarH1 I H M`: the completed relative homology.
* `TauCeti.CompletedRelativeBarH1.proj`: the projection to a level.
* `TauCeti.CompletedRelativeBarH1.mk`: an element from a compatible family.
* `TauCeti.CompletedRelativeBarH1.lift`: a linear map from a compatible family of linear maps.
* `TauCeti.CompletedRelativeBarH1.of`: the map from `H₁(Γ, H; M)`.
* `TauCeti.CompletedRelativeBarH1.isLimitCone`: it is the limit of the levels in the category of
  modules.
* `TauCeti.CompletedRelativeBarH1.map`: the map induced by a continuous map of pairs and a map of
  coefficients.

## Main results

* `TauCeti.CompletedRelativeBarH1.hasBasis_nhds_zero`: the kernels of the projections are a
  neighbourhood basis of `0`.
* `TauCeti.CompletedRelativeBarH1.continuousSMul`: it is a topological module over `R` with its
  `I`-adic topology.
* `TauCeti.CompletedRelativeBarH1.denseRange_of`: the classes from `H₁(Γ, H; M)` are dense.
* `TauCeti.CompletedRelativeBarH1.continuousLinearMap_ext`: continuous linear maps out of the
  completed homology are determined by their values on the classes `[g] ⊗ m`.
* `TauCeti.CompletedRelativeBarH1.continuous_of_mk`: `[g] ⊗ m` is jointly continuous.
* `TauCeti.CompletedRelativeBarH1.topology_eq_adicModuleTopology`: the topology of a finitely
  generated completed homology is `I`-adic.
* `TauCeti.CompletedRelativeBarH1.of_bijective`: the discrete case.
* `TauCeti.CompletedRelativeBarH1.map_bijective_iff_forall_mem_ker`: a surjection of pairs induces a
  bijection exactly when the classes of its kernel vanish.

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

section Lift

variable {T : Type*} [AddCommMonoid T] [Module R T]
  (a : ∀ (U : OpenNormalSubgroup Γ) (n : ℕ), T →ₗ[R] Level (I ^ n) U.toSubgroup H M)
  (ha : ∀ ⦃U V : OpenNormalSubgroup Γ⦄ (hUV : U ≤ V) ⦃m n : ℕ⦄ (hmn : m ≤ n) (x : T),
    transitionMap (Ideal.pow_le_pow_right hmn) hUV (a U n x) = a V m x)

/-- **The universal property of the inverse limit**: linear maps to the levels which are compatible
with the transition maps define a linear map to the completed relative homology. -/
def lift : T →ₗ[R] CompletedRelativeBarH1 I H M where
  toFun x := mk I H M (fun U n ↦ a U n x) fun _ _ hUV _ _ hmn ↦ ha hUV hmn x
  map_add' x y := ext fun U n ↦ by simp
  map_smul' r x := ext fun U n ↦ by simp

@[simp]
lemma proj_lift (U : OpenNormalSubgroup Γ) (n : ℕ) (x : T) :
    proj I H M U n (lift a ha x) = a U n x :=
  proj_mk ..

end Lift

variable (I H M) in
/-- The map from the relative homology `H₁(Γ, H; M)` of the abstract groups to the completed
relative homology. -/
def of : RelativeBarH1 H M →ₗ[R] CompletedRelativeBarH1 I H M :=
  lift (fun U n ↦ toLevel (I ^ n) U.toSubgroup H M)
    fun _ _ hUV _ _ hmn ↦ transitionMap_toLevel (Ideal.pow_le_pow_right hmn) hUV

@[simp]
lemma proj_of (U : OpenNormalSubgroup Γ) (n : ℕ) (x : RelativeBarH1 H M) :
    proj I H M U n (of I H M x) = toLevel (I ^ n) U.toSubgroup H M x :=
  proj_lift ..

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

/-! ### The limit cone -/

section LimitCone

open Limits

variable (I H M)

/-- The inverse system of the levels `H₁(Γ ⧸ U, HU ⧸ U; (M ⧸ Iⁿ M)_U)`, for `U` and `n`. -/
@[expose, simps]
def levelFunctor : OpenNormalSubgroup Γ × ℕᵒᵈ ⥤ ModuleCat.{max v w} R where
  obj p := ModuleCat.of R (Level (I ^ p.2.ofDual) p.1.toSubgroup H M)
  map f := ModuleCat.ofHom (transitionMap (Ideal.pow_le_pow_right f.2.le) f.1.le)
  map_id _ := ModuleCat.hom_ext transitionMap_refl
  map_comp _ _ := ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    (transitionMap_transitionMap _ _ _ _ x).symm

/-- The completed relative homology, with its projections, as a cone over the levels. -/
@[expose, simps]
def cone : Cone (levelFunctor I H M) where
  pt := ModuleCat.of R (CompletedRelativeBarH1 I H M)
  π :=
    { app := fun p ↦ ModuleCat.ofHom (proj I H M p.1 p.2.ofDual)
      naturality := fun _ _ f ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦
        (transitionMap_proj f.1.le f.2.le x).symm }

variable {I H M} in
/-- The legs of a cone over the levels, as linear maps to the levels. -/
private def coneLeg (s : Cone (levelFunctor I H M)) (U : OpenNormalSubgroup Γ) (n : ℕ) :
    s.pt →ₗ[R] Level (I ^ n) U.toSubgroup H M :=
  (s.π.app (U, OrderDual.toDual n)).hom

variable {I H M} in
private lemma transitionMap_coneLeg (s : Cone (levelFunctor I H M)) ⦃U V : OpenNormalSubgroup Γ⦄
    (hUV : U ≤ V) ⦃m n : ℕ⦄ (hmn : m ≤ n) (x : s.pt) :
    transitionMap (Ideal.pow_le_pow_right hmn) hUV (coneLeg s U n x) = coneLeg s V m x :=
  let f : ((U, OrderDual.toDual n) : OpenNormalSubgroup Γ × ℕᵒᵈ) ⟶ (V, OrderDual.toDual m) :=
    (homOfLE hUV, homOfLE hmn)
  ConcreteCategory.congr_hom (s.w f) x

/-- The completed relative homology is the limit of the levels in the category of modules. -/
def isLimitCone : IsLimit (cone I H M) where
  lift s := ModuleCat.ofHom (CompletedRelativeBarH1.lift (coneLeg s) (transitionMap_coneLeg s))
  fac s p := ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    proj_lift (coneLeg s) (transitionMap_coneLeg s) p.1 p.2.ofDual x
  uniq s _ hf := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ ext fun U n ↦
    (ConcreteCategory.congr_hom (hf (U, OrderDual.toDual n)) x).trans
      (proj_lift (coneLeg s) (transitionMap_coneLeg s) U n x).symm

variable {I H M} in
/-- Morphisms of modules to the completed relative homology are determined by their projections to
the levels. -/
@[ext]
lemma moduleCat_hom_ext {T : ModuleCat.{max v w} R}
    {φ ψ : T ⟶ ModuleCat.of R (CompletedRelativeBarH1 I H M)}
    (h : ∀ U n, φ ≫ ModuleCat.ofHom (proj I H M U n) = ψ ≫ ModuleCat.ofHom (proj I H M U n)) :
    φ = ψ :=
  (isLimitCone I H M).hom_ext fun p ↦ h p.1 p.2.ofDual

end LimitCone

/-! ### The inverse limit topology -/

/-- The inverse limit topology on the completed relative homology, for the discrete topology on
the levels. -/
@[no_expose] instance : TopologicalSpace (CompletedRelativeBarH1 I H M) :=
  ⨅ p : OpenNormalSubgroup Γ × ℕ, .induced (proj I H M p.1 p.2) ⊥

/-- The discrete topology on a level, used only for the proofs in this file. -/
@[instance_reducible, local instance]
private def levelTopology (J : Ideal R) (N : Subgroup Γ) [N.Normal] :
    TopologicalSpace (Level J N H M) := ⊥

omit [TopologicalSpace Γ] in
@[local instance]
private lemma discreteTopology_level (J : Ideal R) (N : Subgroup Γ) [N.Normal] :
    DiscreteTopology (Level J N H M) := ⟨rfl⟩

/-- The completed relative homology carries the topology induced from the product of the levels,
which are indexed by a directed order. -/
private lemma isEmbedding_proj :
    IsEmbedding fun (x : CompletedRelativeBarH1 I H M) (i : (OpenNormalSubgroup Γ)ᵒᵈ × ℕ) ↦
      proj I H M i.1.ofDual i.2 x where
  eq_induced := by
    rw [induced_to_pi]
    -- Both sides are infima of the same induced topologies, over the pairs `(U, n)`.
    exact (OrderDual.toDual.prodCongr (.refl ℕ)).iInf_congr fun _ ↦ rfl
  injective _ _ h := ext fun U n ↦ congrFun h (.toDual U, n)

/-- The transition maps between the levels, for the directed order on the pairs `(U, n)`. -/
private def levelTransition ⦃i j : (OpenNormalSubgroup Γ)ᵒᵈ × ℕ⦄ (h : i ≤ j) :
    Level (I ^ j.2) j.1.ofDual.toSubgroup H M →ₗ[R] Level (I ^ i.2) i.1.ofDual.toSubgroup H M :=
  transitionMap (Ideal.pow_le_pow_right h.2) h.1

private lemma levelTransition_proj ⦃i j : (OpenNormalSubgroup Γ)ᵒᵈ × ℕ⦄ (h : i ≤ j)
    (x : CompletedRelativeBarH1 I H M) :
    levelTransition h (proj I H M j.1.ofDual j.2 x) = proj I H M i.1.ofDual i.2 x :=
  transitionMap_proj h.1 h.2 x

/-- A map into the completed relative homology is continuous if and only if its projections to the
discrete levels are locally constant. -/
lemma continuous_iff {X : Type*} [TopologicalSpace X] {f : X → CompletedRelativeBarH1 I H M} :
    Continuous f ↔ ∀ U n, IsLocallyConstant fun x ↦ proj I H M U n (f x) := by
  rw [isEmbedding_proj.continuous_iff, continuous_pi_iff]
  exact Prod.forall.trans <| OrderDual.forall.trans <| forall₂_congr fun U n ↦
    (IsLocallyConstant.iff_continuous _).symm

/-- The projections to the levels are locally constant. -/
lemma isLocallyConstant_proj (U : OpenNormalSubgroup Γ) (n : ℕ) :
    IsLocallyConstant (proj I H M U n) :=
  continuous_iff.1 continuous_id U n

/-- The fibres of the projections to the levels through a point are a neighbourhood basis of it. -/
theorem hasBasis_nhds (x : CompletedRelativeBarH1 I H M) :
    (𝓝 x).HasBasis (fun _ : OpenNormalSubgroup Γ × ℕ ↦ True)
      fun p ↦ {y | proj I H M p.1 p.2 y = proj I H M p.1 p.2 x} :=
  (isEmbedding_proj.isInducing.hasBasis_nhds_of_forall_map_eq
    (f := fun _ _ h ↦ levelTransition h) levelTransition_proj x).comp_equiv
    (OrderDual.toDual.prodCongr (.refl ℕ))

/-- The kernels of the projections to the levels are a neighbourhood basis of `0`. -/
theorem hasBasis_nhds_zero :
    (𝓝 (0 : CompletedRelativeBarH1 I H M)).HasBasis (fun _ : OpenNormalSubgroup Γ × ℕ ↦ True)
      fun p ↦ (proj I H M p.1 p.2).ker :=
  (hasBasis_nhds 0).congr (fun _ ↦ Iff.rfl) fun p _ ↦ Set.ext fun y ↦ by
    simp only [Set.mem_ofPred_eq, map_zero, SetLike.mem_coe, LinearMap.mem_ker]

instance : IsTopologicalAddGroup (CompletedRelativeBarH1 I H M) :=
  isTopologicalAddGroup_iInf fun p ↦ isTopologicalAddGroup_induced (proj I H M p.1 p.2)

instance : ContinuousConstSMul R (CompletedRelativeBarH1 I H M) where
  continuous_const_smul r := continuous_iff.2 fun U n ↦ by
    simpa only [map_smul, Function.comp_def] using (isLocallyConstant_proj U n).comp (r • ·)

/-- The completed relative homology is a topological module over `R`, for the `I`-adic topology on
`R` or a finer one. -/
theorem continuousSMul [TopologicalSpace R] (hR : ‹TopologicalSpace R› ≤ I.adicTopology) :
    ContinuousSMul R (CompletedRelativeBarH1 I H M) where
  continuous_smul := continuous_iff.2 fun U n ↦
    (IsLocallyConstant.iff_eventually_eq _).2 fun p ↦ by
      have hr : ∀ᶠ r in 𝓝 p.1, r - p.1 ∈ I ^ n := by
        refine nhds_mono hR ((I.hasBasis_nhds_adic p.1).mem_iff.2 ⟨n, trivial, ?_⟩)
        rintro _ ⟨r, hr, rfl⟩
        simpa using hr
      filter_upwards [hr.prod_nhds ((isLocallyConstant_proj U n).eventually_eq p.2)] with q hq
      -- The level is killed by `Iⁿ`.
      obtain ⟨y, hy⟩ := toLevel_surjective (I ^ n) U.toSubgroup (proj I H M U n p.2)
      rw [map_smul, map_smul, hq.2, ← sub_eq_zero, ← sub_smul, ← hy, ← map_smul]
      exact smul_top_le_ker_toLevel _ _ _ _ (Submodule.smul_mem_smul hq.1 Submodule.mem_top)

instance : T2Space (CompletedRelativeBarH1 I H M) :=
  isEmbedding_proj.t2Space

/-- The completed relative homology is compact when all of its levels are finite, for instance for
a compact group `Γ` and coefficients with finite reductions `M ⧸ Iⁿ M`; instance search finds the
finiteness of the levels in that case. -/
instance [∀ (U : OpenNormalSubgroup Γ) (n : ℕ), Finite (Level (I ^ n) U.toSubgroup H M)] :
    CompactSpace (CompletedRelativeBarH1 I H M) := by
  refine (IsClosedEmbedding.mk isEmbedding_proj ?_).compactSpace
  -- The range is the set of compatible families, which is closed in the product.
  have h : Set.range (fun (x : CompletedRelativeBarH1 I H M)
      (i : (OpenNormalSubgroup Γ)ᵒᵈ × ℕ) ↦ proj I H M i.1.ofDual i.2 x) =
      {x | ∀ ⦃i j⦄ (h : i ≤ j), levelTransition h (x j) = x i} :=
    Set.Subset.antisymm (Set.range_subset_iff.2 fun y _ _ h ↦ levelTransition_proj h y)
      fun x hx ↦ ⟨mk I H M (fun U n ↦ x (.toDual U, n)) fun U V hUV m n hmn ↦
        hx (i := (.toDual V, m)) (j := (.toDual U, n)) ⟨hUV, hmn⟩, funext fun _ ↦ proj_mk ..⟩
  exact h ▸ isClosed_setOf_forall_map_eq fun _ _ _ ↦ continuous_of_discreteTopology

/-! ### The classes from the homology of the abstract groups -/

/-- The image of `H₁(Γ, H; M)` is dense in the completed relative homology. -/
theorem denseRange_of : DenseRange (of I H M) := fun x ↦
  (mem_closure_iff_nhds_basis (hasBasis_nhds x)).2 fun p _ ↦ by
    obtain ⟨y, hy⟩ := exists_proj_of_eq x p.1 p.2
    exact ⟨_, ⟨y, rfl⟩, hy⟩

/-- Two continuous linear maps from the completed relative homology to a Hausdorff module agree as
soon as they agree on the classes `[g] ⊗ m`. -/
@[ext]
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

/-! ### Comparison with the `I`-adic topology -/

/-- The projection to the level at `U` and `n` kills `Iⁿ` times the completed relative homology. -/
lemma pow_smul_top_le_ker_proj (U : OpenNormalSubgroup Γ) (n : ℕ) :
    I ^ n • ⊤ ≤ (proj I H M U n).ker := by
  refine Submodule.smul_le.2 fun r hr x _ ↦ ?_
  obtain ⟨y, hy⟩ := exists_proj_of_eq x U n
  rw [LinearMap.mem_ker, map_smul, ← hy, proj_of, ← map_smul]
  exact smul_top_le_ker_toLevel _ _ _ _ (Submodule.smul_mem_smul hr Submodule.mem_top)

/-- The completed relative homology is `I`-adically Hausdorff. -/
instance : IsHausdorff I (CompletedRelativeBarH1 I H M) where
  haus' x hx := ext fun U n ↦ by
    rw [map_zero]
    exact pow_smul_top_le_ker_proj U n (SModEq.zero.1 (hx n))

variable (I H M) in
/-- The inverse limit topology of the completed relative homology is coarser than its `I`-adic
topology. -/
theorem adicModuleTopology_le :
    I.adicModuleTopology (CompletedRelativeBarH1 I H M) ≤
      (inferInstance : TopologicalSpace (CompletedRelativeBarH1 I H M)) := by
  let := I.adicModuleTopology (CompletedRelativeBarH1 I H M)
  refine continuous_id_iff_le.1 <| continuous_iff.2 fun U n ↦
    (IsLocallyConstant.iff_eventually_eq _).2 fun x ↦ ?_
  filter_upwards [(I.hasBasis_nhds_adicModule x).mem_of_mem (i := n) trivial]
  rintro _ ⟨y, hy, rfl⟩
  simp [LinearMap.mem_ker.1 (pow_smul_top_le_ker_proj U n hy)]

variable (H M) in
/-- **The topology of a finitely generated completed homology is `I`-adic.** Suppose that the
rings `R ⧸ Iⁿ` are finite, for instance that `I` is finitely generated and `R ⧸ I` is finite
(`Ideal.finite_quotient_pow`). If the completed relative homology is a finitely generated
`R`-module, its inverse limit topology is its `I`-adic topology. -/
theorem topology_eq_adicModuleTopology [∀ n : ℕ, Finite (R ⧸ I ^ n)]
    [Module.Finite R (CompletedRelativeBarH1 I H M)] :
    (inferInstance : TopologicalSpace (CompletedRelativeBarH1 I H M)) =
      I.adicModuleTopology (CompletedRelativeBarH1 I H M) := by
  have (n : ℕ) : Finite (CompletedRelativeBarH1 I H M ⧸
      (I ^ n • ⊤ : Submodule R (CompletedRelativeBarH1 I H M))) :=
    Submodule.finite_quotient_smul _ Module.Finite.fg_top
  -- The levels are quotients of these reductions, so they are finite and the limit is compact.
  have (U : OpenNormalSubgroup Γ) (n : ℕ) : Finite (Level (I ^ n) U.toSubgroup H M) :=
    .of_surjective ((I ^ n • ⊤ : Submodule R (CompletedRelativeBarH1 I H M)).liftQ _
      (pow_smul_top_le_ker_proj U n)) <| by
        rw [← LinearMap.range_eq_top, Submodule.range_liftQ, LinearMap.range_eq_top]
        exact proj_surjective U n
  exact Ideal.eq_adicModuleTopology_of_compactSpace (adicModuleTopology_le I H M)

/-- In the situation of `topology_eq_adicModuleTopology`, every linear map from the completed
relative homology to a module with its `I`-adic topology is continuous. -/
lemma continuous_adicModuleTopology {T : Type*} [AddCommGroup T] [Module R T]
    (f : CompletedRelativeBarH1 I H M →ₗ[R] T) [∀ n : ℕ, Finite (R ⧸ I ^ n)]
    [Module.Finite R (CompletedRelativeBarH1 I H M)] :
    letI := I.adicModuleTopology T; Continuous f := by
  have h := f.continuous_adicModuleTopology I
  rwa [← topology_eq_adicModuleTopology H M] at h

/-! ### Discrete and finite groups -/

/-- If `Γ` has a smallest open normal subgroup and `H₁(Γ, H; M)` is `I`-adically precomplete, the
map from `H₁(Γ, H; M)` to the completed relative homology is surjective. -/
theorem of_surjective [IsPrecomplete I (RelativeBarH1 H M)] {U : OpenNormalSubgroup Γ}
    (hU : ∀ V, U ≤ V) : Function.Surjective (of I H M) := fun x ↦ by
  -- Modulo the classes `[u] ⊗ m` with `u ∈ U`, the approximations of `x` form a Cauchy sequence.
  let S : Submodule R (RelativeBarH1 H M) := ⨆ u ∈ U.toSubgroup, (RelativeBarH1.mk H M u).range
  have hS (n : ℕ) (y : RelativeBarH1 H M) :
      S.mkQ y ∈ (I ^ n • ⊤ : Submodule R (RelativeBarH1 H M ⧸ S)) ↔
        toLevel (I ^ n) U.toSubgroup H M y = 0 := by
    rw [← Submodule.mem_comap, Submodule.comap_smul_top_of_surjective _ _ S.mkQ_surjective,
      Submodule.ker_mkQ, ← ker_toLevel, LinearMap.mem_ker]
  have := IsPrecomplete.of_surjective I S.mkQ S.mkQ_surjective
  choose y hy using exists_proj_of_eq x U
  obtain ⟨z, hz⟩ := IsPrecomplete.prec ‹IsPrecomplete I (RelativeBarH1 H M ⧸ S)›
    (f := fun n ↦ S.mkQ (y n)) fun {m n} hmn ↦ by
      rw [SModEq.sub_mem, ← map_sub, hS, map_sub, sub_eq_zero, ← proj_of, ← proj_of, hy]
      exact (proj_eq_proj_of_le le_rfl hmn (hy n)).symm
  obtain ⟨z, rfl⟩ := S.mkQ_surjective z
  refine ⟨z, ext fun V n ↦ proj_eq_proj_of_le (hU V) le_rfl <| Eq.trans ?_ (hy n)⟩
  rw [proj_of, proj_of, eq_comm, ← sub_eq_zero, ← map_sub, ← hS, map_sub]
  exact SModEq.sub_mem.1 (hz n)

/-- For a finite group `Γ` and a finitely generated `M` over an `I`-adically precomplete ring, the
completed relative homology is finitely generated. -/
instance [Finite Γ] [IsPrecomplete I R] [Module.Finite R M.V] :
    Module.Finite R (CompletedRelativeBarH1 I H M) := by
  have : Finite (OpenNormalSubgroup Γ) := .of_injective
    ((↑) : OpenNormalSubgroup Γ → Set Γ) SetLike.coe_injective
  obtain ⟨U, hU⟩ := Finite.exists_ge (id : OpenNormalSubgroup Γ → OpenNormalSubgroup Γ)
  have := IsPrecomplete.of_finite I (RelativeBarH1 H M)
  exact .of_surjective _ (of_surjective hU)

section Discrete

variable [DiscreteTopology Γ]

/-- For discrete `Γ`, the map from `H₁(Γ, H; M)` to the completed relative homology is injective if
`H₁(Γ, H; M)` is `I`-adically Hausdorff. -/
theorem of_injective [IsHausdorff I (RelativeBarH1 H M)] : Function.Injective (of I H M) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ IsHausdorff.haus ‹_› x fun n ↦ SModEq.zero.2 ?_
  rw [← ker_toLevel_bot, LinearMap.mem_ker]
  exact (proj_of ⊥ n x).symm.trans (by rw [hx, map_zero])

/-- **The discrete case**: if `Γ` is discrete and `H₁(Γ, H; M)` is `I`-adically complete, then the
completed relative homology is `H₁(Γ, H; M)`. -/
theorem of_bijective [IsAdicComplete I (RelativeBarH1 H M)] : Function.Bijective (of I H M) :=
  ⟨of_injective, of_surjective fun _ ↦ bot_le⟩

/-- If `Γ` is discrete and a power of `I` kills `M`, then the completed relative homology is
`H₁(Γ, H; M)`. -/
theorem of_bijective_of_pow_smul_top_eq_bot {n : ℕ} (hn : I ^ n • (⊤ : Submodule R M.V) = ⊥) :
    Function.Bijective (of I H M) :=
  have := isAdicComplete_of_pow_smul_eq_bot (RelativeBarH1.smul_top_eq_bot (H := H) hn)
  of_bijective

end Discrete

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
  toLinearMap := lift
    (fun U n ↦ mapLevel le_rfl f hH (U.toSubgroup_comap f hf).le u ∘ₗ proj I H M (U.comap f hf) n)
    fun U V hUV m n hmn x ↦
      have h := OpenNormalSubgroup.comap_mono f hf hUV
      (transitionMap_mapLevel (Ideal.pow_le_pow_right hmn) h _ hUV _ _ f hH _ _ u _).trans
        (congrArg _ (transitionMap_proj h hmn x))
  cont := continuous_iff.2 fun U n ↦ by
    simpa [Function.comp_def] using (isLocallyConstant_proj (U.comap f hf) n).comp _

@[simp]
lemma proj_map (f : Γ →* Γ') (hf : Continuous f) (hH : H ≤ H'.comap f) (u : M ⟶ Rep.res f M')
    (U : OpenNormalSubgroup Γ') (n : ℕ) (x : CompletedRelativeBarH1 I H M) :
    proj I H' M' U n (map I f hf hH u x) =
      mapLevel le_rfl f hH (U.toSubgroup_comap f hf).le u
        (proj I H M (U.comap f hf) n x) :=
  proj_lift ..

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

/-- The projection of `map I f hf hH u x` to the level at `V` can be computed at the level of any
open normal subgroup `U` with `f(U) ≤ V`. -/
lemma proj_map_of_le (f : Γ →* Γ') (hf : Continuous f) (hH : H ≤ H'.comap f) (u : M ⟶ Rep.res f M')
    {U : OpenNormalSubgroup Γ} {V : OpenNormalSubgroup Γ'}
    (hUV : U.toSubgroup ≤ V.toSubgroup.comap f) (n : ℕ)
    (x : CompletedRelativeBarH1 I H M) :
    proj I H' M' V n (map I f hf hH u x) = mapLevel le_rfl f hH hUV u (proj I H M U n x) := by
  rw [proj_map, ← transitionMap_proj (U := U) (V := V.comap f hf) hUV le_rfl x]
  exact mapLevel_transitionMap ..

/-- **Bijectivity for surjections of pairs.** Let `f : Γ →* Γ'` be a continuous open surjection and
`u : M ⟶ Res_f M'` bijective. The induced map from the completed relative homology of `(Γ, H; M)` to
that of `(Γ', f(H); M')` is bijective exactly when the classes `[g] ⊗ m` with `g ∈ ker f` vanish in
the former. For the relative homology of the abstract groups this is
`TauCeti.RelativeBarH1.map_bijective_iff_forall_mem_ker`. -/
theorem map_bijective_iff_forall_mem_ker {f : Γ →* Γ'} (hf : Continuous f) (hopen : IsOpenMap f)
    (hH : H.map f = H') {u : M ⟶ Rep.res f M'} (hsurj : Function.Surjective f)
    (hu : Function.Bijective u.hom) :
    Function.Bijective (map I f hf (Subgroup.map_le_iff_le_comap.1 hH.le) u) ↔
      ∀ g ∈ f.ker, of I H M ∘ₗ RelativeBarH1.mk H M g = 0 := by
  refine ⟨fun h g hg ↦ LinearMap.ext fun m ↦ h.injective ?_, fun h ↦ ?_⟩
  · simp [MonoidHom.mem_ker.1 hg]
  -- At every level `U` of `Γ`, the map to the level `f(U)` of `Γ'` is bijective.
  obtain ⟨V, hV⟩ : ∃ V : OpenNormalSubgroup Γ → OpenNormalSubgroup Γ',
      ∀ U, U.toSubgroup.map f = (V U).toSubgroup :=
    ⟨fun U ↦ { toOpenSubgroup := ⟨U.toSubgroup.map f, hopen _ U.isOpen⟩
               isNormal' := U.isNormal'.map f hsurj }, fun _ ↦ rfl⟩
  have hUV (U : OpenNormalSubgroup Γ) : U.toSubgroup ≤ (V U).toSubgroup.comap f :=
    Subgroup.map_le_iff_le_comap.1 (hV U).le
  have hlevel (U : OpenNormalSubgroup Γ) (n : ℕ) :=
    (mapLevel_bijective_iff_forall_mem_ker (J := I ^ n) hH (hV U) hsurj hu).2 fun g hg ↦
      LinearMap.ext fun m ↦ by
        simpa using congrArg (proj I H M U n) (LinearMap.congr_fun (h g hg) m)
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ext fun U n ↦ (hlevel U n).injective ?_,
    fun z ↦ ?_⟩
  · rw [← proj_map_of_le f hf _ u (hUV U), hx]
    simp
  · -- The preimages of the components of `z` at the levels `f(U)` form a compatible family.
    choose a ha using fun U n ↦ (hlevel U n).surjective (proj I H' M' (V U) n z)
    refine ⟨mk I H M a fun U U' hU m n hmn ↦ (hlevel U' m).injective ?_, ext fun W n ↦ ?_⟩
    · have hV' : V U ≤ V U' := (hV U).ge.trans ((Subgroup.map_mono hU).trans (hV U').le)
      rw [ha, ← transitionMap_proj hV' hmn, ← ha]
      exact (transitionMap_mapLevel ..).symm
    · -- At `W`, compute through the level `f(f⁻¹(W)) ≤ W`.
      have hW : V (W.comap f hf) ≤ W := (hV _).ge.trans (Subgroup.map_comap_le f W.toSubgroup)
      rw [proj_map_of_le f hf _ u (U := W.comap f hf) le_rfl, proj_mk,
        ← transitionMap_proj hW le_rfl, ← ha]
      exact (transitionMap_mapLevel_eq_mapLevel ..).symm

end Functoriality

end CompletedRelativeBarH1

end TauCeti
