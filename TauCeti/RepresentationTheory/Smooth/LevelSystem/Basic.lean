/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Topology.Algebra.Group.CosetSpaceCat
public import TauCeti.Topology.Algebra.Group.ContinuousAut.CompactOpenSubgroup

/-!
# Level systems

Let `G` be a topological group, in practice locally profinite. A *level system* over `A` is a
contravariant functor `F` from the category of coset spaces `G ⧸ K`, for `K` a compact open
subgroup, to `A`-modules. Concretely it consists of

* an `A`-module `F(K)` for every level `K`;
* for `g⁻¹ K g ≤ L`, a map `F.res g : F(L) → F(K)`, with `F.res g ∘ F.res g' = F.res (g g')`,
  such that `F.res k` is the identity of `F(K)` for `k ∈ K`.

The maps `F.res 1 : F(L) → F(K)` for `K ≤ L` are the pullbacks along the transition maps of the
tower, and for `L = g⁻¹ K g` the map `F.res g` is the translation isomorphism `F(g⁻¹ K g) ≃ F(K)`.
This is the structure on the cohomology of a tower of spaces indexed by the levels `K` on which `G`
acts, and also on the invariants `V^K` of a representation `V` of `G`.

The normalizer of `K` acts on `F(K)`, and `K` itself acts trivially.

## Main definitions

* `TauCeti.LevelSystem A G`: the category of level systems.
* `TauCeti.LevelSystem.res F g h : F(L) → F(K)`, for `g⁻¹ K g ≤ L`.
* `TauCeti.LevelSystem.pull F h : F(L) → F(K)`, for `K ≤ L`.
* `TauCeti.LevelSystem.homMk`: a morphism of level systems from a family of linear maps
  `F(K) → F'(K)` commuting with the maps `res`.
* `TauCeti.LevelSystem.conjEquiv F g K : F(K) ≃ F(g K g⁻¹)`: translation by `g`.
* `TauCeti.LevelSystem.normalizerRep F K`: the action of the normalizer of `K` on `F(K)`.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, §IX.3,
  pp. 324–326.
* M. Emerton, *On the interpolation of systems of eigenvalues attached to automorphic Hecke
  eigenforms*, author draft of 2 January 2006, §2.1 opening, p. 20, and §2.2, pp. 27–28.
-/

public section

open CategoryTheory Opposite

universe w u v

namespace TauCeti

/-- A **level system** over `A` for the topological group `G`: a contravariant functor from the
coset spaces `G ⧸ K`, for `K` a compact open subgroup of `G`, to `A`-modules. -/
abbrev LevelSystem (A : Type u) [Ring A] (G : Type v) [Group G] [TopologicalSpace G] : Type _ :=
  (CosetSpaceCat G)ᵒᵖ ⥤ ModuleCat.{w} A

namespace LevelSystem

variable {A : Type u} [Ring A] {G : Type v} [Group G] [TopologicalSpace G]
  (F F' : LevelSystem.{w} A G) {K L M : CompactOpenSubgroup G}

/-- The module `F(K)` of a level system at the level `K`. -/
abbrev level (K : CompactOpenSubgroup G) : Type w :=
  F.obj (op ⟨K⟩)

/-- The map `F(L) → F(K)` of a level system given by an element `g` of `G` with `g⁻¹ K g ≤ L`. -/
def res (g : G) (h : ∀ k ∈ K, g⁻¹ * k * g ∈ L) : F.level L →ₗ[A] F.level K :=
  (F.map (CosetSpaceCat.homMk (K := ⟨K⟩) (L := ⟨L⟩) g h).op).hom

/-- The pullback `F(L) → F(K)` of a level system from a level `L` to a deeper level `K`. -/
abbrev pull (h : K ≤ L) : F.level L →ₗ[A] F.level K :=
  F.res 1 fun k hk ↦ by simpa using h hk

/-- The value of a level system on the morphism `x K ↦ x g L` is the map given by `g`. -/
@[simp]
theorem map_homMk_op (g : G) (h : ∀ k ∈ K, g⁻¹ * k * g ∈ L) :
    (F.map (CosetSpaceCat.homMk (K := ⟨K⟩) (L := ⟨L⟩) g h).op).hom = F.res g h :=
  (rfl)

/-- The value of a level system on a morphism is the map given by a representative of it. -/
theorem map_op_hom (f : (⟨K⟩ : CosetSpaceCat G) ⟶ ⟨L⟩) :
    (F.map f.op).hom = F.res (CosetSpaceCat.out f) (CosetSpaceCat.out_conj_mem f) := by
  rw [res, CosetSpaceCat.homMk_out]

variable {F} in
/-- The map given by `g` depends only on the coset `g L`. -/
theorem res_congr {g g' : G} {h : ∀ k ∈ K, g⁻¹ * k * g ∈ L} (hg : g⁻¹ * g' ∈ L)
    (h' : ∀ k ∈ K, g'⁻¹ * k * g' ∈ L) : F.res g h = F.res g' h' := by
  rw [res, res, CosetSpaceCat.homMk_eq_homMk_iff.2 hg]

/-- Elements of `K` act trivially at the level `K`. -/
theorem res_eq_id_of_mem {k : G} (hk : k ∈ K) (h : ∀ x ∈ K, k⁻¹ * x * k ∈ K) :
    F.res k h = .id := by
  rw [res, CosetSpaceCat.homMk_eq_id hk, op_id, F.map_id, ModuleCat.hom_id]

@[simp]
theorem res_one (h : ∀ k ∈ K, (1 : G)⁻¹ * k * 1 ∈ K) : F.res 1 h = .id :=
  F.res_eq_id_of_mem (one_mem K) h

/-- The maps of a level system compose by multiplication in `G`. -/
@[simp]
theorem res_res {g g' : G} (h : ∀ k ∈ K, g⁻¹ * k * g ∈ L) (h' : ∀ k ∈ L, g'⁻¹ * k * g' ∈ M)
    (x : F.level M) :
    F.res g h (F.res g' h' x) =
      F.res (g * g') (fun k hk ↦ by simpa [mul_assoc] using h' _ (h k hk)) x := by
  simp only [res, ← CosetSpaceCat.homMk_comp_homMk (K := ⟨K⟩) (L := ⟨L⟩) (M := ⟨M⟩) h h', op_comp,
    F.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]

variable {F F'} in
/-- A morphism of level systems commutes with the maps given by the elements of `G`. -/
theorem app_res (η : F ⟶ F') (g : G) (h : ∀ k ∈ K, g⁻¹ * k * g ∈ L) (x : F.level L) :
    (η.app (op ⟨K⟩)).hom (F.res g h x) = F'.res g h ((η.app (op ⟨L⟩)).hom x) := by
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, map_homMk_op] using
    congr(($(η.naturality (CosetSpaceCat.homMk (K := ⟨K⟩) (L := ⟨L⟩) g h).op)).hom x)

/-- Two morphisms of level systems agree if they agree on the elements of every level. -/
@[ext]
theorem hom_ext {η η' : F ⟶ F'}
    (h : ∀ (K : CompactOpenSubgroup G) (x : F.level K),
      (η.app (op ⟨K⟩)).hom x = (η'.app (op ⟨K⟩)).hom x) : η = η' := by
  ext K x
  exact h K.unop.level x

variable {F F'} in
/-- A family of linear maps `F(K) → F'(K)` commuting with the maps given by the elements of `G` is a
morphism of level systems. -/
def homMk (f : ∀ K : CompactOpenSubgroup G, F.level K →ₗ[A] F'.level K)
    (hf : ∀ ⦃K L⦄ (g : G) (h : ∀ k ∈ K, g⁻¹ * k * g ∈ L) (x : F.level L),
      f K (F.res g h x) = F'.res g h (f L x)) : F ⟶ F' where
  app K := ModuleCat.ofHom (f K.unop.level)
  naturality L K φ := by
    have hφ (E : LevelSystem.{w} A G) : (E.map φ).hom = _ := E.map_op_hom φ.unop
    ext x
    simpa [hφ] using hf _ (CosetSpaceCat.out_conj_mem φ.unop) x

@[simp]
theorem homMk_app_hom (f : ∀ K : CompactOpenSubgroup G, F.level K →ₗ[A] F'.level K)
    (hf : ∀ ⦃K L⦄ (g : G) (h : ∀ k ∈ K, g⁻¹ * k * g ∈ L) (x : F.level L),
      f K (F.res g h x) = F'.res g h (f L x)) (K : CompactOpenSubgroup G) :
    ((homMk f hf).app (op ⟨K⟩)).hom = f K :=
  (rfl)

section Conj

variable [SeparatelyContinuousMul G]

/-- Translation by `g` is an isomorphism from the level `K` to the level `g K g⁻¹`. -/
def conjEquiv (g : G) (K : CompactOpenSubgroup G) :
    F.level K ≃ₗ[A] F.level (ContinuousAut.conj g • K) :=
  .ofLinearMap
    (F.res g fun _ hk ↦ ContinuousAut.mem_conj_smul_compactOpenSubgroup_iff.1 hk)
    (F.res g⁻¹ fun k hk ↦ ContinuousAut.mem_conj_smul_compactOpenSubgroup_iff.2 <| by
      simpa [mul_assoc] using hk)
    (by ext; simp) (by ext; simp)

@[simp]
theorem conjEquiv_apply (g : G) (K : CompactOpenSubgroup G) (x : F.level K) :
    F.conjEquiv g K x =
      F.res g (fun _ hk ↦ ContinuousAut.mem_conj_smul_compactOpenSubgroup_iff.1 hk) x :=
  (rfl)

@[simp]
theorem conjEquiv_symm_apply (g : G) (K : CompactOpenSubgroup G)
    (x : F.level (ContinuousAut.conj g • K)) :
    (F.conjEquiv g K).symm x =
      F.res g⁻¹ (fun k hk ↦ ContinuousAut.mem_conj_smul_compactOpenSubgroup_iff.2 <| by
        simpa [mul_assoc] using hk) x :=
  (rfl)

end Conj

/-- The action of the normalizer of `K` on the module `F(K)` of a level system. -/
def normalizerRep (K : CompactOpenSubgroup G) :
    Representation A (Subgroup.normalizer (K.toSubgroup : Set G)) (F.level K) where
  toFun g := F.res (g : G) fun k ↦ (Subgroup.mem_normalizer_iff''.1 g.property k).1
  map_one' := F.res_one _
  map_mul' g g' := by ext; simp

/-- An element of the normalizer of `K` acts on `F(K)` by `F.res`. This is not a `simp` lemma:
`simp` rewrites the coercion of `K` in the type of the normalizer, after which the lemma no longer
applies. -/
theorem normalizerRep_apply (K : CompactOpenSubgroup G)
    (g : Subgroup.normalizer (K.toSubgroup : Set G)) :
    F.normalizerRep K g = F.res (g : G) fun k ↦ (Subgroup.mem_normalizer_iff''.1 g.property k).1 :=
  (rfl)

end LevelSystem

end TauCeti
