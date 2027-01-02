/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Colimit.Module
public import TauCeti.RepresentationTheory.Smooth.Category
public import TauCeti.RepresentationTheory.Smooth.LevelSystem.Basic

/-!
# The smooth representation at infinite level

For a level system `F` of a topological group `G`, let `F_∞ = colim_K F(K)` be the colimit of the
modules `F(K)` along the pullback maps, over the compact open subgroups `K` of `G` ordered by
reverse inclusion. The translation maps `F(K) → F(g K g⁻¹)` assemble to an action of `G` on `F_∞`.
The image of `F(K)` is fixed by `K`, so the representation `F_∞` is smooth.

## Main definitions

* `TauCeti.LevelSystem.Colimit F`: the `A`-module `F_∞`.
* `TauCeti.LevelSystem.toColimit F K : F(K) → F_∞`: the canonical maps.
* `TauCeti.LevelSystem.colimitDesc`: the universal property of `F_∞`.
* `TauCeti.LevelSystem.colimitRep F`: the action of `G` on `F_∞`.
* `TauCeti.LevelSystem.colimitRepDesc`: the universal property of `F_∞` as a representation.
* `TauCeti.LevelSystem.toColimitInvariants F K : F(K) → (F_∞)^K`: the canonical map to the
  invariants of `K`.
* `TauCeti.LevelSystem.colimitFunctor`: the functor `F ↦ F_∞` to smooth representations.

## Main results

* `TauCeti.LevelSystem.toColimit_eq_toColimit_iff`: two elements of `F(K)` have the same image in
  `F_∞` exactly when they agree after pullback to a deeper level.
* `TauCeti.LevelSystem.colimitRep_toColimit`: `g` sends the image of `x ∈ F(L)` to the image of
  `F.res g x`, at every level `K` with `g⁻¹ K g ≤ L`.
* `TauCeti.LevelSystem.isSmooth_colimitRep`: the representation `F_∞` is smooth.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, §IX.3,
  pp. 324–326.
* M. Emerton, *On the interpolation of systems of eigenvalues attached to automorphic Hecke
  eigenforms*, author draft of 2 January 2006, §2.1 opening, p. 20, and §2.2, pp. 27–28.
-/

public noncomputable section

open CategoryTheory Opposite OrderDual

universe w u v

namespace TauCeti

namespace LevelSystem

section Module

variable {A : Type u} [Ring A] {G : Type v} [Group G] [TopologicalSpace G]
  (F : LevelSystem.{w} A G) {K L : CompactOpenSubgroup G}

open scoped Classical in
/-- The colimit `F_∞` of the modules `F(K)` along the pullback maps, over the compact open subgroups
`K` ordered by reverse inclusion. -/
def Colimit : Type max v w :=
  Module.DirectLimit (fun K : (CompactOpenSubgroup G)ᵒᵈ ↦ F.level (ofDual K))
    fun _ _ h ↦ F.pull (ofDual_le_ofDual.2 h)
deriving AddCommGroup, Module A

open scoped Classical in
/-- The canonical map `F(K) → F_∞`. -/
def toColimit (K : CompactOpenSubgroup G) : F.level K →ₗ[A] F.Colimit :=
  Module.DirectLimit.of A (CompactOpenSubgroup G)ᵒᵈ (fun K ↦ F.level (ofDual K))
    (fun _ _ h ↦ F.pull (ofDual_le_ofDual.2 h)) (toDual K)

open scoped Classical in
/-- The canonical maps to the colimit are compatible with the pullback maps. -/
theorem toColimit_pull (h : K ≤ L) (x : F.level L) :
    F.toColimit K (F.pull h x) = F.toColimit L x :=
  Module.DirectLimit.of_f (f := fun (K L : (CompactOpenSubgroup G)ᵒᵈ) (h : K ≤ L) ↦
    F.pull (ofDual_le_ofDual.2 h)) (hij := toDual_le_toDual.2 h)

/-- The canonical maps to the colimit are compatible with the pullback maps, in simp normal form. -/
@[simp]
theorem toColimit_res_one (h : ∀ k ∈ K, (1 : G)⁻¹ * k * 1 ∈ L) (x : F.level L) :
    F.toColimit K (F.res 1 h x) = F.toColimit L x :=
  F.toColimit_pull (fun k hk ↦ by simpa using h k hk) x

open scoped Classical in
variable {F} in
/-- Linear maps out of `F_∞` agree if they agree on the image of every level. -/
@[ext]
theorem colimit_hom_ext {P : Type*} [AddCommMonoid P] [Module A P] {f f' : F.Colimit →ₗ[A] P}
    (h : ∀ K, f ∘ₗ F.toColimit K = f' ∘ₗ F.toColimit K) : f = f' :=
  Module.DirectLimit.hom_ext fun K ↦ h (ofDual K)

/-- If `G` has no compact open subgroup, then `F_∞ = 0`. -/
instance [IsEmpty (CompactOpenSubgroup G)] : Subsingleton F.Colimit :=
  subsingleton_of_forall_eq 0 fun z ↦ congr($(colimit_hom_ext (F := F) (f := .id) (f' := 0)
    isEmptyElim) z)

open scoped Classical in
/-- The universal property of `F_∞`: a compatible family of linear maps `F(K) → P` induces a linear
map `F_∞ → P`. -/
def colimitDesc {P : Type*} [AddCommMonoid P] [Module A P]
    (f : ∀ K : CompactOpenSubgroup G, F.level K →ₗ[A] P)
    (hf : ∀ ⦃K L⦄ (h : K ≤ L) (x : F.level L), f K (F.pull h x) = f L x) : F.Colimit →ₗ[A] P :=
  Module.DirectLimit.lift _ _ _ _ (fun K ↦ f (ofDual K)) fun _ _ h ↦ hf (ofDual_le_ofDual.2 h)

open scoped Classical in
@[simp]
theorem colimitDesc_toColimit {P : Type*} [AddCommMonoid P] [Module A P]
    (f : ∀ K : CompactOpenSubgroup G, F.level K →ₗ[A] P)
    (hf : ∀ ⦃K L⦄ (h : K ≤ L) (x : F.level L), f K (F.pull h x) = f L x) (x : F.level K) :
    F.colimitDesc f hf (F.toColimit K x) = f K x := by
  -- By definition `F_∞` is the direct limit, and these are its canonical maps.
  exact Module.DirectLimit.lift_of (fun K ↦ f (ofDual K))
    (fun _ _ h ↦ hf (ofDual_le_ofDual.2 h)) (i := toDual K) x

variable [SeparatelyContinuousMul G]

open scoped Classical in
variable {F} in
/-- A linear map out of `F_∞` is injective if it is injective on every level. -/
theorem colimitDesc_injective {P : Type*} [AddCommMonoid P] [Module A P]
    {f : ∀ K : CompactOpenSubgroup G, F.level K →ₗ[A] P}
    {hf : ∀ ⦃K L⦄ (h : K ≤ L) (x : F.level L), f K (F.pull h x) = f L x}
    (h : ∀ K, Function.Injective (f K)) : Function.Injective (F.colimitDesc f hf) :=
  -- By definition `F_∞` is the direct limit, and `colimitDesc` is its universal property.
  Module.DirectLimit.lift_injective _ _ fun K ↦ h (ofDual K)

open scoped Classical in
/-- Every element of `F_∞` comes from a level. -/
theorem exists_toColimit_eq [Nonempty (CompactOpenSubgroup G)] (z : F.Colimit) :
    ∃ K, ∃ x : F.level K, F.toColimit K x = z := by
  obtain ⟨K, x, h⟩ := Module.DirectLimit.exists_of z
  exact ⟨ofDual K, x, h⟩

/-- Every element of `F_∞` comes from a level below a given level `L`. -/
theorem exists_le_toColimit_eq (L : CompactOpenSubgroup G) (z : F.Colimit) :
    ∃ K ≤ L, ∃ x : F.level K, F.toColimit K x = z :=
  have : Nonempty (CompactOpenSubgroup G) := ⟨L⟩
  let ⟨K, x, h⟩ := F.exists_toColimit_eq z
  ⟨K ⊓ L, inf_le_right, F.pull inf_le_left x, by rw [toColimit_pull, h]⟩

/-- The image in `F_∞` of `F.res g x`, for `x` in `F(L)`, does not depend on the level `K` at which
`F.res g x` is formed. -/
theorem toColimit_res_eq_toColimit_res {K' : CompactOpenSubgroup G} (g : G)
    (h : ∀ k ∈ K, g⁻¹ * k * g ∈ L) (h' : ∀ k ∈ K', g⁻¹ * k * g ∈ L) (x : F.level L) :
    F.toColimit K (F.res g h x) = F.toColimit K' (F.res g h' x) := by
  rw [← F.toColimit_pull (inf_le_left : K ⊓ K' ≤ K),
    ← F.toColimit_pull (inf_le_right : K ⊓ K' ≤ K')]
  simp

open scoped Classical in
variable {F} in
/-- Two elements of `F(K)` have the same image in `F_∞` exactly when they have the same pullback to
some deeper level. -/
theorem toColimit_eq_toColimit_iff {x y : F.level K} :
    F.toColimit K x = F.toColimit K y ↔ ∃ N, ∃ h : N ≤ K, F.pull h x = F.pull h y := by
  refine ⟨fun h ↦ ?_, fun ⟨N, h, H⟩ ↦ by rw [← F.toColimit_pull h, H, F.toColimit_pull]⟩
  have : DirectedSystem (fun K : (CompactOpenSubgroup G)ᵒᵈ ↦ F.level (ofDual K))
      fun _ _ h ↦ F.pull (ofDual_le_ofDual.2 h) := ⟨fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
  obtain ⟨N, hN, H⟩ := Module.DirectLimit.exists_eq_of_of_eq h
  exact ⟨ofDual N, hN, H⟩

end Module

section Rep

variable {A : Type u} [Ring A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] (F F' : LevelSystem.{w} A G) {K L : CompactOpenSubgroup G}

/-- The action of `G` on `F_∞`: the element `g` maps `F(K)` to `F(g K g⁻¹)` by translation. -/
def colimitRep : Representation A G F.Colimit where
  toFun g := F.colimitDesc (fun K ↦ F.toColimit _ ∘ₗ (F.conjEquiv g K).toLinearMap) fun K L h x ↦ by
    simpa using F.toColimit_res_eq_toColimit_res g _ _ x
  map_one' := colimit_hom_ext fun K ↦ by
    ext x
    simp
  map_mul' g g' := colimit_hom_ext fun K ↦ by
    ext x
    simpa using F.toColimit_res_eq_toColimit_res (g * g') _ _ x

/-- The element `g` sends the image in `F_∞` of an element `x` of `F(K)` to the image of its
translate in `F(g K g⁻¹)`. -/
@[simp]
theorem colimitRep_toColimit_conj (g : G) (x : F.level K) :
    F.colimitRep g (F.toColimit K x) =
      F.toColimit (ContinuousAut.conj g • K) (F.conjEquiv g K x) := by
  simp [colimitRep]

/-- The element `g` sends the image in `F_∞` of an element `x` of `F(L)` to the image of
`F.res g x`, at every level `K` with `g⁻¹ K g ≤ L`. This is not a `simp` lemma, because `K` is not
determined by the left-hand side; the `simp` form is `colimitRep_toColimit_conj`. -/
theorem colimitRep_toColimit (g : G) (h : ∀ k ∈ K, g⁻¹ * k * g ∈ L) (x : F.level L) :
    F.colimitRep g (F.toColimit L x) = F.toColimit K (F.res g h x) := by
  simpa using F.toColimit_res_eq_toColimit_res g _ h x

/-- The map `F(K) → F_∞` is equivariant for the normalizer of `K`. -/
theorem toColimit_normalizerRep (g : Subgroup.normalizer (K.toSubgroup : Set G)) (x : F.level K) :
    F.toColimit K (F.normalizerRep K g x) = F.colimitRep (g : G) (F.toColimit K x) := by
  rw [normalizerRep_apply, F.colimitRep_toColimit]

/-- The image of `F(K)` in `F_∞` is fixed by `K`. As a `simp` lemma it takes precedence over
`colimitRep_toColimit_conj`. -/
@[simp high]
theorem colimitRep_toColimit_of_mem {k : G} (hk : k ∈ K) (x : F.level K) :
    F.colimitRep k (F.toColimit K x) = F.toColimit K x := by
  rw [F.colimitRep_toColimit k (K := K) fun x hx ↦ mul_mem (mul_mem (inv_mem hk) hx) hk,
    F.res_eq_id_of_mem hk, LinearMap.id_apply]

/-- The representation of `G` on `F_∞` is smooth: the image of `F(K)` is fixed by `K`. -/
instance isSmooth_colimitRep : F.colimitRep.IsSmooth := by
  refine (Representation.isSmooth_iff _).2 fun z ↦ ?_
  cases isEmpty_or_nonempty (CompactOpenSubgroup G)
  · simp
  · obtain ⟨K, x, rfl⟩ := F.exists_toColimit_eq z
    exact Subgroup.isOpen_mono (H₁ := K.toSubgroup)
      (fun _ hk ↦ (F.colimitRep.mem_stabilizer).2 (F.colimitRep_toColimit_of_mem hk x)) K.isOpen

section Desc

variable {V : Type*} [AddCommMonoid V] [Module A V] {σ : Representation A G V}

/-- The universal property of `F_∞` as a representation: a family of linear maps `F(K) → V` that
turns the maps `F.res g` into the action of `g` on `V` induces an intertwining map `F_∞ → V`. -/
def colimitRepDesc (f : ∀ K : CompactOpenSubgroup G, F.level K →ₗ[A] V)
    (hf : ∀ ⦃K L⦄ (g : G) (h : ∀ k ∈ K, g⁻¹ * k * g ∈ L) (x : F.level L),
      f K (F.res g h x) = σ g (f L x)) : F.colimitRep.IntertwiningMap σ where
  toLinearMap := F.colimitDesc f fun K L h x ↦ by simp [hf]
  isIntertwining' g := colimit_hom_ext fun K ↦ by
    ext x
    simp [hf]

/-- The linear map underlying `colimitRepDesc` is `colimitDesc`. -/
theorem colimitRepDesc_toLinearMap (f : ∀ K : CompactOpenSubgroup G, F.level K →ₗ[A] V)
    (hf : ∀ ⦃K L⦄ (g : G) (h : ∀ k ∈ K, g⁻¹ * k * g ∈ L) (x : F.level L),
      f K (F.res g h x) = σ g (f L x)) :
    (F.colimitRepDesc f hf).toLinearMap = F.colimitDesc f fun K L h x ↦ by simp [hf] :=
  (rfl)

@[simp]
theorem colimitRepDesc_toColimit (f : ∀ K : CompactOpenSubgroup G, F.level K →ₗ[A] V)
    (hf : ∀ ⦃K L⦄ (g : G) (h : ∀ k ∈ K, g⁻¹ * k * g ∈ L) (x : F.level L),
      f K (F.res g h x) = σ g (f L x)) (x : F.level K) :
    F.colimitRepDesc f hf (F.toColimit K x) = f K x := by
  rw [← Representation.IntertwiningMap.toLinearMap_apply, colimitRepDesc_toLinearMap,
    colimitDesc_toColimit]

end Desc

variable {F F'} in
/-- The map `F_∞ → F'_∞` induced by a morphism `F → F'` of level systems. -/
def colimitMap (η : F ⟶ F') : F.colimitRep.IntertwiningMap F'.colimitRep :=
  F.colimitRepDesc (fun K ↦ F'.toColimit K ∘ₗ (η.app (op ⟨K⟩)).hom) fun K L g h x ↦ by
    simp [app_res, F'.colimitRep_toColimit g h]

variable {F F'} in
@[simp]
theorem colimitMap_toColimit (η : F ⟶ F') (x : F.level K) :
    colimitMap η (F.toColimit K x) = F'.toColimit K ((η.app (op ⟨K⟩)).hom x) := by
  simp [colimitMap]

variable {F} in
/-- Intertwining maps out of `F_∞` agree if they agree on the image of every level. -/
@[ext]
theorem colimitRep_hom_ext {V : Type*} [AddCommMonoid V] [Module A V] {σ : Representation A G V}
    {f f' : F.colimitRep.IntertwiningMap σ}
    (h : ∀ K x, f (F.toColimit K x) = f' (F.toColimit K x)) : f = f' :=
  Representation.IntertwiningMap.ext <| colimit_hom_ext fun K ↦ LinearMap.ext (h K)

variable (A G) in
/-- The functor sending a level system `F` to the smooth representation `F_∞`. -/
@[expose, simps]
def colimitFunctor : LevelSystem.{w} A G ⥤ SmoothRep.{max v w} A G where
  obj F := SmoothRep.of F.colimitRep
  map η := ObjectProperty.homMk <| Rep.ofHom (colimitMap η)
  map_id F := by
    ext : 2
    exact colimitRep_hom_ext fun K x ↦ by simp
  map_comp η η' := by
    ext : 2
    exact colimitRep_hom_ext fun K x ↦ by simp

/-- The intertwining map underlying the value of `colimitFunctor` at `η` is `colimitMap η`. -/
-- Not a `simp` lemma: the `simps` lemma `colimitFunctor_map` rewrites the left-hand side first.
theorem colimitFunctor_map_hom_hom {F F' : LevelSystem.{w} A G} (η : F ⟶ F') :
    ((colimitFunctor A G).map η).hom.hom = colimitMap η :=
  (rfl)

end Rep

section Invariants

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] (F : LevelSystem.{w} A G) {K : CompactOpenSubgroup G}

/-- The canonical map from `F(K)` to the invariants of `K` on `F_∞`. -/
def toColimitInvariants (K : CompactOpenSubgroup G) :
    F.level K →ₗ[A] Representation.invariants (F.colimitRep.comp K.toSubgroup.subtype) :=
  (F.toColimit K).codRestrict _ fun x k ↦ F.colimitRep_toColimit_of_mem k.property x

@[simp]
theorem coe_toColimitInvariants (x : F.level K) :
    (F.toColimitInvariants K x : F.Colimit) = F.toColimit K x :=
  (rfl)

end Invariants

end LevelSystem

end TauCeti
