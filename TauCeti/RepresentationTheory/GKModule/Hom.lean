/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.Basic

/-!
# Morphisms of `(𝔤, K)`-modules

A **morphism** of `(𝔤, K)`-modules `M → N` is a `𝔤`-module morphism commuting with the actions of
`K`. As for `TauCeti.GKModule`, only the monoid structure of `K` is used.

## Main definitions

* `TauCeti.GKModule.Hom M N`: the morphisms of `(𝔤, K)`-modules, with `id`, `comp` and
  `inverse` for bijections.
* `TauCeti.GKModule.Hom.toIntertwiningMap φ`: the underlying intertwining map of the actions of
  `K`.
* `TauCeti.GKModule.Hom.eigenspace f c`: the eigenspace of an endomorphism for the eigenvalue
  `c`, as a `(𝔤, K)`-submodule.
* `TauCeti.GKModule.Hom.ker φ`, `TauCeti.GKModule.Hom.range φ`: the kernel and the range of a
  morphism, as `(𝔤, K)`-submodules.
* The morphisms `M → N` form a vector space over `k`.
* `TauCeti.GKSubmodule.comap`, `TauCeti.GKSubmodule.incl` and `TauCeti.GKModule.Hom.codRestrict`
  for taking inverse images and restricting morphisms to submodules.
* `TauCeti.GKModule.Hom.rangeRestrict`: the codomain restricted to the range.
* `TauCeti.GKSubmodule.mkQ` and `TauCeti.GKModule.Hom.liftOfSurjective`: the projection onto a
  quotient, and factorization through a surjective morphism.

## Main statements

* `TauCeti.GKModule.Hom.id_comp`, `TauCeti.GKModule.Hom.comp_id`,
  `TauCeti.GKModule.Hom.comp_assoc`: the category laws.

## References

* J. Bernstein and B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, Israel J.
  Math. 199 (2014), 45–111, §4.1.
-/

public section

namespace TauCeti

open Representation

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]
  {Ad : Representation k K 𝔤} [IsLieAction Ad]
  {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]
  {W : Type*} [AddCommGroup W] [Module k W] [LieRingModule 𝔤 W] [LieModule k 𝔤 W]
  {U : Type*} [AddCommGroup U] [Module k U] [LieRingModule 𝔤 U] [LieModule k 𝔤 U]
  {X : Type*} [AddCommGroup X] [Module k X] [LieRingModule 𝔤 X] [LieModule k 𝔤 X]

namespace GKModule

/-- A **morphism of `(𝔤, K)`-modules**: a `𝔤`-module morphism commuting with the actions of
`K`. -/
structure Hom (M : GKModule Ad V) (N : GKModule Ad W) extends V →ₗ⁅k,𝔤⁆ W where
  /-- The morphism commutes with the actions of `K`. -/
  map_ρ (g : K) (v : V) : toLieModuleHom (M.ρ g v) = N.ρ g (toLieModuleHom v)

namespace Hom

variable {M : GKModule Ad V} {N : GKModule Ad W} {P : GKModule Ad U} {Q : GKModule Ad X}

/-- A morphism of `(𝔤, K)`-modules is a function through its underlying `𝔤`-module morphism. -/
instance instFunLike : FunLike (Hom M N) V W where
  coe φ := φ.toLieModuleHom
  coe_injective φ ψ h := by
    obtain ⟨φ, _⟩ := φ
    obtain ⟨ψ, _⟩ := ψ
    congr
    exact LieModuleHom.coe_injective h

/-- A morphism of `(𝔤, K)`-modules is linear. -/
instance instLinearMapClass : LinearMapClass (Hom M N) k V W where
  map_add φ := map_add φ.toLieModuleHom
  map_smulₛₗ φ := map_smul φ.toLieModuleHom

@[simp]
theorem coe_toLieModuleHom (φ : Hom M N) : ⇑φ.toLieModuleHom = φ :=
  (rfl)

@[simp]
theorem coe_mk (f : V →ₗ⁅k,𝔤⁆ W) (h : ∀ (g : K) (v : V), f (M.ρ g v) = N.ρ g (f v)) :
    ⇑(⟨f, h⟩ : Hom M N) = f :=
  (rfl)

theorem toLieModuleHom_injective :
    Function.Injective (toLieModuleHom : Hom M N → V →ₗ⁅k,𝔤⁆ W) := fun _ _ h ↦
  DFunLike.ext _ _ (LieModuleHom.congr_fun h)

@[ext]
theorem ext {φ ψ : Hom M N} (h : ∀ v, φ v = ψ v) : φ = ψ :=
  DFunLike.ext _ _ h

@[simp]
theorem map_lie (φ : Hom M N) (x : 𝔤) (v : V) : φ ⁅x, v⁆ = ⁅x, φ v⁆ :=
  φ.toLieModuleHom.map_lie x v

@[simp]
theorem map_ρ_apply (φ : Hom M N) (g : K) (v : V) : φ (M.ρ g v) = N.ρ g (φ v) :=
  φ.map_ρ g v

/-- The underlying intertwining map `M.ρ → N.ρ` of the actions of `K`. -/
def toIntertwiningMap (φ : Hom M N) : IntertwiningMap M.ρ N.ρ :=
  φ.toLieModuleHom.toLinearMap.intertwiningMap_of_isIntertwiningMap M.ρ N.ρ φ.map_ρ

@[simp]
theorem coe_toIntertwiningMap (φ : Hom M N) : ⇑φ.toIntertwiningMap = φ :=
  (rfl)

/-- The **eigenspace** of an endomorphism `f` of a `(𝔤, K)`-module for the eigenvalue `c`: the
kernel of `f - c`, a `(𝔤, K)`-submodule because `f` commutes with `𝔤` and `K`. -/
def eigenspace (f : Hom M M) (c : k) : GKSubmodule M where
  toLieSubmodule := (f.toLieModuleHom - c • LieModuleHom.id).ker
  apply_mem g v hv := by
    simp_all [LieModuleHom.mem_ker, sub_eq_zero]

@[simp]
theorem mem_eigenspace {f : Hom M M} {c : k} {v : V} : v ∈ f.eigenspace c ↔ f v = c • v := by
  simp [← GKSubmodule.mem_toLieSubmodule, eigenspace, LieModuleHom.mem_ker, sub_eq_zero]

/-- The **kernel** of a morphism of `(𝔤, K)`-modules, a `(𝔤, K)`-submodule. -/
def ker (φ : Hom M N) : GKSubmodule M where
  toLieSubmodule := φ.toLieModuleHom.ker
  apply_mem g v hv := by
    simp_all [LieModuleHom.mem_ker]

@[simp]
theorem mem_ker {φ : Hom M N} {v : V} : v ∈ φ.ker ↔ φ v = 0 :=
  LieModuleHom.mem_ker

/-- A morphism of `(𝔤, K)`-modules is injective exactly when its kernel is `⊥`. -/
theorem ker_eq_bot_iff {φ : Hom M N} : φ.ker = ⊥ ↔ Function.Injective φ := by
  rw [← GKSubmodule.toLieSubmodule_inj, GKSubmodule.toLieSubmodule_bot]
  exact LieModuleHom.ker_eq_bot (f := φ.toLieModuleHom)

/-- The **range** of a morphism of `(𝔤, K)`-modules, a `(𝔤, K)`-submodule. -/
def range (φ : Hom M N) : GKSubmodule N where
  toLieSubmodule := φ.toLieModuleHom.range
  apply_mem g w hw := by
    obtain ⟨v, rfl⟩ := (LieModuleHom.mem_range _ _).1 hw
    exact (LieModuleHom.mem_range _ _).2 ⟨M.ρ g v, φ.map_ρ g v⟩

@[simp]
theorem mem_range {φ : Hom M N} {w : W} : w ∈ φ.range ↔ ∃ v, φ v = w :=
  LieModuleHom.mem_range _ _

/-- A morphism of `(𝔤, K)`-modules is surjective exactly when its range is `⊤`. -/
theorem range_eq_top_iff {φ : Hom M N} : φ.range = ⊤ ↔ Function.Surjective φ := by
  rw [← GKSubmodule.toLieSubmodule_inj, GKSubmodule.toLieSubmodule_top]
  exact LieModuleHom.range_eq_top (f := φ.toLieModuleHom)

variable (M) in
/-- The identity morphism. -/
def id : Hom M M where
  toLieModuleHom := LieModuleHom.id
  map_ρ _ _ := rfl

@[simp]
theorem coe_id : ⇑(id M) = _root_.id :=
  (rfl)

theorem id_apply (v : V) : id M v = v :=
  (rfl)

/-- The composite of two morphisms. -/
def comp (ψ : Hom N P) (φ : Hom M N) : Hom M P where
  toLieModuleHom := ψ.toLieModuleHom.comp φ.toLieModuleHom
  map_ρ g v := (congrArg ψ (φ.map_ρ g v)).trans (ψ.map_ρ g (φ v))

@[simp]
theorem coe_comp (ψ : Hom N P) (φ : Hom M N) : ⇑(ψ.comp φ) = ψ ∘ φ :=
  (rfl)

@[simp]
theorem comp_apply (ψ : Hom N P) (φ : Hom M N) (v : V) : ψ.comp φ v = ψ (φ v) :=
  (rfl)

@[simp]
theorem id_comp (φ : Hom M N) : (id N).comp φ = φ :=
  ext fun _ ↦ rfl

@[simp]
theorem comp_id (φ : Hom M N) : φ.comp (id M) = φ :=
  ext fun _ ↦ rfl

theorem comp_assoc (χ : Hom P Q) (ψ : Hom N P) (φ : Hom M N) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) :=
  ext fun _ ↦ rfl

instance instZero : Zero (Hom M N) where
  zero := { toLieModuleHom := 0, map_ρ := fun _ _ ↦ by simp }

instance : IsZeroApply (Hom M N) where
  zero_apply _ := rfl

instance instAdd : Add (Hom M N) where
  add φ ψ :=
    { toLieModuleHom := φ.toLieModuleHom + ψ.toLieModuleHom, map_ρ := fun _ _ ↦ by simp }

instance : IsAddApply (Hom M N) where
  add_apply _ _ _ := rfl

instance instSub : Sub (Hom M N) where
  sub φ ψ :=
    { toLieModuleHom := φ.toLieModuleHom - ψ.toLieModuleHom, map_ρ := fun _ _ ↦ by simp }

instance : IsSubApply (Hom M N) where
  sub_apply _ _ _ := rfl

instance instNeg : Neg (Hom M N) where
  neg φ := { toLieModuleHom := -φ.toLieModuleHom, map_ρ := fun _ _ ↦ by simp }

instance : IsNegApply (Hom M N) where
  neg_apply _ _ := rfl

instance instNSMul : SMul ℕ (Hom M N) where
  smul n φ := { toLieModuleHom := n • φ.toLieModuleHom, map_ρ := fun _ _ ↦ by simp }

instance : IsSMulApply ℕ (Hom M N) where
  smul_apply _ _ _ := rfl

instance instZSMul : SMul ℤ (Hom M N) where
  smul n φ := { toLieModuleHom := n • φ.toLieModuleHom, map_ρ := fun _ _ ↦ by simp }

instance : IsSMulApply ℤ (Hom M N) where
  smul_apply _ _ _ := rfl

instance instSMul : SMul k (Hom M N) where
  smul c φ := { toLieModuleHom := c • φ.toLieModuleHom, map_ρ := fun _ _ ↦ by simp }

instance : IsSMulApply k (Hom M N) where
  smul_apply _ _ _ := rfl

/-- The morphisms between two `(𝔤, K)`-modules form an additive group under pointwise
addition. -/
instance instAddCommGroup : AddCommGroup (Hom M N) := fast_instance% FunLike.addCommGroup

/-- The morphisms between two `(𝔤, K)`-modules form a vector space. -/
instance instModule : Module k (Hom M N) := fast_instance% FunLike.module

@[simp]
theorem comp_zero (ψ : Hom N P) : ψ.comp (0 : Hom M N) = 0 :=
  ext fun _ ↦ by simp

@[simp]
theorem zero_comp (φ : Hom M N) : (0 : Hom N P).comp φ = 0 :=
  ext fun _ ↦ by simp

theorem comp_add (ψ : Hom N P) (φ φ' : Hom M N) : ψ.comp (φ + φ') = ψ.comp φ + ψ.comp φ' :=
  ext fun _ ↦ by simp

theorem add_comp (ψ ψ' : Hom N P) (φ : Hom M N) : (ψ + ψ').comp φ = ψ.comp φ + ψ'.comp φ :=
  ext fun _ ↦ by simp

theorem comp_sub (ψ : Hom N P) (φ φ' : Hom M N) : ψ.comp (φ - φ') = ψ.comp φ - ψ.comp φ' :=
  ext fun _ ↦ by simp

theorem sub_comp (ψ ψ' : Hom N P) (φ : Hom M N) : (ψ - ψ').comp φ = ψ.comp φ - ψ'.comp φ :=
  ext fun _ ↦ by simp

@[simp]
theorem comp_neg (ψ : Hom N P) (φ : Hom M N) : ψ.comp (-φ) = -ψ.comp φ :=
  ext fun _ ↦ by simp

@[simp]
theorem neg_comp (ψ : Hom N P) (φ : Hom M N) : (-ψ).comp φ = -ψ.comp φ :=
  ext fun _ ↦ by simp

theorem comp_smul (ψ : Hom N P) (c : k) (φ : Hom M N) : ψ.comp (c • φ) = c • ψ.comp φ :=
  ext fun _ ↦ by simp

theorem smul_comp (c : k) (ψ : Hom N P) (φ : Hom M N) : (c • ψ).comp φ = c • ψ.comp φ :=
  ext fun _ ↦ by simp

/-- The eigenspace of `f` for `c` is the kernel of the endomorphism `f - c`. -/
@[simp]
theorem ker_sub_smul_id (f : Hom M M) (c : k) : (f - c • id M).ker = f.eigenspace c :=
  GKSubmodule.ext fun v ↦ by simp [sub_eq_zero]

/-- The inverse morphism of a bijective morphism of `(𝔤, K)`-modules. -/
noncomputable def inverse (φ : Hom M N) (h : Function.Bijective φ) : Hom N M :=
  let e := Equiv.ofBijective φ h
  { toLieModuleHom := φ.toLieModuleHom.inverse e.symm e.symm_apply_apply e.apply_symm_apply
    map_ρ := fun a ↦
      Function.Semiconj.inverse_left (φ.map_ρ_apply a) e.symm_apply_apply e.apply_symm_apply }

@[simp]
theorem inverse_apply_apply (φ : Hom M N) (h : Function.Bijective φ) (v : V) :
    φ.inverse h (φ v) = v :=
  (Equiv.ofBijective φ h).symm_apply_apply v

@[simp]
theorem apply_inverse_apply (φ : Hom M N) (h : Function.Bijective φ) (w : W) :
    φ (φ.inverse h w) = w :=
  (Equiv.ofBijective φ h).apply_symm_apply w

theorem inverse_bijective (φ : Hom M N) (h : Function.Bijective φ) :
    Function.Bijective (φ.inverse h) :=
  (Equiv.ofBijective φ h).symm.bijective

/-- An inclusion of kernels as `(𝔤, K)`-submodules is one of kernels of linear maps. -/
private theorem ker_toLinearMap_le {q : Hom M P} {f : Hom M N} (h : q.ker ≤ f.ker) :
    LinearMap.ker q.toLieModuleHom.toLinearMap ≤ LinearMap.ker f.toLieModuleHom.toLinearMap := by
  intro v hv
  rw [LinearMap.mem_ker, LieModuleHom.coe_toLinearMap, coe_toLieModuleHom, ← mem_ker] at hv ⊢
  exact h hv

/-- The linear map underlying `liftOfSurjective q hq f h` sends `q v` to `f v`. -/
private theorem toLinearMap_liftOfSurjective_apply {q : Hom M P}
    (hq : Function.Surjective q.toLieModuleHom.toLinearMap) {f : Hom M N}
    (h : LinearMap.ker q.toLieModuleHom.toLinearMap ≤ LinearMap.ker f.toLieModuleHom.toLinearMap)
    (v : V) :
    q.toLieModuleHom.toLinearMap.liftOfSurjective hq ⟨f.toLieModuleHom.toLinearMap, h⟩ (q v) =
      f v := by
  simpa only [LieModuleHom.coe_toLinearMap, coe_toLieModuleHom] using
    LinearMap.equivOfSurjective_apply hq h (m := v)

/-- A morphism `f` that vanishes on the kernel of a surjective morphism `q` factors through
`q`. -/
noncomputable def liftOfSurjective (q : Hom M P) (hq : Function.Surjective q) (f : Hom M N)
    (h : q.ker ≤ f.ker) : Hom P N where
  toLinearMap := q.toLieModuleHom.toLinearMap.liftOfSurjective
    (by rwa [LieModuleHom.coe_toLinearMap, coe_toLieModuleHom])
    ⟨f.toLieModuleHom.toLinearMap, ker_toLinearMap_le h⟩
  map_lie' {x w} := by
    obtain ⟨v, rfl⟩ := hq w
    simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, ← map_lie,
      toLinearMap_liftOfSurjective_apply]
  map_ρ a w := by
    obtain ⟨v, rfl⟩ := hq w
    simp only [LieModuleHom.coe_mk, ← map_ρ_apply, toLinearMap_liftOfSurjective_apply]

@[simp]
theorem liftOfSurjective_apply (q : Hom M P) (hq : Function.Surjective q) (f : Hom M N)
    (h : q.ker ≤ f.ker) (v : V) : q.liftOfSurjective hq f h (q v) = f v := by
  rw [liftOfSurjective, coe_mk, LieModuleHom.coe_mk, toLinearMap_liftOfSurjective_apply]

@[simp]
theorem liftOfSurjective_comp (q : Hom M P) (hq : Function.Surjective q) (f : Hom M N)
    (h : q.ker ≤ f.ker) : (q.liftOfSurjective hq f h).comp q = f :=
  ext fun v ↦ by rw [comp_apply, liftOfSurjective_apply]

/-- The factorization of `f` through a surjective morphism `q` is unique. -/
theorem eq_liftOfSurjective (q : Hom M P) (hq : Function.Surjective q) (f : Hom M N)
    (h : q.ker ≤ f.ker) {φ : Hom P N} (hφ : φ.comp q = f) : φ = q.liftOfSurjective hq f h :=
  ext <| hq.forall.2 fun v ↦ by rw [liftOfSurjective_apply, ← hφ, comp_apply]

/-- A morphism whose image lies in a submodule, with codomain restricted to that submodule. -/
def codRestrict (φ : Hom M N) (S : GKSubmodule N) (h : ∀ v, φ v ∈ S) :
    Hom M (N.submodule S) where
  toLieModuleHom := φ.toLieModuleHom.codRestrict S.toLieSubmodule h
  map_ρ a v := by
    apply Subtype.ext
    rw [submodule_ρ_apply_coe]
    exact φ.map_ρ_apply a v

@[simp]
theorem codRestrict_apply_coe (φ : Hom M N) (S : GKSubmodule N) (h : ∀ v, φ v ∈ S) (v : V) :
    (φ.codRestrict S h v : W) = φ v :=
  (rfl)

/-- A morphism with codomain restricted to its range. -/
def rangeRestrict (φ : Hom M N) : Hom M (N.submodule φ.range) :=
  φ.codRestrict φ.range fun v ↦ mem_range.2 ⟨v, rfl⟩

@[simp]
theorem rangeRestrict_apply_coe (φ : Hom M N) (v : V) : (φ.rangeRestrict v : W) = φ v :=
  φ.codRestrict_apply_coe _ _ v

theorem rangeRestrict_surjective (φ : Hom M N) : Function.Surjective φ.rangeRestrict := by
  rintro ⟨w, hw⟩
  obtain ⟨v, rfl⟩ := mem_range.1 hw
  exact ⟨v, Subtype.ext (φ.rangeRestrict_apply_coe v)⟩

@[simp]
theorem ker_rangeRestrict (φ : Hom M N) : φ.rangeRestrict.ker = φ.ker :=
  GKSubmodule.ext fun v ↦ by
    rw [mem_ker, mem_ker, ← φ.rangeRestrict_apply_coe, ZeroMemClass.coe_eq_zero]

/-- An injective morphism is bijective onto its range. -/
theorem rangeRestrict_bijective {φ : Hom M N} (h : Function.Injective φ) :
    Function.Bijective φ.rangeRestrict :=
  ⟨ker_eq_bot_iff.1 (φ.ker_rangeRestrict.trans (ker_eq_bot_iff.2 h)), φ.rangeRestrict_surjective⟩

end Hom

end GKModule

namespace GKSubmodule

variable {M : GKModule Ad V} {N : GKModule Ad W}

/-- Inverse image of a `(𝔤, K)`-submodule along a morphism. -/
def comap (S : GKSubmodule N) (φ : M.Hom N) : GKSubmodule M where
  toLieSubmodule := S.toLieSubmodule.comap φ.toLieModuleHom
  apply_mem a v hv := by
    apply LieSubmodule.mem_comap.mpr
    rw [GKModule.Hom.coe_toLieModuleHom, φ.map_ρ_apply]
    exact S.apply_mem a (LieSubmodule.mem_comap.mp hv)

@[simp]
theorem mem_comap {S : GKSubmodule N} {φ : M.Hom N} {v : V} :
    v ∈ S.comap φ ↔ φ v ∈ S :=
  LieSubmodule.mem_comap

@[simp]
theorem toLieSubmodule_comap (S : GKSubmodule N) (φ : M.Hom N) :
    (S.comap φ).toLieSubmodule = S.toLieSubmodule.comap φ.toLieModuleHom :=
  (rfl)

/-- The inverse image of everything is everything. -/
@[simp]
theorem comap_top (φ : M.Hom N) : (⊤ : GKSubmodule N).comap φ = ⊤ :=
  GKSubmodule.ext fun v ↦ by simp

/-- Taking inverse images of submodules along a surjective morphism is injective. -/
theorem comap_injective_of_surjective {φ : M.Hom N} (hφ : Function.Surjective φ) :
    Function.Injective fun S : GKSubmodule N ↦ S.comap φ := fun S T h ↦ GKSubmodule.ext fun w ↦ by
  obtain ⟨v, rfl⟩ := hφ w
  rw [← mem_comap, ← mem_comap]
  exact SetLike.ext_iff.1 h v

/-- A submodule of the target of a surjective morphism is everything exactly when its inverse image
is. -/
theorem comap_eq_top_iff {φ : M.Hom N} (hφ : Function.Surjective φ) {S : GKSubmodule N} :
    S.comap φ = ⊤ ↔ S = ⊤ := by
  rw [← (comap_injective_of_surjective hφ).eq_iff, comap_top]

/-- A submodule of the target of a surjective morphism is zero if its inverse image is. -/
theorem eq_bot_of_comap_eq_bot {φ : M.Hom N} (hφ : Function.Surjective φ) {S : GKSubmodule N}
    (h : S.comap φ = ⊥) : S = ⊥ := by
  refine eq_bot_iff.2 fun w hw ↦ ?_
  obtain ⟨v, rfl⟩ := hφ w
  rw [← mem_comap, h, mem_bot] at hw
  rw [hw, map_zero, mem_bot]

/-- The inclusion of a `(𝔤, K)`-submodule into the ambient module. -/
def incl (S : GKSubmodule M) : (M.submodule S).Hom M where
  toLieModuleHom := S.toLieSubmodule.incl
  map_ρ a v := M.submodule_ρ_apply_coe S a v

@[simp]
theorem coe_incl (S : GKSubmodule M) : ⇑S.incl = Subtype.val :=
  (rfl)

theorem incl_injective (S : GKSubmodule M) : Function.Injective S.incl :=
  S.toLieSubmodule.injective_incl

@[simp]
theorem range_incl (S : GKSubmodule M) : S.incl.range = S :=
  toLieSubmodule_injective S.toLieSubmodule.range_incl

@[simp]
theorem incl_comp_codRestrict (S : GKSubmodule N) (φ : M.Hom N) (h : ∀ v, φ v ∈ S) :
    S.incl.comp (φ.codRestrict S h) = φ :=
  GKModule.Hom.ext fun _ ↦ rfl

@[simp]
theorem _root_.TauCeti.GKModule.Hom.incl_comp_rangeRestrict (φ : M.Hom N) :
    φ.range.incl.comp φ.rangeRestrict = φ :=
  incl_comp_codRestrict _ φ _

/-- The projection of a `(𝔤, K)`-module onto the quotient by a `(𝔤, K)`-submodule. -/
def mkQ (S : GKSubmodule M) : M.Hom (M.quotient S) where
  toLieModuleHom := LieSubmodule.Quotient.mk' S.toLieSubmodule
  map_ρ a v := (M.quotient_ρ_apply_mk S a v).symm

@[simp]
theorem mkQ_apply (S : GKSubmodule M) (v : V) : S.mkQ v = LieSubmodule.Quotient.mk v :=
  (rfl)

theorem mkQ_surjective (S : GKSubmodule M) : Function.Surjective S.mkQ :=
  LieSubmodule.Quotient.surjective_mk' S.toLieSubmodule

@[simp]
theorem ker_mkQ (S : GKSubmodule M) : S.mkQ.ker = S :=
  toLieSubmodule_injective (LieSubmodule.Quotient.mk'_ker S.toLieSubmodule)

end GKSubmodule

end TauCeti
