/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Category
public import TauCeti.Topology.VectorBundle.Section.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Topology.ContinuousMap.Algebra

import TauCeti.Topology.VectorBundle.Smul

/-!
# Additive structure on variable-rank bundle atlases

Continuous fibrewise-linear maps between `TauCeti.FiniteRankAtlas` objects form abelian
groups under pointwise operations, and composition is bilinear. Thus these
variable-rank bundle atlases form a preadditive category, without a bounded-rank or
finite-cover hypothesis on the base.

The continuity criterion `TauCeti.FiniteRankAtlas.continuous_mk_iff_rankStrata` reduces a map
into a reconstructed total space to maps into its native vector-bundle cores on the
clopen rank strata. Fibrewise arithmetic is continuous by this criterion and the
native bundle trivializations. Evaluation at any base point is an additive
functor to `ModuleCat`.

Continuous scalar functions act on bundle maps by pointwise multiplication, and composition is
bilinear over them, so the category is linear over the ring `C(X, 𝕜)`.
-/

public section

open Bundle CategoryTheory Topology

namespace TauCeti.FiniteRankAtlas

universe u v

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜]
  {X : Type u} [TopologicalSpace X]
  (A : FiniteRankAtlas 𝕜 X)
  {Y : Type*} [TopologicalSpace Y] {b : Y → X}

/-- Sums of continuous maps lying over the same base map are continuous, even when
the rank of the target bundle is unbounded. -/
theorem continuous_add {s t : ∀ y, A.Fiber (b y)}
    (hs : Continuous (fun y => (⟨b y, s y⟩ : TotalSpace Unit A.Fiber)))
    (ht : Continuous (fun y => (⟨b y, t y⟩ : TotalSpace Unit A.Fiber))) :
    Continuous (fun y => (⟨b y, s y + t y⟩ : TotalSpace Unit A.Fiber)) := by
  have hb : Continuous b := A.continuous_proj.comp hs
  rw [A.continuous_mk_iff_rankStrata hb] at hs ht ⊢
  intro n
  exact (hs n).add_totalSpace 𝕜 (ht n)

/-- Continuous scalar multiples of maps into a variable-rank total space are continuous. -/
theorem continuous_smul {s : ∀ y, A.Fiber (b y)} {c : Y → 𝕜}
    (hc : Continuous c)
    (hs : Continuous (fun y => (⟨b y, s y⟩ : TotalSpace Unit A.Fiber))) :
    Continuous (fun y => (⟨b y, c y • s y⟩ : TotalSpace Unit A.Fiber)) := by
  have hb : Continuous b := A.continuous_proj.comp hs
  rw [A.continuous_mk_iff_rankStrata hb] at hs ⊢
  intro n
  exact (hc.comp continuous_subtypeVal).smul_totalSpace (hs n)

variable {A} {D : FiniteRankAtlas 𝕜 X}

namespace Hom

instance : Zero (A ⟶ D) where
  zero := ⟨fun _ => 0, D.continuous_zeroSection.comp A.continuous_proj⟩

instance : Add (A ⟶ D) where
  add f g := ⟨fun x => f.fiberMap x + g.fiberMap x,
    D.continuous_add f.continuous_totalSpaceMap g.continuous_totalSpaceMap⟩

instance : Neg (A ⟶ D) where
  neg f := ⟨fun x => -f.fiberMap x, by
    simpa only [neg_one_smul, LinearMap.neg_apply] using
      D.continuous_smul (continuous_const (y := (-1 : 𝕜)))
        f.continuous_totalSpaceMap⟩

instance : Sub (A ⟶ D) where
  sub f g := f + -g

instance : SMul ℕ (A ⟶ D) where
  smul n f := ⟨fun x => n • f.fiberMap x, by
    simpa only [Nat.cast_smul_eq_nsmul, LinearMap.smul_apply] using
      D.continuous_smul (continuous_const (y := (n : 𝕜)))
        f.continuous_totalSpaceMap⟩

instance : SMul ℤ (A ⟶ D) where
  smul n f := ⟨fun x => n • f.fiberMap x, by
    simpa only [Int.cast_smul_eq_zsmul, LinearMap.smul_apply] using
      D.continuous_smul (continuous_const (y := (n : 𝕜)))
        f.continuous_totalSpaceMap⟩

/-- Bundle morphisms form an abelian group under fibrewise operations. -/
instance : AddCommGroup (A ⟶ D) :=
  Function.Injective.addCommGroup (fun f => f.fiberMap) (fun _ _ h => Hom.ext h)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => by
      funext x; exact (sub_eq_add_neg _ _).symm)
    (fun _ _ => rfl) (fun _ _ => rfl)

end Hom

/-- The category of variable-rank bundle atlases is preadditive: composition is
bilinear on the abelian groups of continuous fibrewise-linear maps. -/
instance : Preadditive (FiniteRankAtlas 𝕜 X) where
  add_comp _ _ _ f g h := hom_ext fun x => LinearMap.ext fun _ =>
    (h.fiberMap x).map_add _ _
  comp_add _ _ _ f g h := hom_ext fun x => LinearMap.ext fun _ => rfl

@[simp] theorem fiberMap_zero (x : X) :
    (0 : A ⟶ D).fiberMap x = 0 := (rfl)

@[simp] theorem fiberMap_add (f g : A ⟶ D) (x : X) :
    (f + g).fiberMap x = f.fiberMap x + g.fiberMap x := (rfl)

@[simp] theorem fiberMap_neg (f : A ⟶ D) (x : X) :
    (-f).fiberMap x = -f.fiberMap x := (rfl)

@[simp] theorem fiberMap_sub (f g : A ⟶ D) (x : X) :
    (f - g).fiberMap x = f.fiberMap x - g.fiberMap x := by
  simp only [sub_eq_add_neg, fiberMap_add, fiberMap_neg]

@[simp] theorem fiberMap_nsmul (n : ℕ) (f : A ⟶ D) (x : X) :
    (n • f).fiberMap x = n • f.fiberMap x := (rfl)

@[simp] theorem fiberMap_zsmul (n : ℤ) (f : A ⟶ D) (x : X) :
    (n • f).fiberMap x = n • f.fiberMap x := (rfl)

@[simp] theorem fiberMap_sum {J : Type*} (s : Finset J) (f : J → (A ⟶ D)) (x : X) :
    (∑ j ∈ s, f j).fiberMap x = ∑ j ∈ s, (f j).fiberMap x :=
  map_sum (AddMonoidHom.mk' (fun g : A ⟶ D ↦ g.fiberMap x) fun f g ↦ fiberMap_add f g x) f s

@[simp] theorem fiberCLM_zero (x : X) :
    Hom.fiberCLM (0 : A ⟶ D) x = 0 := by
  ext; simp

@[simp] theorem fiberCLM_add (f g : A ⟶ D) (x : X) :
    Hom.fiberCLM (f + g) x = f.fiberCLM x + g.fiberCLM x := by
  ext; simp

@[simp] theorem fiberCLM_neg (f : A ⟶ D) (x : X) :
    Hom.fiberCLM (-f) x = -f.fiberCLM x := by
  ext; simp

@[simp] theorem fiberCLM_sub (f g : A ⟶ D) (x : X) :
    Hom.fiberCLM (f - g) x = f.fiberCLM x - g.fiberCLM x := by
  ext; simp

@[simp] theorem fiberCLM_nsmul (n : ℕ) (f : A ⟶ D) (x : X) :
    Hom.fiberCLM (n • f) x = n • f.fiberCLM x := by
  ext; simp

@[simp] theorem fiberCLM_zsmul (n : ℤ) (f : A ⟶ D) (x : X) :
    Hom.fiberCLM (n • f) x = n • f.fiberCLM x := by
  ext; simp

@[simp] theorem fiberCLM_sum {J : Type*} (s : Finset J) (f : J → (A ⟶ D)) (x : X) :
    Hom.fiberCLM (∑ j ∈ s, f j) x = ∑ j ∈ s, (f j).fiberCLM x :=
  map_sum (AddMonoidHom.mk' (fun g : A ⟶ D ↦ g.fiberCLM x) fun f g ↦ fiberCLM_add f g x) f s

/-- The continuous scalar functions on the base act on bundle morphisms by pointwise
multiplication. -/
instance : Module C(X, 𝕜) (A ⟶ D) where
  smul c f := ⟨fun x ↦ c x • f.fiberMap x,
    D.continuous_smul (c.continuous.comp A.continuous_proj) f.continuous_totalSpaceMap⟩
  one_smul _ := hom_ext fun _ ↦ one_smul 𝕜 _
  mul_smul _ _ _ := hom_ext fun _ ↦ mul_smul _ _ _
  smul_zero _ := hom_ext fun _ ↦ smul_zero _
  smul_add _ _ _ := hom_ext fun _ ↦ smul_add _ _ _
  add_smul _ _ _ := hom_ext fun _ ↦ add_smul _ _ _
  zero_smul _ := hom_ext fun _ ↦ zero_smul 𝕜 _

@[simp] theorem fiberMap_smul (c : C(X, 𝕜)) (f : A ⟶ D) (x : X) :
    (c • f).fiberMap x = c x • f.fiberMap x := (rfl)

@[simp] theorem fiberCLM_smul (c : C(X, 𝕜)) (f : A ⟶ D) (x : X) :
    Hom.fiberCLM (c • f) x = c x • f.fiberCLM x := by
  ext; simp

/-- Composition of bundle morphisms is bilinear over the continuous scalar functions on the
base. -/
instance : Linear C(X, 𝕜) (FiniteRankAtlas 𝕜 X) where
  smul_comp _ _ _ c f g := hom_ext fun x ↦ LinearMap.comp_smul (g.fiberMap x) (c x) (f.fiberMap x)
  comp_smul _ _ _ f c g := hom_ext fun x ↦ LinearMap.smul_comp (c x) (g.fiberMap x) (f.fiberMap x)

/-- Evaluation on a fibre preserves the addition of bundle morphisms. -/
instance (x : X) : (fiberFunctor (𝕜 := 𝕜) x).Additive where
  map_add := by intros; rfl

end TauCeti.FiniteRankAtlas
