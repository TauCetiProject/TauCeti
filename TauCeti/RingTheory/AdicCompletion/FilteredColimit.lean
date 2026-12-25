/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Presentable.IsCardinalFiltered
public import Mathlib.RingTheory.AdicCompletion.Basic
public import TauCeti.SetTheory.Cardinal.AlephOne
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.CardinalFiltered
import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.FilteredColimits
import TauCeti.Algebra.Category.ModuleCat.FilteredColimits
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# Adic completeness of `ℵ₁`-filtered colimits

A colimit of adically complete modules over an `ℵ₁`-filtered category is adically complete: no
completion of the colimit is needed. The ideal is arbitrary; in particular it need not be
finitely generated. The reason is that countably many elements, and countably many equations
between them, are already realised at one stage of the diagram.

## Main results

* `ModuleCat.isAdicComplete_of_isColimit_of_isCardinalFiltered`: the statement for modules.
* `CommRingCat.isAdicComplete_map_of_isColimit_of_isCardinalFiltered`: the statement for a diagram
  of commutative rings with compatible ideals `I j`.
* `CommRingCat.isAdicComplete_span_singleton_of_isColimit_of_isCardinalFiltered`: the statement for
  compatible elements `t j` and the `(t)`-adic topology.
-/

public section

universe w v

open CategoryTheory Limits Cardinal

attribute [local instance] TauCeti.fact_isRegular_aleph_one

namespace ModuleCat

variable {R : Type*} [CommRing R] {I : Ideal R} {J : Type*} [Category* J]
  {F : J ⥤ ModuleCat.{v} R} {c : Cocone F} [PreservesColimit F (forget (ModuleCat.{v} R))]

variable [IsCardinalFiltered J (ℵ₁ : Cardinal.{w})]

/-- Countably many memberships in `I ^ n • ⊤` in the colimit hold at one common later stage. -/
private theorem exists_map_forall_mem_pow_smul_top_of_isColimit (hc : IsColimit c) {j : J}
    (y : ℕ → F.obj j) (hy : ∀ n, c.ι.app j (y n) ∈ (I ^ n • ⊤ : Submodule R c.pt)) :
    ∃ (l : J) (g : j ⟶ l), ∀ n, F.map g (y n) ∈ (I ^ n • ⊤ : Submodule R (F.obj l)) := by
  have := isFiltered_of_isCardinalFiltered J (ℵ₁ : Cardinal.{w})
  choose k a ha using fun n ↦
    TauCeti.ModuleCat.exists_map_mem_smul_top_of_isColimit hc (y n) (hy n)
  obtain ⟨l, b, g, h⟩ := IsCardinalFiltered.wideSpan a
    ((TauCeti.hasCardinalLT_aleph_one_iff ℕ).2 inferInstance)
  refine ⟨l, g, fun n ↦ ?_⟩
  rw [← h n, F.map_comp]
  exact Submodule.smul_top_le_comap_smul_top _ (F.map (b n)).hom (ha n)

/-- A colimit over an `ℵ₁`-filtered category of `I`-adically separated modules is `I`-adically
separated. -/
theorem isHausdorff_of_isColimit_of_isCardinalFiltered (hc : IsColimit c)
    [∀ j, IsHausdorff I (F.obj j)] : IsHausdorff I c.pt := by
  have := isFiltered_of_isCardinalFiltered J (ℵ₁ : Cardinal.{w})
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨j, y, rfl⟩ := Concrete.isColimit_exists_rep F hc x
  obtain ⟨l, g, h⟩ := exists_map_forall_mem_pow_smul_top_of_isColimit.{w} hc (fun _ ↦ y)
    fun n ↦ SModEq.zero.1 (hx n)
  have hy : F.map g y = 0 :=
    IsHausdorff.haus (I := I) inferInstance _ fun n ↦ SModEq.zero.2 (h n)
  refine (ConcreteCategory.congr_hom (c.w g) y).symm.trans ?_
  exact (congrArg (c.ι.app l).hom hy).trans (map_zero _)

/-- A colimit over an `ℵ₁`-filtered category of `I`-adically precomplete modules is `I`-adically
precomplete. -/
theorem isPrecomplete_of_isColimit_of_isCardinalFiltered (hc : IsColimit c)
    [∀ j, IsPrecomplete I (F.obj j)] : IsPrecomplete I c.pt := by
  have := isFiltered_of_isCardinalFiltered J (ℵ₁ : Cardinal.{w})
  refine ⟨fun f hf ↦ ?_⟩
  have hℕ : HasCardinalLT ℕ (ℵ₁ : Cardinal.{w}) :=
    (TauCeti.hasCardinalLT_aleph_one_iff ℕ).2 inferInstance
  obtain ⟨j, y, hy⟩ := Types.FilteredColimit.jointly_surjective_of_isColimit_of_hasCardinalLT
    ℵ₁ (isColimitOfPreserves (forget (ModuleCat.{v} R)) hc) hℕ f
  replace hy (n : ℕ) : c.ι.app j (y n) = f n := hy n
  have hmem (n : ℕ) : c.ι.app j (y (n + 1) - y n) ∈ (I ^ n • ⊤ : Submodule R c.pt) := by
    rw [map_sub, hy, hy]
    exact SModEq.sub_mem.1 (hf n.le_succ).symm
  obtain ⟨l, g, h⟩ :=
    exists_map_forall_mem_pow_smul_top_of_isColimit.{w} hc (fun n ↦ y (n + 1) - y n) hmem
  obtain ⟨z, hz⟩ := IsPrecomplete.exists_forall_sub_mem_of_succ_sub_mem (I := I)
    (u := fun n ↦ F.map g (y n)) fun n ↦ by simpa only [map_sub] using h n
  refine ⟨c.ι.app l z, fun n ↦ ?_⟩
  have key := (SModEq.sub_mem.2 (hz n)).map (c.ι.app l).hom
  rw [← hy n, ← ConcreteCategory.congr_hom (c.w g) (y n)]
  exact key.mono (Submodule.map_le_iff_le_comap.2 (Submodule.smul_top_le_comap_smul_top _ _))

/-- A colimit over an `ℵ₁`-filtered category of `I`-adically complete modules is `I`-adically
complete. -/
theorem isAdicComplete_of_isColimit_of_isCardinalFiltered (hc : IsColimit c)
    [∀ j, IsAdicComplete I (F.obj j)] : IsAdicComplete I c.pt where
  toIsHausdorff := isHausdorff_of_isColimit_of_isCardinalFiltered.{w} hc
  toIsPrecomplete := isPrecomplete_of_isColimit_of_isCardinalFiltered.{w} hc

end ModuleCat

namespace CommRingCat

variable {J : Type w} [SmallCategory J] [IsCardinalFiltered J (ℵ₁ : Cardinal.{w})]
  {B : J ⥤ CommRingCat.{w}} {c : Cocone B}

/-- Let `B` be an `ℵ₁`-filtered diagram of commutative rings with colimit `c`, and let `I j` be
ideals that the transition maps carry to each other. If each `B j` is `I j`-adically complete, then
the colimit is complete for the ideal generated by any `I j`. -/
theorem isAdicComplete_map_of_isColimit_of_isCardinalFiltered (hc : IsColimit c)
    (I : ∀ j, Ideal (B.obj j)) (hI : ∀ ⦃j k⦄ (a : j ⟶ k), (I j).map (B.map a).hom = I k)
    (h : ∀ j, IsAdicComplete (I j) (B.obj j)) (j : J) :
    IsAdicComplete ((I j).map (CommRingCat.Hom.hom (S := c.pt) (c.ι.app j))) c.pt := by
  have := isFiltered_of_isCardinalFiltered J (ℵ₁ : Cardinal.{w})
  have := isFiltered_of_isCardinalFiltered (Under j) (ℵ₁ : Cardinal.{w})
  -- The rings under `B j` form a diagram of `B j`-modules with colimit `c.pt`.
  have hd : IsColimit ((B.obj j).underToModuleCat.mapCocone (c.underPost j)) :=
    isColimitOfReflects (forget (ModuleCat.{w} (B.obj j)))
      (isColimitOfPreserves (forget CommRingCat)
        ((Functor.Final.isColimitWhiskerEquiv (Under.forget j) c).symm hc))
  have (k : Under j) :
      IsAdicComplete (I j) ((Under.post B ⋙ (B.obj j).underToModuleCat).obj k) := by
    let : Algebra (B.obj j) (B.obj k.right) := (B.map k.hom).hom.toAlgebra
    exact (IsAdicComplete.map_algebraMap_iff (I j) (B.obj k.right) (S := B.obj k.right)).1
      ((hI k.hom).symm ▸ h k.right)
  let : Algebra (B.obj j) c.pt := (CommRingCat.Hom.hom (S := c.pt) (c.ι.app j)).toAlgebra
  exact (IsAdicComplete.map_algebraMap_iff (I j) c.pt (S := c.pt)).2
    (ModuleCat.isAdicComplete_of_isColimit_of_isCardinalFiltered.{w} (I := I j) hd)

/-- An `ℵ₁`-filtered colimit of commutative rings `B j`, each complete for the `(t j)`-adic
topology for compatible elements `t j`, is complete for the `(T)`-adic topology of the common
image `T`. No injectivity of the transition maps and no regularity of `t j` is needed. -/
theorem isAdicComplete_span_singleton_of_isColimit_of_isCardinalFiltered (hc : IsColimit c)
    (t : ∀ j, B.obj j) (ht : ∀ ⦃j k⦄ (a : j ⟶ k), B.map a (t j) = t k) (T : c.pt)
    (hT : ∀ j, c.ι.app j (t j) = T) (h : ∀ j, IsAdicComplete (Ideal.span {t j}) (B.obj j)) :
    IsAdicComplete (Ideal.span {T}) c.pt := by
  have := isFiltered_of_isCardinalFiltered J (ℵ₁ : Cardinal.{w})
  obtain ⟨j⟩ := IsFiltered.nonempty (C := J)
  have hI ⦃k l : J⦄ (a : k ⟶ l) : (Ideal.span {t k}).map (B.map a).hom = Ideal.span {t l} := by
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun x ↦ Ideal.span {x}) (ht a)
  have hj : (Ideal.span {t j}).map (CommRingCat.Hom.hom (S := c.pt) (c.ι.app j))
      = Ideal.span {T} := by
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun x ↦ Ideal.span {x}) (hT j)
  exact hj ▸ isAdicComplete_map_of_isColimit_of_isCardinalFiltered hc _ hI h j

end CommRingCat
