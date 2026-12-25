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
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-!
# Adic completeness of `ℵ₁`-filtered colimits

A colimit of adically complete modules over an `ℵ₁`-filtered category is adically complete: no
completion of the colimit is needed. The ideal is arbitrary; in particular it need not be
finitely generated. The reason is that countably many elements, and countably many equations
between them, are already realised at one stage of the diagram.

## Main results

* `ModuleCat.exists_map_mem_pow_smul_top_of_isColimit`: membership in `I ^ n • ⊤` in a
  filtered colimit is already visible at a stage.
* `ModuleCat.isAdicComplete_of_isColimit_of_isCardinalFiltered`: the statement for modules.
* `CommRingCat.isAdicComplete_map_of_isColimit_of_isCardinalFiltered`: the statement for a diagram
  of commutative rings under a fixed ring `R`.
* `CommRingCat.isAdicComplete_span_singleton_of_isColimit_of_isCardinalFiltered`: the statement for
  compatible elements `t j` and the `(t)`-adic topology.
-/

public section

universe w

open CategoryTheory Limits Cardinal
open scoped Polynomial

attribute [local instance] TauCeti.fact_isRegular_aleph_one

namespace ModuleCat

variable {R : Type w} [CommRing R] {I : Ideal R} {J : Type w} [SmallCategory J]
  {F : J ⥤ ModuleCat.{w} R} {c : Cocone F}

/-- In a filtered colimit of modules, if the image in the colimit of an element `x` of a stage lies
in `I ^ n • ⊤`, then this holds for the image of `x` at some later stage. -/
theorem exists_map_mem_pow_smul_top_of_isColimit [IsFiltered J] (hc : IsColimit c)
    {n : ℕ} {j : J} (x : F.obj j)
    (hx : c.ι.app j x ∈ (I ^ n • ⊤ : Submodule R c.pt)) :
    ∃ (k : J) (a : j ⟶ k), F.map a x ∈ (I ^ n • ⊤ : Submodule R (F.obj k)) := by
  let S (k : J) : Submodule R c.pt := (I ^ n • ⊤ : Submodule R (F.obj k)).map (c.ι.app k).hom
  have hS : Directed (· ≤ ·) S := fun k l ↦ by
    have key {i m : J} (f : i ⟶ m) : S i ≤ S m := by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨F.map f y, Submodule.smul_top_le_comap_smul_top _ (F.map f).hom hy, ?_⟩
      exact ConcreteCategory.congr_hom (c.w f) y
    exact ⟨IsFiltered.max k l, key (IsFiltered.leftToMax k l), key (IsFiltered.rightToMax k l)⟩
  have htop : (⊤ : Submodule R c.pt) = ⨆ k, LinearMap.range (c.ι.app k).hom := by
    refine (eq_top_iff.2 fun y _ ↦ ?_).symm
    obtain ⟨k, z, rfl⟩ := Concrete.isColimit_exists_rep F hc y
    exact Submodule.mem_iSup_of_mem k ⟨z, rfl⟩
  have hle : (I ^ n • ⊤ : Submodule R c.pt) ≤ ⨆ k, S k := by
    rw [htop, Submodule.smul_iSup]
    simp only [S, Submodule.map_smul'', Submodule.map_top, le_rfl]
  have : Nonempty J := ⟨j⟩
  obtain ⟨k, y, hy, hyx⟩ := (Submodule.mem_iSup_of_directed S hS).1 (hle hx)
  obtain ⟨l, f, g, h⟩ := Concrete.isColimit_exists_of_rep_eq F hc x y hyx.symm
  exact ⟨l, f, h ▸ Submodule.smul_top_le_comap_smul_top _ (F.map g).hom hy⟩

variable [IsCardinalFiltered J (ℵ₁ : Cardinal.{w})]

/-- A colimit over an `ℵ₁`-filtered category of `I`-adically separated modules is `I`-adically
separated. -/
theorem isHausdorff_of_isColimit_of_isCardinalFiltered (hc : IsColimit c)
    [∀ j, IsHausdorff I (F.obj j)] : IsHausdorff I c.pt := by
  have := isFiltered_of_isCardinalFiltered J (ℵ₁ : Cardinal.{w})
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨j, y, rfl⟩ := Concrete.isColimit_exists_rep F hc x
  choose k a ha using fun n ↦
    exists_map_mem_pow_smul_top_of_isColimit hc y (SModEq.zero.1 (hx n))
  have hℕ : HasCardinalLT ℕ (ℵ₁ : Cardinal.{w}) :=
    (TauCeti.hasCardinalLT_aleph_one_iff ℕ).2 inferInstance
  obtain ⟨l, b, g, h⟩ := IsCardinalFiltered.wideSpan a hℕ
  have hy : F.map g y = 0 := by
    refine IsHausdorff.haus (I := I) inferInstance _ fun n ↦ SModEq.zero.2 ?_
    rw [← h n, F.map_comp]
    exact Submodule.smul_top_le_comap_smul_top _ (F.map (b n)).hom (ha n)
  refine (ConcreteCategory.congr_hom (c.w g) y).symm.trans ?_
  exact (congrArg (c.ι.app l).hom hy).trans (map_zero _)

/-- A colimit over an `ℵ₁`-filtered category of `I`-adically precomplete modules is `I`-adically
precomplete. -/
theorem isPrecomplete_of_isColimit_of_isCardinalFiltered (hc : IsColimit c)
    [∀ j, IsPrecomplete I (F.obj j)] : IsPrecomplete I c.pt := by
  have := isFiltered_of_isCardinalFiltered J (ℵ₁ : Cardinal.{w})
  refine ⟨fun f hf ↦ ?_⟩
  choose i x hx using fun n ↦ Concrete.isColimit_exists_rep F hc (f n)
  have hℕ : HasCardinalLT ℕ (ℵ₁ : Cardinal.{w}) :=
    (TauCeti.hasCardinalLT_aleph_one_iff ℕ).2 inferInstance
  let j : J := IsCardinalFiltered.max i hℕ
  let y (n : ℕ) : F.obj j := F.map (IsCardinalFiltered.toMax i hℕ n) (x n)
  have hy (n : ℕ) : c.ι.app j (y n) = f n :=
    (ConcreteCategory.congr_hom (c.w _) (x n)).trans (hx n)
  have hmem (n : ℕ) : c.ι.app j (y n - y (n + 1)) ∈ (I ^ n • ⊤ : Submodule R c.pt) := by
    rw [map_sub, hy, hy]
    exact SModEq.sub_mem.1 (hf n.le_succ)
  choose k a ha using fun n ↦ exists_map_mem_pow_smul_top_of_isColimit hc _ (hmem n)
  obtain ⟨l, b, g, h⟩ := IsCardinalFiltered.wideSpan a hℕ
  have hcauchy : AdicCompletion.IsAdicCauchy I (F.obj l) fun n ↦ F.map g (y n) := by
    rw [AdicCompletion.isAdicCauchy_iff]
    refine fun n ↦ SModEq.sub_mem.2 ?_
    rw [← map_sub, ← h n, F.map_comp]
    exact Submodule.smul_top_le_comap_smul_top _ (F.map (b n)).hom (ha n)
  obtain ⟨z, hz⟩ := IsPrecomplete.prec (I := I) inferInstance fun {_ _} hmn ↦ hcauchy hmn
  refine ⟨c.ι.app l z, fun n ↦ ?_⟩
  have key := (hz n).map (c.ι.app l).hom
  rw [← hy n, ← ConcreteCategory.congr_hom (c.w g) (y n)]
  exact key.mono (Submodule.map_le_iff_le_comap.2 (Submodule.smul_top_le_comap_smul_top _ _))

/-- A colimit over an `ℵ₁`-filtered category of `I`-adically complete modules is `I`-adically
complete. -/
theorem isAdicComplete_of_isColimit_of_isCardinalFiltered (hc : IsColimit c)
    [∀ j, IsAdicComplete I (F.obj j)] : IsAdicComplete I c.pt where
  toIsHausdorff := isHausdorff_of_isColimit_of_isCardinalFiltered hc
  toIsPrecomplete := isPrecomplete_of_isColimit_of_isCardinalFiltered hc

end ModuleCat

namespace CommRingCat

variable {J : Type w} [SmallCategory J] [IsCardinalFiltered J (ℵ₁ : Cardinal.{w})]
  {B : J ⥤ CommRingCat.{w}} {c : Cocone B}

/-- Let `B` be an `ℵ₁`-filtered diagram of commutative rings under a ring `R`, with colimit `c`,
and let `I` be an ideal of `R`. If each `B j` is adically complete for the ideal generated by `I`,
then so is the colimit. -/
theorem isAdicComplete_map_of_isColimit_of_isCardinalFiltered {R : Type w} [CommRing R]
    (I : Ideal R) (hc : IsColimit c) (φ : ∀ j, R →+* B.obj j)
    (hφ : ∀ ⦃j k⦄ (a : j ⟶ k), (B.map a).hom.comp (φ j) = φ k) (ψ : R →+* c.pt)
    (hψ : ∀ j, (c.ι.app j).hom.comp (φ j) = ψ)
    (h : ∀ j, IsAdicComplete (I.map (φ j)) (B.obj j)) :
    IsAdicComplete (I.map ψ) c.pt := by
  have := isFiltered_of_isCardinalFiltered J (ℵ₁ : Cardinal.{w})
  let (j : J) : Algebra R (B.obj j) := (φ j).toAlgebra
  let : Algebra R c.pt := ψ.toAlgebra
  let F : J ⥤ ModuleCat.{w} R :=
    { obj := fun j ↦ ModuleCat.of R (B.obj j)
      map := fun {j k} a ↦ ModuleCat.ofHom
        ({ (B.map a).hom with commutes' := RingHom.congr_fun (hφ a) } :
          B.obj j →ₐ[R] B.obj k).toLinearMap }
  let d : Cocone F :=
    { pt := ModuleCat.of R c.pt
      ι :=
        { app := fun j ↦ ModuleCat.ofHom
            ({ (c.ι.app j).hom with commutes' := RingHom.congr_fun (hψ j) } :
              B.obj j →ₐ[R] c.pt).toLinearMap
          naturality := fun j k a ↦ by
            ext x
            exact ConcreteCategory.congr_hom (c.w a) x } }
  have hd : IsColimit d :=
    isColimitOfReflects (forget (ModuleCat.{w} R)) (isColimitOfPreserves (forget CommRingCat) hc)
  have (j : J) : IsAdicComplete I (F.obj j) :=
    (IsAdicComplete.map_algebraMap_iff I (B.obj j) (S := B.obj j)).1 (h j)
  exact (IsAdicComplete.map_algebraMap_iff I c.pt (S := c.pt)).2
    (ModuleCat.isAdicComplete_of_isColimit_of_isCardinalFiltered (I := I) hd)

/-- An `ℵ₁`-filtered colimit of commutative rings `B j`, each complete for the `(t j)`-adic
topology for compatible elements `t j`, is complete for the `(T)`-adic topology of the common
image `T`. No injectivity of the transition maps and no regularity of `t j` is needed. -/
theorem isAdicComplete_span_singleton_of_isColimit_of_isCardinalFiltered (hc : IsColimit c)
    (t : ∀ j, B.obj j) (ht : ∀ ⦃j k⦄ (a : j ⟶ k), B.map a (t j) = t k) (T : c.pt)
    (hT : ∀ j, c.ι.app j (t j) = T) (h : ∀ j, IsAdicComplete (Ideal.span {t j}) (B.obj j)) :
    IsAdicComplete (Ideal.span {T}) c.pt := by
  let e (S : Type w) [CommRing S] : ULift.{w} ℤ →+* S :=
    (Int.castRingHom S).comp ULift.ringEquiv.toRingHom
  have key {S : Type w} [CommRing S] (s : S) :
      (Ideal.span {(Polynomial.X : (ULift.{w} ℤ)[X])}).map (Polynomial.eval₂RingHom (e S) s) =
        Ideal.span {s} := by
    simp [Ideal.map_span]
  have hC {S S' : Type w} [CommRing S] [CommRing S'] (g : S →+* S') : g.comp (e S) = e S' :=
    RingHom.ext fun n ↦ by simp [e]
  rw [← key T]
  refine isAdicComplete_map_of_isColimit_of_isCardinalFiltered _ hc
    (fun j ↦ Polynomial.eval₂RingHom (e (B.obj j)) (t j))
    (fun j k a ↦ ?_) _ (fun j ↦ ?_) fun j ↦ (key (t j)).symm ▸ h j
  · refine Polynomial.ringHom_ext (fun n ↦ ?_) ?_
    · simpa using RingHom.congr_fun (hC (B.map a).hom) n
    · simpa using ht a
  · refine Polynomial.ringHom_ext (fun n ↦ ?_) ?_
    · simpa using RingHom.congr_fun (hC (c.ι.app j).hom) n
    · simpa using hT j

end CommRingCat
