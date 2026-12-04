/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.Noetherian.Defs

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Finiteness.Basic
import TauCeti.Data.Matrix.Finite
import TauCeti.Data.Matrix.Torsion
import TauCeti.RepresentationTheory.AsAlgebraHom

/-!
# Finite free quotients of group rings from matrix representations

For a finite family of matrix representations `τ s : G →* Matrix (m s) (m s) K` over a commutative
`O`-algebra `K`, `groupRingPiHom O τ : MonoidAlgebra O G →ₐ[O] ∀ s, Matrix (m s) (m s) K` has image
`T` presenting the quotient of `MonoidAlgebra O G` by the congruence of having equal images under
every linear extension `MonoidAlgebra.lift O (Matrix (m s) (m s) K) G (τ s)` (whose zero fiber is
characterized by `rangeRestrict_groupRingPiHom_eq_zero_iff`). When each `τ s` lands in a finitely
generated `O`-submodule (e.g. when conjugate to matrices over a finitely generated `O`-submodule of
`K`), `T` is finitely generated as an `O`-module over any Noetherian ring `O`. Over a PID `O` with
`O`-torsion-free `K`, downstream callers importing `Mathlib.LinearAlgebra.FreeModule.PID` and
`TauCeti.Data.Matrix.Torsion` can install the `Module.Finite O T` theorem's result as a local
instance and synthesize `Module.Free O T` automatically via `inferInstance` (using
`Matrix.instIsTorsionFree` and `Module.free_of_finite_type_torsion_free'`). Along
`w : Δ →* MonoidAlgebra O G`, the column maps `rangeGroupRingPiHomColMap` form a jointly injective
`Δ`-equivariant family from `rangeGroupRingPiHomLeftMul O w τ` into `viaGroupRing O w (τ s)`.

## References

* Adapted and generalized from `New.Period.groupRingHom`, `New.Period.viaGroupRing`,
  `New.Period.finite_range_pi_groupRingHom`, and `New.Period.exists_finite_groupRing_quotient` in
  `src/Lib/PadicHodge/Limit/CrystallineLimit.lean` of `grh-lean`
  (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open scoped Matrix

namespace TauCeti.RepresentationTheory

section GroupRingPiHom
variable (O : Type*) [CommSemiring O] {K G κ : Type*} [CommSemiring K] [Algebra O K] [Monoid G]
  {m : κ → Type*} [∀ s, Fintype (m s)] [∀ s, DecidableEq (m s)]

/-- The `O`-algebra homomorphism from `MonoidAlgebra O G` into `∀ s, Matrix (m s) (m s) K`
induced by a family `τ` of matrix representations of `G`. -/
noncomputable def groupRingPiHom (τ : ∀ s : κ, G →* Matrix (m s) (m s) K) :
    MonoidAlgebra O G →ₐ[O] ∀ s : κ, Matrix (m s) (m s) K :=
  AlgHom.pi fun s ↦ MonoidAlgebra.lift O (Matrix (m s) (m s) K) G (τ s)

@[simp] theorem groupRingPiHom_apply (τ : ∀ s : κ, G →* Matrix (m s) (m s) K)
    (y : MonoidAlgebra O G) (s : κ) :
    groupRingPiHom O τ y s = MonoidAlgebra.lift O (Matrix (m s) (m s) K) G (τ s) y := by rfl

/-- The zero fiber of `MonoidAlgebra O G → (groupRingPiHom O τ).range` consists of the elements
lying in the zero fiber of every linear extension `MonoidAlgebra.lift O _ G (τ s)`. -/
theorem rangeRestrict_groupRingPiHom_eq_zero_iff (τ : ∀ s : κ, G →* Matrix (m s) (m s) K)
    (y : MonoidAlgebra O G) :
    (groupRingPiHom O τ).rangeRestrict y = 0 ↔
      ∀ s : κ, MonoidAlgebra.lift O (Matrix (m s) (m s) K) G (τ s) y = 0 := by
  simp [Subtype.ext_iff, funext_iff, groupRingPiHom_apply]

end GroupRingPiHom

section FiniteRange
variable (O : Type*) [CommRing O] {K G κ : Type*} [CommRing K] [Algebra O K] [Monoid G]
  {m : κ → Type*} [∀ s, Fintype (m s)] [∀ s, DecidableEq (m s)]

/-- If `O` is Noetherian, `κ` is finite, and each `τ s` takes values in a finitely generated
`O`-submodule of `Matrix (m s) (m s) K`, then `(groupRingPiHom O τ).range` is finite over `O`. -/
theorem finite_range_groupRingPiHom [IsNoetherianRing O] [Finite κ]
    {τ : ∀ s : κ, G →* Matrix (m s) (m s) K}
    (hτ : ∀ s : κ, ∃ M : Submodule O (Matrix (m s) (m s) K), M.FG ∧ ∀ g : G, τ s g ∈ M) :
    Module.Finite O (groupRingPiHom O τ).range := by
  classical
  choose M hM_fg hM_mem using hτ
  refine Module.Finite.of_fg
    ((Submodule.fg_pi hM_fg).of_le (S := (groupRingPiHom O τ).range.toSubmodule) ?_)
  rintro _ ⟨y, rfl⟩ s -
  have h : MonoidAlgebra.lift O (Matrix (m s) (m s) K) G (τ s) y ∈
      Submodule.span O (Set.range (τ s)) := by
    rw [← MonoidAlgebra.toSubmodule_range_lift]
    exact AlgHom.mem_range_self _ y
  simpa [groupRingPiHom_apply] using
    Submodule.span_le.2 (Set.range_subset_iff.2 (hM_mem s)) h

/-- If `O` is Noetherian, `κ` is finite, and each `τ s` is conjugate by `P s` to matrices over a
finitely generated `O`-submodule `A s` of `K`, then `(groupRingPiHom O τ).range` is finitely
generated as an `O`-module. -/
theorem finite_range_groupRingPiHom_of_conj [IsNoetherianRing O] [Finite κ]
    {τ : ∀ s : κ, G →* Matrix (m s) (m s) K}
    (hτ : ∀ s : κ, ∃ (A : Submodule O K) (P : (Matrix (m s) (m s) K)ˣ),
      A.FG ∧ ∀ (g : G) (i j : m s), (P.inv * τ s g * P.val) i j ∈ A) :
    Module.Finite O (groupRingPiHom O τ).range := by
  refine finite_range_groupRingPiHom O fun s ↦ ?_
  obtain ⟨A, P, hA_fg, hA_mem⟩ := hτ s
  have : Module.Finite O A := Module.Finite.iff_fg.mpr hA_fg
  let L : Matrix (m s) (m s) A →ₗ[O] Matrix (m s) (m s) K :=
    LinearMap.mulLeftRight O (P.val, P.inv) ∘ₗ A.subtype.mapMatrix
  refine ⟨LinearMap.range L, by rw [← Submodule.map_top]; exact Module.Finite.fg_top.map L,
    fun g ↦ ⟨Matrix.of fun i j ↦ ⟨(P.inv * τ s g * P.val) i j, hA_mem g i j⟩, ?_⟩⟩
  have hmap : A.subtype.mapMatrix (Matrix.of fun i j ↦
      (⟨(P.inv * τ s g * P.val) i j, hA_mem g i j⟩ : A)) = P.inv * τ s g * P.val := by
    ext i j; simp [LinearMap.mapMatrix_apply]
  simp only [L, LinearMap.comp_apply, LinearMap.mulLeftRight_apply, hmap]
  simp [mul_assoc]

-- Over a PID `O` with `O`-torsion-free `K`, once `Mathlib.LinearAlgebra.FreeModule.PID` and
-- `TauCeti.Data.Matrix.Torsion` are imported and the `Module.Finite O (groupRingPiHom O τ).range`
-- result is installed as a local instance, `Module.Free O (groupRingPiHom O τ).range` is
-- synthesized automatically by `inferInstance` via `Matrix.instIsTorsionFree` and
-- `Module.free_of_finite_type_torsion_free'`.
example [IsDomain O] [IsPrincipalIdealRing O] [Module.IsTorsionFree O K]
    (τ : ∀ s : κ, G →* Matrix (m s) (m s) K) [Module.Finite O (groupRingPiHom O τ).range] :
    Module.Free O (groupRingPiHom O τ).range :=
  inferInstance

end FiniteRange

section PullbackAndColumns
variable (O : Type*) [CommSemiring O] {K G Δ κ : Type*} [CommSemiring K] [Algebra O K]
  [Monoid G] [Monoid Δ] {m : κ → Type*} [∀ s, Fintype (m s)] [∀ s, DecidableEq (m s)]

/-- Pullback of `σ : G →* Matrix n n K` along `w : Δ →* MonoidAlgebra O G`, acting on `n → K`
by left multiplication with `MonoidAlgebra.lift O _ G σ (w g)`. -/
noncomputable def viaGroupRing {n : Type*} [Fintype n] [DecidableEq n]
    (w : Δ →* MonoidAlgebra O G) (σ : G →* Matrix n n K) : Representation K Δ (n → K) :=
  (Matrix.toLinAlgEquiv' (R := K) (n := n)).toAlgHom.toMonoidHom.comp
    ((MonoidAlgebra.lift O (Matrix n n K) G σ).toMonoidHom.comp w)

@[simp] theorem viaGroupRing_apply {n : Type*} [Fintype n] [DecidableEq n]
    (w : Δ →* MonoidAlgebra O G) (σ : G →* Matrix n n K) (g : Δ) (v : n → K) :
    viaGroupRing O w σ g v = MonoidAlgebra.lift O (Matrix n n K) G σ (w g) *ᵥ v := by rfl

/-- Left-multiplication representation of `Δ` on `(groupRingPiHom O τ).range` through `w`. -/
noncomputable def rangeGroupRingPiHomLeftMul (w : Δ →* MonoidAlgebra O G)
    (τ : ∀ s : κ, G →* Matrix (m s) (m s) K) :
    Representation O Δ (groupRingPiHom O τ).range :=
  (Algebra.lmul O (groupRingPiHom O τ).range).toMonoidHom.comp
    ((groupRingPiHom O τ).rangeRestrict.toMonoidHom.comp w)

@[simp] theorem rangeGroupRingPiHomLeftMul_apply (w : Δ →* MonoidAlgebra O G)
    (τ : ∀ s : κ, G →* Matrix (m s) (m s) K) (g : Δ) (t : (groupRingPiHom O τ).range) :
    rangeGroupRingPiHomLeftMul O w τ g t = (groupRingPiHom O τ).rangeRestrict (w g) * t := by rfl

/-- The `(s, j)`-column map sending `t ∈ (groupRingPiHom O τ).range` to column `j` of `t.val s`. -/
noncomputable def rangeGroupRingPiHomColMap (τ : ∀ s : κ, G →* Matrix (m s) (m s) K)
    (s : κ) (j : m s) : (groupRingPiHom O τ).range →ₗ[O] (m s → K) where
  toFun t := (t.val s).col j
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp

@[simp] theorem rangeGroupRingPiHomColMap_apply (τ : ∀ s : κ, G →* Matrix (m s) (m s) K)
    (s : κ) (j : m s) (t : (groupRingPiHom O τ).range) :
    rangeGroupRingPiHomColMap O τ s j t = (t.val s).col j := by rfl

/-- The column evaluations `rangeGroupRingPiHomColMap O τ s j` are jointly injective. -/
theorem rangeGroupRingPiHomColMap_jointly_injective (τ : ∀ s : κ, G →* Matrix (m s) (m s) K)
    {t t' : (groupRingPiHom O τ).range}
    (ht : ∀ (s : κ) (j : m s),
      rangeGroupRingPiHomColMap O τ s j t = rangeGroupRingPiHomColMap O τ s j t') :
    t = t' := by
  ext s i j; simpa [rangeGroupRingPiHomColMap_apply] using congrFun (ht s j) i

/-- Each column evaluation intertwines `rangeGroupRingPiHomLeftMul` with `viaGroupRing`. -/
theorem rangeGroupRingPiHomColMap_equivariant (w : Δ →* MonoidAlgebra O G)
    (τ : ∀ s : κ, G →* Matrix (m s) (m s) K) (s : κ) (j : m s)
    (g : Δ) (t : (groupRingPiHom O τ).range) :
    rangeGroupRingPiHomColMap O τ s j (rangeGroupRingPiHomLeftMul O w τ g t) =
      viaGroupRing O w (τ s) g (rangeGroupRingPiHomColMap O τ s j t) := by
  simp [rangeGroupRingPiHomColMap_apply, rangeGroupRingPiHomLeftMul_apply, viaGroupRing_apply,
    groupRingPiHom_apply, Matrix.col_mul_eq_mulVec_col]

end PullbackAndColumns

end TauCeti.RepresentationTheory
