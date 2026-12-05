/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.PrincipalIdealDomain
public import TauCeti.RepresentationTheory.RestrictScalars

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Finiteness.Basic
import TauCeti.Data.Matrix.Finite
import TauCeti.Data.Matrix.Torsion
import TauCeti.RepresentationTheory.AsAlgebraHom

/-!
# Finite free quotients of group rings from families of algebra homomorphisms

For a family of monoid homomorphisms `τ s : G →* A s` into `O`-algebras `A s`,
`groupRingPiHom O τ : MonoidAlgebra O G →ₐ[O] ∀ s, A s` has image `T` presenting the quotient of
`MonoidAlgebra O G` by the congruence of having equal images under every linear extension
`MonoidAlgebra.lift O (A s) G (τ s)` (characterized by `rangeRestrict_groupRingPiHom_eq_iff`, with
zero fiber and ideal kernel characterized by `rangeRestrict_groupRingPiHom_eq_zero_iff` and
`ker_rangeRestrict_groupRingPiHom`). When `κ` is finite and each `τ s` lands in a finitely
generated `O`-submodule of `A s`, `T` is finitely generated as an `O`-module over any Noetherian
ring `O` (`finite_range_groupRingPiHom`), and free over a principal ideal domain `O` when each
`A s` is `O`-torsion-free (`free_range_groupRingPiHom`), with matrix specializations
`finite_range_groupRingPiHom_of_conj` and `free_range_groupRingPiHom_of_conj` when each
`τ s : G →* Matrix (m s) (m s) K` is conjugate to matrices over a finitely generated `O`-submodule
of `K`. Along `w : Δ →* MonoidAlgebra O G`, `rangeGroupRingPiHomLeftMul O w τ` gives the
left-multiplication action of `Δ` on `T`, `viaGroupRing O w ρ` pulls back any `K`-linear
representation `ρ : Representation K G V` along `w`, and in the matrix case the column maps
`rangeGroupRingPiHomColMap` and `rangeGroupRingPiHomColIntertwiningMap` form a jointly injective
`Δ`-equivariant family from `rangeGroupRingPiHomLeftMul O w τ` into the restricted-scalars
pullback representations of `τ s`.

## References

* Adapted and generalized from `New.Period.groupRingHom`, `New.Period.viaGroupRing`,
  `New.Period.finite_range_pi_groupRingHom`, and `New.Period.exists_finite_groupRing_quotient` in
  `grh/src/Lib/PadicHodge/Limit/CrystallineLimit.lean` of `grh-lean`
  (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open scoped Matrix

namespace TauCeti.RepresentationTheory

section GroupRingPiHom
variable (O : Type*) [CommSemiring O] {G κ : Type*} [Monoid G]
  {A : κ → Type*} [∀ s, Semiring (A s)] [∀ s, Algebra O (A s)]

/-- The `O`-algebra homomorphism from `MonoidAlgebra O G` into `∀ s, A s` induced by a family `τ`
of monoid homomorphisms into `O`-algebras. -/
noncomputable def groupRingPiHom (τ : ∀ s : κ, G →* A s) :
    MonoidAlgebra O G →ₐ[O] ∀ s : κ, A s :=
  AlgHom.pi fun s ↦ MonoidAlgebra.lift O (A s) G (τ s)

@[simp] theorem groupRingPiHom_apply (τ : ∀ s : κ, G →* A s)
    (y : MonoidAlgebra O G) (s : κ) :
    groupRingPiHom O τ y s = MonoidAlgebra.lift O (A s) G (τ s) y := by rfl

/-- Two elements of `MonoidAlgebra O G` have the same image in `(groupRingPiHom O τ).range` if and
only if they have the same image under every linear extension
`MonoidAlgebra.lift O (A s) G (τ s)`. -/
theorem rangeRestrict_groupRingPiHom_eq_iff (τ : ∀ s : κ, G →* A s)
    (y y' : MonoidAlgebra O G) :
    (groupRingPiHom O τ).rangeRestrict y = (groupRingPiHom O τ).rangeRestrict y' ↔
      ∀ s : κ, MonoidAlgebra.lift O (A s) G (τ s) y = MonoidAlgebra.lift O (A s) G (τ s) y' := by
  simp [Subtype.ext_iff, funext_iff, groupRingPiHom_apply]

/-- The zero fiber of `MonoidAlgebra O G → (groupRingPiHom O τ).range` consists of the elements
lying in the zero fiber of every linear extension `MonoidAlgebra.lift O (A s) G (τ s)`. -/
theorem rangeRestrict_groupRingPiHom_eq_zero_iff (τ : ∀ s : κ, G →* A s)
    (y : MonoidAlgebra O G) :
    (groupRingPiHom O τ).rangeRestrict y = 0 ↔
      ∀ s : κ, MonoidAlgebra.lift O (A s) G (τ s) y = 0 := by
  simpa only [map_zero] using rangeRestrict_groupRingPiHom_eq_iff O τ y 0

/-- The kernel of `MonoidAlgebra O G → (groupRingPiHom O τ).range` is the intersection of the
kernels of the coordinate linear extensions `MonoidAlgebra.lift O (A s) G (τ s)`. -/
theorem ker_rangeRestrict_groupRingPiHom (τ : ∀ s : κ, G →* A s) :
    RingHom.ker (groupRingPiHom O τ).rangeRestrict =
      ⨅ s : κ, RingHom.ker (MonoidAlgebra.lift O (A s) G (τ s)) := by
  ext y
  simp [RingHom.mem_ker, rangeRestrict_groupRingPiHom_eq_zero_iff]

/-- Left-multiplication representation of `Δ` on `(groupRingPiHom O τ).range` through `w`. -/
noncomputable def rangeGroupRingPiHomLeftMul {Δ : Type*} [Monoid Δ] (w : Δ →* MonoidAlgebra O G)
    (τ : ∀ s : κ, G →* A s) :
    Representation O Δ (groupRingPiHom O τ).range :=
  (Algebra.lmul O (groupRingPiHom O τ).range).toMonoidHom.comp
    ((groupRingPiHom O τ).rangeRestrict.toMonoidHom.comp w)

@[simp] theorem rangeGroupRingPiHomLeftMul_apply {Δ : Type*} [Monoid Δ]
    (w : Δ →* MonoidAlgebra O G) (τ : ∀ s : κ, G →* A s)
    (g : Δ) (t : (groupRingPiHom O τ).range) :
    rangeGroupRingPiHomLeftMul O w τ g t = (groupRingPiHom O τ).rangeRestrict (w g) * t := by rfl

end GroupRingPiHom

section FiniteRange
variable (O : Type*) [CommRing O] {G κ : Type*} [Monoid G]

/-- If `O` is Noetherian, `κ` is finite, and each `τ s` takes values in a finitely generated
`O`-submodule of `A s`, then `(groupRingPiHom O τ).range` is finite over `O`. -/
theorem finite_range_groupRingPiHom {A : κ → Type*} [∀ s, Ring (A s)] [∀ s, Algebra O (A s)]
    [IsNoetherianRing O] [Finite κ] {τ : ∀ s : κ, G →* A s}
    (hτ : ∀ s : κ, ∃ M : Submodule O (A s), M.FG ∧ ∀ g : G, τ s g ∈ M) :
    Module.Finite O (groupRingPiHom O τ).range := by
  classical
  choose M hM_fg hM_mem using hτ
  refine Module.Finite.of_fg
    ((Submodule.fg_pi hM_fg).of_le (S := (groupRingPiHom O τ).range.toSubmodule) ?_)
  rintro _ ⟨y, rfl⟩ s -
  have h : MonoidAlgebra.lift O (A s) G (τ s) y ∈ Submodule.span O (Set.range (τ s)) := by
    rw [← MonoidAlgebra.toSubmodule_range_lift]
    exact AlgHom.mem_range_self _ y
  simpa [groupRingPiHom_apply] using
    Submodule.span_le.2 (Set.range_subset_iff.2 (hM_mem s)) h

/-- Over a principal ideal domain `O`, if `κ` is finite, each `A s` is `O`-torsion-free, and each
`τ s` takes values in a finitely generated `O`-submodule of `A s`, then
`(groupRingPiHom O τ).range` is free as an `O`-module. -/
theorem free_range_groupRingPiHom {A : κ → Type*} [∀ s, Ring (A s)] [∀ s, Algebra O (A s)]
    [∀ s, Module.IsTorsionFree O (A s)] [IsDomain O] [IsPrincipalIdealRing O] [Finite κ]
    {τ : ∀ s : κ, G →* A s}
    (hτ : ∀ s : κ, ∃ M : Submodule O (A s), M.FG ∧ ∀ g : G, τ s g ∈ M) :
    Module.Free O (groupRingPiHom O τ).range := by
  have : Module.Finite O (groupRingPiHom O τ).range := finite_range_groupRingPiHom O hτ
  exact Module.free_of_finite_type_torsion_free'

/-- If `O` is Noetherian, `κ` is finite, and each `τ s` is conjugate by `P s` to matrices over a
finitely generated `O`-submodule `A s` of `K`, then `(groupRingPiHom O τ).range` is finitely
generated as an `O`-module. -/
theorem finite_range_groupRingPiHom_of_conj {K : Type*} [Ring K] [Algebra O K]
    {m : κ → Type*} [∀ s, Fintype (m s)] [∀ s, DecidableEq (m s)]
    [IsNoetherianRing O] [Finite κ] {τ : ∀ s : κ, G →* Matrix (m s) (m s) K}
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

/-- Over a principal ideal domain `O`, if `κ` is finite, `K` is `O`-torsion-free, and each `τ s`
is conjugate by `P s` to matrices over a finitely generated `O`-submodule `A s` of `K`, then
`(groupRingPiHom O τ).range` is free as an `O`-module. -/
theorem free_range_groupRingPiHom_of_conj {K : Type*} [Ring K] [Algebra O K]
    [Module.IsTorsionFree O K] {m : κ → Type*} [∀ s, Fintype (m s)] [∀ s, DecidableEq (m s)]
    [IsDomain O] [IsPrincipalIdealRing O] [Finite κ] {τ : ∀ s : κ, G →* Matrix (m s) (m s) K}
    (hτ : ∀ s : κ, ∃ (A : Submodule O K) (P : (Matrix (m s) (m s) K)ˣ),
      A.FG ∧ ∀ (g : G) (i j : m s), (P.inv * τ s g * P.val) i j ∈ A) :
    Module.Free O (groupRingPiHom O τ).range := by
  have : Module.Finite O (groupRingPiHom O τ).range := finite_range_groupRingPiHom_of_conj O hτ
  exact Module.free_of_finite_type_torsion_free'

end FiniteRange

section Columns
variable (O : Type*) [CommSemiring O] {K G κ : Type*} [Semiring K] [Algebra O K]
  [Monoid G] {m : κ → Type*} [∀ s, Fintype (m s)] [∀ s, DecidableEq (m s)]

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

end Columns

section Pullback
variable (O : Type*) [CommSemiring O] {K G Δ : Type*} [CommSemiring K] [Algebra O K]
  [Monoid G] [Monoid Δ]

/-- Pullback of a `K`-linear representation `ρ : Representation K G V` along
`w : Δ →* MonoidAlgebra O G`, acting via `ρ.asAlgebraHom` after base change along
`algebraMap O K`. -/
noncomputable def viaGroupRing {V : Type*} [AddCommMonoid V] [Module K V]
    (w : Δ →* MonoidAlgebra O G) (ρ : Representation K G V) : Representation K Δ V :=
  ρ.asAlgebraHom.toRingHom.toMonoidHom.comp
    ((MonoidAlgebra.mapRingHom (M := G) (algebraMap O K)).toMonoidHom.comp w)

@[simp] theorem viaGroupRing_apply {V : Type*} [AddCommMonoid V] [Module K V]
    (w : Δ →* MonoidAlgebra O G) (ρ : Representation K G V) (g : Δ) (v : V) :
    viaGroupRing O w ρ g v =
      ρ.asAlgebraHom (MonoidAlgebra.mapRingHom (M := G) (algebraMap O K) (w g)) v := by rfl

/-- Each column evaluation intertwines `rangeGroupRingPiHomLeftMul` with `viaGroupRing` applied
to the matrix representation `τ s`. -/
theorem rangeGroupRingPiHomColMap_equivariant {κ : Type*} {m : κ → Type*}
    [∀ s, Fintype (m s)] [∀ s, DecidableEq (m s)] (w : Δ →* MonoidAlgebra O G)
    (τ : ∀ s : κ, G →* Matrix (m s) (m s) K) (s : κ) (j : m s)
    (g : Δ) (t : (groupRingPiHom O τ).range) :
    rangeGroupRingPiHomColMap O τ s j (rangeGroupRingPiHomLeftMul O w τ g t) =
      viaGroupRing O w
        ((Matrix.toLinAlgEquiv' (R := K) (n := m s)).toAlgHom.toMonoidHom.comp (τ s)) g
        (rangeGroupRingPiHomColMap O τ s j t) := by
  have hact : ∀ y : MonoidAlgebra O G,
      Representation.asAlgebraHom
          ((Matrix.toLinAlgEquiv' (R := K) (n := m s)).toAlgHom.toMonoidHom.comp (τ s))
          (MonoidAlgebra.mapRingHom (M := G) (algebraMap O K) y) =
        Matrix.toLinAlgEquiv' (MonoidAlgebra.lift O (Matrix (m s) (m s) K) G (τ s) y) := by
    intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single a r =>
      simp [MonoidAlgebra.mapRingHom_single, Representation.asAlgebraHom_single,
        MonoidAlgebra.lift_single, Algebra.smul_def,
        IsScalarTower.algebraMap_apply O K (Matrix (m s) (m s) K)]
  simp only [rangeGroupRingPiHomColMap_apply, rangeGroupRingPiHomLeftMul_apply, viaGroupRing_apply,
    hact]
  simp [groupRingPiHom_apply, Matrix.col_mul_eq_mulVec_col]

/-- The `(s, j)`-column map as an `O`-linear intertwining map from
`rangeGroupRingPiHomLeftMul O w τ` to the restricted-scalars pullback representation of `τ s`. -/
noncomputable def rangeGroupRingPiHomColIntertwiningMap {κ : Type*} {m : κ → Type*}
    [∀ s, Fintype (m s)] [∀ s, DecidableEq (m s)] (w : Δ →* MonoidAlgebra O G)
    (τ : ∀ s : κ, G →* Matrix (m s) (m s) K) (s : κ) (j : m s) :
    Representation.IntertwiningMap (rangeGroupRingPiHomLeftMul O w τ)
      ((viaGroupRing O w
        ((Matrix.toLinAlgEquiv' (R := K) (n := m s)).toAlgHom.toMonoidHom.comp
          (τ s))).restrictScalars O) :=
  (rangeGroupRingPiHomColMap O τ s j).intertwiningMap_of_isIntertwiningMap _ _
    fun g t ↦ by
      simpa only [Representation.restrictScalars_apply] using
        rangeGroupRingPiHomColMap_equivariant O w τ s j g t

@[simp] theorem rangeGroupRingPiHomColIntertwiningMap_apply {κ : Type*} {m : κ → Type*}
    [∀ s, Fintype (m s)] [∀ s, DecidableEq (m s)] (w : Δ →* MonoidAlgebra O G)
    (τ : ∀ s : κ, G →* Matrix (m s) (m s) K) (s : κ) (j : m s)
    (t : (groupRingPiHom O τ).range) :
    rangeGroupRingPiHomColIntertwiningMap O w τ s j t = (t.val s).col j := by rfl

end Pullback

end TauCeti.RepresentationTheory
