/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Abel

/-!
# Algebraic 1-cocycles with commutative values

Let `G` be a group, let `D`, `Q`, `C` be commutative groups, with actions of `G` on `Q` and `C`, let
`e : D →+ Q →+ C` be a biadditive pairing, and let `a : G → G → D`. We have in mind the case where
`a` is a 2-cocycle, so that it describes an extension `W` of `G` by `D`, with `D = Hom(X, Lˣ)`,
`Q = M ⊗ X` and `C = M ⊗ Lˣ`, where `M` is the group of cocharacters of a torus that splits over
`L`.

An algebraic 1-cocycle of `W` with values in `C` is a pair of an invariant element `ν` of `Q` and a
1-cocycle of `W` in `C` which is `d ↦ e(d, ν)` on `D`. After the choice of a section it is a
function `c : G → C` with `c(σ) + σ c(τ) = e(a(σ, τ), ν) + c(σ τ)`.

## Main definitions

* `TauCeti.BandCocycle.cocycles`, `TauCeti.BandCocycle.H1`: the cocycles and their classes.
* `TauCeti.BandCocycle.newton`: the Newton point of a class.

## Main results

* `TauCeti.BandCocycle.newton_mk_eq_zero_iff`: the classes with Newton point `0` are those of the
  1-cocycles of `G` in `C`.
* `TauCeti.BandCocycle.mem_range_newton_iff`: an invariant element `ν` is a Newton point exactly
  when the 2-cochain `e(a, ν)` is the coboundary of a 1-cochain.

Both results are criteria for cochains. They need neither that `a` is a 2-cocycle nor that `e` is
equivariant.

## References

* R. E. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728 (2014), §3, §11.
-/

public section

namespace TauCeti.BandCocycle

section Defs

variable {G D Q C : Type*} [Group G] [AddCommGroup D] [AddCommGroup Q] [AddCommGroup C]
  [DistribMulAction G Q] [DistribMulAction G C]

-- Exposed: later files build and take apart the elements of this subgroup.
/-- The algebraic 1-cocycles `(ν, c)` with commutative values: `ν` is invariant and
`c(σ) + σ c(τ) = e(a(σ, τ), ν) + c(σ τ)`. -/
@[expose] def cocycles (e : D →+ Q →+ C) (a : G → G → D) : AddSubgroup (Q × (G → C)) where
  carrier := {p | (∀ σ : G, σ • p.1 = p.1) ∧
    ∀ σ τ, p.2 σ + σ • p.2 τ = e (a σ τ) p.1 + p.2 (σ * τ)}
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' {p q} hp hq := ⟨fun σ ↦ by rw [Prod.fst_add, smul_add, hp.1, hq.1], fun σ τ ↦ by
    simp only [Prod.snd_add, Pi.add_apply, smul_add, Prod.fst_add, map_add]
    calc _ = (p.2 σ + σ • p.2 τ) + (q.2 σ + σ • q.2 τ) := by abel
      _ = _ := by rw [hp.2, hq.2]; abel⟩
  neg_mem' {p} hp := ⟨fun σ ↦ by rw [Prod.fst_neg, smul_neg, hp.1], fun σ τ ↦ by
    simp only [Prod.snd_neg, Pi.neg_apply, smul_neg, Prod.fst_neg, map_neg]
    calc _ = -(p.2 σ + σ • p.2 τ) := by abel
      _ = _ := by rw [hp.2]; abel⟩

/-- Membership in `cocycles e a`: `ν` is invariant and `c` has coboundary `e(a, ν)`. -/
theorem mem_cocycles {e : D →+ Q →+ C} {a : G → G → D} {p : Q × (G → C)} :
    p ∈ cocycles e a ↔ (∀ σ : G, σ • p.1 = p.1) ∧
      ∀ σ τ, p.2 σ + σ • p.2 τ = e (a σ τ) p.1 + p.2 (σ * τ) :=
  Iff.rfl

variable (G Q C) in
/-- The coboundary `(0, σ ↦ b - σ b)` of `b ∈ C`. -/
def coboundary : C →+ Q × (G → C) where
  toFun b := (0, fun σ ↦ b - σ • b)
  map_zero' := by ext <;> simp
  map_add' b b' := by
    refine Prod.ext (add_zero _).symm (funext fun σ ↦ ?_)
    simp only [smul_add, Prod.mk_add_mk, Pi.add_apply]
    abel

omit [DistribMulAction G Q] in
/-- The two components of the coboundary of `b`. -/
@[simp]
theorem coboundary_apply (b : C) : coboundary G Q C b = (0, fun σ ↦ b - σ • b) :=
  (rfl)

-- An abbreviation, so that the quotient group instances and lemmas apply.
/-- The classes of algebraic 1-cocycles with commutative values. -/
abbrev H1 (e : D →+ Q →+ C) (a : G → G → D) : Type _ :=
  cocycles e a ⧸ (coboundary G Q C).range.addSubgroupOf (cocycles e a)

variable (e : D →+ Q →+ C) (a : G → G → D)

/-- The class of an algebraic 1-cocycle. -/
def mk : cocycles e a →+ H1 e a := QuotientAddGroup.mk' _

variable {e a}

/-- Each class is the class of an algebraic 1-cocycle. -/
theorem mk_surjective : Function.Surjective (mk e a) :=
  QuotientAddGroup.mk'_surjective _

/-- A class is zero exactly when `ν = 0` and `c` is the coboundary of an element of `C`. -/
theorem mk_eq_zero_iff {p : cocycles e a} :
    mk e a p = 0 ↔ p.val.1 = 0 ∧ ∃ b : C, ∀ σ, p.val.2 σ = b - σ • b := by
  rw [mk, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  constructor
  · rintro ⟨b, hb⟩
    rw [← hb]
    exact ⟨rfl, b, fun σ ↦ rfl⟩
  · rintro ⟨h, b, hb⟩
    exact ⟨b, Prod.ext h.symm (funext fun σ ↦ (hb σ).symm)⟩

variable (e a) in
/-- The Newton point of a class. -/
def newton : H1 e a →+ Q :=
  QuotientAddGroup.lift _ ((AddMonoidHom.fst Q (G → C)).comp (cocycles e a).subtype) <| by
    rintro ⟨p, hp⟩ ⟨b, hb⟩
    exact (congrArg Prod.fst hb).symm

/-- The Newton point of the class of `(ν, c)` is `ν`. -/
@[simp]
theorem newton_mk (p : cocycles e a) : newton e a (mk e a p) = p.val.1 :=
  (rfl)

/-- The Newton point of a class is invariant under `G`. -/
theorem smul_newton (σ : G) (x : H1 e a) : σ • newton e a x = newton e a x := by
  obtain ⟨p, rfl⟩ := mk_surjective x
  exact p.property.1 σ

/-- A class has trivial Newton point exactly when it comes from a 1-cocycle of `G`. -/
theorem newton_mk_eq_zero_iff {p : cocycles e a} : newton e a (mk e a p) = 0 ↔
    p.val.1 = 0 ∧ ∀ σ τ, p.val.2 (σ * τ) = p.val.2 σ + σ • p.val.2 τ := by
  rw [newton_mk]
  refine ⟨fun h ↦ ⟨h, fun σ τ ↦ ?_⟩, And.left⟩
  have := p.property.2 σ τ
  rw [h, map_zero, zero_add] at this
  exact this.symm

/-- An invariant element `ν` is a Newton point exactly when the 2-cochain `e(a, ν)` is the
coboundary of a 1-cochain. -/
theorem mem_range_newton_iff {ν : Q} : ν ∈ (newton e a).range ↔ (∀ σ : G, σ • ν = ν) ∧
    ∃ c : G → C, ∀ σ τ, e (a σ τ) ν = c σ + σ • c τ - c (σ * τ) := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨p, rfl⟩ := mk_surjective x
    exact ⟨p.property.1, p.val.2, fun σ τ ↦ eq_sub_of_add_eq (p.property.2 σ τ).symm⟩
  · rintro ⟨h, c, hc⟩
    exact ⟨mk e a ⟨(ν, c), h, fun σ τ ↦ by simp [hc σ τ]⟩, rfl⟩

end Defs

end TauCeti.BandCocycle
