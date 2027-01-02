/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
import Mathlib.Tactic.Abel

/-!
# Algebraic 1-cocycles with commutative values, in additive form

Let `G` be a monoid, let `D`, `Q`, `C` be commutative groups, with actions of `G` on `Q` and `C`,
let `e : D →+ Q →+ C` be a biadditive pairing, and let `a : G → G → D` be a function. This file
studies the pairs `(ν, c)` of an invariant element `ν` of `Q` and a function `c : G → C` with
`c(σ) + σ c(τ) = e(a(σ, τ), ν) + c(σ τ)`, modulo the coboundaries of elements of `C`.

These pairs describe algebraic 1-cocycles of an extension `W` of a group `G` by `D`. Suppose that
`G` acts on `D` by conjugation in `W`, that `a` is the 2-cocycle of a section `s` of `W → G`, and
that `e` is `G`-equivariant. Then `(ν, c)` corresponds to the 1-cocycle `d s(σ) ↦ e(d, ν) + c(σ)`
of `W` in `C`, whose restriction to `D` is `d ↦ e(d, ν)`. The definitions and results of this file
do not need these assumptions.

The motivating case is a torus. Let `L/k` be a finite Galois extension with group `G`, let `X` be a
`G`-module, the character group of the band, and let `M` be the cocharacter group of a torus `T`
over `k` that splits over `L`. Then `D = Hom(X, Lˣ)`, `Q = M ⊗ X`, `C = M ⊗ Lˣ = T(L)`, and the
pairing is `e(d, m ⊗ x) = m ⊗ d(x)`.

## Main definitions

* `TauCeti.AdditiveAlgebraicCocycle.cocycles`, `TauCeti.AdditiveAlgebraicCocycle.H1`: the cocycles
  and their classes.
* `TauCeti.AdditiveAlgebraicCocycle.lift`: the descent to classes of a homomorphism on cocycles
  that vanishes on coboundaries.
* `TauCeti.AdditiveAlgebraicCocycle.newtonPointHom`: the Newton point of a class.

## Main results

* `TauCeti.AdditiveAlgebraicCocycle.mk_eq_mk_iff`: two cocycles have the same class exactly when
  they have the same `ν` and their functions `c` differ by a coboundary.
* `TauCeti.AdditiveAlgebraicCocycle.newtonPointHom_mk_eq_zero_iff`: a class has trivial Newton point
  exactly when it is given by a 1-cocycle of `G` in `C`.
* `TauCeti.AdditiveAlgebraicCocycle.mem_range_newtonPointHom_iff`: a cochain-level criterion for `ν`
  to be a Newton point.

## References

* R. E. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728 (2014), §3, §11.
-/

public section

open TauCeti.ContCohomology groupCohomology

namespace TauCeti.AdditiveAlgebraicCocycle

variable {G D Q C : Type*} [Monoid G] [AddCommGroup D] [AddCommGroup Q] [AddCommGroup C]
  [DistribMulAction G Q] [DistribMulAction G C]

/-- The algebraic 1-cocycles `(ν, c)` with commutative values: `ν` is invariant and the
differential of `c` is `(σ, τ) ↦ e(a(σ, τ), ν)`. See `mem_cocycles` for the elementwise form. -/
def cocycles (e : D →+ Q →+ C) (a : G → G → D) : AddSubgroup (Q × (G → C)) :=
  (FixedPoints.addSubgroup G Q).comap (AddMonoidHom.fst Q (G → C)) ⊓
    ((d1 G C).comp (AddMonoidHom.snd Q (G → C))).eqLocus
      ((AddMonoidHom.pi fun p : G × G ↦ e (a p.1 p.2)).comp (AddMonoidHom.fst Q (G → C)))

/-- Membership in `cocycles e a`: `ν` is invariant and
`c(σ) + σ c(τ) = e(a(σ, τ), ν) + c(σ τ)`. -/
theorem mem_cocycles {e : D →+ Q →+ C} {a : G → G → D} {p : Q × (G → C)} :
    p ∈ cocycles e a ↔ (∀ σ : G, σ • p.1 = p.1) ∧
      ∀ σ τ, p.2 σ + σ • p.2 τ = e (a σ τ) p.1 + p.2 (σ * τ) := by
  refine and_congr Iff.rfl (funext_iff.trans <| Prod.forall.trans <| forall₂_congr fun σ τ ↦ ?_)
  have h : σ • p.2 τ - p.2 (σ * τ) + p.2 σ = p.2 σ + σ • p.2 τ - p.2 (σ * τ) := by abel
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddMonoidHom.coe_snd, AddMonoidHom.coe_fst,
    AddMonoidHom.pi_apply, d1_apply, h, sub_eq_iff_eq_add]

variable (G Q C) in
/-- The coboundary `(0, σ ↦ σ b - b)` of `b ∈ C`. -/
def coboundary : C →+ Q × (G → C) :=
  (AddMonoidHom.inr Q (G → C)).comp (d0 G C)

omit [DistribMulAction G Q] in
/-- The two components of the coboundary of `b`. -/
@[simp]
theorem coboundary_apply (b : C) : coboundary G Q C b = (0, fun σ ↦ σ • b - b) :=
  Prod.ext rfl (funext (d0_apply b))

/-- The coboundary of an element of `C` is an algebraic 1-cocycle. -/
theorem coboundary_mem_cocycles (e : D →+ Q →+ C) (a : G → G → D) (b : C) :
    coboundary G Q C b ∈ cocycles e a := by
  rw [coboundary_apply, mem_cocycles]
  refine ⟨fun σ ↦ smul_zero σ, fun σ τ ↦ ?_⟩
  simp only [smul_sub, mul_smul, map_zero]
  abel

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

/-- A class is zero exactly when `ν = 0` and `c` is a coboundary. -/
theorem mk_eq_zero_iff {p : cocycles e a} :
    mk e a p = 0 ↔ p.val.1 = 0 ∧ IsCoboundary₁ p.val.2 := by
  rw [mk, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  simp only [AddMonoidHom.mem_range, coboundary_apply, Prod.ext_iff, funext_iff, IsCoboundary₁,
    exists_and_left, eq_comm (a := (0 : Q))]

/-- Two algebraic 1-cocycles have the same class exactly when they have the same `ν` and their
functions `c` differ by a coboundary. -/
theorem mk_eq_mk_iff {p q : cocycles e a} :
    mk e a p = mk e a q ↔ p.val.1 = q.val.1 ∧ IsCoboundary₁ (p.val.2 - q.val.2) := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff, AddSubgroup.coe_sub, Prod.fst_sub, Prod.snd_sub,
    sub_eq_zero]

/-- The class of a coboundary is zero. -/
theorem mk_coboundary (b : C) :
    mk e a ⟨coboundary G Q C b, coboundary_mem_cocycles e a b⟩ = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 ⟨b, rfl⟩

section Lift

variable {A : Type*} [AddMonoid A]

/-- The homomorphism on classes given by a homomorphism on algebraic 1-cocycles that vanishes on
coboundaries. -/
def lift (f : cocycles e a →+ A)
    (hf : ∀ b : C, f ⟨coboundary G Q C b, coboundary_mem_cocycles e a b⟩ = 0) : H1 e a →+ A :=
  QuotientAddGroup.lift _ f <| by
    rintro ⟨p, hp⟩ ⟨b, rfl⟩
    exact hf b

/-- The value of `lift f hf` on the class of `p` is `f p`. -/
@[simp]
theorem lift_mk (f : cocycles e a →+ A)
    (hf : ∀ b : C, f ⟨coboundary G Q C b, coboundary_mem_cocycles e a b⟩ = 0)
    (p : cocycles e a) : lift f hf (mk e a p) = f p :=
  (rfl)

-- High priority: otherwise `ext` uses the lemma for quotient groups, which does not give `mk`.
/-- Two homomorphisms on classes are equal if they agree on the classes of cocycles. -/
@[ext high]
theorem hom_ext {f g : H1 e a →+ A} (h : f.comp (mk e a) = g.comp (mk e a)) : f = g :=
  QuotientAddGroup.addMonoidHom_ext _ h

end Lift

variable (e a) in
/-- The Newton point of a class, as a homomorphism. -/
def newtonPointHom : H1 e a →+ Q :=
  lift ((AddMonoidHom.fst Q (G → C)).comp (cocycles e a).subtype) fun b ↦ by simp

/-- The Newton point of the class of `(ν, c)` is `ν`. -/
@[simp]
theorem newtonPointHom_mk (p : cocycles e a) : newtonPointHom e a (mk e a p) = p.val.1 :=
  lift_mk ..

/-- The Newton point of a class is invariant under `G`. -/
@[simp]
theorem smul_newtonPointHom (σ : G) (x : H1 e a) :
    σ • newtonPointHom e a x = newtonPointHom e a x := by
  obtain ⟨p, rfl⟩ := mk_surjective x
  rw [newtonPointHom_mk]
  exact (mem_cocycles.1 p.property).1 σ

/-- A class has trivial Newton point exactly when it is given by a 1-cocycle of `G` in `C`. -/
theorem newtonPointHom_mk_eq_zero_iff {p : cocycles e a} :
    newtonPointHom e a (mk e a p) = 0 ↔ p.val.1 = 0 ∧ IsCocycle₁ p.val.2 := by
  rw [newtonPointHom_mk]
  refine ⟨fun h ↦ ⟨h, fun σ τ ↦ ?_⟩, And.left⟩
  have hc := (mem_cocycles.1 p.property).2 σ τ
  rw [h, map_zero, zero_add] at hc
  rw [← hc, add_comm]

/-- An element `ν` is a Newton point exactly when it is invariant and the 2-cochain
`(σ, τ) ↦ e(a(σ, τ), ν)` is a coboundary. -/
theorem mem_range_newtonPointHom_iff {ν : Q} : ν ∈ (newtonPointHom e a).range ↔
    (∀ σ : G, σ • ν = ν) ∧ IsCoboundary₂ fun p : G × G ↦ e (a p.1 p.2) ν := by
  have key (c : G → C) (σ τ : G) : σ • c τ - c (σ * τ) + c σ = e (a σ τ) ν ↔
      c σ + σ • c τ = e (a σ τ) ν + c (σ * τ) := by
    rw [← sub_eq_iff_eq_add, add_comm (c σ), sub_add_eq_add_sub]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨p, rfl⟩ := mk_surjective x
    obtain ⟨h, hc⟩ := mem_cocycles.1 p.property
    simp only [newtonPointHom_mk] at key ⊢
    exact ⟨h, p.val.2, fun σ τ ↦ (key _ σ τ).2 (hc σ τ)⟩
  · rintro ⟨h, c, hc⟩
    exact ⟨mk e a ⟨(ν, c), mem_cocycles.2 ⟨h, fun σ τ ↦ (key c σ τ).1 (hc σ τ)⟩⟩,
      newtonPointHom_mk _⟩

end TauCeti.AdditiveAlgebraicCocycle
