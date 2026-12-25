/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Induction.Primitive
public import TauCeti.RepresentationTheory.Irreducible.Absolute
import TauCeti.RepresentationTheory.BaseChange.Descent
import TauCeti.RepresentationTheory.BaseChange.NoetherDeuring
import TauCeti.RepresentationTheory.BaseChange.Semisimple
import TauCeti.RepresentationTheory.Induction.BaseChange
import TauCeti.RepresentationTheory.Intertwining.Transport
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Irreducible.Absolute.Restriction
import TauCeti.RepresentationTheory.Semisimple.Induction
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Weak primitivity under extension of scalars

Weak primitivity depends on the field of coefficients: over `𝔽₅` the two-dimensional
representation of `S₃` is not induced, since `𝔽₅` has no primitive cube root of unity, but over
`𝔽₂₅` it is induced from a character of `A₃`. This file shows that the dependence disappears over
a field that splits every subgroup.

Extending scalars along any `k`-algebra `K` commutes with induction, so if `K ⊗[k] ρ` is weakly
primitive then so is `ρ` (`Representation.IsWeaklyPrimitive.of_baseChange`). Conversely, let `G`
be finite and `ρ` finite-dimensional and semisimple over a field `k` such that, for every subgroup
`H` of `G`, the irreducible representations of `H` over `k` are absolutely irreducible. If `ρ` is
weakly primitive, then so is `K ⊗[k] ρ` for every field extension `K` of `k`
(`Representation.IsWeaklyPrimitive.baseChange`). Suppose `K ⊗[k] ρ ≅ Ind_H^G σ`. Then:

* `K ⊗[k] ρ` is semisimple, because the irreducible summands of `ρ` stay irreducible
  (`Representation.isSemisimpleRepresentation_baseChange_of_forall_isAtom`), and therefore `σ` is
  semisimple (`Representation.isSemisimpleRepresentation_of_ind`);
* by the splitting hypothesis for `H`, `σ ≅ K ⊗[k] σ₀` for a representation `σ₀` of `H` over `k`
  (`Representation.exists_equiv_baseChange_of_isSemisimpleRepresentation`);
* so `K ⊗[k] ρ ≅ K ⊗[k] Ind_H^G σ₀`, semisimplicity descends to `Ind_H^G σ₀`
  (`Representation.isSemisimpleRepresentation_of_baseChange`), and the Noether–Deuring theorem
  (`Representation.nonempty_equiv_of_nonempty_equiv_baseChange`) gives `ρ ≅ Ind_H^G σ₀`.

In particular, under the splitting hypothesis, `ρ` is weakly primitive over an algebraic closure of
`k` exactly when it is weakly primitive after every finite extension of `k`
(`Representation.isWeaklyPrimitive_baseChange_algebraicClosure_iff`). A finite field `k` always has
a finite extension splitting every subgroup of a finite group, so weak primitivity hypotheses can
be imposed over such an extension instead of over an algebraic closure.

## Main statements

* `Representation.IsWeaklyPrimitive.of_baseChange`: weak primitivity descends along every
  extension of scalars.
* `Representation.IsWeaklyPrimitive.baseChange` and
  `Representation.isWeaklyPrimitive_baseChange_iff`: over a field splitting every
  subgroup of a finite group, weak primitivity of a finite-dimensional semisimple
  representation is unchanged by any field extension.
* `Representation.isWeaklyPrimitive_baseChange_algebraicClosure_iff`: under the same hypotheses,
  weak primitivity over an algebraic closure is weak primitivity after every finite extension.

## References

* J. A. Thorne, *Automorphy lifting for residually reducible l-adic Galois representations*,
  J. Amer. Math. Soc. 28 (2015), Theorem 7.1(5), which imposes primitivity over the residue field.
* P. B. Allen, J. Newton, J. A. Thorne, *Automorphy lifting for residually reducible l-adic Galois
  representations, II*, Compos. Math. 156 (2020), Theorem 6.2(5).
* C. W. Curtis and I. Reiner, *Representation theory of finite groups and associative algebras*,
  Theorem 29.7 (Noether–Deuring) and §29 (splitting fields).
-/

public section

universe u w

namespace Representation

section CommRing

variable {k : Type u} {G : Type*} {V : Type w} [CommRing k] [Group G] [TopologicalSpace G]
  [AddCommGroup V] [Module k V] {ρ : Representation k G V}

/-- **Weak primitivity descends along extension of scalars.** If `K ⊗[k] ρ` is weakly primitive
for some commutative `k`-algebra `K`, then `ρ` is weakly primitive. -/
theorem IsWeaklyPrimitive.of_baseChange (K : Type*) [CommRing K] [Algebra k K]
    (h : (ρ.baseChange K).IsWeaklyPrimitive) : ρ.IsWeaklyPrimitive := by
  rw [isWeaklyPrimitive_iff]
  intro H hH hne _ W _ _ σ
  refine ⟨fun e ↦ ?_⟩
  -- Extending the scalars of `ρ ≅ Ind_H^G σ` gives `K ⊗[k] ρ ≅ Ind_H^G (K ⊗[k] σ)`.
  -- Move `σ` to a universe containing that of `k`, where `Rep.indBaseChangeEquiv` applies.
  let σ' := σ.transport (ULift.moduleEquiv.{u, w} (R := k) (M := W)).symm
  let e' : ρ.Equiv (ind H.subtype σ') := e.trans (Equiv.ind H.subtype (σ.transportEquiv _))
  exact not_isWeaklyPrimitive_of_equiv_ind hH hne
    ((e'.baseChange K).trans (Rep.indBaseChangeEquiv (Rep.of σ' : Rep.{max w u} k H))) h

end CommRing

section Field

variable {k : Type u} {G : Type*} {V : Type w} [Field k] [Group G] [TopologicalSpace G] [Finite G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V] {ρ : Representation k G V}

/-- **Weak primitivity ascends to extensions of a splitting field.** Let `G` be finite and `k` a
field over which, for every subgroup `H` of `G`, every irreducible representation of `H` is
absolutely irreducible. If a finite-dimensional semisimple representation `ρ` of `G` over `k` is
weakly primitive, then so is `K ⊗[k] ρ` for every field extension `K` of `k`. -/
theorem IsWeaklyPrimitive.baseChange (K : Type*) [Field K] [Algebra k K]
    [ρ.IsSemisimpleRepresentation]
    (hsplit : ∀ (H : Subgroup G) (n : ℕ) (τ : Representation k H (Fin n → k)), τ.IsIrreducible →
      τ.IsAbsolutelyIrreducible)
    (h : ρ.IsWeaklyPrimitive) : (ρ.baseChange K).IsWeaklyPrimitive := by
  rw [isWeaklyPrimitive_iff]
  intro H hH hne _ W _ _ σ
  refine ⟨fun e ↦ ?_⟩
  -- `K ⊗[k] ρ` is semisimple, as the irreducible summands of `ρ` are absolutely irreducible: the
  -- hypothesis for `G` is the one for `⊤`.
  have : (ρ.baseChange K).IsSemisimpleRepresentation :=
    isSemisimpleRepresentation_baseChange_of_forall_isAtom K ρ fun S hS ↦
      (isIrreducible_toRepresentation_of_isAtom hS).isAbsolutelyIrreducible_of_forall_fin
        fun n τ hτ ↦ IsAbsolutelyIrreducible.of_comp (f := (⊤ : Subgroup G).subtype)
          (hsplit ⊤ n _ ((MonoidHom.isIrreducible_comp_surjective_iff _
            (fun g ↦ ⟨⟨g, Subgroup.mem_top g⟩, rfl⟩) τ).mpr hτ))
  -- Hence `σ` is semisimple and finite-dimensional, so it descends to some `σ₀` over `k`.
  have : (ind H.subtype σ).IsSemisimpleRepresentation := e.isSemisimpleRepresentation_iff.mp ‹_›
  have : σ.IsSemisimpleRepresentation := isSemisimpleRepresentation_of_ind H.subtype_injective σ
  have : FiniteDimensional K W := .of_injective (e.symm.toLinearMap ∘ₗ IndV.mk H.subtype σ 1)
    (e.symm.injective.comp (IndV.mk_one_injective H.subtype_injective σ))
  obtain ⟨n, σ₀, ⟨f⟩⟩ := exists_equiv_baseChange_of_isSemisimpleRepresentation (hsplit H) σ
  -- `K ⊗[k] ρ ≅ Ind σ ≅ Ind (K ⊗[k] σ₀) ≅ K ⊗[k] Ind σ₀`, so `ρ ≅ Ind σ₀` by Noether–Deuring.
  let e₂ : (ρ.baseChange K).Equiv ((ind H.subtype σ₀).baseChange K) :=
    e.trans ((f.symm.ind H.subtype).trans (Rep.indBaseChangeEquiv (Rep.of σ₀)).symm)
  have : ((ind H.subtype σ₀).baseChange K).IsSemisimpleRepresentation :=
    e₂.isSemisimpleRepresentation_iff.mp ‹_›
  have : (ind H.subtype σ₀).IsSemisimpleRepresentation :=
    isSemisimpleRepresentation_of_baseChange K _
  obtain ⟨e₃⟩ := nonempty_equiv_of_nonempty_equiv_baseChange ρ (ind H.subtype σ₀) ⟨e₂⟩
  exact not_isWeaklyPrimitive_of_equiv_ind hH hne e₃ h

/-- **Weak primitivity over a splitting field is insensitive to field extensions.** Let `G` be
finite and `k` a field over which, for every subgroup `H` of `G`, every irreducible representation
of `H` is absolutely irreducible. A finite-dimensional semisimple representation `ρ` of `G` over
`k` is weakly primitive if and only if `K ⊗[k] ρ` is, for any field extension `K` of `k`. -/
theorem isWeaklyPrimitive_baseChange_iff (K : Type*) [Field K] [Algebra k K]
    [ρ.IsSemisimpleRepresentation]
    (hsplit : ∀ (H : Subgroup G) (n : ℕ) (τ : Representation k H (Fin n → k)), τ.IsIrreducible →
      τ.IsAbsolutelyIrreducible) :
    (ρ.baseChange K).IsWeaklyPrimitive ↔ ρ.IsWeaklyPrimitive :=
  ⟨.of_baseChange K, .baseChange K hsplit⟩

/-- **Weak primitivity over an algebraic closure is weak primitivity after every finite
extension**, for a finite-dimensional semisimple representation of a finite group `G` over a
field `k` over which, for every subgroup `H` of `G`, every irreducible representation of `H` is
absolutely irreducible. -/
theorem isWeaklyPrimitive_baseChange_algebraicClosure_iff [ρ.IsSemisimpleRepresentation]
    (hsplit : ∀ (H : Subgroup G) (n : ℕ) (τ : Representation k H (Fin n → k)), τ.IsIrreducible →
      τ.IsAbsolutelyIrreducible) :
    (ρ.baseChange (AlgebraicClosure k)).IsWeaklyPrimitive ↔
      ∀ (K : Type u) [Field K] [Algebra k K] [FiniteDimensional k K],
        (ρ.baseChange K).IsWeaklyPrimitive := by
  rw [isWeaklyPrimitive_baseChange_iff _ hsplit]
  exact ⟨fun h K _ _ _ ↦ (isWeaklyPrimitive_baseChange_iff K hsplit).mpr h,
    fun h ↦ (isWeaklyPrimitive_baseChange_iff k hsplit).mp (h k)⟩

end Field

end Representation
