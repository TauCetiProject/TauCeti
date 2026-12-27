/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.FinitePresentation
public import TauCeti.RingTheory.Perfect.Colimit
import TauCeti.RingTheory.Perfect.IsPRadical.FinitePresentation

/-!
# Perfectly finitely presented ring maps

Let `p` be a prime. A map `g : B →+* A` of perfect rings in which `p` vanishes is *perfectly
finitely presented* if `A` is the perfection of a finitely presented `B`-algebra `A₀`, called a
*model* of `A` (Bhatt–Scholze 2017, Definition 3.10). For instance the perfection of a polynomial
ring in finitely many variables over a perfect ring `B` is perfectly finitely presented over `B`,
although it is usually not finitely generated.

The perfection of `A₀` is the unique perfect ring with a `p`-radical map from `A₀` (Mathlib's
`IsPRadical`), so we define `RingHom.PerfectlyFinitePresentation g p` by the existence of a
factorization of `g` into a finitely presented map and a `p`-radical one. This form makes no
reference to a construction of the perfection, and it is the affine case of the description of a
perfectly finitely presented morphism as a universal homeomorphism followed by a finitely presented
morphism. The prime `p` is an explicit argument, as in `IsPRadical`: it cannot be recovered from the
rings when they are zero.

Perfectly finitely presented maps are stable under composition and base change. Neither statement
needs the rings to be perfect. When `A`, `B` and `B'` are perfect, `B' ⊗[B] A` is perfect by
`Algebra.TensorProduct.perfectRing`, so base change stays within perfect rings.

## Main definitions

* `RingHom.PerfectlyFinitePresentation g p`: `g` is perfectly finitely presented.

## Main results

* `RingHom.perfectlyFinitePresentation_iff_exists_colimitPerfection`: for a perfect ring `A` in
  which `p = 0`, the map `g : B →+* A` is perfectly finitely presented exactly when `A` is
  isomorphic over `B` to the colimit perfection of a finitely presented `B`-algebra.
* `RingHom.FinitePresentation.perfectlyFinitePresentation`: finitely presented ring maps are
  perfectly finitely presented.
* `RingHom.PerfectlyFinitePresentation.comp`: stability under composition.
* `RingHom.PerfectlyFinitePresentation.of_isPushout`: stability under base change.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 3.10 and Proposition 3.11.
-/

public section

open scoped TensorProduct

universe u v w

namespace RingHom

variable {B : Type u} {A : Type v} [CommRing B] [CommRing A] {g : B →+* A} {p : ℕ}

/-- A ring map `g : B →+* A` is *perfectly finitely presented* if it factors as a finitely
presented map `B →+* A₀` followed by a `p`-radical map `A₀ →+* A`. The notion is meant for perfect
rings `A` and `B` in which the prime `p` vanishes; then `A` is the colimit perfection of `A₀`
(`RingHom.perfectlyFinitePresentation_iff_exists_colimitPerfection`), and `A₀` is called a *model*
of `A`. Bhatt–Scholze 2017, Definition 3.10. -/
def PerfectlyFinitePresentation (g : B →+* A) (p : ℕ) : Prop :=
  ∃ (A₀ : Type u) (_ : CommRing A₀) (g₀ : B →+* A₀) (φ : A₀ →+* A),
    g₀.FinitePresentation ∧ IsPRadical φ p ∧ φ.comp g₀ = g

/-- The definition of a perfectly finitely presented ring map: a finitely presented map followed by
a `p`-radical one. -/
theorem perfectlyFinitePresentation_iff_exists_isPRadical :
    g.PerfectlyFinitePresentation p ↔
      ∃ (A₀ : Type u) (_ : CommRing A₀) (g₀ : B →+* A₀) (φ : A₀ →+* A),
        g₀.FinitePresentation ∧ IsPRadical φ p ∧ φ.comp g₀ = g :=
  .rfl

namespace PerfectlyFinitePresentation

/-- A finitely presented map `B →+* A₀` followed by a `p`-radical map is perfectly finitely
presented. The ring `A₀` may live in any universe. -/
theorem of_isPRadical {A₀ : Type w} [CommRing A₀] {g₀ : B →+* A₀} (hg₀ : g₀.FinitePresentation)
    (φ : A₀ →+* A) [IsPRadical φ p] : (φ.comp g₀).PerfectlyFinitePresentation p := by
  algebraize [g₀]
  obtain ⟨n, I, e, hI⟩ := Algebra.FinitePresentation.iff.mp ‹Algebra.FinitePresentation B A₀›
  have : IsPRadical (e : (MvPolynomial (Fin n) B ⧸ I) →+* A₀) p := .of_bijective p e.bijective
  refine ⟨_, inferInstance, algebraMap B (MvPolynomial (Fin n) B ⧸ I),
    φ.comp (e : (MvPolynomial (Fin n) B ⧸ I) →+* A₀),
    finitePresentation_algebraMap.mpr (.quotient hI), .trans _ _ p, ?_⟩
  rw [RingHom.comp_assoc]
  exact congrArg φ.comp e.toAlgHom.comp_algebraMap

/-- A perfectly finitely presented map followed by a `p`-radical map is perfectly finitely
presented. -/
theorem comp_isPRadical {C : Type w} [CommRing C] (hg : g.PerfectlyFinitePresentation p)
    (φ : A →+* C) [IsPRadical φ p] : (φ.comp g).PerfectlyFinitePresentation p := by
  obtain ⟨A₀, _, g₀, ψ, hg₀, _, rfl⟩ := hg
  exact ⟨A₀, _, g₀, φ.comp ψ, hg₀, .trans _ _ p, rfl⟩

/-- A finitely presented map followed by a perfectly finitely presented map is perfectly finitely
presented. -/
theorem comp_finitePresentation {C : Type w} [CommRing C] (hg : g.PerfectlyFinitePresentation p)
    {h : C →+* B} (hh : h.FinitePresentation) : (g.comp h).PerfectlyFinitePresentation p := by
  obtain ⟨A₀, _, g₀, φ, hg₀, _, rfl⟩ := hg
  exact of_isPRadical (hg₀.comp hh) φ

/-- A finitely presented ring map is perfectly finitely presented. -/
theorem _root_.RingHom.FinitePresentation.perfectlyFinitePresentation (hg : g.FinitePresentation) :
    g.PerfectlyFinitePresentation p :=
  of_isPRadical hg (RingHom.id A)

/-- Being perfectly finitely presented is invariant under isomorphisms of the source and of the
target. -/
theorem respectsIso (p : ℕ) :
    RespectsIso fun {_ _ : Type u} _ _ f ↦ f.PerfectlyFinitePresentation p :=
  ⟨fun _ e hf ↦
    have : IsPRadical e.toRingHom p := .of_bijective p e.bijective
    hf.comp_isPRadical e.toRingHom,
  fun _ e hf ↦ hf.comp_finitePresentation (.of_surjective _ e.surjective <| by
    simpa using! Submodule.fg_bot)⟩

/-- If `p = 0` in the target of a perfectly finitely presented map, then it has a model in which
`p = 0`. -/
theorem exists_natCast_eq_zero (hg : g.PerfectlyFinitePresentation p) (hA : (p : A) = 0) :
    ∃ (A₀ : Type u) (_ : CommRing A₀) (g₀ : B →+* A₀) (φ : A₀ →+* A),
      (p : A₀) = 0 ∧ g₀.FinitePresentation ∧ IsPRadical φ p ∧ φ.comp g₀ = g := by
  obtain ⟨A₀, _, g₀, φ, hg₀, hφ, rfl⟩ := hg
  obtain rfl | hp := eq_or_ne p 0
  · exact ⟨A₀, _, g₀, φ, Nat.cast_zero, hg₀, hφ, rfl⟩
  have : NeZero p := ⟨hp⟩
  -- The map `φ` factors through the finitely presented algebra `A₀ / p`.
  let I : Ideal A₀ := .span {(p : A₀)}
  let ψ : A₀ ⧸ I →+* A := Ideal.Quotient.lift I φ fun a ha ↦ by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    rw [map_mul, map_natCast, hA, zero_mul]
  have hψ : ψ.comp (Ideal.Quotient.mk I) = φ := Ideal.Quotient.lift_comp_mk I φ _
  have : IsPRadical (ψ.comp (Ideal.Quotient.mk I)) p := hψ ▸ hφ
  refine ⟨A₀ ⧸ I, inferInstance, (Ideal.Quotient.mk I).comp g₀, ψ,
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self (p : A₀)), ?_, ?_, ?_⟩
  · refine hg₀.comp_surjective Ideal.Quotient.mk_surjective ?_
    rw [Ideal.mk_ker]
    exact Submodule.fg_span_singleton _
  · refine .of_comp (Ideal.Quotient.mk I) ψ fun x ↦ ⟨0, ?_⟩
    simpa using Ideal.Quotient.mk_surjective x
  · rw [← RingHom.comp_assoc, hψ]

/-- **Perfectly finitely presented maps are stable under composition**, if the prime `p` vanishes in
the last ring. None of the rings has to be perfect. Bhatt–Scholze 2017, Proposition 3.11. -/
theorem comp [Fact p.Prime] {C : Type w} [CommRing C] {h : A →+* C}
    (hh : h.PerfectlyFinitePresentation p) (hg : g.PerfectlyFinitePresentation p)
    (hC : (p : C) = 0) : (h.comp g).PerfectlyFinitePresentation p := by
  obtain ⟨A₀, _, g₀, φ, hg₀, _, rfl⟩ := hg
  obtain ⟨C₀, _, h₀, ψ, hC₀, hh₀, _, rfl⟩ := hh.exists_natCast_eq_zero hC
  -- A model of `C₀` over `A₀` is one of `C` over `B`.
  obtain ⟨D, _, j, f, hj, _, hfj⟩ := IsPRadical.exists_finitePresentation_comp_eq φ hh₀ hC₀
  refine ⟨D, _, j.comp g₀, ψ.comp f, hj.comp hg₀, .trans _ _ p, ?_⟩
  rw [RingHom.comp_assoc, ← RingHom.comp_assoc g₀, hfj, RingHom.comp_assoc, RingHom.comp_assoc]

/-- **Perfectly finitely presented maps are stable under base change.** Let `A' = B' ⊗[B] A` be a
pushout of rings in which the prime `p` vanishes, for instance because `p = 0` in `B'`. If `B → A`
is perfectly finitely presented, then so is `B' → A'`. None of the rings has to be perfect.
Bhatt–Scholze 2017, Proposition 3.11. -/
theorem of_isPushout [Fact p.Prime] (B : Type u) (A : Type v) {B' A' : Type*} [CommRing B]
    [CommRing A] [CommRing B'] [CommRing A'] [Algebra B A] [Algebra B B'] [Algebra B A']
    [Algebra A A'] [Algebra B' A'] [IsScalarTower B A A'] [IsScalarTower B B' A']
    [Algebra.IsPushout B A B' A'] (hg : (algebraMap B A).PerfectlyFinitePresentation p)
    (h : (p : A') = 0) : (algebraMap B' A').PerfectlyFinitePresentation p := by
  obtain ⟨A₀, _, g₀, φ, hg₀, hφ, hφg₀⟩ := hg
  algebraize [g₀, φ, (algebraMap A A').comp φ]
  have : IsScalarTower B A₀ A := .of_algebraMap_eq' hφg₀.symm
  have : IsScalarTower B A₀ A' := .to₁₂₄ B A₀ A A'
  -- The base change `S = B' ⊗[B] A₀` of a model `A₀` of `A` is a model of `A'`.
  let S := B' ⊗[B] A₀
  let : Algebra A₀ S := Algebra.TensorProduct.rightAlgebra
  let ψ : S →ₐ[B'] A' :=
    Algebra.TensorProduct.lift (Algebra.ofId B' A') (IsScalarTower.toAlgHom B A₀ A') fun _ _ ↦
      .all _ _
  let := ψ.toRingHom.toAlgebra
  have : IsScalarTower B' S A' := .of_algebraMap_eq fun x ↦ (ψ.commutes x).symm
  have : IsScalarTower B S A' := .to₁₃₄ B B' S A'
  have : IsScalarTower A₀ S A' := .of_algebraMap_eq fun x ↦ by
    simp [S, ψ, RingHom.algebraMap_toAlgebra]
  have : Algebra.IsPushout A₀ A S A' := (Algebra.IsPushout.comp_iff B A₀ B' S).1 ‹_›
  have : IsPRadical (algebraMap A₀ A) p := hφ
  have : IsPRadical (algebraMap S A') p := .of_isPushout A₀ A h
  rw [IsScalarTower.algebraMap_eq B' S A']
  exact of_isPRadical (finitePresentation_algebraMap.2 inferInstance) _

end PerfectlyFinitePresentation

/-- **A map to a perfect ring is perfectly finitely presented exactly when the target is the
perfection of a finitely presented algebra.** The prime `p` need not vanish in the source `B`.
Bhatt–Scholze 2017, Definition 3.10. -/
theorem perfectlyFinitePresentation_iff_exists_colimitPerfection [Fact p.Prime]
    [PerfectRing A p] (hA : (p : A) = 0) :
    g.PerfectlyFinitePresentation p ↔ ∃
      (A₀ : Type u) (_ : CommRing A₀) (hA₀ : (p : A₀) = 0)
      (g₀ : B →+* A₀) (e : TauCeti.ColimitPerfection A₀ p hA₀ ≃+* A),
      g₀.FinitePresentation ∧
        (e : _ →+* A).comp ((TauCeti.ColimitPerfection.of A₀ p hA₀).comp g₀) = g := by
  constructor
  · intro hg
    obtain ⟨A₀, _, g₀, φ, hA₀, hg₀, _, rfl⟩ := hg.exists_natCast_eq_zero hA
    exact ⟨A₀, _, hA₀, g₀, TauCeti.ColimitPerfection.equivOfIsPRadical hA₀ φ, hg₀,
      RingHom.ext fun x ↦ TauCeti.ColimitPerfection.equivOfIsPRadical_of φ (g₀ x)⟩
  · rintro ⟨A₀, _, hA₀, g₀, e, hg₀, rfl⟩
    have : IsPRadical (e : TauCeti.ColimitPerfection A₀ p hA₀ →+* A) p :=
      .of_bijective p e.bijective
    exact (PerfectlyFinitePresentation.of_isPRadical hg₀ _).comp_isPRadical _

end RingHom
