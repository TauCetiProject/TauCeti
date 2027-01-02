/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.ArthurHom.LGroup
public import TauCeti.Topology.Algebra.Module.FGContinuous.Basic
import TauCeti.Algebra.AlgebraicGroup.CondensedFamily
import TauCeti.RingTheory.FiniteType.AlgHom

/-!
# FG-continuity of Arthur homomorphisms

Let `R` be a topological ring and `k` a commutative `R`-algebra without a topology, in practice
`R = ℚ_ℓ` and `k` an algebraic closure of `ℚ_ℓ`. Let `W` be a topological monoid and `ψ` an Arthur
homomorphism with values in the L-group `G(k) ⋊ Q`. We say that `ψ` is *FG-continuous* on `W` if,
for every function `h` on `G`, the function `w ↦ h(ψ(w))`, where `h` is applied to the
`G(k)`-coordinate, has values in a finitely generated `R`-submodule of `k` and is continuous for the
module topology of this submodule (`TauCeti.FGContinuous`).

The submodule depends on `h`, but it is the same for all of `W`. Fargues and Scholze, and
`Representation.IsFGContinuous`, only ask for such a submodule on each compact subset of `W`. For a
general ring `R` the condition used here is stronger. For example, the homomorphism from the
discrete group `ℤ` to `𝔾ₘ(ℚ_ℓ)` with `1 ↦ ℓ` satisfies the condition on compact subsets for
`R = ℤ_ℓ`, but its values are unbounded, so it is not FG-continuous over `ℤ_ℓ` in the present sense.

For a field `R` over which `k` is algebraic, FG-continuity expresses that `ψ` is continuous with a
finite coefficient model on `W`. Suppose that `G` has a model over `R`, with coordinate ring
`A ⊆ H` of finite type over `R`. Then there is one finite extension `E` of `R` in `k` such that all
the `G(k)`-coordinates of the values of `ψ` on `W` are `E`-points of the model
(`TauCeti.Langlands.LArthurHom.IsFGContinuous.exists_finiteDimensional`). No model is chosen in the
definition.

## Main definitions

* `TauCeti.Langlands.LArthurHom.IsFGContinuous`: FG-continuity on `W`.

## Main results

* `TauCeti.Langlands.LArthurHom.IsFGContinuous.exists_finiteDimensional`: the field of definition of
  the values is a finite extension.
* `TauCeti.Langlands.LArthurHom.isFGContinuous_smul_iff`: invariance under conjugation by `G(k)`.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §1.2.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.1, for
  the notion of an FG-continuous function.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct Matrix.SpecialLinearGroup TauCeti.CommHopfAlgCat WithConv
open scoped MatrixGroups

namespace TauCeti.Langlands.LArthurHom

universe u

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {Q : Type*} [Group Q]
  {ρ : Q →* Aut H} {W : Type*} [Monoid W] [TopologicalSpace W]

section Def

variable {η : W →* Q} (R : Type*) [CommRing R] [TopologicalSpace R] [Algebra R k]

/-- An Arthur homomorphism `ψ` is **FG-continuous** over `R` on `W` if each coordinate function of
`G`, applied to the `G(k)`-coordinate of `ψ(w)`, is an FG-continuous function of `w`. The condition
is on all of `W` and not only on its compact subsets, unlike that of
`Representation.IsFGContinuous`. -/
def IsFGContinuous (ψ : LArthurHom ρ η) : Prop :=
  ∀ h : H, FGContinuous R fun w ↦ (ψ.weil w).left.ofConv h

variable {R}

/-- The definition of FG-continuity by coordinate functions. -/
theorem isFGContinuous_iff {ψ : LArthurHom ρ η} :
    ψ.IsFGContinuous R ↔ ∀ h : H, FGContinuous R fun w ↦ (ψ.weil w).left.ofConv h :=
  .rfl

/-- FG-continuity is preserved by restriction along a continuous homomorphism. -/
theorem IsFGContinuous.comp {ψ : LArthurHom ρ η} (hψ : ψ.IsFGContinuous R) {W' : Type*} [Monoid W']
    [TopologicalSpace W'] {f : W' →* W} (hf : Continuous f) : (ψ.comp f).IsFGContinuous R :=
  fun h ↦ by simpa using (hψ h).comp hf

end Def

section Model

/-- **The finite coefficient model.** Let `k` be an algebraic extension of a topological field `K₀`,
and let `A` be a `K₀`-subalgebra of finite type of the coordinate ring of `G`, for instance the
coordinate ring of a model of `G` over `K₀`. If `ψ` is FG-continuous over `K₀`, then there is a
finite extension `E` of `K₀` in `k` such that every function in `A` has values in `E` at the
`G(k)`-coordinates of all `ψ(w)`. -/
theorem IsFGContinuous.exists_finiteDimensional {k : Type u} [Field k]
    {H : _root_.CommHopfAlgCat.{u} k} {ρ : Q →* Aut H} {η : W →* Q} {ψ : LArthurHom ρ η}
    {K₀ : Type*} [Field K₀] [TopologicalSpace K₀] [Algebra K₀ k] [Algebra.IsAlgebraic K₀ k]
    [Algebra K₀ H] [IsScalarTower K₀ k H] (hψ : ψ.IsFGContinuous K₀) {A : Subalgebra K₀ H}
    (hA : A.FG) :
    ∃ E : IntermediateField K₀ k, FiniteDimensional K₀ E ∧
      ∀ w, ∀ a ∈ A, (ψ.weil w).left.ofConv a ∈ E := by
  have := A.fg_iff_finiteType.1 hA
  obtain ⟨E, hE, h⟩ := Algebra.FiniteType.exists_finite_subalgebra_forall_mem
    (x := fun w ↦ ((ψ.weil w).left.ofConv.restrictScalars K₀).comp A.val) fun a ↦
      have ⟨N, hmem, hN, _⟩ := fgContinuous_iff.1 (hψ a)
      ⟨N, hN, fun w ↦ by simpa using hmem w⟩
  -- A subalgebra of an algebraic extension is a field. By definition this field and `E` are the
  -- same `K₀`-module, so `hE` says that it is finite-dimensional.
  exact ⟨subalgebraEquivIntermediateField E, hE, fun w a ha ↦ by simpa using h w ⟨a, ha⟩⟩

end Model

section Conj

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [Algebra R k]
  [TopologicalSpace Q] [DiscreteTopology Q] [Finite ρ.range] {η : W →ₜ* Q}
  {ψ : LArthurHom ρ (η : W →* Q)}

/-- FG-continuity is preserved by conjugation by points of `G`, if `W` acts through a continuous
homomorphism to a discrete group and a finite group of automorphisms. -/
theorem IsFGContinuous.smul (hψ : ψ.IsFGContinuous R) (g : WithConv (H →ₐ[k] k)) :
    (g • ψ).IsFGContinuous R := by
  intro h
  have hη : IsLocallyConstant fun w ↦ ρ (η w) :=
    ((IsLocallyConstant.iff_continuous _).2 η.continuous).comp ρ
  have hfin : (Set.range fun w ↦ ρ (η w)).Finite :=
    (Set.toFinite (ρ.range : Set (Aut H))).subset <| by rintro _ ⟨w, rfl⟩; exact ⟨_, rfl⟩
  have h₁ (w : W) : ((g • ψ).weil w).left =
      g * ((ψ.weil w).left * (BialgHom.mapDomain ((ρ (η w))⁻¹).asIso.hom.hom g)⁻¹) := by
    rw [weil_smul_apply, LGroup.conj_inl_left, right_weil, mul_assoc, MonoidHom.coe_ofClass]
  simp only [h₁]
  exact fgContinuous_mul_apply (fun _ ↦ .const _) (fgContinuous_mul_apply hψ fun h ↦
    hη.fgContinuous_apply_of_finite_range hfin
      (F := fun e _ ↦ ((BialgHom.mapDomain (e⁻¹).asIso.hom.hom g)⁻¹).ofConv h) fun _ ↦ .const _) h

/-- Conjugation by a point of `G` does not affect FG-continuity. -/
@[simp]
theorem isFGContinuous_smul_iff (g : WithConv (H →ₐ[k] k)) :
    (g • ψ).IsFGContinuous R ↔ ψ.IsFGContinuous R :=
  ⟨fun h ↦ by simpa using h.smul g⁻¹, fun h ↦ h.smul g⟩

end Conj

end TauCeti.Langlands.LArthurHom
