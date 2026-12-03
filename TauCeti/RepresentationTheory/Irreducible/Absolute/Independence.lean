/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.RepresentationTheory.Irreducible.Absolute
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RingTheory.SimpleModule.Basic
import TauCeti.RingTheory.SimpleModule.Isotypic

/-!
# Independence of absolutely irreducible characters

For pairwise inequivalent absolutely irreducible representations `ρ_1, …, ρ_r` of a monoid `G` over
a field `k`, in Burnside's formulation (`Representation.IsAbsolutelyIrreducible`: the operators
`ρ_i g` span `End_k(V_i)`), the monoid algebra maps onto `∏ i, End_k(V_i)`
(`Representation.exists_forall_asAlgebraHom_eq_of_isAbsolutelyIrreducible`). No condition on `k`
or its characteristic is needed: absolute irreducibility replaces the algebraic closedness used in
`IsSemisimpleModule.exists_forall_lsmul_eq`. Consequently the characters `tr ρ_i` are linearly
independent over `k` (`Representation.linearIndependent_character_of_isAbsolutelyIrreducible`), and
two absolutely irreducible representations with the same character are equivalent
(`Representation.nonempty_equiv_of_character_eq_of_isAbsolutelyIrreducible`), so in particular of
the same dimension, in any characteristic. This is the *Independence of characters* target of
ArithmeticGaloisRepresentations §5.5.

The module-theoretic input is `IsSemisimpleModule.exists_forall_lsmul_eq_of_surjective`: for
finitely many pairwise non-isomorphic simple `A`-modules on each of which `A` acts through all of
`End_k`, `A` maps onto the product. The isotypic projections of the product module, which are
actions of elements of `A` (`IsSemisimpleModule.exists_forall_smul_eq_ite`), separate the factors.

## Main results

* `IsSemisimpleModule.exists_forall_lsmul_eq_of_surjective`: Jacobson density for finitely many
  pairwise non-isomorphic simple modules whose individual action maps are surjective.
* `Representation.IsAbsolutelyIrreducible.isIrreducible`: absolutely irreducible representations
  are irreducible.
* `Representation.exists_forall_asAlgebraHom_eq_of_isAbsolutelyIrreducible`: `k[G]` maps onto
  `∏ i, End_k(V_i)` for pairwise inequivalent absolutely irreducible `ρ_i`.
* `Representation.linearIndependent_character_of_isAbsolutelyIrreducible`: their characters are
  linearly independent over `k`.
* `Representation.nonempty_equiv_of_character_eq_of_isAbsolutelyIrreducible`: absolutely
  irreducible representations with equal characters are equivalent.

## References

* G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group, and
  pseudorepresentations over arbitrary rings*, arXiv:0809.0415v2, Definition-Proposition 2.18,
  p. 32.
-/

public section

open Module

namespace IsSemisimpleModule

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

/-- **Jacobson density for simple modules with surjective action maps.** Let `T_i` be finitely many
pairwise non-isomorphic simple `A`-modules, finite-dimensional over `k`, such that each action map
`A → End_k(T_i)` is surjective. Then `A → ∏ i, End_k(T_i)` is surjective: any family of `k`-linear
endomorphisms is the action of one element. Over an algebraically closed field the surjectivity of
each action map is Burnside's theorem, and this is `IsSemisimpleModule.exists_forall_lsmul_eq`. -/
theorem exists_forall_lsmul_eq_of_surjective {ι : Type*} [Finite ι] {T : ι → Type*}
    [∀ i, AddCommGroup (T i)] [∀ i, Module k (T i)] [∀ i, Module A (T i)]
    [∀ i, IsScalarTower k A (T i)] [∀ i, IsSimpleModule A (T i)] [∀ i, FiniteDimensional k (T i)]
    (hT : Pairwise fun i j => IsEmpty (T i ≃ₗ[A] T j))
    (hs : ∀ i, Function.Surjective (Algebra.lsmul k k (T i) : A →ₐ[k] Module.End k (T i)))
    (f : ∀ i, Module.End k (T i)) : ∃ a : A, ∀ i, Algebra.lsmul k k (T i) a = f i := by
  classical
  cases nonempty_fintype ι
  have : Module.Finite (Module.End A (∀ i, T i)) (∀ i, T i) :=
    Module.Finite.of_restrictScalars_finite k _ _
  choose b hb using fun i => hs i (f i)
  -- The isotypic projections of `∏ j, T_j` are actions of elements `e i`, which separate the
  -- factors.
  choose e he using fun i => exists_forall_smul_eq_ite (R := A) (M := ∀ i, T i) (T i)
  have hδ (i j : ι) (y : T j) : e i • y = if i = j then y else 0 := by
    rw [smul_eq_ite_of_injective (he i) (LinearMap.single A T j) (Pi.single_injective j)]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left ⟨LinearEquiv.refl A _⟩, ite_eq_left rfl]
    · rw [ite_eq_right fun ⟨e⟩ => (hT hij).false e, ite_eq_right hij]
  refine ⟨∑ i, e i * b i, fun j => LinearMap.ext fun x => ?_⟩
  simpa [Finset.sum_smul, mul_smul, hδ] using LinearMap.congr_fun (hb j) x

end IsSemisimpleModule

namespace Representation

variable {k G V W : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

open scoped MonoidAlgebra

/-- The action of `k[G]` on `V` is its action on `ρ.asModule`, transported along
`ρ.asModuleEquiv`. -/
private theorem asAlgebraHom_eq_conj_lsmul (ρ : Representation k G V) (x : k[G]) :
    ρ.asAlgebraHom x = ρ.asModuleEquiv.conj (Algebra.lsmul k k ρ.asModule x) := by
  ext v
  obtain ⟨y, rfl⟩ := ρ.asModuleEquiv.surjective v
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, Algebra.lsmul_coe,
    Representation.asModuleEquiv_map_smul]

/-- **An absolutely irreducible representation exhausts the endomorphisms**: `k[G] → End_k(V)` is
surjective, since its range is the span of the operators `ρ g`. -/
theorem IsAbsolutelyIrreducible.asAlgebraHom_surjective {ρ : Representation k G V}
    (h : ρ.IsAbsolutelyIrreducible) : Function.Surjective ρ.asAlgebraHom := by
  rw [← AlgHom.range_eq_top, ← Algebra.toSubmodule_eq_top, toSubmodule_range_asAlgebraHom]
  exact h.span_range_eq_top

/-- The carrier of an absolutely irreducible representation is finite-dimensional. -/
theorem IsAbsolutelyIrreducible.finiteDimensional {ρ : Representation k G V}
    (h : ρ.IsAbsolutelyIrreducible) : FiniteDimensional k V :=
  Module.finite_of_finrank_pos h.finrank_pos

/-- **Absolutely irreducible representations are irreducible.** -/
theorem IsAbsolutelyIrreducible.isIrreducible {ρ : Representation k G V}
    (h : ρ.IsAbsolutelyIrreducible) : ρ.IsIrreducible :=
  have : Nontrivial V := Module.nontrivial_of_finrank_pos h.finrank_pos
  isIrreducible_of_asAlgebraHom_surjective ρ h.asAlgebraHom_surjective

/-- The action of `k[G]` on `ρ.asModule` exhausts its endomorphisms when `ρ` is absolutely
irreducible. -/
private theorem IsAbsolutelyIrreducible.lsmul_surjective {ρ : Representation k G V}
    (h : ρ.IsAbsolutelyIrreducible) :
    Function.Surjective (Algebra.lsmul k k ρ.asModule : k[G] →ₐ[k] Module.End k ρ.asModule) := by
  intro T
  obtain ⟨a, ha⟩ := h.asAlgebraHom_surjective (ρ.asModuleEquiv.conj T)
  refine ⟨a, ρ.asModuleEquiv.conj.injective ?_⟩
  rw [← asAlgebraHom_eq_conj_lsmul, ha]

/-- **Jacobson density for absolutely irreducible representations.** For finitely many pairwise
inequivalent absolutely irreducible representations `ρ i` of a monoid over any field, the monoid
algebra maps onto `∏ i, End_k(V i)`: every family of endomorphisms is the action of one element
of `k[G]`. -/
theorem exists_forall_asAlgebraHom_eq_of_isAbsolutelyIrreducible {ι : Type*} [Finite ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i, Representation k G (V i)) (hρ : ∀ i, (ρ i).IsAbsolutelyIrreducible)
    (h : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j))) (f : ∀ i, Module.End k (V i)) :
    ∃ a : k[G], ∀ i, (ρ i).asAlgebraHom a = f i := by
  have (i : ι) : (ρ i).IsIrreducible := (hρ i).isIrreducible
  have (i : ι) : FiniteDimensional k (V i) := (hρ i).finiteDimensional
  have hT : Pairwise fun i j ↦ IsEmpty ((ρ i).asModule ≃ₗ[k[G]] (ρ j).asModule) :=
    fun i j hij ↦ ⟨fun e ↦ (h hij).false (TauCeti.Representation.nonempty_equiv_iff.mpr ⟨e⟩).some⟩
  obtain ⟨a, ha⟩ := IsSemisimpleModule.exists_forall_lsmul_eq_of_surjective (k := k) hT
    (fun i ↦ (hρ i).lsmul_surjective) fun i ↦ (ρ i).asModuleEquiv.symm.conj (f i)
  refine ⟨a, fun i ↦ ?_⟩
  rw [asAlgebraHom_eq_conj_lsmul, ha i]
  ext v
  simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]

/-- A relation among characters extends linearly to the traces of all elements of `k[G]`. -/
private theorem sum_mul_trace_asAlgebraHom_eq_zero {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i))
    (s : Finset ι) (c : ι → k) (hc : ∑ i ∈ s, c i • (ρ i).character = 0) (x : k[G]) :
    ∑ i ∈ s, c i * LinearMap.trace k (V i) ((ρ i).asAlgebraHom x) = 0 := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    simpa [Representation.asAlgebraHom_of, Representation.character] using congrFun hc g
  | add x y hx hy => simp only [map_add, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
  | smul r x hx =>
    simp only [map_smul, smul_eq_mul, mul_left_comm (c _), ← Finset.mul_sum, hx, mul_zero]

/-- Representations with equal characters have equal traces on all of `k[G]`. -/
private theorem trace_asAlgebraHom_eq_of_character_eq {ρ : Representation k G V}
    {σ : Representation k G W} (h : ρ.character = σ.character) (x : k[G]) :
    LinearMap.trace k V (ρ.asAlgebraHom x) = LinearMap.trace k W (σ.asAlgebraHom x) := by
  induction x using MonoidAlgebra.induction_on with
  | of g => simpa [Representation.asAlgebraHom_of, Representation.character] using congrFun h g
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul r x hx => simp only [map_smul, hx]

/-- A rank-one idempotent endomorphism of a nonzero finite-dimensional space, of trace one. -/
private theorem exists_trace_eq_one [FiniteDimensional k V] [Nontrivial V] :
    ∃ E : Module.End k V, LinearMap.trace k V E = 1 := by
  let B := Module.finBasis k V
  let i₀ : Fin (finrank k V) := ⟨0, finrank_pos⟩
  exact ⟨(B.coord i₀).smulRight (B i₀), by simp [B, LinearMap.trace_smulRight]⟩

/-- **Characters of absolutely irreducible representations are linearly independent.** Over any
field, the characters of pairwise inequivalent absolutely irreducible representations of a monoid
are linearly independent. Over an algebraically closed field this is
`TauCeti.linearIndependent_character`. -/
theorem linearIndependent_character_of_isAbsolutelyIrreducible {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i))
    (hρ : ∀ i, (ρ i).IsAbsolutelyIrreducible)
    (h : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j))) :
    LinearIndependent k fun i ↦ (ρ i).character := by
  classical
  rw [linearIndependent_iff']
  intro s c hc j hj
  have : FiniteDimensional k (V j) := (hρ j).finiteDimensional
  have : Nontrivial (V j) := Module.nontrivial_of_finrank_pos (hρ j).finrank_pos
  obtain ⟨E, hE⟩ := exists_trace_eq_one (k := k) (V := V j)
  -- An element of `k[G]` acting as `E` on `V j` and as zero on the other `V i`, `i ∈ s`.
  obtain ⟨a, ha⟩ := exists_forall_asAlgebraHom_eq_of_isAbsolutelyIrreducible (ι := s)
    (fun i ↦ ρ i) (fun i ↦ hρ i) (fun i i' hii' ↦ h (Subtype.coe_ne_coe.mpr hii'))
    (Pi.single ⟨j, hj⟩ E : ∀ i : s, Module.End k (V i))
  have hrel := sum_mul_trace_asAlgebraHom_eq_zero ρ s c hc a
  rw [Finset.sum_eq_single_of_mem j hj fun i hi hij => by
    rw [ha ⟨i, hi⟩, Pi.single_eq_of_ne fun h' => hij (congrArg Subtype.val h'), map_zero,
      mul_zero]] at hrel
  simpa [ha ⟨j, hj⟩, hE] using hrel

/-- **Absolutely irreducible representations are determined by their characters.** Over any field,
in any characteristic, two absolutely irreducible representations of a monoid with the same
character are equivalent. -/
theorem nonempty_equiv_of_character_eq_of_isAbsolutelyIrreducible {ρ : Representation k G V}
    {σ : Representation k G W} (hρ : ρ.IsAbsolutelyIrreducible) (hσ : σ.IsAbsolutelyIrreducible)
    (h : ρ.character = σ.character) : Nonempty (ρ.Equiv σ) := by
  by_contra hne
  have : ρ.IsIrreducible := hρ.isIrreducible
  have : σ.IsIrreducible := hσ.isIrreducible
  have : FiniteDimensional k V := hρ.finiteDimensional
  have : FiniteDimensional k W := hσ.finiteDimensional
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hρ.finrank_pos
  have hT : IsEmpty (ρ.asModule ≃ₗ[k[G]] σ.asModule) :=
    ⟨fun e ↦ hne (TauCeti.Representation.nonempty_equiv_iff.mpr ⟨e⟩)⟩
  obtain ⟨E, hE⟩ := exists_trace_eq_one (k := k) (V := V)
  -- An element `e * b` acting by `E` on `ρ` and by zero on `σ`.
  have : Module.Finite (Module.End k[G] (ρ.asModule × σ.asModule)) (ρ.asModule × σ.asModule) :=
    Module.Finite.of_restrictScalars_finite k _ _
  obtain ⟨e, he⟩ := IsSemisimpleModule.exists_forall_smul_eq_ite (R := k[G])
    (M := ρ.asModule × σ.asModule) ρ.asModule
  have hl (y : ρ.asModule) : e • y = y := by
    rw [IsSemisimpleModule.smul_eq_ite_of_injective he (LinearMap.inl _ _ _)
      LinearMap.inl_injective, ite_eq_left ⟨LinearEquiv.refl _ _⟩]
  have hr (y : σ.asModule) : e • y = 0 := by
    rw [IsSemisimpleModule.smul_eq_ite_of_injective he (LinearMap.inr _ _ _)
      LinearMap.inr_injective, ite_eq_right fun ⟨f⟩ ↦ hT.false f]
  obtain ⟨b, hb⟩ := hρ.asAlgebraHom_surjective E
  have hρe : ρ.asAlgebraHom (e * b) = E := LinearMap.ext fun v ↦ by
    simp only [map_mul, mul_apply_eq_comp, asAlgebraHom_eq_conj_lsmul ρ e,
      LinearEquiv.conj_apply_apply, Algebra.lsmul_coe, hl, LinearEquiv.apply_symm_apply, hb]
  have hσe : σ.asAlgebraHom (e * b) = 0 := LinearMap.ext fun w ↦ by
    simp only [map_mul, mul_apply_eq_comp, asAlgebraHom_eq_conj_lsmul σ e,
      LinearEquiv.conj_apply_apply, Algebra.lsmul_coe, hr, map_zero, LinearMap.zero_apply]
  have htr := trace_asAlgebraHom_eq_of_character_eq h (e * b)
  rw [hρe, hσe, hE, map_zero] at htr
  exact one_ne_zero htr

end Representation
