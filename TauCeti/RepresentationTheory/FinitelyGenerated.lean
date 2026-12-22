/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Stabilizer
public import TauCeti.RepresentationTheory.Intertwining.DirectSum
import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.RepresentationTheory.OfMulAction.Coset.Lift
import TauCeti.RepresentationTheory.Rep.DirectSum.AsModule

/-!
# Finitely generated representations

A representation `ρ` of a monoid `G` on an `A`-module `V` is *finitely generated* when `V` is a
finitely generated module over the group algebra `A[G]`, that is
`Module.Finite A[G] ρ.asModule`. This file proves that finite generation passes to quotients and
to finite direct sums, and that a permutation representation `A[X]` with finitely many orbits,
such as `A[G ⧸ U]` on the cosets of a subgroup, is finitely generated. Conversely, generators
`v_i` of a finitely generated representation give a surjection from `⊕_{i < n} A[G ⧸ U_i]`
through the coset lifts `g U_i ↦ ρ g v_i` (`Representation.cosetLift`), for any subgroups `U_i`
fixing `v_i`.

## Main results

* `Representation.finite_asModule_of_surjective`: finite generation passes to quotients.
* `Representation.finite_asModule_comp_of_finite_image`: finite generation passes to the restriction
  along `f : H →* G` if `G = f(H) C` and each vector has finitely many translates by `C`.
* `Representation.finite_asModule_directSum`: a finite direct sum of finitely generated
  representations is finitely generated.
* `Representation.finite_asModule_ofMulAction`: a permutation representation `A[X]` with finitely
  many `G`-orbits on `X` is finitely generated; in particular so is `A[G ⧸ U]`.
* `Representation.span_biUnion_range_apply_eq_top`: the translates of a generating set over `A[G]`
  span the representation over `A`.
* `Representation.IntertwiningMap.surjective_of_span_eq_top`: an intertwiner is surjective
  if its range contains a generating family of the target.
* `Representation.IntertwiningMap.directSumToModule_surjective_of_span_eq_top`: intertwining
  maps whose ranges contain a generating family of `V` give a surjection from their direct sum.
* `Representation.exists_surjective_of_finite_asModule`: a finitely generated representation
  whose vectors are fixed by subgroups satisfying `P` is a quotient of `⊕_{i < n} A[G ⧸ U_i]`
  with each `U_i` satisfying `P`.
-/

public section

open scoped MonoidAlgebra

namespace Representation

variable {A G V W : Type*} [CommSemiring A] [Monoid G]
  [AddCommMonoid V] [Module A V] [AddCommMonoid W] [Module A W]
  {ρ : Representation A G V} {σ : Representation A G W}

/-- **The translates of generators span.** If a set `T` generates `V` over `A[G]`, then the
translates `ρ g v`, `v ∈ T`, span `V` over `A`. -/
theorem span_biUnion_range_apply_eq_top (ρ : Representation A G V) {T : Set ρ.asModule}
    (hT : Submodule.span A[G] T = ⊤) :
    Submodule.span A (⋃ v ∈ T, Set.range fun g ↦ ρ g (ρ.asModuleEquiv v)) = ⊤ := by
  -- The span is stable under `G`, so it is a submodule over `A[G]`, and it contains `T`.
  let W : Subrepresentation ρ :=
    { toSubmodule := Submodule.span A (⋃ v ∈ T, Set.range fun g ↦ ρ g (ρ.asModuleEquiv v))
      apply_mem_toSubmodule := fun g w hw ↦ by
        refine (Submodule.map_span_le (ρ g) _ _).2 (fun x hx ↦ ?_) (Submodule.mem_map_of_mem hw)
        simp only [Set.mem_iUnion, Set.mem_range] at hx
        obtain ⟨v, hv, g', rfl⟩ := hx
        refine Submodule.subset_span (Set.mem_biUnion hv ⟨g * g', ?_⟩)
        exact LinearMap.congr_fun (map_mul ρ g g') (ρ.asModuleEquiv v) }
  -- Membership in `W.asSubmodule` is membership in `W`: the module `ρ.asModule` is a type synonym
  -- of `V`, and `ρ.asModuleEquiv` is the identity map.
  have hW : ⊤ ≤ W.asSubmodule := hT ▸ Submodule.span_le.2 fun v hv ↦
    Subrepresentation.mem_asSubmodule_iff.2 <| Submodule.subset_span <|
      Set.mem_biUnion hv ⟨1, LinearMap.congr_fun (map_one ρ) (ρ.asModuleEquiv v)⟩
  exact eq_top_iff.2 fun w _ ↦
    (Subrepresentation.mem_asSubmodule_iff (σ := W) (v := w)).1 (hW Submodule.mem_top)

/-- **Finite generation passes to quotients.** -/
theorem finite_asModule_of_surjective [Module.Finite A[G] ρ.asModule] (f : IntertwiningMap ρ σ)
    (hf : Function.Surjective f) : Module.Finite A[G] σ.asModule :=
  Module.Finite.of_surjective (IntertwiningMap.equivLinearMapAsModule ρ σ f)
    ((IntertwiningMap.equivLinearMapAsModule_surjective_iff f).2 hf)

variable (ρ) in
/-- **Finite generation along a homomorphism.** Let `f : H →* G` and let `C` be a subset of `G` such
that each `g` is a product `f h * c` with `c ∈ C`. Suppose that each vector has finitely many
translates by `C`. If `ρ` is finitely generated over `A[G]`, then its restriction along `f` is
finitely generated over `A[H]`, by the `C`-translates of the generators. -/
theorem finite_asModule_comp_of_finite_image {H : Type*} [Monoid H] (f : H →* G) {C : Set G}
    (hC : ∀ g, ∃ h, ∃ c ∈ C, f h * c = g) (hfin : ∀ v, ((fun c ↦ ρ c v) '' C).Finite)
    [Module.Finite A[G] ρ.asModule] : Module.Finite A[H] (asModule (ρ.comp f)) := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A[G]) (M := ρ.asModule)
  let σ : Representation A H V := ρ.comp f
  let T : Set σ.asModule := σ.asModuleEquiv.symm ''
    ⋃ v ∈ (s : Set ρ.asModule), (fun c ↦ ρ c (ρ.asModuleEquiv v)) '' C
  have hT : T.Finite := (s.finite_toSet.biUnion fun v _ ↦ hfin _).image _
  -- All `G`-translates of an element of the `A[G]`-span of `s` lie in the `A[H]`-span of `T`.
  have key : ∀ x ∈ Submodule.span A[G] (s : Set ρ.asModule), ∀ g : G,
      σ.asModuleEquiv.symm (ρ g (ρ.asModuleEquiv x)) ∈ Submodule.span A[H] T := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem v hv =>
      intro g
      obtain ⟨h, c, hc, rfl⟩ := hC g
      have e : ρ (f h * c) (ρ.asModuleEquiv v) = σ h (ρ c (ρ.asModuleEquiv v)) := by
        rw [map_mul, mul_apply_eq_comp, MonoidHom.comp_apply]
      rw [e, asModuleEquiv_symm_map_rho]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, Set.mem_biUnion hv ⟨c, hc, rfl⟩, rfl⟩)
    | zero => intro g; simp only [map_zero, zero_mem]
    | add x y _ _ hx hy => intro g; simpa only [map_add] using add_mem (hx g) (hy g)
    | smul r x _ hx =>
      intro g
      induction r using MonoidAlgebra.induction_linear with
      | zero => simp only [zero_smul, map_zero, zero_mem]
      | add r r' hr hr' => simpa only [add_smul, map_add] using add_mem hr hr'
      | single a t =>
        have e : ρ g (ρ.asModuleEquiv (MonoidAlgebra.single a t • x)) =
            t • ρ (g * a) (ρ.asModuleEquiv x) := by
          rw [asModuleEquiv_map_smul, asAlgebraHom_single, LinearMap.smul_apply, map_smul, map_mul,
            mul_apply_eq_comp]
        rw [e, asModuleEquiv_symm_map_smul]
        exact Submodule.smul_mem _ _ (hx _)
  refine ⟨Submodule.fg_def.2 ⟨T, hT, eq_top_iff.2 fun x _ ↦ ?_⟩⟩
  have hx := key (ρ.asModuleEquiv.symm (σ.asModuleEquiv x)) (hs ▸ Submodule.mem_top) 1
  rwa [LinearEquiv.apply_symm_apply, map_one, one_apply_eq_self,
    LinearEquiv.symm_apply_apply] at hx

/-- A finite direct sum of finitely generated representations is finitely generated. -/
instance finite_asModule_directSum {ι : Type*} [Finite ι] {V' : ι → Type*}
    [∀ i, AddCommMonoid (V' i)] [∀ i, Module A (V' i)] (ρ' : ∀ i, Representation A G (V' i))
    [∀ i, Module.Finite A[G] (ρ' i).asModule] : Module.Finite A[G] (directSum ρ').asModule :=
  Module.Finite.equiv (directSumAsModuleEquiv ρ').symm

/-- **A permutation representation with finitely many orbits is finitely generated**: `A[X]` is
generated over `A[G]` by the basis vectors of one point in each `G`-orbit of `X`. -/
instance finite_asModule_ofMulAction {G X : Type*} [Group G] [MulAction G X]
    [Finite (MulAction.orbitRel.Quotient G X)] :
    Module.Finite A[G] (ofMulAction A G X).asModule := by
  set τ := ofMulAction A G X
  set S := Set.range fun q : MulAction.orbitRel.Quotient G X ↦
    τ.asModuleEquiv.symm (MonoidAlgebra.single q.out 1)
  refine ⟨Submodule.fg_def.2 ⟨S, Set.finite_range _, ?_⟩⟩
  suffices h : ∀ y, τ.asModuleEquiv.symm y ∈ Submodule.span A[G] S from
    eq_top_iff.2 fun x _ ↦ by
      have := h (τ.asModuleEquiv x)
      rwa [LinearEquiv.symm_apply_apply] at this
  intro y
  induction y using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add y z hy hz => rw [map_add]; exact add_mem hy hz
  | single x c =>
    obtain ⟨g, hg⟩ : ∃ g : G, g • (Quotient.mk (MulAction.orbitRel G X) x).out = x :=
      MulAction.mem_orbit_iff.1
        (MulAction.orbitRel_apply.1 ((MulAction.orbitRel G X).symm (Quotient.mk_out x)))
    have hx : MonoidAlgebra.single x c =
        c • τ g (MonoidAlgebra.single (Quotient.mk (MulAction.orbitRel G X) x).out 1) := by
      simp [τ, ofMulAction_single, MonoidAlgebra.smul_single, hg]
    rw [hx, asModuleEquiv_symm_map_smul, asModuleEquiv_symm_map_rho]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

/-- A permutation representation `A[G ⧸ U]` on cosets is finitely generated, `G` acting
transitively on `G ⧸ U`. -/
instance finite_asModule_ofMulAction_quotient {G : Type*} [Group G] (U : Subgroup G) :
    Module.Finite A[G] (ofMulAction A G (G ⧸ U)).asModule :=
  have := (MulAction.pretransitive_iff_subsingleton_quotient G (G ⧸ U)).1 inferInstance
  inferInstance

/-- An intertwiner is surjective if its range contains a set of group algebra generators. -/
theorem IntertwiningMap.surjective_of_span_eq_top {ι : Type*} (f : IntertwiningMap σ ρ)
    {s : ι → ρ.asModule} (hs : Submodule.span A[G] (Set.range s) = ⊤)
    (hf : ∀ i, ρ.asModuleEquiv (s i) ∈ Set.range f) : Function.Surjective f := by
  refine (equivLinearMapAsModule_surjective_iff f).1 <|
    LinearMap.surjective_of_span_range_eq_top (equivLinearMapAsModule σ ρ f) hs ?_
  intro i
  obtain ⟨v, hv⟩ := hf i
  refine ⟨σ.asModuleEquiv.symm v, ρ.asModuleEquiv.injective ?_⟩
  rw [asModuleEquiv_apply, equivLinearMapAsModule_apply, asModuleEquiv_symm_apply]
  exact hv

/-- **Maps hitting generators give a surjection from a direct sum.** If the vectors `s i` generate
`V` over `A[G]` and each `s i` lies in the range of an intertwining map `f i : V_i → V`, then the
sum map `⊕_i V_i → V` is surjective. -/
theorem IntertwiningMap.directSumToModule_surjective_of_span_eq_top {ι : Type*} [DecidableEq ι]
    {V' : ι → Type*} [∀ i, AddCommMonoid (V' i)] [∀ i, Module A (V' i)]
    {ρ' : ∀ i, Representation A G (V' i)} (f : ∀ i, IntertwiningMap (ρ' i) ρ)
    {s : ι → ρ.asModule} (hs : Submodule.span A[G] (Set.range s) = ⊤)
    (hf : ∀ i, ρ.asModuleEquiv (s i) ∈ Set.range (f i)) :
    Function.Surjective (directSumToModule f) := by
  apply (directSumToModule f).surjective_of_span_eq_top hs
  intro i
  obtain ⟨v, hv⟩ := hf i
  exact ⟨DirectSum.lof A ι V' i v, (directSumToModule_lof ..).trans hv⟩

/-- **Generators give a surjection from permutation representations.** If `V` is finitely
generated and every vector is fixed by a subgroup satisfying `P`, then `V` is a quotient of
`⊕_{i < n} A[G ⧸ U_i]` for subgroups `U_i` satisfying `P`. -/
theorem exists_surjective_of_finite_asModule {G : Type*} [Group G] {ρ : Representation A G V}
    [Module.Finite A[G] ρ.asModule] {P : Subgroup G → Prop}
    (hP : ∀ v : V, ∃ U : Subgroup G, P U ∧ U ≤ ρ.stabilizer v) :
    ∃ (n : ℕ) (U : Fin n → Subgroup G), (∀ i, P (U i)) ∧
      ∃ f : IntertwiningMap (directSum fun i ↦ ofMulAction A G (G ⧸ U i)) ρ,
        Function.Surjective f := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := A[G]) (M := ρ.asModule)
  choose U hPU hU using fun i : Fin n ↦ hP (ρ.asModuleEquiv (s i))
  refine ⟨n, U, hPU, _, IntertwiningMap.directSumToModule_surjective_of_span_eq_top
    (fun i ↦ ρ.cosetLift _ _ (hU i)) hs fun i ↦ ⟨MonoidAlgebra.single ((1 : G) : G ⧸ U i) 1, ?_⟩⟩
  rw [cosetLift_single, map_one, one_smul, one_apply_eq_self]

end Representation
