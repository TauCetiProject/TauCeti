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
public import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.Algebra.Module.FinitePresentation
import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.RepresentationTheory.OfMulAction.Coset.Lift
import TauCeti.RepresentationTheory.Rep.DirectSum.AsModule

/-!
# Finitely generated representations

A representation `ρ` of a monoid `G` on an `A`-module `V` is *finitely generated* when `V` is a
finitely generated module over the group algebra `A[G]`, that is
`Module.Finite A[G] ρ.asModule`. This file proves that finite generation passes to quotients,
to extensions and to finite direct sums, and that a permutation representation `A[X]` with
finitely many orbits, such as `A[G ⧸ U]` on the cosets of a subgroup, is finitely generated.
Conversely, generators `v_i` of a finitely generated representation give a surjection from
`⊕_{i < n} A[G ⧸ U_i]` through the coset lifts `g U_i ↦ ρ g v_i` (`Representation.cosetLift`),
for any subgroups `U_i` fixing `v_i`.

## Main results

* `Representation.finite_asModule_of_surjective`: finite generation passes to quotients.
* `Representation.finite_asModule_of_exact`: finite generation passes to extensions.
* `Representation.IntertwiningMap.finite_asModule_ker_iff`: the kernel of an intertwiner is
  finitely generated exactly when the kernel of the associated `A[G]`-linear map is.
* `Representation.IntertwiningMap.finite_asModule_ker_comp`,
  `Representation.IntertwiningMap.finite_asModule_ker_of_comp`,
  `Representation.IntertwiningMap.finite_asModule_ker_of_ker_le`,
  `Representation.IntertwiningMap.finite_asModule_ker_of_exact`: kernels of finite type under
  composition, factorization, restriction to a subrepresentation and exactness.
* `Representation.finite_asModule_comp_of_finite_image`: finite generation passes to the restriction
  along `f : H →* G` if `G = f(H) C` and each vector has finitely many translates by `C`.
* `Representation.finite_asModule_directSum`: a finite direct sum of finitely generated
  representations is finitely generated.
* `Representation.finite_asModule_ofMulAction`: a permutation representation `A[X]` with finitely
  many `G`-orbits on `X` is finitely generated; in particular so is `A[G ⧸ U]`.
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

/-- The kernel of an intertwining map is finitely generated over `A[G]` exactly when the kernel of
the associated `A[G]`-linear map is a finitely generated submodule. -/
theorem IntertwiningMap.finite_asModule_ker_iff (f : IntertwiningMap ρ σ) :
    Module.Finite A[G] f.ker.toRepresentation.asModule ↔
      (LinearMap.ker (equivLinearMapAsModule ρ σ f)).FG := by
  -- `ρ.asModule` is a type synonym for `V`, and both memberships unfold to `f x = 0`
  -- (`IntertwiningMap.mem_ker`, `equivLinearMapAsModule_apply` and `LinearMap.mem_ker`).
  have hker : f.ker.asSubmodule = LinearMap.ker (equivLinearMapAsModule ρ σ f) :=
    Submodule.ext fun _ ↦ Iff.rfl
  rw [← hker, ← Module.Finite.iff_fg]
  exact ⟨fun _ ↦ Module.Finite.equiv f.ker.asModuleEquivAsSubmodule,
    fun _ ↦ Module.Finite.equiv f.ker.asModuleEquivAsSubmodule.symm⟩

end Representation

namespace Representation

variable {A G V W U : Type*} [CommRing A] [Monoid G] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W] [AddCommGroup U] [Module A U]
  {ρ : Representation A G V} {σ : Representation A G W} {τ : Representation A G U}

/-- If `ρ → σ → τ` is exact and `ρ` is finitely generated over `A[G]`, then so is the kernel of
`σ → τ`, the image of `ρ`. -/
theorem IntertwiningMap.finite_asModule_ker_of_exact [Module.Finite A[G] ρ.asModule]
    {f : IntertwiningMap ρ σ} {g : IntertwiningMap σ τ} (hfg : Function.Exact f g) :
    Module.Finite A[G] g.ker.toRepresentation.asModule := by
  -- The `A[G]`-linear maps attached to `f` and `g` have the same underlying functions.
  rw [finite_asModule_ker_iff, (LinearMap.exact_iff (f := equivLinearMapAsModule ρ σ f)
    (g := equivLinearMapAsModule σ τ g)).1 hfg, LinearMap.range_eq_map]
  exact Module.Finite.fg_top.map _

/-- If `f : ρ → σ` is surjective and the kernels of `f` and `g : σ → τ` are finitely generated over
`A[G]`, then so is the kernel of `g ∘ f`. -/
theorem IntertwiningMap.finite_asModule_ker_comp {f : IntertwiningMap ρ σ}
    {g : IntertwiningMap σ τ} (hf : Function.Surjective f)
    (hfk : Module.Finite A[G] f.ker.toRepresentation.asModule)
    (hgk : Module.Finite A[G] g.ker.toRepresentation.asModule) :
    Module.Finite A[G] (g.comp f).ker.toRepresentation.asModule := by
  rw [finite_asModule_ker_iff] at hfk hgk ⊢
  exact Submodule.fg_ker_comp _ _ hfk hgk ((equivLinearMapAsModule_surjective_iff f).2 hf)

/-- **Finitely generated kernels through a factorization.** If `σ` is finitely generated over
`A[G]` and `l ∘ f` is surjective with kernel finitely generated over `A[G]` for some
`f : ρ → σ`, then the kernel of `l : σ → τ` is finitely generated over `A[G]`. -/
theorem IntertwiningMap.finite_asModule_ker_of_comp [Module.Finite A[G] σ.asModule]
    {f : IntertwiningMap ρ σ} {l : IntertwiningMap σ τ} (hsurj : Function.Surjective (l.comp f))
    (hker : Module.Finite A[G] (l.comp f).ker.toRepresentation.asModule) :
    Module.Finite A[G] l.ker.toRepresentation.asModule := by
  rw [finite_asModule_ker_iff] at hker ⊢
  exact Submodule.fg_ker_of_fg_ker_comp _ (equivLinearMapAsModule ρ σ f)
    ((equivLinearMapAsModule_surjective_iff (l.comp f)).2 hsurj) hker

/-- If the kernel of `f : ρ → σ` lies in a subrepresentation `S` and the kernel of the
restriction of `f` to `S` is finitely generated over `A[G]`, then so is the kernel of `f`. -/
theorem IntertwiningMap.finite_asModule_ker_of_ker_le {f : IntertwiningMap ρ σ}
    {S : Subrepresentation ρ} (hS : f.ker ≤ S)
    (h : Module.Finite A[G] (f.comp S.subtype).ker.toRepresentation.asModule) :
    Module.Finite A[G] f.ker.toRepresentation.asModule := by
  rw [finite_asModule_ker_iff] at h ⊢
  convert h.map (equivLinearMapAsModule _ _ S.subtype) using 1
  -- `ρ.asModule` and `S.toRepresentation.asModule` are type synonyms for `V` and `S`, on which
  -- `equivLinearMapAsModule` is the intertwiner itself (`equivLinearMapAsModule_apply`). So
  -- membership in the kernels below unfolds (`LinearMap.mem_ker`) to `f x = 0`, that is to
  -- `x ∈ f.ker`, and to `f (S.subtype y) = 0`.
  have hsub (y : S.toSubmodule) : S.subtype y = y := by rw [Subrepresentation.coe_subtype]
  refine le_antisymm (fun x hx ↦ ⟨⟨x, hS hx⟩, ?_, hsub _⟩) ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact hy
  · have hx' : f x = 0 := hx
    have hfx : f (S.subtype ⟨x, hS hx⟩) = 0 := by rw [hsub]; exact hx'
    exact hfx

/-- **Finite generation passes to extensions.** If `ρ → σ → τ → 0` is exact and `ρ` and `τ` are
finitely generated over `A[G]`, then so is `σ`. -/
theorem finite_asModule_of_exact [Module.Finite A[G] ρ.asModule] [Module.Finite A[G] τ.asModule]
    {f : IntertwiningMap ρ σ} {g : IntertwiningMap σ τ} (hfg : Function.Exact f g)
    (hg : Function.Surjective g) : Module.Finite A[G] σ.asModule :=
  -- The `A[G]`-linear maps attached to `f` and `g` have the same underlying functions.
  Module.Finite.of_exact (f := IntertwiningMap.equivLinearMapAsModule ρ σ f)
    (g := IntertwiningMap.equivLinearMapAsModule σ τ g) hfg
    ((IntertwiningMap.equivLinearMapAsModule_surjective_iff g).2 hg)

end Representation
