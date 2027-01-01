/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import Mathlib.Order.RelSeries
public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Stabilizer
public import TauCeti.RepresentationTheory.Intertwining.DirectSum
public import TauCeti.RepresentationTheory.Subrepresentation.Quotient
import TauCeti.Algebra.Module.FinitePresentation
import TauCeti.Algebra.Module.Submodule.Finite
import TauCeti.Algebra.DirectSum.Exact
import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.OfMulAction.Coset.Lift
import TauCeti.RepresentationTheory.Rep.DirectSum.AsModule

/-!
# Finitely generated representations

A representation `ρ` of a monoid `G` on an `A`-module `V` is *finitely generated* when `V` is a
finitely generated module over the group algebra `A[G]`, that is
`Module.Finite A[G] ρ.asModule`. This file proves that finite generation passes to quotients,
to extensions and to finite direct sums, that it is insensitive to restriction to a subgroup of
finite index, and that a permutation representation `A[X]` with
finitely many orbits, such as `A[G ⧸ U]` on the cosets of a subgroup, is finitely generated.
Conversely, generators `v_i` of a finitely generated representation give a surjection from
`⊕_{i < n} A[G ⧸ U_i]` through the coset lifts `g U_i ↦ ρ g v_i` (`Representation.cosetLift`),
for any subgroups `U_i` fixing `v_i`.

## Main results

* `Representation.finite_asModule_of_surjective`: finite generation passes to quotients.
* `Representation.finite_asModule_of_exact`: finite generation passes to extensions.
* `Representation.finite_asModule_of_relSeries`: a representation with a finite filtration whose
  graded pieces are finitely generated is finitely generated.
* `Representation.IntertwiningMap.finite_asModule_ker_iff`: the kernel of an intertwiner is
  finitely generated exactly when the kernel of the associated `A[G]`-linear map is.
* `Representation.IntertwiningMap.finite_asModule_ker_comp`,
  `Representation.IntertwiningMap.finite_asModule_ker_of_comp`,
  `Representation.IntertwiningMap.finite_asModule_ker_of_comp_of_surjective`,
  `Representation.IntertwiningMap.finite_asModule_ker_of_ker_le`,
  `Representation.IntertwiningMap.finite_asModule_ker_of_exact`,
  `Representation.IntertwiningMap.finite_asModule_ker_directSumMap`: kernels of finite type under
  composition, factorization, restriction to a subrepresentation, exactness and finite direct sums.
* `Representation.IntertwiningMap.surjective_and_finite_asModule_ker_of_apply_eq_lof`,
  `Representation.IntertwiningMap.surjective_and_finite_asModule_ker_of_res`: surjectivity with
  finitely generated kernel can be checked on the summands of a finite direct sum, and after
  restriction along a homomorphism over which the source stays finitely generated.
* `Representation.finite_asModule_comp_of_forall_exists_finite`: finite generation passes to the
  restriction along `f : H →* G` if each orbit is covered by finitely many `f(H)`-orbits.
* `Representation.finite_asModule_comp_of_finite_image`: finite generation passes to the restriction
  along `f : H →* G` if `G = f(H) C` and each vector has finitely many translates by `C`.
* `Representation.finite_asModule_of_isSimpleOrder`: an irreducible representation is finitely
  generated.
* `Representation.finite_asModule_toCoinvariants_comp`: if `P = φ(M) N`, the coinvariants `V_N` of a
  finitely generated representation `V` of `P` are finitely generated over `M`.
* `Representation.finite_asModule_of_finite_asModule_comp`: finite generation ascends from the
  restriction along any `f : H →* G`.
* `Representation.finite_asModule_comp_subtype_iff`,
  `Representation.IntertwiningMap.finite_asModule_ker_res_iff`: a representation, or the kernel of
  an intertwining map, is finitely generated exactly when its restriction to a subgroup of finite
  index is.
* `Representation.finite_asModule_comp_subtype_of_forall_apply_eq_smul`: if a subgroup `Z`, such as
  the centre, acts by scalars, then the restriction of a finitely generated representation to a
  subgroup `H` with `H ⊔ Z` of finite index is finitely generated.
* `Representation.finite_asModule_directSum`: a finite direct sum of finitely generated
  representations is finitely generated.
* `Representation.finite_asModule_ofMulAction`: a permutation representation `A[X]` with finitely
  many `G`-orbits on `X` is finitely generated; in particular so is `A[G ⧸ U]`.
* `Representation.span_biUnion_range_apply_eq_top`: the translates of a generating set over `A[G]`
  span the representation over `A`.
* `Representation.finite_asModule_of_forall_eq_top`: a representation is finitely generated if some
  finite set of vectors lies in no proper subrepresentation.
* `Representation.exists_span_range_apply_eq_top`: a finitely generated representation is spanned
  over `A` by the translates of finitely many vectors.
* `Representation.IntertwiningMap.surjective_of_span_eq_top`: an intertwiner is surjective
  if its range contains a generating family of the target.
* `Representation.IntertwiningMap.directSumToModule_surjective_of_span_eq_top`: intertwining
  maps whose ranges contain a generating family of `V` give a surjection from their direct sum.
* `Representation.exists_surjective_of_finite_asModule`: a finitely generated representation
  whose vectors are fixed by subgroups satisfying `P` is a quotient of `⊕_{i < n} A[G ⧸ U_i]`
  with each `U_i` satisfying `P`.

The subrepresentations of a finitely generated representation form a coatomic lattice (an instance),
so over a commutative ring a nonzero finitely generated representation has an irreducible quotient.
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
  -- The span is the sum of the subrepresentations generated by the elements of `T`, and the
  -- corresponding sum of `A[G]`-submodules contains `T`. The module `ρ.asModule` is a type synonym
  -- of `V`, and `ρ.asModuleEquiv` is the identity map.
  have h : ⊤ ≤ ⨆ v : T, (cyclicSubrepresentation ρ (ρ.asModuleEquiv v)).asSubmodule :=
    hT ▸ Submodule.span_le.2 fun v hv ↦ Submodule.mem_iSup_of_mem ⟨v, hv⟩ <|
      (Subrepresentation.mem_asSubmodule_iff (v := ρ.asModuleEquiv v)).2 <|
        mem_cyclicSubrepresentation_self _
  rw [Submodule.span_iUnion₂, iSup_subtype', eq_top_iff]
  simp_rw [← toSubmodule_cyclicSubrepresentation]
  exact fun w _ ↦ Subrepresentation.mem_iSup_asSubmodule_iff.1 (h Submodule.mem_top)

/-- **Finitely many vectors whose translates span.** If `ρ` is finitely generated over `A[G]`, then
there are finitely many vectors `x i` whose translates `ρ g (x i)` span `V` over `A`. -/
theorem exists_span_range_apply_eq_top (ρ : Representation A G V) [Module.Finite A[G] ρ.asModule] :
    ∃ (n : ℕ) (x : Fin n → V),
      Submodule.span A (Set.range fun p : G × Fin n ↦ ρ p.1 (x p.2)) = ⊤ := by
  obtain ⟨n, x, hx⟩ := Module.Finite.exists_fin (R := A[G]) (M := ρ.asModule)
  refine ⟨n, fun i ↦ ρ.asModuleEquiv (x i), ?_⟩
  rw [← span_biUnion_range_apply_eq_top ρ hx, Set.biUnion_range]
  congr 1
  ext w
  simp [exists_comm (α := G)]

open scoped IsSimpleOrder in
/-- **Irreducible representations are finitely generated**: a nonzero representation without proper
nonzero subrepresentations is finitely generated over `A[G]`. Over a field the instance hypothesis
is `ρ.IsIrreducible`. -/
theorem finite_asModule_of_isSimpleOrder (ρ : Representation A G V)
    [h : IsSimpleOrder (Subrepresentation ρ)] : Module.Finite A[G] ρ.asModule := by
  have := Subrepresentation.subrepresentationSubmoduleOrderIso.isSimpleOrder_iff.1 h
  -- `IsSimpleModule` needs a ring. Over a semiring, `ρ.asModule` is Noetherian since it has only
  -- finitely many submodules.
  have : IsNoetherian A[G] ρ.asModule := isNoetherian_iff.2 inferInstance
  infer_instance

/-- **Finite generation passes to quotients.** -/
theorem finite_asModule_of_surjective [Module.Finite A[G] ρ.asModule] (f : IntertwiningMap ρ σ)
    (hf : Function.Surjective f) : Module.Finite A[G] σ.asModule :=
  Module.Finite.of_surjective (IntertwiningMap.equivLinearMapAsModule ρ σ f)
    ((IntertwiningMap.equivLinearMapAsModule_surjective_iff f).2 hf)

variable (ρ) in
/-- **Finite generation ascends along a homomorphism.** If the restriction of `ρ` along
`f : H →* G` is finitely generated over `A[H]`, then `ρ` is finitely generated over `A[G]`, by the
same vectors: their `f(H)`-translates already span `V` over `A`. -/
theorem finite_asModule_of_finite_asModule_comp {H : Type*} [Monoid H] (f : H →* G)
    [Module.Finite A[H] (asModule (ρ.comp f))] : Module.Finite A[G] ρ.asModule := by
  let φ := MonoidAlgebra.mapDomainRingHom A f
  let : Module A[H] A[G] := φ.toModule
  let : Module A[H] ρ.asModule := Module.compHom _ φ
  have : IsScalarTower A[H] A[G] ρ.asModule := ⟨fun r s x ↦ mul_smul (φ r) s x⟩
  have : Module.Finite A[H] ρ.asModule :=
    .equiv (ρ.linearEquivAsModuleComp f (fun _ _ ↦ rfl) (LinearEquiv.refl _ _)).symm
  exact .of_restrictScalars_finite A[H] A[G] ρ.asModule

/-- **Finite generation in terms of subrepresentations.** If some finite set of vectors lies in no
subrepresentation other than `⊤`, then `ρ` is finitely generated over `A[G]`. -/
theorem finite_asModule_of_forall_eq_top (ρ : Representation A G V) {s : Set V} (hs : s.Finite)
    (h : ∀ Y : Subrepresentation ρ, s ⊆ Y.toSubmodule → Y = ⊤) : Module.Finite A[G] ρ.asModule := by
  -- The restriction of `ρ` along `FreeMonoid G →* G` is already finitely generated.
  have hρ : ρ.comp (FreeMonoid.lift id) = FreeMonoid.lift ρ := FreeMonoid.hom_eq fun g ↦ by simp
  have : Module.Finite A[FreeMonoid G] (asModule (ρ.comp (FreeMonoid.lift id))) :=
    hρ ▸ finite_asModule_lift ρ hs fun P hsP hP ↦
      congr(Subrepresentation.toSubmodule $(h ⟨P, fun g _ hx ↦ hP g _ hx⟩ hsP))
  exact ρ.finite_asModule_of_finite_asModule_comp (FreeMonoid.lift id)

variable (ρ) in
/-- **Finite generation along a homomorphism.** Let `f : H →* G`, and suppose that the orbit of each
vector lies in the union of the `f(H)`-orbits of finitely many vectors. If `ρ` is finitely generated
over `A[G]`, then its restriction along `f` is finitely generated over `A[H]`. -/
theorem finite_asModule_comp_of_forall_exists_finite {H : Type*} [Monoid H] (f : H →* G)
    (hf : ∀ v, ∃ T : Set V, T.Finite ∧ ∀ g, ∃ h, ∃ w ∈ T, ρ g v = ρ (f h) w)
    [Module.Finite A[G] ρ.asModule] : Module.Finite A[H] (asModule (ρ.comp f)) := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A[G]) (M := ρ.asModule)
  choose O hO hOf using hf
  refine finite_asModule_of_forall_eq_top (ρ.comp f)
    (s.finite_toSet.biUnion fun v _ ↦ hO (ρ.asModuleEquiv v)) fun Y hY ↦
      Subrepresentation.toSubmodule_injective (eq_top_iff.2 ?_)
  -- `Y` contains the `G`-translates of the generators, which span `V` over `A`.
  rw [← ρ.span_biUnion_range_apply_eq_top hs, Submodule.span_le]
  refine Set.iUnion₂_subset fun v hv ↦ Set.range_subset_iff.2 fun g ↦ ?_
  obtain ⟨h, w, hw, e⟩ := hOf (ρ.asModuleEquiv v) g
  exact e ▸ Y.apply_mem_toSubmodule h (hY (Set.mem_biUnion hv hw))

variable (ρ) in
/-- **Finite generation along a homomorphism with representatives.** Let `f : H →* G` and let `C` be
a subset of `G` such that each `g` is a product `f h * c` with `c ∈ C`. Suppose that each vector has
finitely many translates by `C`. If `ρ` is finitely generated over `A[G]`, then its restriction
along `f` is finitely generated over `A[H]`. -/
theorem finite_asModule_comp_of_finite_image {H : Type*} [Monoid H] (f : H →* G) {C : Set G}
    (hC : ∀ g, ∃ h, ∃ c ∈ C, f h * c = g) (hfin : ∀ v, ((fun c ↦ ρ c v) '' C).Finite)
    [Module.Finite A[G] ρ.asModule] : Module.Finite A[H] (asModule (ρ.comp f)) := by
  refine ρ.finite_asModule_comp_of_forall_exists_finite f fun v ↦ ⟨_, hfin v, fun g ↦ ?_⟩
  obtain ⟨h, c, hc, rfl⟩ := hC g
  exact ⟨h, _, ⟨c, hc, rfl⟩, by rw [map_mul, mul_apply_eq_comp]⟩

/-- **The coinvariants of a finitely generated representation are finitely generated.** If
`P = φ(M) N` and the representation `V` of `P` is finitely generated over `A[P]`, then `V_N` is
finitely generated over `A[M]`, by the classes of generators of `V`. -/
theorem finite_asModule_toCoinvariants_comp {A P M V : Type*} [CommRing A] [Group P]
    [Group M] [AddCommGroup V] [Module A V]
    (ρ : Representation A P V) [Module.Finite A[P] ρ.asModule] {N : Subgroup P} [N.Normal]
    {φ : M →* P} (hφ : φ.range ⊔ N = ⊤) :
    Module.Finite A[M] (asModule ((ρ.toCoinvariants N).comp φ)) := by
  have : Module.Finite A[P] (ρ.toCoinvariants N).asModule :=
    finite_asModule_of_surjective (ρ.toCoinvariantsMkQ N) (Coinvariants.mk_surjective _)
  -- `N` acts trivially on `V_N`, so each vector has a single translate by `N`.
  refine (ρ.toCoinvariants N).finite_asModule_comp_of_finite_image φ
    (C := (N : Set P)) (fun p ↦ ?_) fun x ↦ (Set.finite_singleton x).subset ?_
  · obtain ⟨_, ⟨m, rfl⟩, n, hn, h⟩ := Subgroup.mem_sup_of_normal_right.1 (hφ ▸ Subgroup.mem_top p)
    exact ⟨m, n, hn, h⟩
  · rintro _ ⟨n, hn, rfl⟩
    simpa only [Set.mem_singleton_iff, MonoidHom.comp_apply, Subgroup.subtype_apply] using
      isTrivial_apply ((ρ.toCoinvariants N).comp N.subtype) ⟨n, hn⟩ x

/-- **Finite generation and restriction to a subgroup of finite index.** A representation of a
group is finitely generated over `A[G]` exactly when its restriction to a subgroup `S` of finite
index is finitely generated over `A[S]`: the translates of generators by representatives of the
cosets of `S` generate over `S`. -/
theorem finite_asModule_comp_subtype_iff {G : Type*} [Group G] (ρ : Representation A G V)
    (S : Subgroup G) [S.FiniteIndex] :
    Module.Finite A[S] (asModule (ρ.comp S.subtype)) ↔ Module.Finite A[G] ρ.asModule := by
  refine ⟨fun _ ↦ ρ.finite_asModule_of_finite_asModule_comp S.subtype, fun _ ↦
    ρ.finite_asModule_comp_of_finite_image S.subtype
      (C := Set.range fun q : G ⧸ S ↦ q.out⁻¹) (fun g ↦ ?_) fun v ↦ (Set.finite_range _).image _⟩
  -- `g⁻¹ = q.out * k` for `q` the coset of `g⁻¹` and some `k ∈ S`, so `g = k * q.out⁻¹`.
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul S g⁻¹
  exact ⟨k, _, ⟨((g⁻¹ : G) : G ⧸ S), rfl⟩, by simp only [Subgroup.subtype_apply, hk]; group⟩

/-- **Finite generation and restriction to a subgroup of finite index modulo scalars.** If `ρ` is
finitely generated, a subgroup `Z`, for instance the centre, acts by scalars, and `H ⊔ Z` has finite
index in `G`, then the restriction of `ρ` to `H` is finitely generated. -/
theorem finite_asModule_comp_subtype_of_forall_apply_eq_smul {G : Type*} [Group G]
    (ρ : Representation A G V) [Module.Finite A[G] ρ.asModule] (H : Subgroup G) {Z : Subgroup G}
    [(H ⊔ Z).FiniteIndex] (hρ : ∀ z ∈ Z, ∃ c : A, ∀ v, ρ z v = c • v) :
    Module.Finite A[H] (asModule (ρ.comp H.subtype)) := by
  have := (finite_asModule_comp_subtype_iff ρ (H ⊔ Z)).2 ‹_›
  obtain ⟨n, x, hx⟩ := exists_span_range_apply_eq_top (ρ.comp (H ⊔ Z).subtype)
  refine finite_asModule_of_forall_eq_top (ρ.comp H.subtype) (Set.finite_range x) fun Y hY ↦ ?_
  -- An `H`-stable subspace `Y` that contains the `x i` is also stable under `Z`.
  have hYg (g : G) (hg : g ∈ H ⊔ Z) : ∀ v ∈ Y.toSubmodule, ρ g v ∈ Y.toSubmodule := by
    have hYs (g : G) (hg : g ∈ (H : Set G) ∪ Z) (v : V) (hv : v ∈ Y.toSubmodule) :
        ρ g v ∈ Y.toSubmodule := by
      rcases hg with hg | hg
      · exact Y.apply_mem_toSubmodule ⟨g, hg⟩ hv
      · obtain ⟨c, hc⟩ := hρ g hg
        exact hc v ▸ Y.toSubmodule.smul_mem c hv
    rw [Subgroup.sup_eq_closure] at hg
    induction hg using Subgroup.closure_induction'' with
    | mem g hg => exact hYs g hg
    | inv_mem g hg => exact hYs g⁻¹ (hg.imp H.inv_mem Z.inv_mem)
    | one => simp
    | mul g h _ _ ihg ihh => exact fun v hv ↦ by simpa using ihg _ (ihh v hv)
  refine Subrepresentation.toSubmodule_injective (eq_top_iff.2 ?_)
  rw [← hx, Submodule.span_le, Set.range_subset_iff]
  exact fun ⟨g, i⟩ ↦ hYg g g.property _ (hY (Set.mem_range_self i))

/-- **Kernels of finite type and restriction to a subgroup of finite index.** The kernel of an
intertwining map `f` of representations of a group is finitely generated over `A[G]` exactly when
the kernel of its restriction to a subgroup `S` of finite index is finitely generated over
`A[S]`. -/
theorem IntertwiningMap.finite_asModule_ker_res_iff {G : Type*} [Group G]
    {ρ : Representation A G V} {σ : Representation A G W} (f : IntertwiningMap ρ σ)
    (S : Subgroup G) [S.FiniteIndex] :
    Module.Finite A[S] (f.res S.subtype).ker.toRepresentation.asModule ↔
      Module.Finite A[G] f.ker.toRepresentation.asModule := by
  rw [ker_res, Subrepresentation.toRepresentation_res]
  exact finite_asModule_comp_subtype_iff _ S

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

/-- If `ρ → σ → τ` is exact and `ρ` is finitely generated over `A[G]`, then so is the kernel of
`σ → τ`, the image of `ρ`. -/
theorem IntertwiningMap.finite_asModule_ker_of_exact {U : Type*} [AddCommMonoid U] [Module A U]
    {τ : Representation A G U} [Module.Finite A[G] ρ.asModule]
    {f : IntertwiningMap ρ σ} {g : IntertwiningMap σ τ} (hfg : Function.Exact f g) :
    Module.Finite A[G] g.ker.toRepresentation.asModule := by
  -- The `A[G]`-linear maps attached to `f` and `g` have the same underlying functions.
  rw [finite_asModule_ker_iff, (LinearMap.exact_iff (f := equivLinearMapAsModule ρ σ f)
    (g := equivLinearMapAsModule σ τ g)).1 hfg, LinearMap.range_eq_map]
  exact Module.Finite.fg_top.map _

/-- If `f : ρ → σ` is surjective and the kernel of `l ∘ f` is finitely generated over `A[G]`, then
so is the kernel of `l : σ → τ`, the image of the former under `f`. In contrast with
`Representation.IntertwiningMap.finite_asModule_ker_of_comp`, `σ` need not be finitely generated. -/
theorem IntertwiningMap.finite_asModule_ker_of_comp_of_surjective {U : Type*} [AddCommMonoid U]
    [Module A U] {τ : Representation A G U} {f : IntertwiningMap ρ σ} {l : IntertwiningMap σ τ}
    (hf : Function.Surjective f)
    (hker : Module.Finite A[G] (l.comp f).ker.toRepresentation.asModule) :
    Module.Finite A[G] l.ker.toRepresentation.asModule := by
  rw [finite_asModule_ker_iff, equivLinearMapAsModule_comp, LinearMap.ker_comp] at hker
  rw [finite_asModule_ker_iff, ← Submodule.map_comap_eq_of_surjective
    ((equivLinearMapAsModule_surjective_iff f).2 hf) (LinearMap.ker (equivLinearMapAsModule σ τ l))]
  exact hker.map (equivLinearMapAsModule ρ σ f)

/-- If the kernels of finitely many intertwiners are finitely generated over `A[G]`, then so is the
kernel of their direct sum. -/
theorem IntertwiningMap.finite_asModule_ker_directSumMap {ι : Type*} [Finite ι]
    {V' W' : ι → Type*} [∀ i, AddCommMonoid (V' i)] [∀ i, Module A (V' i)]
    [∀ i, AddCommMonoid (W' i)] [∀ i, Module A (W' i)] {ρ' : ∀ i, Representation A G (V' i)}
    {σ' : ∀ i, Representation A G (W' i)} {f : ∀ i, IntertwiningMap (ρ' i) (σ' i)}
    (hf : ∀ i, Module.Finite A[G] (f i).ker.toRepresentation.asModule) :
    Module.Finite A[G] (directSumMap f).ker.toRepresentation.asModule := by
  refine finite_asModule_ker_of_exact (f := directSumMap fun i ↦ (f i).ker.subtype) ?_
  rw [← coe_toLinearMap, ← coe_toLinearMap, directSumMap_toLinearMap, directSumMap_toLinearMap]
  refine DirectSum.exact_lmap_iff.2 fun i ↦ ?_
  rw [(f i).ker.toLinearMap_subtype, ker_toSubmodule]
  exact LinearMap.exact_iff.2 (Submodule.range_subtype _).symm

/-- **Surjectivity and finitely generated kernels on the summands.** Let `P : σ → ⊕ ρ i` be an
intertwiner, for a finite family `ρ`, and `f i : ρ' i → σ` intertwiners that are jointly surjective.
If `P ∘ f i` is a surjection `p i : ρ' i → ρ i` with finitely generated kernel, followed by the
inclusion of `ρ i`, then `P` is surjective with finitely generated kernel. -/
theorem IntertwiningMap.surjective_and_finite_asModule_ker_of_apply_eq_lof {ι : Type*} [Finite ι]
    [DecidableEq ι] {V V' : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module A (V i)]
    [∀ i, AddCommMonoid (V' i)] [∀ i, Module A (V' i)] {ρ : ∀ i, Representation A G (V i)}
    {ρ' : ∀ i, Representation A G (V' i)}
    {p : ∀ i, IntertwiningMap (ρ' i) (ρ i)} (hp : ∀ i, Function.Surjective (p i))
    (hpk : ∀ i, Module.Finite A[G] (p i).ker.toRepresentation.asModule)
    {f : ∀ i, IntertwiningMap (ρ' i) σ} (hf : Function.Surjective (directSumToModule f))
    {P : IntertwiningMap σ (directSum ρ)}
    (hPf : ∀ i v, P (f i v) = lof ρ i (p i v)) :
    Function.Surjective P ∧ Module.Finite A[G] P.ker.toRepresentation.asModule := by
  have hPF : P.comp (directSumToModule f) = .directSumMap p := directSum_ext fun i ↦ by
    ext v : 2
    simp [hPf]
  have hsurj : Function.Surjective (P.comp (directSumToModule f)) := by
    rw [hPF, ← coe_toLinearMap, directSumMap_toLinearMap]
    exact (DirectSum.lmap_surjective _).2 hp
  exact ⟨.of_comp (g := directSumToModule f) hsurj,
    finite_asModule_ker_of_comp_of_surjective hf (hPF ▸ finite_asModule_ker_directSumMap hpk)⟩

/-- A finitely generated representation has a maximal proper subrepresentation above every proper
subrepresentation. In particular, if it is nonzero and the coefficients are a commutative ring, it
has an irreducible quotient. -/
instance [Module.Finite A[G] ρ.asModule] : IsCoatomic (Subrepresentation ρ) :=
  Subrepresentation.subrepresentationSubmoduleOrderIso.isCoatomic_iff.mpr inferInstance

end Representation

namespace Representation

variable {A G V W U : Type*} [CommRing A] [Monoid G] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W] [AddCommGroup U] [Module A U]
  {ρ : Representation A G V} {σ : Representation A G W} {τ : Representation A G U}

/-- If `f : ρ → σ` is surjective and the kernels of `f` and `g : σ → τ` are finitely generated over
`A[G]`, then so is the kernel of `g ∘ f`. -/
theorem IntertwiningMap.finite_asModule_ker_comp {f : IntertwiningMap ρ σ}
    {g : IntertwiningMap σ τ} (hf : Function.Surjective f)
    (hfk : Module.Finite A[G] f.ker.toRepresentation.asModule)
    (hgk : Module.Finite A[G] g.ker.toRepresentation.asModule) :
    Module.Finite A[G] (g.comp f).ker.toRepresentation.asModule := by
  rw [finite_asModule_ker_iff] at hfk hgk ⊢
  rw [equivLinearMapAsModule_comp]
  exact Submodule.fg_ker_comp _ _ hfk hgk ((equivLinearMapAsModule_surjective_iff f).2 hf)

/-- **Finitely generated kernels through a factorization.** If `σ` is finitely generated over
`A[G]` and `l ∘ f` is surjective with kernel finitely generated over `A[G]` for some
`f : ρ → σ`, then the kernel of `l : σ → τ` is finitely generated over `A[G]`. -/
theorem IntertwiningMap.finite_asModule_ker_of_comp {V : Type*} [AddCommMonoid V] [Module A V]
    {ρ : Representation A G V} [Module.Finite A[G] σ.asModule]
    {f : IntertwiningMap ρ σ} {l : IntertwiningMap σ τ} (hsurj : Function.Surjective (l.comp f))
    (hker : Module.Finite A[G] (l.comp f).ker.toRepresentation.asModule) :
    Module.Finite A[G] l.ker.toRepresentation.asModule := by
  rw [← equivLinearMapAsModule_surjective_iff, equivLinearMapAsModule_comp] at hsurj
  rw [finite_asModule_ker_iff, equivLinearMapAsModule_comp] at hker
  rw [finite_asModule_ker_iff]
  exact Submodule.fg_ker_of_fg_ker_comp _ _ hsurj hker

/-- **Surjectivity and finitely generated kernels after restriction.** Let `P : σ → τ` be an
intertwiner of representations of `G` and `φ : H →* G` a homomorphism such that the restriction
`σ|_H` along `φ` is finitely generated over `A[H]`, as is the case for `σ` finitely generated over
`A[G]` and `φ` the inclusion of a subgroup of finite index. If a surjection `p : υ → τ|_H` with
kernel finitely generated over `A[H]` factors through `P` over `H`, then `P` is surjective with
kernel finitely generated over `A[G]`. -/
theorem IntertwiningMap.surjective_and_finite_asModule_ker_of_res {V H : Type*}
    [AddCommMonoid V] [Module A V] [Monoid H]
    {φ : H →* G} [Module.Finite A[H] (asModule (σ.comp φ))] {υ : Representation A H V}
    {P : IntertwiningMap σ τ} {j : IntertwiningMap υ (σ.comp φ)} {p : IntertwiningMap υ (τ.comp φ)}
    (hPj : ∀ x, P (j x) = p x) (hp : Function.Surjective p)
    (hpk : Module.Finite A[H] p.ker.toRepresentation.asModule) :
    Function.Surjective P ∧ Module.Finite A[G] P.ker.toRepresentation.asModule := by
  have h : (P.res φ).comp j = p := DFunLike.ext _ _ fun x ↦ by
    rw [comp_apply, coe_res, hPj]
  have hPj' : P ∘ j = p := funext hPj
  have hk := finite_asModule_ker_of_comp (f := j) (l := P.res φ) (h ▸ hp) (h ▸ hpk)
  rw [ker_res, Subrepresentation.toRepresentation_res] at hk
  -- The type of `hk` carries `P.ker.res φ`, whose underlying submodule is that of `P.ker`.
  have : Module.Finite A[H] (asModule (P.ker.toRepresentation.comp φ)) := hk
  exact ⟨.of_comp (g := j) (hPj' ▸ hp), finite_asModule_of_finite_asModule_comp _ φ⟩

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

/-- **Finite generation from a filtration.** If there is a finite chain of subrepresentations from
`⊥` to `⊤` whose graded pieces are finitely generated over `A[G]`, then `ρ` is finitely generated
over `A[G]`. Consecutive terms `S`, `T` of the chain need not be nested; the piece attached to them
is `T ⧸ (S ⊓ T)`, which is `T ⧸ S` when `S ≤ T`. -/
theorem finite_asModule_of_relSeries
    (s : RelSeries {(S, T) : Subrepresentation ρ × Subrepresentation ρ |
      Module.Finite A[G] (S.comap T.subtype).quotient.asModule})
    (h0 : s.head = ⊥) (h1 : s.last = ⊤) : Module.Finite A[G] ρ.asModule := by
  -- Each term lies in a finitely generated submodule, obtained by adding lifts of generators of
  -- the next graded piece.
  have key (i : Fin (s.length + 1)) :
      ∃ N : Submodule A[G] ρ.asModule, N.FG ∧ ∀ v ∈ s i, ρ.asModuleEquiv.symm v ∈ N := by
    induction i using Fin.induction with
    | zero =>
      refine ⟨⊥, Submodule.fg_bot, fun v hv ↦ ?_⟩
      rw [s.apply_zero, h0, Subrepresentation.mem_bot] at hv
      rw [hv, map_zero]
      exact Submodule.zero_mem _
    | succ i ih =>
      obtain ⟨N, hN, hSN⟩ := ih
      let S := s i.castSucc
      let T := s i.succ
      let q := IntertwiningMap.equivLinearMapAsModule _ _ (S.comap T.subtype).mkQ
      let j := IntertwiningMap.equivLinearMapAsModule _ _ T.subtype
      have hj (y) : j y = ρ.asModuleEquiv.symm (T.toRepresentation.asModuleEquiv y : V) :=
        (IntertwiningMap.equivLinearMapAsModule_apply T.subtype y).trans <| by
          rw [Subrepresentation.coe_subtype, asModuleEquiv_symm_apply, asModuleEquiv_apply]
      have hq : Function.Surjective q :=
        (IntertwiningMap.equivLinearMapAsModule_surjective_iff _).2
          (S.comap T.subtype).mkQ_surjective
      have : Module.Finite A[G] (S.comap T.subtype).quotient.asModule := s.step i
      obtain ⟨P, hP, hPq⟩ := Module.Finite.fg_top.exists_fg_map_eq_of_le_range
        (LinearMap.range_eq_top.2 hq).ge
      refine ⟨N ⊔ P.map j, hN.sup (hP.map j), fun v hv ↦ ?_⟩
      let x := T.toRepresentation.asModuleEquiv.symm ⟨v, hv⟩
      obtain ⟨p, hp, hpx⟩ : q x ∈ P.map q := hPq ▸ Submodule.mem_top
      -- `x` and its lift `p` have the same class, so they differ by an element of `S`.
      have hxp : x - p ∈ LinearMap.ker q := by
        rw [LinearMap.mem_ker, map_sub, hpx, sub_self]
      have hjS : j (x - p) ∈ N := by
        rw [hj]
        exact hSN _ ((Subrepresentation.mkQ_comap_subtype_eq_zero_iff _).1
          ((IntertwiningMap.mem_ker_equivLinearMapAsModule_iff _).1 hxp))
      have hjx : j x = ρ.asModuleEquiv.symm v := by rw [hj, LinearEquiv.apply_symm_apply]
      rw [← hjx, ← sub_add_cancel x p, map_add]
      exact Submodule.add_mem_sup hjS (Submodule.mem_map_of_mem hp)
  obtain ⟨N, hN, h⟩ := key (Fin.last _)
  have hN' : N = ⊤ := eq_top_iff.2 fun v _ ↦ by
    rw [← ρ.asModuleEquiv.symm_apply_apply v]
    exact h _ ((s.apply_last.trans h1).symm ▸ Subrepresentation.mem_top)
  exact ⟨hN' ▸ hN⟩

end Representation
