/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Algebra.Equiv
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Maps.Strict.Module
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Compactness.LocallyCompact
import TauCeti.Topology.Algebra.Module.DualContinuity
import TauCeti.Topology.Algebra.Ring.Subring

/-!
# Module topology in coordinates and presentations

Sets compact in the module topology remain compact in every topology making addition and
scalar multiplication continuous (`IsCompact.of_moduleTopology`).

The module topology on a module with a basis over a Hausdorff topological semiring is Hausdorff.
Its basis coordinates give a continuous injection into a product of copies of the scalars; the
basis may be infinite.

For a module over a topological semiring with a finite basis, the module topology is the
coordinate topology through that basis. This identifies the canonical topology used on quadratic
spaces and their endomorphisms with a finite product of copies of the scalars. In particular, over
a Hausdorff locally compact division ring equipped with a topological semiring structure, the
module topology of a finite-dimensional space is Hausdorff and locally compact; every subspace of
a module with the module topology is closed; over σ-compact (respectively second-countable) scalars
it is σ-compact (respectively second countable). No norm or
completeness hypothesis on the scalars is needed.

Separation of the scalars cannot be dropped from the Hausdorff and closed-subspace statements:
over a semiring with the indiscrete topology, the module topology of every module is indiscrete
(`IndiscreteTopology.of_continuousSMul`), so `IsModuleTopology` on its own does not replace the
separation of the scalars.

Without a basis, any linear equivalence between modules with the module topology is a continuous
linear equivalence (`LinearEquiv.toContinuousLinearEquivOfIsModuleTopology`), and a tensor product
`M ⊗[𝕜] N` carrying the `𝕜`-module topology (equipped by default on opening
`TauCeti.ModuleTopology`) is a topological additive group
(`TauCeti.instIsTopologicalAddGroupTensorProductOfIsModuleTopology`). The module topology
on `M` is the quotient topology along any linear surjection `q : F → M` from a module with its
module topology (`LinearMap.quotKerContinuousLinearEquivOfSurjective`), so any two presentations of
an untopologised module from modules with the module topology induce topologically isomorphic
quotients (`LinearMap.presentationContinuousLinearEquiv`), and `moduleTopology A M` is Hausdorff
exactly when `ker q` is closed (`TauCeti.t2Space_moduleTopology_iff_isClosed_ker`). Finally, a
linear map out of a module with the module topology is strict whenever its range carries the module
topology for the subspace topology (`LinearMap.isStrictMap_of_isModuleTopology_range`).

A submodule with a linear retraction carries the module topology as its subspace topology
(`IsModuleTopology.submodule_of_retraction`); over a division ring every subspace does
(`IsModuleTopology.instSubmodule`).

Restriction of scalars along a finite algebra carrying the module topology preserves the
module topology (`IsModuleTopology.restrictScalars`). No finiteness of the module is needed.
In a finite module with the module topology, the multiples `I • M` of an open ideal `I` of the
scalars form an open submodule (`IsModuleTopology.isOpen_smul_top`). In any module with the module
topology, a submodule over an open subring of the scalars that spans the module is open
(`IsModuleTopology.isOpen_of_span_eq_top`), and so is a spanning submodule over a ring whose image
in the scalars is open (`Submodule.isOpen_of_isOpen_range_algebraMap`).
Over finite index types, matrices with entries in a module with the module topology carry the
module topology (`IsModuleTopology.instMatrix`).

Every `R`-linear endomorphism and automorphism acts continuously on a module carrying its
`R`-module topology (`TauCeti.instContinuousConstSMulLinearMapOfIsModuleTopology`,
`TauCeti.instContinuousConstSMulLinearEquivOfIsModuleTopology`).

A family `f : X → (M →ₗ[R] N)` of linear maps out of a finite module `M` with its module topology,
into a topological module `N`, is jointly continuous on `X × M` exactly when each orbit map
`x ↦ f x m` is continuous, and it suffices to check this on a finite generating family or one
equipped with dual coordinates (`IsModuleTopology.continuous_linearMap_apply_iff`,
`IsModuleTopology.continuous_linearMap_apply_iff_of_span_eq_top`,
`IsModuleTopology.continuous_linearMap_apply_of_sum_dual_smul_eq`,
`IsModuleTopology.continuous_linearMap_apply_iff_of_projective`). When `N` is finite projective
with its module topology, continuity into `N` is continuity against all linear functionals
(`IsModuleTopology.continuous_iff_forall_dual`), so joint continuity on finite projective modules is
continuity of every matrix coefficient `x ↦ φ (f x m)`
(`IsModuleTopology.continuous_linearMap_apply_iff_forall_dual_of_projective`). When `M` and `N` have
finite bases and their module topologies, this is continuity of the basis coordinates or matrices of
the `f x` (`TauCeti.ModuleTopology.continuous_linearMap_apply_iff_continuous_repr`,
`TauCeti.ModuleTopology.continuous_linearMap_apply_iff_continuous_toMatrix`). Joint continuity
is how continuity of a Galois representation is defined.

The basis-dependent API is grouped in `TauCeti.ModuleTopology`, alongside Mathlib's
organizational `ModuleTopology` namespace.
-/

public section

/-- A set compact in the module topology is compact in any topology for which addition and
scalar multiplication are continuous. -/
theorem IsCompact.of_moduleTopology {R M : Type*} [TopologicalSpace R] [Add M] [SMul R M]
    [TopologicalSpace M] [ContinuousAdd M] [ContinuousSMul R M] {s : Set M}
    (hs : @IsCompact M (moduleTopology R M) s) : IsCompact s := by
  rw [← Set.image_id s]
  exact @IsCompact.image M M (moduleTopology R M) _ s id hs
    (continuous_id_of_le (moduleTopology_le R M))

namespace IsModuleTopology

/-- In a continuous scalar tower, the module topology over the smaller scalar semiring is
also the module topology over the larger scalar semiring, provided the larger scalar action
is continuous for the given topology. No finiteness assumption is needed. -/
theorem of_restrictScalars {R S M : Type*} [Semiring R] [Semiring S]
    [TopologicalSpace R] [TopologicalSpace S] [SMul R S] [ContinuousSMul R S]
    [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]
    [TopologicalSpace M] [IsModuleTopology R M] [ContinuousSMul S M] :
    IsModuleTopology S M := by
  have := IsModuleTopology.toContinuousAdd R M
  refine ⟨le_antisymm ?_ (moduleTopology_le S M)⟩
  rw [eq_moduleTopology R M]
  let := moduleTopology S M
  have := IsModuleTopology.toContinuousAdd S M
  have : ContinuousSMul R M := IsScalarTower.continuousSMul S
  exact moduleTopology_le R M

/-- Restricting scalars along a finite algebra with its natural topology preserves the module
topology, even for modules that are not finitely generated. -/
theorem restrictScalars (R S M : Type*) [CommRing R] [Ring S] [Algebra R S]
    [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace S]
    [IsModuleTopology R S] [Module.Finite R S] [AddCommGroup M]
    [Module S M] [Module R M] [IsScalarTower R S M]
    [τM : TopologicalSpace M] [hM : IsModuleTopology S M] : IsModuleTopology R M := by
  have : ContinuousAdd M := IsModuleTopology.toContinuousAdd S M
  have : ContinuousSMul R M := IsScalarTower.continuousSMul S
  apply IsModuleTopology.of_continuous_id
  let τ := moduleTopology R M
  have : @ContinuousSMul S M _ _ τ := by
    let _ : TopologicalSpace M := τ
    have : IsModuleTopology R M := inferInstance
    exact ⟨IsModuleTopology.continuous_bilinear_of_finite_left
      (Algebra.lsmul R (A := S) R M).toLinearMap⟩
  -- The source keeps its given topology; only the target has the `R`-module topology.
  exact @IsModuleTopology.continuous_of_linearMap S _ _ M _ _ τM hM
    M _ _ τ (ModuleTopology.continuousAdd R M) this (LinearMap.id : M →ₗ[S] M)

/-- Matrices with entries in a module with the module topology carry the module topology: the
topology on `Matrix m n A` is the product topology on `m → n → A`. -/
instance instMatrix {R A m n : Type*} [Semiring R] [TopologicalSpace R] [AddCommMonoid A]
    [Module R A] [TopologicalSpace A] [IsModuleTopology R A] [Finite m] [Finite n] :
    IsModuleTopology R (Matrix m n A) :=
  inferInstanceAs (IsModuleTopology R (m → n → A))

section JointContinuity

variable {R M N X ι : Type*} [Ring R] [TopologicalSpace R] [IsTopologicalSemiring R]
  [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsModuleTopology R M]
  [AddCommMonoid N] [Module R N] [TopologicalSpace N] [ContinuousAdd N] [ContinuousSMul R N]
  [TopologicalSpace X]

/-- **Joint continuity of a family of linear maps from a finite generating family.** For a
module `M` with its module topology, spanned by a finite family `v`, a family `f` of linear maps
`M → N` parametrised by a space `X` is jointly continuous on `X × M` as soon as each map
`x ↦ f x (v i)` is continuous. The converse is clear. -/
theorem continuous_linearMap_apply_iff_of_span_eq_top [Finite ι] (f : X → M →ₗ[R] N)
    {v : ι → M} (hv : Submodule.span R (Set.range v) = ⊤) :
    (Continuous fun p : X × M => f p.1 p.2) ↔ ∀ i, Continuous fun x => f x (v i) := by
  refine ⟨fun h i => h.comp (continuous_id.prodMk continuous_const), fun h => ?_⟩
  cases nonempty_fintype ι
  -- The family `v` presents `M` as the open quotient `c ↦ ∑ i, c i • v i` of `ι → R`; through
  -- that quotient the map is `(x, c) ↦ ∑ i, c i • f x (v i)`.
  let q := Fintype.linearCombination R v
  have hq : IsOpenQuotientMap q := isOpenQuotientMap_of_surjective
    (LinearMap.range_eq_top.mp (by rw [Fintype.range_linearCombination, hv]))
  refine ((IsOpenQuotientMap.id.prodMap hq).continuous_comp_iff).mp ?_
  have hF : Continuous fun p : X × (ι → R) => ∑ i, p.2 i • f p.1 (v i) := by
    fun_prop
  refine hF.congr fun p => ?_
  simp [q, Fintype.linearCombination_apply]

/-- **Joint continuity of a family of linear maps on a finite module.** For a finite module `M`
with its module topology, a family `f` of linear maps `M → N` parametrised by a space `X` is
jointly continuous on `X × M` exactly when each orbit map `x ↦ f x m` is continuous. -/
theorem continuous_linearMap_apply_iff [Module.Finite R M] (f : X → M →ₗ[R] N) :
    (Continuous fun p : X × M => f p.1 p.2) ↔ ∀ m, Continuous fun x => f x m := by
  refine ⟨fun h m => h.comp (continuous_id.prodMk continuous_const), fun h => ?_⟩
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := R) (M := M)
  exact (continuous_linearMap_apply_iff_of_span_eq_top f hv).2 fun i => h (v i)

end JointContinuity

section ProjectiveJointContinuity

/-- **Continuity into a finite projective module via linear functionals.** For a finite projective
module `M` over a topological semiring `R` carrying its `R`-module topology, a map `f : X → M`
from a topological space `X` is continuous if and only if `x ↦ φ (f x)` is continuous for every
`R`-linear functional `φ : Module.Dual R M`. -/
theorem continuous_iff_forall_dual (R : Type*) {M X : Type*} [Semiring R] [TopologicalSpace R]
    [IsTopologicalSemiring R] [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [IsModuleTopology R M] [Module.Finite R M] [Module.Projective R M] [TopologicalSpace X]
    {f : X → M} :
    Continuous f ↔ ∀ φ : Module.Dual R M, Continuous fun x => φ (f x) := by
  have := IsModuleTopology.toContinuousAdd R M
  exact ⟨fun hf φ => (IsModuleTopology.continuous_of_linearMap φ).comp hf,
    LinearMap.id.continuous_comp_of_forall_dual fun _ => continuous_id.smul continuous_const⟩

/-- **Joint continuity from a dual-coordinate decomposition.** Over a topological semiring `R`, for
a module `M` carrying its `R`-module topology and a topological `R`-module `N`, if `v : ι → M` and
`φ : ι → Module.Dual R M` satisfy `∑ j, φ j m • v j = m` for every `m : M` (with `ι` finite), then a
family `f : X → M →ₗ[R] N` is jointly continuous on `X × M` as soon as each orbit map
`x ↦ f x (v j)` is continuous. -/
theorem continuous_linearMap_apply_of_sum_dual_smul_eq {R M N X ι : Type*} [Semiring R]
    [TopologicalSpace R] [IsTopologicalSemiring R] [AddCommMonoid M] [Module R M]
    [TopologicalSpace M] [IsModuleTopology R M] [AddCommMonoid N] [Module R N]
    [TopologicalSpace N] [ContinuousAdd N] [ContinuousSMul R N] [TopologicalSpace X] [Fintype ι]
    {f : X → M →ₗ[R] N} {v : ι → M} {φ : ι → Module.Dual R M}
    (hv : ∀ m, ∑ j, φ j m • v j = m) (horb : ∀ j, Continuous fun x => f x (v j)) :
    Continuous fun p : X × M => f p.1 p.2 := by
  have := IsModuleTopology.toContinuousAdd R M
  refine (continuous_finsetSum Finset.univ (f := fun j (p : X × M) => φ j p.2 • f p.1 (v j))
    fun j _ => ((IsModuleTopology.continuous_of_linearMap (φ j)).comp continuous_snd).smul
      ((horb j).comp continuous_fst)).congr fun p => ?_
  simpa only [map_sum, map_smul] using congrArg (f p.1) (hv p.2)

/-- **Joint continuity of a family of linear maps on a finite projective module.** Over a
topological semiring `R`, for a finite projective module `M` with its module topology and a
topological `R`-module `N`, a family `f : X → M →ₗ[R] N` is jointly continuous on `X × M` if and
only if each orbit map `x ↦ f x m` is continuous. -/
theorem continuous_linearMap_apply_iff_of_projective {R M N X : Type*} [Semiring R]
    [TopologicalSpace R] [IsTopologicalSemiring R] [AddCommMonoid M] [Module R M]
    [TopologicalSpace M] [IsModuleTopology R M] [Module.Finite R M] [Module.Projective R M]
    [AddCommMonoid N] [Module R N] [TopologicalSpace N] [ContinuousAdd N] [ContinuousSMul R N]
    [TopologicalSpace X] (f : X → M →ₗ[R] N) :
    (Continuous fun p : X × M => f p.1 p.2) ↔ ∀ m, Continuous fun x => f x m := by
  refine ⟨fun hf m => hf.comp (continuous_id.prodMk continuous_const), fun h => ?_⟩
  obtain ⟨n, b, φ, hb⟩ := TauCeti.exists_sum_dual_smul_eq (R := R) (M := M)
  exact continuous_linearMap_apply_of_sum_dual_smul_eq hb fun j => h (b j)

/-- **Joint continuity from matrix coefficients on finite projective modules.** Over a topological
semiring `R`, for finite projective modules `M` and `N` carrying their `R`-module topologies, a
family `f : X → M →ₗ[R] N` is jointly continuous on `X × M` if and only if every matrix coefficient
`x ↦ φ (f x m)` (`φ : Module.Dual R N`, `m : M`) is continuous. -/
theorem continuous_linearMap_apply_iff_forall_dual_of_projective {R M N X : Type*} [Semiring R]
    [TopologicalSpace R] [IsTopologicalSemiring R]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M] [IsModuleTopology R M]
    [Module.Finite R M] [Module.Projective R M]
    [AddCommMonoid N] [Module R N] [TopologicalSpace N] [IsModuleTopology R N]
    [Module.Finite R N] [Module.Projective R N] [TopologicalSpace X] (f : X → M →ₗ[R] N) :
    (Continuous fun p : X × M => f p.1 p.2) ↔
      ∀ (φ : Module.Dual R N) (m : M), Continuous fun x => φ (f x m) := by
  have := IsModuleTopology.toContinuousAdd R N
  exact (continuous_linearMap_apply_iff_of_projective f).trans
    ((forall_congr' fun _ => continuous_iff_forall_dual R).trans forall_comm)

end ProjectiveJointContinuity

/-- **Ideal multiples of a finite module are open.** If `I` is an open ideal of a topological ring
`R`, then `I • M` is open in a finite `R`-module `M` carrying the module topology. -/
theorem isOpen_smul_top {R M : Type*} [Ring R] [TopologicalSpace R] [IsTopologicalSemiring R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [TopologicalSpace M] [IsModuleTopology R M]
    {I : Ideal R} (hI : IsOpen (I : Set R)) : IsOpen ((I • ⊤ : Submodule R M) : Set M) := by
  have := toContinuousAdd R M
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' R M
  -- The image of the open box `Iⁿ` under the open surjection `π` is a neighbourhood of `0`
  -- contained in `I • M`.
  have hU : IsOpen (π '' Set.univ.pi fun _ ↦ (I : Set R)) :=
    isOpenMap_of_surjective hπ _ (isOpen_set_pi Set.finite_univ fun _ _ ↦ hI)
  refine (I • ⊤ : Submodule R M).toAddSubgroup.isOpen_of_mem_nhds
    (Filter.mem_of_superset (hU.mem_nhds ⟨0, fun _ _ ↦ I.zero_mem, map_zero π⟩) ?_)
  rintro _ ⟨v, hv, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_toAddSubgroup, ← LinearMap.sum_single_apply (φ := fun _ ↦ R) v,
    map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [show Pi.single i (v i) = v i • Pi.single i (1 : R) by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul]
  exact Submodule.smul_mem_smul (hv i (Set.mem_univ i)) Submodule.mem_top

open Filter Topology in
/-- **A spanning submodule over an open subring is open.** Let `S` be an open subring of a ring `R`
with separately continuous multiplication and continuous addition, and let `M` be an `R`-module
carrying the module topology. An `S`-submodule of `M` that spans `M` over `R` is open. Neither the
submodule nor `M` need be finitely generated. For the valuation ring of a field with a valuative
topology this is `Submodule.isOpen_of_span_eq_top`. -/
theorem isOpen_of_span_eq_top {R M : Type*} [Ring R] [TopologicalSpace R]
    [IsSemitopologicalRing R] [AddCommGroup M] [Module R M]
    [TopologicalSpace M] [IsModuleTopology R M] {S : Subring R} [Module S M] [IsScalarTower S R M]
    (hS : IsOpen (S : Set R)) {L : Submodule S M} (hL : Submodule.span R (L : Set M) = ⊤) :
    IsOpen (L : Set M) := by
  have hM := eq_moduleTopology R M
  -- Let `τ` be the coarsest topology on `M` for which every `m ↦ r • m`, `r : R`, is continuous
  -- into the discrete group `M ⧸ L`.
  let _ : TopologicalSpace (M ⧸ L.toAddSubgroup) := ⊥
  have : DiscreteTopology (M ⧸ L.toAddSubgroup) := ⟨rfl⟩
  let f : M →+ (R → M ⧸ L.toAddSubgroup) :=
    AddMonoidHom.pi fun r ↦ (QuotientAddGroup.mk' L.toAddSubgroup).comp
      (DistribSMul.toAddMonoidHom M r)
  let τ : TopologicalSpace M := .induced f inferInstance
  have : @IsTopologicalAddGroup M τ _ := isTopologicalAddGroup_induced f
  have hτ : @nhds M τ 0 = ⨅ r : R, 𝓟 {m | r • m ∈ L} := by
    simp [τ, f, nhds_induced, nhds_pi, Filter.pi, comap_iInf, nhds_discrete,
      ← principal_singleton, Set.preimage]
  have hmem {a : R} (ha : a ∈ S) {m : M} (hm : m ∈ L) : a • m ∈ L := by
    have h := L.smul_mem ⟨a, ha⟩ hm
    rwa [← smul_one_smul R, Subring.smul_def, smul_eq_mul, mul_one] at h
  have hmul (r : R) : Tendsto (r * ·) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_mul r).tendsto 0
  have hid (r : R) : ∀ᶠ m in @nhds M τ 0, r • m ∈ L :=
    hτ ▸ mem_iInf_of_mem r (mem_principal_self _)
  -- Scalar multiplication is continuous for `τ`, so the module topology is finer than `τ`.
  have hsmul : @ContinuousSMul R M _ _ τ := by
    refine ⟨continuous_of_continuousAt_zero₂ (AddMonoidHom.smul : R →+ M →+ M) ?_
      (fun a ↦ ?_) fun m ↦ ?_⟩
    all_goals
      simp only [ContinuousAt, nhds_prod_eq, map_zero, zero_apply]
      refine (tendsto_iInf.2 fun r ↦ tendsto_principal.2 ?_).mono_right hτ.ge
    · filter_upwards [((hmul r).eventually (hS.mem_nhds S.zero_mem)).prod_mk (hid 1)] with x hx
      simpa [mul_smul] using hmem hx.1 hx.2
    · simpa [mul_smul] using hid (r * a)
    · have hm : m ∈ Submodule.span R (L : Set M) := hL ▸ Submodule.mem_top
      simpa [mul_smul] using
        (hmul r).eventually (Submodule.eventually_smul_mem_of_mem_span hS hm)
  have hle : moduleTopology R M ≤ τ := moduleTopology_le R M
  have hLτ : IsOpen[τ] (L : Set M) :=
    L.toAddSubgroup.isOpen_of_mem_nhds (g := 0) (by simpa [Filter.Eventually] using hid 1)
  exact hLτ.mono (hM.trans_le hle)

/-- **A spanning submodule over a ring with open image is open.** Let `A` be an algebra over `R` in
which the image of `R` is open, with separately continuous multiplication and continuous addition,
and `V` an `A`-module carrying the module topology. An `R`-submodule of `V` that spans `V` over `A`
is open. -/
theorem _root_.Submodule.isOpen_of_isOpen_range_algebraMap {R A V : Type*} [CommRing R] [Ring A]
    [Algebra R A] [TopologicalSpace A] [IsSemitopologicalRing A] [AddCommGroup V] [Module R V]
    [Module A V] [IsScalarTower R A V] [TopologicalSpace V] [IsModuleTopology A V]
    (hR : IsOpen (Set.range (algebraMap R A))) {L : Submodule R V}
    (hL : Submodule.span A (L : Set V) = ⊤) : IsOpen (L : Set V) := by
  -- `L` is also a submodule over the image of `R`, an open subring of `A`
  let L' : Submodule (algebraMap R A).range V :=
    { L with
      smul_mem' := by
        rintro ⟨_, r, rfl⟩ x hx
        have h : algebraMap R A r • x ∈ L := (algebraMap_smul A r x).symm ▸ L.smul_mem r hx
        exact h }
  exact isOpen_of_span_eq_top (S := (algebraMap R A).range) (by rwa [RingHom.coe_range])
    (L := L') hL

/-- **A retract carries the module topology.** If a submodule `P` of a module with the module
topology admits a linear retraction `p : M → P`, then its subspace topology is the module
topology: the inclusion is continuous out of the module topology of `P`, and the identity of `P`
from the subspace topology factors as `p` after the inclusion. -/
theorem submodule_of_retraction {R M : Type*} [Semiring R] [TopologicalSpace R]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M] [IsModuleTopology R M]
    (P : Submodule R M) (p : M →ₗ[R] P) (hp : ∀ x : P, p x = x) : IsModuleTopology R P := by
  have := toContinuousAdd R M
  have : ContinuousAdd P := inferInstanceAs (ContinuousAdd P.toAddSubmonoid)
  refine of_continuous_id ?_
  have hp' : @Continuous M P _ (moduleTopology R P) p := by
    let _ : TopologicalSpace P := moduleTopology R P
    have := ModuleTopology.continuousAdd R P
    have := ModuleTopology.continuousSMul R P
    exact continuous_of_linearMap p
  -- The identity from the subspace topology to the module topology is `p ∘ P.subtype`.
  exact @Continuous.congr P P _ (moduleTopology R P) _ _
    (@Continuous.comp P M P _ _ (moduleTopology R P) _ _ hp' continuous_subtypeVal) hp

/-- **Subspaces carry the module topology.** Over a division ring, every subspace of a space with
the module topology carries the module topology as its subspace topology, being a retract. -/
instance instSubmodule {K V : Type*} [DivisionRing K] [TopologicalSpace K]
    [AddCommGroup V] [Module K V] [TopologicalSpace V] [IsModuleTopology K V]
    (P : Submodule K V) : IsModuleTopology K P :=
  have ⟨p, hp⟩ := P.exists_isCompl
  submodule_of_retraction P (P.projectionOnto p hp) (P.projectionOnto_apply_left hp)

end IsModuleTopology

namespace LinearEquiv

variable {R M N : Type*} [Semiring R] [TopologicalSpace R]
  [AddCommMonoid M] [Module R M] [TopologicalSpace M] [IsModuleTopology R M]
  [AddCommMonoid N] [Module R N] [TopologicalSpace N] [IsModuleTopology R N]

/-- Any linear equivalence between modules carrying the module topology is a continuous linear
equivalence. -/
def toContinuousLinearEquivOfIsModuleTopology (e : M ≃ₗ[R] N) : M ≃L[R] N :=
  let _ : ContinuousAdd M := IsModuleTopology.toContinuousAdd R M
  let _ : ContinuousAdd N := IsModuleTopology.toContinuousAdd R N
  { e with
    continuous_toFun := IsModuleTopology.continuous_of_linearMap e.toLinearMap
    continuous_invFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap }

/-- `LinearEquiv.toContinuousLinearEquivOfIsModuleTopology` has the same underlying function. -/
@[simp]
theorem coe_toContinuousLinearEquivOfIsModuleTopology (e : M ≃ₗ[R] N) :
    ⇑e.toContinuousLinearEquivOfIsModuleTopology = e := (rfl)

/-- The underlying linear equivalence of `LinearEquiv.toContinuousLinearEquivOfIsModuleTopology`
is the original equivalence. -/
@[simp]
theorem toLinearEquiv_toContinuousLinearEquivOfIsModuleTopology (e : M ≃ₗ[R] N) :
    e.toContinuousLinearEquivOfIsModuleTopology.toLinearEquiv = e := (rfl)

/-- Inverting `LinearEquiv.toContinuousLinearEquivOfIsModuleTopology` upgrades the inverse linear
equivalence. -/
@[simp]
theorem symm_toContinuousLinearEquivOfIsModuleTopology (e : M ≃ₗ[R] N) :
    e.toContinuousLinearEquivOfIsModuleTopology.symm =
      e.symm.toContinuousLinearEquivOfIsModuleTopology := (rfl)

end LinearEquiv

namespace AlgEquiv

variable {R A B : Type*} [CommSemiring R] [TopologicalSpace R]
  [Semiring A] [Algebra R A] [TopologicalSpace A] [IsModuleTopology R A] [CompactSpace A]
  [Semiring B] [Algebra R B] [TopologicalSpace B] [ContinuousAdd B] [ContinuousSMul R B]
  [T2Space B]

/-- An algebra equivalence from a compact algebra with the module topology to a Hausdorff
topological module is a continuous algebra equivalence. -/
def toContinuousAlgEquivOfIsModuleTopology (e : A ≃ₐ[R] B) : A ≃A[R] B :=
  have he : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  ⟨e, he, he.continuous_symm_of_equiv_compact_to_t2⟩

/-- The continuous equivalence has the original underlying algebra equivalence. -/
@[simp]
theorem toAlgEquiv_toContinuousAlgEquivOfIsModuleTopology (e : A ≃ₐ[R] B) :
    e.toContinuousAlgEquivOfIsModuleTopology.toAlgEquiv = e := (rfl)

/-- The continuous equivalence has the same forward map as `e`. -/
@[simp]
theorem coe_toContinuousAlgEquivOfIsModuleTopology (e : A ≃ₐ[R] B) :
    ⇑e.toContinuousAlgEquivOfIsModuleTopology = e := (rfl)

/-- The continuous equivalence has the same inverse map as `e`. -/
@[simp]
theorem coe_symm_toContinuousAlgEquivOfIsModuleTopology (e : A ≃ₐ[R] B) :
    ⇑e.toContinuousAlgEquivOfIsModuleTopology.symm = e.symm := (rfl)

end AlgEquiv

namespace LinearMap

section Surjective

variable {R M N : Type*} [Ring R] [TopologicalSpace R]
  [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsModuleTopology R M]
  [AddCommGroup N] [Module R N] [TopologicalSpace N] [IsModuleTopology R N]

/-- **Topological first isomorphism theorem for the module topology.** For a surjective linear map
`f : M →ₗ[R] N` between modules carrying the module topology, `M ⧸ ker f ≃ₗ[R] N` is a continuous
linear equivalence. -/
noncomputable def quotKerContinuousLinearEquivOfSurjective (f : M →ₗ[R] N)
    (hf : Function.Surjective f) : (M ⧸ LinearMap.ker f) ≃L[R] N :=
  (f.quotKerEquivOfSurjective hf).toContinuousLinearEquivOfIsModuleTopology

/-- The topological first isomorphism sends the class of `x` to `f x`. -/
@[simp]
theorem quotKerContinuousLinearEquivOfSurjective_apply_mk (f : M →ₗ[R] N)
    (hf : Function.Surjective f) (x : M) :
    f.quotKerContinuousLinearEquivOfSurjective hf (Submodule.Quotient.mk x) = f x := (rfl)

/-- The inverse of `LinearMap.quotKerContinuousLinearEquivOfSurjective` sends `f x` to the class
of `x`. -/
@[simp]
theorem quotKerContinuousLinearEquivOfSurjective_symm_apply (f : M →ₗ[R] N)
    (hf : Function.Surjective f) (x : M) :
    (f.quotKerContinuousLinearEquivOfSurjective hf).symm (f x) = Submodule.Quotient.mk x :=
  f.quotKerEquivOfSurjective_symm_apply hf x

/-- The underlying linear equivalence of `LinearMap.quotKerContinuousLinearEquivOfSurjective` is
`LinearMap.quotKerEquivOfSurjective`. -/
@[simp]
theorem toLinearEquiv_quotKerContinuousLinearEquivOfSurjective (f : M →ₗ[R] N)
    (hf : Function.Surjective f) :
    (f.quotKerContinuousLinearEquivOfSurjective hf).toLinearEquiv =
      f.quotKerEquivOfSurjective hf := (rfl)

end Surjective

section Presentation

variable {R F₁ F₂ M : Type*} [Ring R] [TopologicalSpace R]
  [AddCommGroup F₁] [Module R F₁] [TopologicalSpace F₁] [IsModuleTopology R F₁]
  [AddCommGroup F₂] [Module R F₂] [TopologicalSpace F₂] [IsModuleTopology R F₂]
  [AddCommGroup M] [Module R M]

/-- **Independence of presentation for quotient topologies.** Two surjective linear maps onto the
same `R`-module `M` from modules carrying the module topology induce a continuous linear
equivalence between the corresponding quotient modules, compatible with both presentations. No
topology on `M` is needed. -/
noncomputable def presentationContinuousLinearEquiv (π₁ : F₁ →ₗ[R] M)
    (hπ₁ : Function.Surjective π₁) (π₂ : F₂ →ₗ[R] M) (hπ₂ : Function.Surjective π₂) :
    (F₁ ⧸ LinearMap.ker π₁) ≃L[R] (F₂ ⧸ LinearMap.ker π₂) :=
  ((π₁.quotKerEquivOfSurjective hπ₁).trans
    (π₂.quotKerEquivOfSurjective hπ₂).symm).toContinuousLinearEquivOfIsModuleTopology

/-- `LinearMap.presentationContinuousLinearEquiv` commutes with the maps to `M` induced by both
presentations. -/
@[simp]
theorem liftQ_presentationContinuousLinearEquiv (π₁ : F₁ →ₗ[R] M)
    (hπ₁ : Function.Surjective π₁) (π₂ : F₂ →ₗ[R] M) (hπ₂ : Function.Surjective π₂)
    (x : F₁ ⧸ LinearMap.ker π₁) :
    (LinearMap.ker π₂).liftQ π₂ le_rfl (π₁.presentationContinuousLinearEquiv hπ₁ π₂ hπ₂ x) =
      (LinearMap.ker π₁).liftQ π₁ le_rfl x := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨z, hz⟩ := hπ₂ (π₁ y)
  simp [presentationContinuousLinearEquiv, ← hz]

/-- Inverting `LinearMap.presentationContinuousLinearEquiv` swaps the two presentations. -/
@[simp]
theorem symm_presentationContinuousLinearEquiv (π₁ : F₁ →ₗ[R] M)
    (hπ₁ : Function.Surjective π₁) (π₂ : F₂ →ₗ[R] M) (hπ₂ : Function.Surjective π₂) :
    (π₁.presentationContinuousLinearEquiv hπ₁ π₂ hπ₂).symm =
      π₂.presentationContinuousLinearEquiv hπ₂ π₁ hπ₁ := by
  ext x
  rfl

/-- The underlying linear equivalence of `LinearMap.presentationContinuousLinearEquiv` is the
composite of the algebraic first isomorphisms. -/
@[simp]
theorem toLinearEquiv_presentationContinuousLinearEquiv (π₁ : F₁ →ₗ[R] M)
    (hπ₁ : Function.Surjective π₁) (π₂ : F₂ →ₗ[R] M) (hπ₂ : Function.Surjective π₂) :
    (π₁.presentationContinuousLinearEquiv hπ₁ π₂ hπ₂).toLinearEquiv =
      (π₁.quotKerEquivOfSurjective hπ₁).trans (π₂.quotKerEquivOfSurjective hπ₂).symm := (rfl)

end Presentation

/-- A linear map from a module with the module topology is strict whenever its range, equipped with
the subspace topology, carries the module topology. -/
theorem isStrictMap_of_isModuleTopology_range {R M N : Type*} [Ring R] [TopologicalSpace R]
    [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsModuleTopology R M]
    [AddCommGroup N] [Module R N] [TopologicalSpace N] (f : M →ₗ[R] N)
    (hr : IsModuleTopology R (LinearMap.range f)) : Topology.IsStrictMap f := by
  have := IsModuleTopology.isTopologicalAddGroup R M
  rw [LinearMap.isStrictMap_iff_isOpenQuotientMap_rangeRestrict]
  exact IsModuleTopology.isOpenQuotientMap_of_surjective f.surjective_rangeRestrict

end LinearMap

namespace TauCeti

namespace ModuleTopology

variable {K V ι : Type*} [Semiring K] [TopologicalSpace K] [IsTopologicalSemiring K]
  [AddCommMonoid V] [Module K V] [TopologicalSpace V] [IsModuleTopology K V]

/-- The module topology is Hausdorff when the scalars are Hausdorff and the module has a basis,
including an infinite basis. -/
theorem t2Space (b : _root_.Module.Basis ι K V) [T2Space K] : T2Space V :=
  T2Space.of_injective_continuous
    (f := fun x i ↦ b.coord i x)
    (fun _ _ h ↦ b.ext_elem (congrFun h))
    (continuous_pi fun i ↦ IsModuleTopology.continuous_of_linearMap (b.coord i))

variable [Finite ι]

/-- Coordinates through a finite basis are continuous for the module topology. -/
theorem continuous_equivFun (b : _root_.Module.Basis ι K V) : Continuous b.equivFun :=
  IsModuleTopology.continuous_of_linearMap b.equivFun.toLinearMap

/-- The inverse of the coordinates through a finite basis is continuous for the module
topology. -/
theorem continuous_equivFun_symm (b : _root_.Module.Basis ι K V) : Continuous b.equivFun.symm :=
  let _ : ContinuousAdd V := IsModuleTopology.toContinuousAdd K V
  IsModuleTopology.continuous_of_linearMap b.equivFun.symm.toLinearMap

/-- Coordinates through a finite basis give a homeomorphism for the module topology. -/
noncomputable def equivFunHomeomorph (b : _root_.Module.Basis ι K V) : V ≃ₜ (ι → K) :=
  { b.equivFun with
    continuous_toFun := continuous_equivFun b
    continuous_invFun := continuous_equivFun_symm b }

@[simp]
theorem equivFunHomeomorph_apply (b : _root_.Module.Basis ι K V) (v : V) :
    equivFunHomeomorph b v = b.equivFun v := by
  simp [equivFunHomeomorph]

@[simp]
theorem equivFunHomeomorph_symm_apply (b : _root_.Module.Basis ι K V) (c : ι → K) :
    (equivFunHomeomorph b).symm c = b.equivFun.symm c := by
  simp [equivFunHomeomorph]

/-- The module topology is locally compact when the scalars are locally compact and the module
has a finite basis. -/
theorem locallyCompactSpace (b : _root_.Module.Basis ι K V) [LocallyCompactSpace K] :
    LocallyCompactSpace V :=
  (equivFunHomeomorph b).isOpenEmbedding.locallyCompactSpace

/-- The module topology is σ-compact when the scalars are σ-compact and the module has a finite
basis. -/
theorem sigmaCompactSpace (b : _root_.Module.Basis ι K V) [SigmaCompactSpace K] :
    SigmaCompactSpace V :=
  (equivFunHomeomorph b).isClosedEmbedding.sigmaCompactSpace

/-- The module topology is second countable when the scalars are second countable and the module
has a finite basis. -/
theorem secondCountableTopology (b : _root_.Module.Basis ι K V) [SecondCountableTopology K] :
    SecondCountableTopology V :=
  (equivFunHomeomorph b).isEmbedding.secondCountableTopology

section Repr

variable {R M N X ι κ : Type*} [Semiring R] [TopologicalSpace R] [IsTopologicalSemiring R]
  [AddCommMonoid M] [Module R M] [TopologicalSpace M] [IsModuleTopology R M]
  [AddCommMonoid N] [Module R N] [TopologicalSpace N] [IsModuleTopology R N]
  [TopologicalSpace X] [Finite ι] [Finite κ]

/-- **Joint continuity of a family of linear maps in basis coordinates.** For finite bases `b` of
`M` and `c` of `N` over a topological semiring `R`, with both modules carrying their module
topologies, a family `f` of linear maps `M → N` parametrised by a space `X` is jointly continuous
on `X × M` if and only if every coordinate function `x ↦ c.repr (f x (b j)) i` is continuous. -/
theorem continuous_linearMap_apply_iff_continuous_repr (b : _root_.Module.Basis ι R M)
    (c : _root_.Module.Basis κ R N) (f : X → M →ₗ[R] N) :
    (Continuous fun p : X × M => f p.1 p.2) ↔
      ∀ i j, Continuous fun x => c.repr (f x (b j)) i := by
  refine ⟨fun h i j => ?_, fun h => ?_⟩
  · have := IsModuleTopology.toContinuousAdd R N
    exact (IsModuleTopology.continuous_of_linearMap (c.coord i)).comp
      (h.comp (continuous_id.prodMk continuous_const))
  · cases nonempty_fintype ι
    have := IsModuleTopology.toContinuousAdd R N
    have hcol (j : ι) : Continuous fun x => f x (b j) := by
      rw [← (equivFunHomeomorph c).comp_continuous_iff, continuous_pi_iff]
      intro i
      simpa only [Function.comp_def, equivFunHomeomorph_apply, Module.Basis.equivFun_apply] using
        h i j
    exact IsModuleTopology.continuous_linearMap_apply_of_sum_dual_smul_eq
      (φ := b.coord) b.sum_equivFun hcol

end Repr

section toMatrix

variable {R M N X ι κ : Type*} [CommSemiring R] [TopologicalSpace R] [IsTopologicalSemiring R]
  [AddCommMonoid M] [Module R M] [TopologicalSpace M] [IsModuleTopology R M]
  [AddCommMonoid N] [Module R N] [TopologicalSpace N] [IsModuleTopology R N]
  [TopologicalSpace X] [Fintype ι] [DecidableEq ι] [Finite κ]

/-- **Joint continuity of a family of linear maps through its matrices.** For finite bases `b`
of `M` and `c` of `N` over a commutative topological semiring, with both modules carrying their
module topologies, a family `f` of linear maps `M → N` parametrised by a space `X` is jointly
continuous on `X × M` exactly when its matrix `x ↦ LinearMap.toMatrix b c (f x)` is continuous,
that is, when every matrix entry is. The bases may be empty. -/
theorem continuous_linearMap_apply_iff_continuous_toMatrix (b : _root_.Module.Basis ι R M)
    (c : _root_.Module.Basis κ R N) (f : X → M →ₗ[R] N) :
    (Continuous fun p : X × M => f p.1 p.2) ↔
      Continuous fun x => LinearMap.toMatrix b c (f x) :=
  (continuous_linearMap_apply_iff_continuous_repr b c f).trans
    ⟨fun h => continuous_matrix fun i j => by simpa only [LinearMap.toMatrix_apply] using h i j,
      fun h i j => by simpa only [LinearMap.toMatrix_apply] using h.matrix_elem i j⟩

end toMatrix

end ModuleTopology

/-- The module topology on a free module over a Hausdorff topological semiring is Hausdorff. -/
theorem t2Space_moduleTopology {R V : Type*} [Semiring R] [TopologicalSpace R]
    [IsTopologicalSemiring R] [T2Space R] [AddCommMonoid V] [Module R V] [Module.Free R V] :
    @T2Space V (moduleTopology R V) := by
  let _ : TopologicalSpace V := moduleTopology R V
  exact ModuleTopology.t2Space (Module.Free.chooseBasis R V)

/-- **The module topology is Hausdorff exactly when the kernel of a presentation is closed.** For
a linear surjection `q : F → M` from a module with its module topology, `moduleTopology A M` is
Hausdorff if and only if `ker q` is closed in `F`. No finiteness is needed: the module topology on
`M` is the quotient topology along `q`. -/
theorem t2Space_moduleTopology_iff_isClosed_ker {A M F : Type*} [Ring A] [TopologicalSpace A]
    [AddCommGroup M] [Module A M] [AddCommGroup F] [Module A F] [TopologicalSpace F]
    [IsModuleTopology A F] {q : F →ₗ[A] M} (hq : Function.Surjective q) :
    @T2Space M (moduleTopology A M) ↔ IsClosed (LinearMap.ker q : Set F) := by
  let _ : TopologicalSpace M := moduleTopology A M
  have _ : IsModuleTopology A M := ⟨rfl⟩
  have _ : IsTopologicalAddGroup M := IsModuleTopology.isTopologicalAddGroup A M
  rw [IsTopologicalAddGroup.t2Space_iff_zero_closed,
    ← (IsModuleTopology.isQuotientMap_of_surjective hq).isClosed_preimage]
  rfl

variable {K V : Type*} [DivisionRing K] [TopologicalSpace K] [IsTopologicalSemiring K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The module topology of a finite-dimensional space over a locally compact division ring
equipped with a topological semiring structure is locally compact. -/
theorem locallyCompactSpace_moduleTopology [LocallyCompactSpace K] :
    @LocallyCompactSpace V (moduleTopology K V) := by
  let _ : TopologicalSpace V := moduleTopology K V
  let b := Module.finBasis K V
  exact ModuleTopology.locallyCompactSpace b

/-- The module topology of a finite-dimensional space over a σ-compact division ring equipped
with a topological semiring structure is σ-compact. -/
theorem sigmaCompactSpace_moduleTopology [SigmaCompactSpace K] :
    @SigmaCompactSpace V (moduleTopology K V) := by
  let _ : TopologicalSpace V := moduleTopology K V
  let b := Module.finBasis K V
  exact ModuleTopology.sigmaCompactSpace b

omit [FiniteDimensional K V] in
/-- Every subspace of a space over a Hausdorff division ring equipped with a topological semiring
structure is closed for the module topology. -/
theorem _root_.Submodule.isClosed_of_isModuleTopology [T2Space K] [TopologicalSpace V]
    [IsModuleTopology K V] (W : Submodule K V) : IsClosed (W : Set V) := by
  have : T2Space (V ⧸ W) := ModuleTopology.t2Space (Module.Free.chooseBasis K (V ⧸ W))
  have : ContinuousAdd (V ⧸ W) := IsModuleTopology.toContinuousAdd K (V ⧸ W)
  have hW : (W : Set V) = W.mkQ ⁻¹' {0} := by
    ext x
    simp [Submodule.Quotient.mk_eq_zero]
  rw [hW]
  exact isClosed_singleton.preimage (IsModuleTopology.continuous_of_linearMap W.mkQ)

/-- A space on which scalars with the indiscrete topology act continuously, with zero, is
indiscrete. In particular, over a semiring with the indiscrete topology, the module topology of
any module is indiscrete. -/
theorem _root_.IndiscreteTopology.of_continuousSMul (R M : Type*) [MonoidWithZero R]
    [TopologicalSpace R] [IndiscreteTopology R] [Zero M] [MulActionWithZero R M]
    [TopologicalSpace M] [ContinuousSMul R M] : IndiscreteTopology M := by
  -- The indiscrete scalars `0` and `1` are inseparable, so `0 = 0 • x` and `x = 1 • x` are.
  have h (x : M) : Inseparable (0 : M) x := by
    simpa using (Inseparable.all (0 : R) 1).smul (.refl x)
  exact .of_forall_inseparable fun x y ↦ (h x).symm.trans (h y)

/-- A tensor product `M ⊗[𝕜] N` carrying the `𝕜`-module topology is a topological additive group;
unlike `IsModuleTopology.isTopologicalAddGroup`, this can be an instance because `𝕜` appears in the
type `TensorProduct 𝕜 M N`. -/
instance instIsTopologicalAddGroupTensorProductOfIsModuleTopology
    {𝕜 M N : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜]
    [AddCommGroup M] [Module 𝕜 M] [AddCommGroup N] [Module 𝕜 N]
    [TopologicalSpace (TensorProduct 𝕜 M N)] [IsModuleTopology 𝕜 (TensorProduct 𝕜 M N)] :
    IsTopologicalAddGroup (TensorProduct 𝕜 M N) :=
  IsModuleTopology.isTopologicalAddGroup 𝕜 (TensorProduct 𝕜 M N)

section ContinuousConstSMul

variable {R V : Type*} [Semiring R] [TopologicalSpace R]
  [AddCommMonoid V] [Module R V] [TopologicalSpace V] [IsModuleTopology R V]

/-- Every `R`-linear endomorphism acts continuously on a module carrying its `R`-module topology;
via `Units.continuousConstSMul`, this also equips `LinearMap.GeneralLinearGroup R V` with a
`ContinuousConstSMul` instance on `V`. -/
instance instContinuousConstSMulLinearMapOfIsModuleTopology :
    ContinuousConstSMul (V →ₗ[R] V) V :=
  have := IsModuleTopology.toContinuousAdd R V
  ⟨fun f ↦ IsModuleTopology.continuous_of_linearMap f⟩

/-- Every `R`-linear automorphism acts continuously on a module carrying its `R`-module topology. -/
instance instContinuousConstSMulLinearEquivOfIsModuleTopology :
    ContinuousConstSMul (V ≃ₗ[R] V) V :=
  have := IsModuleTopology.toContinuousAdd R V
  ⟨fun T ↦ IsModuleTopology.continuous_of_linearMap (T : V →ₗ[R] V)⟩

end ContinuousConstSMul

end TauCeti

section
open scoped TensorProduct

namespace TauCeti.ModuleTopology

variable {𝕜 M N : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜]
  [AddCommGroup M] [Module 𝕜 M] [AddCommGroup N] [Module 𝕜 N]

-- Scoped in `TauCeti.ModuleTopology` so `open scoped TensorProduct` stays unambiguous in `TauCeti`.
/-- Scoped default topology on `M ⊗[𝕜] N`, given by `moduleTopology 𝕜 (M ⊗[𝕜] N)`. -/
scoped instance instTopologicalSpaceTensorProduct : TopologicalSpace (M ⊗[𝕜] N) :=
  moduleTopology 𝕜 (M ⊗[𝕜] N)

/-- Under the scoped default topology `TauCeti.ModuleTopology`, `M ⊗[𝕜] N` carries the `𝕜`-module
topology. -/
scoped instance instIsModuleTopologyTensorProduct : IsModuleTopology 𝕜 (M ⊗[𝕜] N) := ⟨rfl⟩

end TauCeti.ModuleTopology

end
