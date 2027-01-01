/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.Algebra.Module.Spaces.WeakBilin
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Topology.Algebra.Module.LinearTopology.Tate.Lattice
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import TauCeti.Topology.Algebra.Nonarchimedean.EquicontinuousSum
import TauCeti.Topology.Algebra.Nonarchimedean.LinearTopology

/-!
# The dual of a discrete module

For a module `Q` over a commutative ring `R`, both regarded as discrete, every linear functional
on `Q` is continuous. This file topologizes the dual `Q* = Hom_R(Q, R)` by pointwise evaluation: a
net of functionals converges when its value at each `q : Q` is eventually constant. The submodules
`P^⊥` of the functionals vanishing on a finitely generated `P ≤ Q` form a basis of neighbourhoods of
zero, so the topology is linear, and `Q*` is Hausdorff and complete.

For `Q` free on a set `J` this is the product `J → R` of discrete modules; in particular `R⟦t⟧`
is the dual of a free module on countably many generators. When `R` is a field these are the
linearly compact spaces. The modules `Q*` for `Q` projective are the second factors
of the elementary Tate modules `P × Q*`.

The type `TauCeti.DiscreteDual R Q` is a synonym of `Module.Dual R Q`, since the latter has no
topology of its own and `R` is not assumed to carry one. Its topology is that of Mathlib's
`WeakBilin`, applied to the evaluation pairing, for the discrete topology on `R`.

## Main definitions

* `TauCeti.DiscreteDual R Q`: the dual of a discrete module, with the topology of pointwise
  evaluation.
* `TauCeti.DiscreteDual.dualAnnihilator P`: the functionals vanishing on a submodule `P` of `Q`.
* `TauCeti.DiscreteDual.dualMap f`: the continuous linear map `Q'* → Q*` dual to `f : Q → Q'`.
* `TauCeti.DiscreteDual.coord R j`: the `j`-th coordinate functional on a free module.
* `TauCeti.DiscreteDual.ofNullFamily c`: the continuous linear map `f ↦ ∑ f(eⱼ) cⱼ` on the dual of a
  free module with basis `eⱼ`, for a family `c` which tends to zero.

## Main results

* `TauCeti.DiscreteDual.continuous_iff`: continuity of a map to `Q*` is tested on each `q : Q`.
* `TauCeti.DiscreteDual.hasBasis_nhds_zero`: the submodules `P^⊥`, for `P` finitely generated, form
  a basis of neighbourhoods of zero.
* `TauCeti.DiscreteDual.isTateLattice_dualAnnihilator_supported`: in the dual of a free module, the
  functionals vanishing on finitely many basis vectors form a lattice.
* `TauCeti.DiscreteDual.isTateLattice_top`: the dual of a projective module is a lattice in itself.
* `TauCeti.DiscreteDual.hasSum_apply_single_smul_coord`,
  `TauCeti.DiscreteDual.continuousLinearMap_ext_coord`: functionals on a free module are convergent
  sums of multiples of the coordinate functionals, so a continuous linear map from the dual
  to a Hausdorff module is determined by its values on these.

## References

* V. Drinfeld, *Infinite-dimensional vector bundles in algebraic geometry: an introduction*, §3.1.
-/

public section

open Filter Topology

namespace TauCeti

variable (R Q : Type*) [CommRing R] [AddCommGroup Q] [Module R Q]

/-- The dual `Hom_R(Q, R)` of a discrete `R`-module `Q`, with the topology of pointwise evaluation
for the discrete topology on `R`. -/
@[expose] def DiscreteDual : Type _ := Module.Dual R Q

namespace DiscreteDual

noncomputable instance : AddCommGroup (DiscreteDual R Q) :=
  inferInstanceAs (AddCommGroup (Module.Dual R Q))

/-- Scalars acting on `R` and commuting with it act on `Q*` through the values of functionals. In
particular `Q*` is a module over `R`, and over every commutative ring over which `R` is an
algebra. -/
noncomputable instance {A : Type*} [Semiring A] [Module A R] [SMulCommClass R A R] :
    Module A (DiscreteDual R Q) :=
  inferInstanceAs (Module A (Module.Dual R Q))

/-- The actions of `R` and of `A` on `Q*` commute, so `A` acts on `R`-linear maps into `Q*`. -/
instance {A : Type*} [Semiring A] [Module A R] [SMulCommClass R A R] :
    SMulCommClass R A (DiscreteDual R Q) :=
  inferInstanceAs (SMulCommClass R A (Module.Dual R Q))

instance {A : Type*} [Semiring A] [Module A R] [SMulCommClass R A R] :
    IsScalarTower A R (DiscreteDual R Q) :=
  have := SMulCommClass.symm R A R
  have := IsScalarTower.of_commMonoid A R
  inferInstanceAs (IsScalarTower A R (Module.Dual R Q))

instance : FunLike (DiscreteDual R Q) Q R :=
  inferInstanceAs (FunLike (Module.Dual R Q) Q R)

instance : LinearMapClass (DiscreteDual R Q) R Q R :=
  inferInstanceAs (LinearMapClass (Module.Dual R Q) R Q R)

/-- The identification of `DiscreteDual R Q` with the module `Module.Dual R Q`, which has no
topology. -/
noncomputable def linearEquiv : DiscreteDual R Q ≃ₗ[R] Module.Dual R Q := LinearEquiv.refl _ _

/-- The topology of pointwise evaluation, for the discrete topology on `R`. -/
instance : TopologicalSpace (DiscreteDual R Q) :=
  letI : TopologicalSpace R := ⊥
  inferInstanceAs (TopologicalSpace (WeakBilin (.id : Module.Dual R Q →ₗ[R] Module.Dual R Q)))

variable {R Q}

@[simp]
theorem linearEquiv_apply (f : DiscreteDual R Q) (q : Q) : linearEquiv R Q f q = f q := (rfl)

@[simp]
theorem linearEquiv_symm_apply (f : Module.Dual R Q) (q : Q) :
    (linearEquiv R Q).symm f q = f q := (rfl)

@[ext]
theorem ext {f g : DiscreteDual R Q} (h : ∀ q, f q = g q) : f = g := DFunLike.ext f g h

/-- Two functionals on `J →₀ M` which agree on each `Finsupp.single j m` are equal. -/
@[ext high]
theorem ext_finsupp {J M : Type*} [AddCommGroup M] [Module R M] {f g : DiscreteDual R (J →₀ M)}
    (h : ∀ j m, f (.single j m) = g (.single j m)) : f = g :=
  (linearEquiv R _).injective (Finsupp.lhom_ext h)

instance : IsZeroApply (DiscreteDual R Q) where

instance : IsAddApply (DiscreteDual R Q) where

instance : IsNegApply (DiscreteDual R Q) where

instance : IsSubApply (DiscreteDual R Q) where

instance {A : Type*} [Semiring A] [Module A R] [SMulCommClass R A R] :
    IsSMulApply A (DiscreteDual R Q) where

/-- The topology of `DiscreteDual R Q` is induced by evaluation from the product topology on
`Q → R`, with `R` discrete. -/
theorem isInducing_coeFn [TopologicalSpace R] [DiscreteTopology R] :
    IsInducing (fun (f : DiscreteDual R Q) (q : Q) ↦ f q) := by
  obtain rfl : ‹TopologicalSpace R› = ⊥ := DiscreteTopology.eq_bot
  let _ : TopologicalSpace R := ⊥
  -- By definition the topology is the one induced by evaluation, for the discrete topology on `R`.
  exact ⟨rfl⟩

/-- A map to `DiscreteDual R Q` is continuous exactly when its value at each `q` is locally
constant. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {g : X → DiscreteDual R Q} :
    Continuous g ↔ ∀ q, IsLocallyConstant fun x ↦ g x q := by
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  simp_rw [isInducing_coeFn.continuous_iff, continuous_pi_iff, IsLocallyConstant.iff_continuous,
    Function.comp_apply]

/-- The value at `q` is a locally constant function of the functional. -/
theorem isLocallyConstant_apply (q : Q) : IsLocallyConstant fun f : DiscreteDual R Q ↦ f q :=
  continuous_iff.mp continuous_id q

instance : T2Space (DiscreteDual R Q) := by
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  exact .of_injective_continuous DFunLike.coe_injective isInducing_coeFn.continuous

instance [Subsingleton Q] : Subsingleton (DiscreteDual R Q) :=
  ⟨fun f g ↦ ext fun q ↦ by rw [Subsingleton.elim q 0, map_zero, map_zero]⟩

/-- The submodule `P^⊥` of the functionals which vanish on `P`. -/
noncomputable def dualAnnihilator (P : Submodule R Q) : Submodule R (DiscreteDual R Q) :=
  P.dualAnnihilator.comap (linearEquiv R Q).toLinearMap

@[simp]
theorem mem_dualAnnihilator {P : Submodule R Q} {f : DiscreteDual R Q} :
    f ∈ dualAnnihilator P ↔ ∀ q ∈ P, f q = 0 := by
  simp [dualAnnihilator]

theorem dualAnnihilator_anti : Antitone (dualAnnihilator (R := R) (Q := Q)) :=
  fun _ _ h ↦ Submodule.comap_mono (Submodule.dualAnnihilator_anti h)

/-- A functional vanishes on the span of `s` when it vanishes on `s`. -/
theorem mem_dualAnnihilator_span {s : Set Q} {f : DiscreteDual R Q} :
    f ∈ dualAnnihilator (Submodule.span R s) ↔ ∀ q ∈ s, f q = 0 := by
  rw [dualAnnihilator, Submodule.mem_comap, ← SetLike.mem_coe, Submodule.coe_dualAnnihilator_span]
  simp [Set.subset_def]

/-- The annihilator of a finitely generated submodule is open. -/
theorem isOpen_dualAnnihilator {P : Submodule R Q} (hP : P.FG) :
    IsOpen (dualAnnihilator P : Set (DiscreteDual R Q)) := by
  obtain ⟨s, rfl⟩ := hP
  have : (dualAnnihilator (Submodule.span R (s : Set Q)) : Set (DiscreteDual R Q)) =
      ⋂ q ∈ s, {f | f q = 0} := by
    ext f
    simp only [SetLike.mem_coe, mem_dualAnnihilator_span, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [this]
  exact isOpen_biInter_finset fun q _ ↦ (isLocallyConstant_apply q).isOpen_fiber 0

/-- The submodules `P^⊥`, for `P` a finitely generated submodule of `Q`, form a basis of
neighbourhoods of zero in `Q*`. -/
theorem hasBasis_nhds_zero :
    (𝓝 (0 : DiscreteDual R Q)).HasBasis (fun P : Submodule R Q ↦ P.FG)
      (fun P ↦ (dualAnnihilator P : Set (DiscreteDual R Q))) := by
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  refine ⟨fun U ↦ ⟨fun hU ↦ ?_, fun ⟨P, hP, hPU⟩ ↦
    mem_of_superset ((isOpen_dualAnnihilator hP).mem_nhds (zero_mem _)) hPU⟩⟩
  rw [isInducing_coeFn.nhds_eq_comap, mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨⟨s, t⟩, ⟨hs, ht⟩, hst⟩ := (hasBasis_pi fun _ ↦ (𝓝 _).basis_sets).mem_iff.mp
    (nhds_pi (a := fun q ↦ (0 : DiscreteDual R Q) q) ▸ hV)
  refine ⟨Submodule.span R s, Submodule.fg_span hs, fun f hf ↦ hVU (hst fun q hq ↦ ?_)⟩
  simpa [mem_dualAnnihilator_span.mp hf q hq] using mem_of_mem_nhds (ht q hq)

/-- For `Q = J →₀ R` free, the submodules of the functionals vanishing on the basis vectors with
index in a finite set `s` form a basis of neighbourhoods of zero in `Q*`. -/
theorem hasBasis_nhds_zero_finsupp {J : Type*} :
    (𝓝 (0 : DiscreteDual R (J →₀ R))).HasBasis (fun s : Set J ↦ s.Finite)
      (fun s ↦ (dualAnnihilator (Finsupp.supported R R s) : Set (DiscreteDual R (J →₀ R)))) := by
  classical
  refine hasBasis_nhds_zero.to_hasBasis (fun P hP ↦ ?_) fun s hs ↦
    ⟨_, Finsupp.supported_eq_span_single R s ▸ Submodule.fg_span (hs.image _), subset_rfl⟩
  obtain ⟨t, rfl⟩ := hP
  refine ⟨t.biUnion Finsupp.support, Finset.finite_toSet _, dualAnnihilator_anti ?_⟩
  refine Submodule.span_le.mpr fun q hq ↦ (Finsupp.mem_supported R q).mpr ?_
  exact_mod_cast Finset.subset_biUnion_of_mem Finsupp.support hq

/-- A functional on `J →₀ R` vanishes on the vectors supported in `s` when it vanishes on the basis
vectors with index in `s`. -/
theorem mem_dualAnnihilator_supported {J : Type*} {s : Set J} {f : DiscreteDual R (J →₀ R)} :
    f ∈ dualAnnihilator (Finsupp.supported R R s) ↔ ∀ j ∈ s, f (.single j 1) = 0 := by
  rw [Finsupp.supported_eq_span_single, mem_dualAnnihilator_span, Set.forall_mem_image]

section Map

variable {Q' Q'' : Type*} [AddCommGroup Q'] [Module R Q'] [AddCommGroup Q''] [Module R Q'']

/-- The continuous linear map `Q'* → Q*` dual to a linear map `Q → Q'`. -/
noncomputable def dualMap (φ : Q →ₗ[R] Q') : DiscreteDual R Q' →L[R] DiscreteDual R Q where
  toLinearMap := (linearEquiv R Q).symm.toLinearMap ∘ₗ φ.dualMap ∘ₗ (linearEquiv R Q').toLinearMap
  cont := continuous_iff.mpr fun q ↦ isLocallyConstant_apply (φ q)

@[simp]
theorem dualMap_apply (φ : Q →ₗ[R] Q') (f : DiscreteDual R Q') (q : Q) :
    dualMap φ f q = f (φ q) := (rfl)

@[simp]
theorem dualMap_id : dualMap (.id : Q →ₗ[R] Q) = .id R _ := by ext; simp

/-- Restricting a functional on `J →₀ R` to the vectors supported in the range of an injective map
`b : J' → J`, and extending it by zero on the other basis vectors, changes it by a functional which
vanishes on the vectors supported in the range of `b`. -/
theorem dualMap_lcomapDomain_dualMap_lmapDomain_sub_mem_dualAnnihilator {J J' : Type*}
    {b : J' → J} (hb : Function.Injective b) (f : DiscreteDual R (J →₀ R)) :
    dualMap (Finsupp.lcomapDomain b hb) (dualMap (Finsupp.lmapDomain R R b) f) - f ∈
      dualAnnihilator (Finsupp.supported R R (Set.range b)) := by
  refine mem_dualAnnihilator_supported.mpr ?_
  rintro _ ⟨j, rfl⟩
  simp [Finsupp.comapDomain_single]

/-- The isomorphism `Q'* ≃ Q*` dual to a linear equivalence `Q ≃ Q'`. -/
noncomputable def dualMapEquiv (e : Q ≃ₗ[R] Q') : DiscreteDual R Q' ≃L[R] DiscreteDual R Q :=
  .ofContinuousLinearMap (dualMap e.toLinearMap) (dualMap e.symm.toLinearMap) (by ext; simp)
    (by ext; simp)

@[simp]
theorem dualMapEquiv_apply (e : Q ≃ₗ[R] Q') (f : DiscreteDual R Q') (q : Q) :
    dualMapEquiv e f q = f (e q) := (rfl)

@[simp]
theorem dualMapEquiv_symm (e : Q ≃ₗ[R] Q') : (dualMapEquiv e).symm = dualMapEquiv e.symm := (rfl)

theorem dualMap_comp (ψ : Q' →ₗ[R] Q'') (φ : Q →ₗ[R] Q') :
    dualMap (ψ ∘ₗ φ) = (dualMap φ).comp (dualMap ψ) := by
  ext; simp

/-- In the dual of a free module, the functionals vanishing on finitely many basis vectors form a
lattice. -/
theorem isTateLattice_dualAnnihilator_supported {J : Type*} {s : Set J}
    (hs : s.Finite) : (dualAnnihilator (Finsupp.supported R R s)).IsTateLattice := by
  classical
  refine ⟨isOpen_dualAnnihilator (Finsupp.supported_eq_span_single R s ▸
    Submodule.fg_span (hs.image _)), fun U hU _ ↦ ?_⟩
  obtain ⟨t, ht, htU⟩ := hasBasis_nhds_zero_finsupp.mem_iff.mp (hU.mem_nhds U.zero_mem)
  -- Modulo `U`, the lattice is the image of the dual of the finite free module on `T = t \ s`.
  have : Finite ↑(t \ s) := ht.sdiff.to_subtype
  let ρ : (J →₀ R) →ₗ[R] (↑(t \ s) →₀ R) := Finsupp.lcomapDomain _ Subtype.val_injective
  have hρ {k : J} (hk : k ∉ t \ s) : ρ (.single k 1) = 0 :=
    Finsupp.comapDomain_single_of_notMem_range (by rwa [Subtype.range_coe]) _ _
  have hρ' (k : ↑(t \ s)) : ρ (.single k 1) = .single k 1 :=
    Finsupp.comapDomain_single _ _ _ _
  have : Module.Finite R (DiscreteDual R (↑(t \ s) →₀ R)) :=
    Module.Finite.equiv (linearEquiv R _).symm
  suffices (dualAnnihilator (Finsupp.supported R R s)).map U.mkQ =
      LinearMap.range (U.mkQ ∘ₗ (dualMap ρ).toLinearMap) from this ▸ Submodule.fg_range _
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun f hf ↦ ?_) ?_
  · refine ⟨dualMap (Finsupp.lmapDomain R R (↑)) f, (Submodule.Quotient.eq _).mpr
      (htU (mem_dualAnnihilator_supported.mpr fun k hk ↦ ?_))⟩
    by_cases hks : k ∈ s
    · simp [hρ (k := k) (by simp [hks]), mem_dualAnnihilator_supported.mp hf k hks]
    · simp [hρ' ⟨k, hk, hks⟩]
  · rintro _ ⟨g, rfl⟩
    refine ⟨dualMap ρ g, mem_dualAnnihilator_supported.mpr fun k hk ↦ ?_, rfl⟩
    simp [hρ (k := k) (by simp [hk])]

/-- The dual of a projective module is a lattice in itself. -/
theorem isTateLattice_top [Module.Projective R Q] :
    (⊤ : Submodule R (DiscreteDual R Q)).IsTateLattice := by
  have hfree : (⊤ : Submodule R (DiscreteDual R (Q →₀ R))).IsTateLattice := by
    convert isTateLattice_dualAnnihilator_supported (R := R) (J := Q) Set.finite_empty
    simp [Submodule.ext_iff]
  -- The dual of a projective module is a quotient of the dual of a free module.
  obtain ⟨s, hs⟩ := Module.projective_def'.mp ‹Module.Projective R Q›
  have hsurj : Submodule.map (dualMap s).toLinearMap ⊤ = ⊤ := by
    refine Submodule.map_top _ |>.trans (LinearMap.range_eq_top.mpr fun f ↦
      ⟨dualMap (Finsupp.linearCombination R id) f, ?_⟩)
    ext q
    simpa using congr(f ($hs q))
  exact ⟨isOpen_univ, fun U hU _ ↦ hsurj ▸ hfree.fg_map_map_mkQ (dualMap s) hU⟩

end Map

instance : IsTopologicalAddGroup (DiscreteDual R Q) :=
  letI : TopologicalSpace R := ⊥
  haveI : DiscreteTopology R := ⟨rfl⟩
  inferInstanceAs
    (IsTopologicalAddGroup (WeakBilin (.id : Module.Dual R Q →ₗ[R] Module.Dual R Q)))

instance : IsLinearTopology R (DiscreteDual R Q) := .mk_of_hasBasis R hasBasis_nhds_zero

/-- The uniform structure of the additive topological group `DiscreteDual R Q`. -/
noncomputable instance : UniformSpace (DiscreteDual R Q) :=
  IsTopologicalAddGroup.rightUniformSpace (DiscreteDual R Q)

instance : IsUniformAddGroup (DiscreteDual R Q) := isUniformAddGroup_of_addCommGroup

/-- The dual of a discrete module is complete: it is the closed subspace of the linear maps in the
product `Q → R` of discrete spaces. -/
instance : CompleteSpace (DiscreteDual R Q) := by
  let _ : UniformSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  let c : DiscreteDual R Q →+ (Q → R) :=
    { toFun := DFunLike.coe, map_zero' := by ext; simp, map_add' _ _ := by ext; simp }
  have hc : IsUniformInducing c := AddMonoidHom.isUniformInducing_of_isInducing isInducing_coeFn
  refine (completeSpace_iff_isComplete_range hc).mpr (IsClosed.isComplete ?_)
  have hcoe : ⇑c = (DFunLike.coe : Module.Dual R Q → Q → R) ∘ linearEquiv R Q := by
    ext f q
    simp [c]
  rw [hcoe, (linearEquiv R Q).surjective.range_comp]
  exact LinearMap.isClosed_range_coe Q R (RingHom.id R)

/-- The dual of a direct sum of two discrete modules is the product of the duals. -/
noncomputable def prodEquiv (Q' : Type*) [AddCommGroup Q'] [Module R Q'] :
    DiscreteDual R (Q × Q') ≃L[R] DiscreteDual R Q × DiscreteDual R Q' :=
  .ofContinuousLinearMap ((dualMap (.inl R Q Q')).prod (dualMap (.inr R Q Q')))
    ((dualMap (.fst R Q Q')).coprod (dualMap (.snd R Q Q')))
    (by ext <;> simp) (by ext f ⟨q, q'⟩; simp [← map_add])

@[simp]
theorem prodEquiv_apply_fst {Q' : Type*} [AddCommGroup Q'] [Module R Q']
    (f : DiscreteDual R (Q × Q')) (q : Q) : (prodEquiv Q' f).1 q = f (q, 0) := (rfl)

@[simp]
theorem prodEquiv_apply_snd {Q' : Type*} [AddCommGroup Q'] [Module R Q']
    (f : DiscreteDual R (Q × Q')) (q : Q') : (prodEquiv Q' f).2 q = f (0, q) := (rfl)

@[simp]
theorem prodEquiv_symm_apply {Q' : Type*} [AddCommGroup Q'] [Module R Q']
    (f : DiscreteDual R Q × DiscreteDual R Q') (q : Q × Q') :
    (prodEquiv Q').symm f q = f.1 q.1 + f.2 q.2 := (rfl)

section NullFamily

variable {J N : Type*}

variable (R) in
/-- The `j`-th coordinate functional on the free module `J →₀ R`. -/
noncomputable def coord (j : J) : DiscreteDual R (J →₀ R) :=
  (linearEquiv R (J →₀ R)).symm (FunLike.evalLinearMap R (J →₀ R) j)

@[simp]
theorem coord_apply (j : J) (x : J →₀ R) : coord R j x = x j := (rfl)

/-- The coordinate functionals on a free module tend to zero along the cofinite filter. -/
theorem tendsto_coord_cofinite : Tendsto (coord R : J → _) cofinite (𝓝 0) := by
  refine hasBasis_nhds_zero_finsupp.tendsto_right_iff.mpr fun s hs ↦ ?_
  filter_upwards [hs.compl_mem_cofinite] with j hj
  refine mem_dualAnnihilator_supported.mpr fun k hk ↦ ?_
  simpa using Finsupp.single_eq_of_ne fun h : j = k ↦ hj (h ▸ hk)

variable [AddCommGroup N] [Module R N] [UniformSpace N] [IsUniformAddGroup N]
  [IsLinearTopology R N] [CompleteSpace N] [T2Space N]

private theorem exists_hasSum_apply_single_smul {c : J → N} (hc : Tendsto c cofinite (𝓝 0)) :
    ∃ φ : DiscreteDual R (J →₀ R) →L[R] N, ∀ f, HasSum (fun j ↦ f (.single j 1) • c j) (φ f) := by
  have := IsLinearTopology.nonarchimedeanAddGroup R (M := N)
  have := IsLinearTopology.continuousConstSMul R N
  -- The terms tend to zero uniformly in `f`, since the submodules of `N` absorb all scalars.
  have h : Tendsto (fun p : J × DiscreteDual R (J →₀ R) ↦ p.2 (.single p.1 1) • c p.1)
      (cofinite ×ˢ ⊤) (𝓝 0) :=
    IsLinearTopology.tendsto_smul_zero R _ _ (hc.comp tendsto_fst)
  obtain ⟨g, hg⟩ : ∃ g : J → DiscreteDual R (J →₀ R) →L[R] N,
      ∀ j f, g j f = f (.single j 1) • c j :=
    ⟨fun j ↦
      { toLinearMap := ((linearEquiv R (J →₀ R)).toLinearMap.flip (.single j 1)).smulRight (c j)
        cont := ((isLocallyConstant_apply (R := R) (Finsupp.single j 1)).comp
          (· • c j)).continuous.congr fun f ↦ by simp }, fun j f ↦ by simp⟩
  simp only [← hg] at h ⊢
  exact exists_continuousLinearMap_hasSum_of_tendsto_cofinite_prod_top g h

/-- The continuous linear map `f ↦ ∑ f(eⱼ) cⱼ` on the dual of a free module with basis `eⱼ`, for a
family `c` which tends to zero in a complete Hausdorff linearly topologized module. -/
noncomputable def ofNullFamily (c : J → N) (hc : Tendsto c cofinite (𝓝 0)) :
    DiscreteDual R (J →₀ R) →L[R] N :=
  (exists_hasSum_apply_single_smul hc).choose

/-- The value of `TauCeti.DiscreteDual.ofNullFamily c` at `f` is the sum of the `f(eⱼ) cⱼ`. -/
theorem hasSum_ofNullFamily_apply (c : J → N) (hc : Tendsto c cofinite (𝓝 0))
    (f : DiscreteDual R (J →₀ R)) :
    HasSum (fun j ↦ f (.single j 1) • c j) (ofNullFamily c hc f) :=
  (exists_hasSum_apply_single_smul hc).choose_spec f

/-- The map `TauCeti.DiscreteDual.ofNullFamily c` sends the `j`-th coordinate functional to
`c j`. -/
@[simp]
theorem ofNullFamily_coord (c : J → N) (hc : Tendsto c cofinite (𝓝 0)) (j : J) :
    ofNullFamily c hc (coord R j) = c j := by
  classical
  refine (hasSum_ofNullFamily_apply c hc _).unique ?_
  convert hasSum_single j fun k hk ↦ ?_ using 1 <;> simp [*]

omit [AddCommGroup N] [Module R N] [UniformSpace N] [IsUniformAddGroup N]
  [IsLinearTopology R N] [CompleteSpace N] [T2Space N] in
/-- A functional on a free module is the sum of its values on the basis vectors times the coordinate
functionals. -/
theorem hasSum_apply_single_smul_coord (f : DiscreteDual R (J →₀ R)) :
    HasSum (fun j ↦ f (.single j 1) • coord R j) f := by
  have h := hasSum_ofNullFamily_apply _ (tendsto_coord_cofinite (R := R)) f
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  suffices ofNullFamily (coord R) tendsto_coord_cofinite f = f by rwa [this] at h
  -- Evaluation at `eₖ` is continuous and sends the `j`-th term to `f(eₖ)` for `j = k`, else to `0`.
  ext k a
  rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul]
  congr 1
  have hk := h.map ((linearEquiv R (J →₀ R)).toLinearMap.flip (.single k 1))
    ((isLocallyConstant_apply (Finsupp.single k 1)).continuous.congr fun f ↦ by simp)
  refine hk.unique ?_
  convert hasSum_single k fun j hj ↦ ?_ using 1 <;> simp [*]

/-- A continuous linear map from the dual of a free module to a Hausdorff module is determined by
its values on the coordinate functionals. -/
@[ext]
theorem continuousLinearMap_ext_coord {N : Type*} [AddCommMonoid N] [Module R N]
    [TopologicalSpace N] [T2Space N] {φ ψ : DiscreteDual R (J →₀ R) →L[R] N}
    (h : ∀ j, φ (coord R j) = ψ (coord R j)) : φ = ψ := by
  ext f
  have hf := hasSum_apply_single_smul_coord f
  exact (hf.mapL φ).unique (by simpa [h] using hf.mapL ψ)

end NullFamily

end DiscreteDual

end TauCeti
