/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.LinearAlgebra.Alternating.Conormal.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Finite
import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.Topology.Algebra.Group.DenseRange
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.Algebra.Module.LinearTopology.CompactTarget
import TauCeti.Topology.Algebra.Module.Multilinear.OpenSubmodule
import TauCeti.Topology.Algebra.Module.Quotient

/-!
# Completed exterior powers of a linearly topologized module

Let `A` be a module over a commutative ring `R` with a topology. Its **completed exterior power** of
degree `n` is the inverse limit

`CompletedExteriorPower R n A = lim_U ⋀[R]^n (A ⧸ U)`

over the open submodules `U` of `A`, with the inverse limit topology of the discrete modules
`⋀[R]^n (A ⧸ U)`. For `R = ℤ`, `n = 2` and a profinite abelian group `A` this is the profinite
exterior square `∧²_prof A = lim_U ∧² (A ⧸ U)` over the open subgroups of `A`.

If addition on `A` is separately continuous, the alternating map `a ↦ a₁ ∧ ⋯ ∧ aₙ` into the
completed exterior power is continuous. If `A` is also compact, this map is universal among
continuous alternating maps from `A` to compact Hausdorff modules with a linear topology and
continuous addition and negation. The algebraic exterior power `⋀[R]^n A` maps to the completed
one with dense image, but this map need not be injective when `A` is compact.

Any `R`-module `A` with a topology is allowed in the definition. The open submodules need not
separate the points of `A`, and only the largest quotient of `A` in which they do matters.

## Main definitions

* `TauCeti.CompletedExteriorPower`: the completed exterior power, with its projections
  `TauCeti.CompletedExteriorPower.proj` to the exterior powers of the discrete quotients.
* `TauCeti.CompletedExteriorPower.ofExteriorPower`: the map from the algebraic exterior power.
* `TauCeti.CompletedExteriorPower.ιMulti`: the canonical continuous alternating map.
* `TauCeti.CompletedExteriorPower.lift`, `TauCeti.CompletedExteriorPower.liftEquiv`: the
  continuous linear map induced by a continuous alternating map, and the resulting equivalence.
* `TauCeti.CompletedExteriorPower.map`, `TauCeti.CompletedExteriorPower.mapEquiv`: functoriality.
* `TauCeti.CompletedExteriorPower.equivOfDiscrete`: for discrete `A` the completed exterior power is
  the algebraic one.

## Main results

* The completed exterior power is Hausdorff and totally disconnected, its topology is linear, and it
  is compact if `A` is compact with separately continuous addition and `n ≠ 0`.
* `TauCeti.CompletedExteriorPower.dense_span_range_ιMulti`: the wedges span a dense submodule.
* `TauCeti.CompletedExteriorPower.existsUnique_forall_apply_ιMulti`: the universal property.
* `TauCeti.CompletedExteriorPower.subsingleton_of_dense_span_of_card_lt`: if `A` has separately
  continuous addition and fewer than `n` topological generators, its completed exterior power of
  degree `n` vanishes.

## References

* P. Koymans and C. Pagano, *Two-step nilpotent extensions are not anabelian*, Math. Z. 306 (2024),
  art. 31, arXiv:2301.10342, §4.1 and Proposition 4.3, for profinite abelian groups in degree two.
-/

public noncomputable section

open Filter Topology

namespace TauCeti

variable (R : Type*) (n : ℕ) (A : Type*) [CommRing R] [AddCommGroup A] [Module R A]
  [TopologicalSpace A]

/-- The exterior power of the quotient of `A` by an open submodule `U`, as a family in `U`. The
combinators for linear maps to and from products are given this family explicitly, because
elaboration times out if it has to be found by unification. -/
private abbrev level (U : {U : Submodule R A // IsOpen (U : Set A)}) : Type _ := ⋀[R]^n (A ⧸ U.val)

/-- The compatible families of elements of the exterior powers `⋀[R]^n (A ⧸ U)`, for `U` an open
submodule of `A`. This is the carrier of `TauCeti.CompletedExteriorPower`. -/
private def completedExteriorPowerSubmodule :
    Submodule R (∀ U : {U : Submodule R A // IsOpen (U : Set A)}, ⋀[R]^n (A ⧸ U.val)) :=
  ⨅ (U : {U : Submodule R A // IsOpen (U : Set A)})
    (V : {U : Submodule R A // IsOpen (U : Set A)}) (h : U.val ≤ V.val),
    LinearMap.eqLocus (M₂ := ⋀[R]^n (A ⧸ V.val))
      (exteriorPower.map n (Submodule.factor h) ∘ₗ LinearMap.proj (φ := level R n A) U)
      (LinearMap.proj (φ := level R n A) V)

/-- The compatible families are cut out by one condition for each pair `U ≤ V`. -/
private theorem mem_completedExteriorPowerSubmodule
    {x : ∀ U : {U : Submodule R A // IsOpen (U : Set A)}, ⋀[R]^n (A ⧸ U.val)} :
    x ∈ completedExteriorPowerSubmodule R n A ↔
      ∀ (U V : {U : Submodule R A // IsOpen (U : Set A)}) (h : U.val ≤ V.val),
        exteriorPower.map n (Submodule.factor h) (x U) = x V := by
  simp only [completedExteriorPowerSubmodule, Submodule.mem_iInf, LinearMap.mem_eqLocus,
    LinearMap.comp_apply, LinearMap.proj_apply]

/-- The **completed exterior power** of degree `n` of a topological module `A`: the inverse limit of
the exterior powers `⋀[R]^n (A ⧸ U)` over the open submodules `U` of `A`. -/
def CompletedExteriorPower : Type _ := completedExteriorPowerSubmodule R n A

namespace CompletedExteriorPower

@[no_expose] instance : AddCommMonoid (CompletedExteriorPower R n A) :=
  inferInstanceAs (AddCommMonoid (completedExteriorPowerSubmodule R n A))

@[no_expose] instance : Module R (CompletedExteriorPower R n A) :=
  inferInstanceAs (Module R (completedExteriorPowerSubmodule R n A))

/-- Integer multiples are defined through the action of `R`. So for `R = ℤ` the module structure of
the completed exterior power agrees with the one it has as an additive commutative group. -/
instance : AddCommGroup (CompletedExteriorPower R n A) :=
  Module.addCommMonoidToAddCommGroup R

variable {R n A}

/-- The projection of the completed exterior power of `A` to the exterior power of the quotient of
`A` by an open submodule `U`. -/
def proj (U : Submodule R A) (hU : IsOpen (U : Set A)) :
    CompletedExteriorPower R n A →ₗ[R] ⋀[R]^n (A ⧸ U) :=
  (LinearMap.proj (φ := level R n A) ⟨U, hU⟩).domRestrict (completedExteriorPowerSubmodule R n A)

/-- The projections are the components of the underlying compatible family. -/
private theorem proj_apply (U : {U : Submodule R A // IsOpen (U : Set A)})
    (x : CompletedExteriorPower R n A) : proj U.val U.property x = x.val U := rfl

/-- Elements of the completed exterior power are equal if all their projections are. -/
@[ext]
theorem ext {x y : CompletedExteriorPower R n A} (h : ∀ U hU, proj U hU x = proj U hU y) : x = y :=
  Subtype.ext (funext fun U ↦ h U.val U.property)

/-- The projections are compatible with the maps `A ⧸ U → A ⧸ V` for `U ≤ V`. -/
@[simp]
theorem map_factor_proj {U V : Submodule R A} (h : U ≤ V) (hU : IsOpen (U : Set A))
    (hV : IsOpen (V : Set A)) (x : CompletedExteriorPower R n A) :
    exteriorPower.map n (Submodule.factor h) (proj U hU x) = proj V hV x :=
  (mem_completedExteriorPowerSubmodule R n A).1 x.property ⟨U, hU⟩ ⟨V, hV⟩ h

/-- The element of the completed exterior power with prescribed compatible projections. -/
def mk (x : ∀ U : Submodule R A, IsOpen (U : Set A) → ⋀[R]^n (A ⧸ U))
    (hx : ∀ (U V : Submodule R A) (hU : IsOpen (U : Set A)) (hV : IsOpen (V : Set A)) (h : U ≤ V),
      exteriorPower.map n (Submodule.factor h) (x U hU) = x V hV) :
    CompletedExteriorPower R n A :=
  ⟨fun U ↦ x U.val U.property, (mem_completedExteriorPowerSubmodule R n A).2 fun U V h ↦
    hx U.val V.val U.property V.property h⟩

/-- The projections of `mk x hx` are the prescribed ones. -/
@[simp]
theorem proj_mk (x : ∀ U : Submodule R A, IsOpen (U : Set A) → ⋀[R]^n (A ⧸ U)) (hx)
    (U : Submodule R A) (hU : IsOpen (U : Set A)) : proj U hU (mk x hx) = x U hU := (rfl)

/-- The linear map into the completed exterior power with prescribed compatible composites with the
projections. -/
def linearMapMk {N : Type*} [AddCommMonoid N] [Module R N]
    (f : ∀ U : Submodule R A, IsOpen (U : Set A) → N →ₗ[R] ⋀[R]^n (A ⧸ U))
    (hf : ∀ (U V : Submodule R A) (hU : IsOpen (U : Set A)) (hV : IsOpen (V : Set A)) (h : U ≤ V),
      exteriorPower.map n (Submodule.factor h) ∘ₗ f U hU = f V hV) :
    N →ₗ[R] CompletedExteriorPower R n A :=
  (LinearMap.pi (φ := level R n A) fun U ↦ f U.val U.property).codRestrict
    (completedExteriorPowerSubmodule R n A)
    fun x ↦ (mem_completedExteriorPowerSubmodule R n A).2 fun U V h ↦
      LinearMap.congr_fun (hf U.val V.val U.property V.property h) x

/-- The projections of `linearMapMk f hf` are the prescribed ones. -/
@[simp]
theorem proj_linearMapMk {N : Type*} [AddCommMonoid N] [Module R N]
    (f : ∀ U : Submodule R A, IsOpen (U : Set A) → N →ₗ[R] ⋀[R]^n (A ⧸ U)) (hf)
    (U : Submodule R A) (hU : IsOpen (U : Set A)) (x : N) :
    proj U hU (linearMapMk f hf x) = f U hU x := (rfl)

/-! ### The topology -/

/-- The inverse limit topology of the discrete modules `⋀[R]^n (A ⧸ U)`. -/
@[no_expose] instance : TopologicalSpace (CompletedExteriorPower R n A) :=
  letI (U : Submodule R A) : TopologicalSpace (⋀[R]^n (A ⧸ U)) := ⊥
  inferInstanceAs (TopologicalSpace (completedExteriorPowerSubmodule R n A))

/-- The discrete topology on the exterior powers of the quotients of `A`. -/
private abbrev levelTopology (U : Submodule R A) : TopologicalSpace (⋀[R]^n (A ⧸ U)) := ⊥

attribute [local instance] levelTopology

omit [TopologicalSpace A] in
private theorem discreteTopology_level (U : Submodule R A) :
    DiscreteTopology (⋀[R]^n (A ⧸ U)) := ⟨rfl⟩

attribute [local instance] discreteTopology_level

instance : T2Space (CompletedExteriorPower R n A) :=
  inferInstanceAs (T2Space (completedExteriorPowerSubmodule R n A))

instance : TotallyDisconnectedSpace (CompletedExteriorPower R n A) :=
  inferInstanceAs (TotallyDisconnectedSpace (completedExteriorPowerSubmodule R n A))

/-- A map into the completed exterior power is continuous exactly when its projections are locally
constant. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → CompletedExteriorPower R n A} :
    Continuous f ↔ ∀ (U : Submodule R A) (hU : IsOpen (U : Set A)),
      IsLocallyConstant fun x ↦ proj U hU (f x) := by
  have key : Continuous f ↔ ∀ U : {U : Submodule R A // IsOpen (U : Set A)},
      Continuous fun x ↦ proj U.val U.property (f x) := by
    simp only [proj_apply]
    -- The topology is by definition the one induced from the product of the discrete levels.
    exact continuous_induced_rng.trans continuous_pi_iff
  rw [key]
  exact ⟨fun h U hU ↦ (IsLocallyConstant.iff_continuous _).2 (h ⟨U, hU⟩),
    fun h U ↦ (IsLocallyConstant.iff_continuous _).1 (h U.val U.property)⟩

/-- The projections are locally constant. -/
theorem isLocallyConstant_proj (U : Submodule R A) (hU : IsOpen (U : Set A)) :
    IsLocallyConstant (proj (n := n) U hU) :=
  continuous_iff.1 continuous_id U hU

instance : ContinuousConstSMul R (CompletedExteriorPower R n A) :=
  ⟨fun r ↦ continuous_iff.2 fun U hU ↦ by
    simpa [Function.comp_def] using (isLocallyConstant_proj U hU).comp (r • ·)⟩

instance : IsTopologicalAddGroup (CompletedExteriorPower R n A) where
  continuous_add := continuous_iff.2 fun U hU ↦ by
    simpa [Function.comp_def, Pi.add_def] using
      ((isLocallyConstant_proj (n := n) U hU).comp_continuous continuous_fst).add
        ((isLocallyConstant_proj U hU).comp_continuous continuous_snd)
  continuous_neg := by simpa only [neg_one_smul] using
    continuous_const_smul (T := CompletedExteriorPower R n A) (-1 : R)

/-- The projections have open kernels. -/
theorem isOpen_ker_proj (U : Submodule R A) (hU : IsOpen (U : Set A)) :
    IsOpen ((proj (n := n) U hU).ker : Set (CompletedExteriorPower R n A)) :=
  (isLocallyConstant_proj U hU).isOpen_fiber 0

/-- The fibres of the projections through `x` are a basis of neighbourhoods of `x`: finitely many
conditions on the projections of an element follow from one, since the open submodules are stable
under finite intersections. -/
theorem mem_nhds_iff {x : CompletedExteriorPower R n A} {s : Set (CompletedExteriorPower R n A)} :
    s ∈ 𝓝 x ↔ ∃ (U : Submodule R A) (hU : IsOpen (U : Set A)),
      {y | proj U hU y = proj U hU x} ⊆ s := by
  refine ⟨fun hs ↦ ?_, fun ⟨U, hU, hs⟩ ↦
    mem_of_superset (((isLocallyConstant_proj U hU).isOpen_fiber _).mem_nhds rfl) hs⟩
  -- The topology is by definition the one induced from the product of the discrete levels.
  obtain ⟨t, ht, hts⟩ := mem_nhds_induced _ x s |>.1 hs
  rw [nhds_pi, mem_pi'] at ht
  obtain ⟨I, t', ht', hI⟩ := ht
  -- The infimum of the finitely many open submodules involved controls all of them.
  have hopen : IsOpen ((I.inf (·.val) : Submodule R A) : Set A) := by
    rw [Submodule.coe_finsetInf]
    exact isOpen_biInter_finset fun U _ ↦ U.property
  refine ⟨I.inf (·.val), hopen, fun y hy ↦ hts (hI fun U hU ↦ ?_)⟩
  have hle : I.inf (·.val) ≤ U.val := Finset.inf_le (f := Subtype.val) hU
  have hyx : proj U.val U.property y = proj U.val U.property x := by
    rw [← map_factor_proj hle hopen, ← map_factor_proj hle hopen, hy]
  rw [proj_apply, proj_apply] at hyx
  exact hyx ▸ mem_of_mem_nhds (ht' U)

instance : IsLinearTopology R (CompletedExteriorPower R n A) := by
  refine isLinearTopology_iff_hasBasis_submodule.2 (hasBasis_iff.2 fun s ↦
    ⟨fun hs ↦ ?_, fun ⟨N, hN, hNs⟩ ↦ mem_of_superset hN hNs⟩)
  obtain ⟨U, hU, hUs⟩ := mem_nhds_iff.1 hs
  exact ⟨(proj U hU).ker, (isOpen_ker_proj U hU).mem_nhds (zero_mem _), fun y hy ↦
    hUs (by simpa using hy)⟩

/-- The completed exterior powers of positive degree of a compact module with separately
continuous addition are compact. The degree zero is excluded: `⋀[R]^0 (A ⧸ U)` is a copy of `R`. -/
instance [CompactSpace A] [SeparatelyContinuousAdd A] [NeZero n] :
    CompactSpace (CompletedExteriorPower R n A) := by
  -- The quotient by a submodule is the quotient by its underlying additive subgroup.
  have (U : {U : Submodule R A // IsOpen (U : Set A)}) : Finite (A ⧸ U.val) :=
    U.val.toAddSubgroup.quotient_finite_of_isOpen U.property
  -- The completed exterior power is by definition a subspace of a product of finite spaces.
  refine isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)
  simp only [completedExteriorPowerSubmodule, Submodule.coe_iInf]
  refine isClosed_iInter fun U ↦ isClosed_iInter fun V ↦ isClosed_iInter fun h ↦ ?_
  have hc : Continuous (exteriorPower.map n (Submodule.factor h)) := continuous_of_discreteTopology
  -- The equalizer submodule is by definition the set where the two maps agree.
  exact isClosed_eq (hc.comp (continuous_apply U)) (continuous_apply V)

/-! ### The canonical alternating map -/

variable (R n A) in
/-- The canonical map from the exterior power of `A` to its completed exterior power. It has dense
range (`denseRange_ofExteriorPower`) but is not injective in general. -/
def ofExteriorPower : ⋀[R]^n A →ₗ[R] CompletedExteriorPower R n A :=
  linearMapMk (fun U _ ↦ exteriorPower.map n U.mkQ) fun U V _ _ h ↦ by
    rw [← exteriorPower.map_comp, Submodule.factor_comp_mk]

/-- The projections of the image of an element of the algebraic exterior power. -/
@[simp]
theorem proj_ofExteriorPower (U : Submodule R A) (hU : IsOpen (U : Set A)) (x : ⋀[R]^n A) :
    proj U hU (ofExteriorPower R n A x) = exteriorPower.map n U.mkQ x := (rfl)

/-- The image of the exterior power of `A` is dense in the completed exterior power. -/
theorem denseRange_ofExteriorPower : DenseRange (ofExteriorPower R n A) := by
  refine fun x ↦ mem_closure_iff_nhds.2 fun s hs ↦ ?_
  obtain ⟨U, hU, hUs⟩ := mem_nhds_iff.1 hs
  obtain ⟨y, hy⟩ := exteriorPower.map_surjective U.mkQ_surjective (proj U hU x)
  exact ⟨_, hUs (by simpa using hy), y, rfl⟩

variable (R n A) in
/-- The canonical continuous alternating map `(a₁, …, aₙ) ↦ a₁ ∧ ⋯ ∧ aₙ` into the completed exterior
power, for `A` with separately continuous addition. If `A` is also compact, the map is universal
among continuous alternating maps from `A` to compact Hausdorff modules with a linear topology and
continuous addition and negation. See
`TauCeti.CompletedExteriorPower.existsUnique_forall_apply_ιMulti`. -/
def ιMulti [SeparatelyContinuousAdd A] : A [⋀^Fin n]→L[R] CompletedExteriorPower R n A where
  __ := (ofExteriorPower R n A).compAlternatingMap (exteriorPower.ιMulti R n)
  cont := by
    refine continuous_iff.2 fun U hU ↦ ?_
    -- The projection of a wedge only depends on the classes of its factors in `A ⧸ U`.
    have := Submodule.Quotient.discreteTopology_of_isOpen U hU
    have h : IsLocallyConstant fun (v : Fin n → A) i ↦ U.mkQ (v i) :=
      (IsLocallyConstant.iff_continuous _).2 (.piMap fun _ ↦ U.continuous_mkQ)
    simpa [Function.comp_def] using h.comp (exteriorPower.ιMulti R n)

section SeparatelyContinuousAdd

variable [SeparatelyContinuousAdd A]

/-- The canonical map sends the wedge of `v` to the wedge of `v`. -/
@[simp]
theorem ofExteriorPower_ιMulti (v : Fin n → A) :
    ofExteriorPower R n A (exteriorPower.ιMulti R n v) = ιMulti R n A v := (rfl)

/-- The projection of a wedge is the wedge of the classes. -/
@[simp]
theorem proj_ιMulti (U : Submodule R A) (hU : IsOpen (U : Set A)) (v : Fin n → A) :
    proj U hU (ιMulti R n A v) = exteriorPower.ιMulti R n fun i ↦ U.mkQ (v i) := by
  rw [← ofExteriorPower_ιMulti, proj_ofExteriorPower, exteriorPower.map_apply_ιMulti,
    Function.comp_def]

/-- The wedges `a₁ ∧ ⋯ ∧ aₙ` generate the completed exterior power topologically. -/
theorem dense_span_range_ιMulti :
    Dense (Submodule.span R (Set.range (ιMulti R n A)) : Set (CompletedExteriorPower R n A)) := by
  have : Submodule.span R (Set.range (ιMulti R n A)) = (ofExteriorPower R n A).range := by
    rw [LinearMap.range_eq_map, ← exteriorPower.ιMulti_span, Submodule.map_span, ← Set.range_comp]
    simp only [Function.comp_def, ofExteriorPower_ιMulti]
  rw [this, LinearMap.coe_range]
  exact denseRange_ofExteriorPower

/-- Continuous linear maps from the completed exterior power to a Hausdorff module are equal if
they agree on wedges. -/
@[ext]
theorem hom_ext {N : Type*} [AddCommMonoid N] [Module R N] [TopologicalSpace N] [T2Space N]
    {φ ψ : CompletedExteriorPower R n A →L[R] N}
    (h : φ.compContinuousAlternatingMap (ιMulti R n A) =
      ψ.compContinuousAlternatingMap (ιMulti R n A)) : φ = ψ :=
  ContinuousLinearMap.ext_on dense_span_range_ιMulti <| Set.forall_mem_range.2 fun v ↦ by
    simpa using DFunLike.congr_fun h v

/-- If `A` has separately continuous addition and fewer than `n` topological generators, its
completed exterior power of degree `n` vanishes. -/
theorem subsingleton_of_dense_span_of_card_lt {ι : Type*} [Finite ι] (g : ι → A)
    (hg : Dense (Submodule.span R (Set.range g) : Set A)) (hn : Nat.card ι < n) :
    Subsingleton (CompletedExteriorPower R n A) := by
  refine ⟨fun x y ↦ ext fun U hU ↦ ?_⟩
  -- The classes of the generators span the discrete quotient `A ⧸ U`.
  have hspan : Submodule.span R (Set.range (U.mkQ ∘ g)) = ⊤ := by
    rw [Set.range_comp, Submodule.span_image_mkQ_eq_top_iff]
    refine Submodule.eq_top_iff'.2 fun a ↦ ?_
    obtain ⟨x, u, hu, rfl⟩ := hg.denseRange_subtypeVal.exists_add_eq (U := U.toAddSubgroup) hU a
    exact add_mem (Submodule.mem_sup_right x.property) (Submodule.mem_sup_left hu)
  have := exteriorPower.subsingleton_of_span_eq_top_of_card_lt (U.mkQ ∘ g) hspan n hn
  exact Subsingleton.elim _ _

/-! ### The universal property -/

section Lift

variable [CompactSpace A] {N : Type*} [AddCommGroup N] [Module R N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [IsLinearTopology R N] [CompactSpace N] [T2Space N]

/-- **The universal property of the completed exterior power.** Let `A` be compact with separately
continuous addition. Every continuous alternating map from `A` to a compact Hausdorff module with
a linear topology and continuous addition and negation factors through `ιMulti R n A` by a unique
continuous linear map. -/
theorem existsUnique_forall_apply_ιMulti (c : A [⋀^Fin n]→L[R] N) :
    ∃! φ : CompletedExteriorPower R n A →L[R] N, ∀ v, φ (ιMulti R n A v) = c v := by
  refine ContinuousLinearMap.existsUnique_forall_apply_eq_of_forall_isOpen
    dense_span_range_ιMulti c fun V hV ↦ ?_
  -- Modulo `V`, the map `c` factors through the quotient of `A` by an open submodule `U`.
  choose U hU hUc using c.toContinuousMultilinearMap.exists_isOpen_forall_apply_mem hV
  have hUo : IsOpen ((⨅ i, U i : Submodule R A) : Set A) := by
    rw [Submodule.coe_iInf]
    exact isOpen_iInter_of_finite hU
  obtain ⟨β, hβ⟩ := Submodule.exists_compLinearMap_mkQ_eq (W := ⨅ i, U i)
    (α := V.mkQ.compAlternatingMap c.toAlternatingMap) <| Submodule.mem_conormalForms.2 fun v i hv ↦
      by simpa using hUc i v ((Submodule.mem_iInf _).1 hv i)
  exact ⟨exteriorPower.alternatingMapLinearEquiv β ∘ₗ proj _ hUo,
    (proj _ hUo).toAddMonoidHom.isOpen_ker_comp_left (isOpen_ker_proj _ hUo)
      (exteriorPower.alternatingMapLinearEquiv β).toAddMonoidHom,
    fun v ↦ by simpa using DFunLike.congr_fun hβ v⟩

/-- The continuous linear map out of the completed exterior power induced by a continuous
alternating map `c`. -/
def lift (c : A [⋀^Fin n]→L[R] N) : CompletedExteriorPower R n A →L[R] N :=
  (existsUnique_forall_apply_ιMulti c).exists.choose

/-- The induced map takes the wedge of `v` to `c v`. -/
@[simp]
theorem lift_ιMulti (c : A [⋀^Fin n]→L[R] N) (v : Fin n → A) : lift c (ιMulti R n A v) = c v :=
  (existsUnique_forall_apply_ιMulti c).exists.choose_spec v

/-- On the image of the algebraic exterior power, the induced map is the linear map which `c`
induces there. -/
@[simp]
theorem lift_ofExteriorPower (c : A [⋀^Fin n]→L[R] N) (x : ⋀[R]^n A) :
    lift c (ofExteriorPower R n A x) =
      exteriorPower.alternatingMapLinearEquiv c.toAlternatingMap x := by
  have h : (lift c).toLinearMap ∘ₗ ofExteriorPower R n A =
      exteriorPower.alternatingMapLinearEquiv c.toAlternatingMap :=
    exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ by simp)
  simpa using LinearMap.congr_fun h x

variable (R n A N) in
/-- The universal property as a linear equivalence between continuous alternating maps on `A` and
continuous linear maps on the completed exterior power. -/
def liftEquiv [ContinuousConstSMul R N] :
    (A [⋀^Fin n]→L[R] N) ≃ₗ[R] (CompletedExteriorPower R n A →L[R] N) where
  toFun := lift
  map_add' c d := hom_ext <| ContinuousAlternatingMap.ext fun v ↦ by simp
  map_smul' r c := hom_ext <| ContinuousAlternatingMap.ext fun v ↦ by simp
  invFun φ := φ.compContinuousAlternatingMap (ιMulti R n A)
  left_inv c := ContinuousAlternatingMap.ext fun v ↦ by simp
  right_inv φ := hom_ext <| ContinuousAlternatingMap.ext fun v ↦ by simp

@[simp]
theorem liftEquiv_apply [ContinuousConstSMul R N] (c : A [⋀^Fin n]→L[R] N) :
    liftEquiv R n A N c = lift c := (rfl)

@[simp]
theorem liftEquiv_symm_apply [ContinuousConstSMul R N] (φ : CompletedExteriorPower R n A →L[R] N) :
    (liftEquiv R n A N).symm φ = φ.compContinuousAlternatingMap (ιMulti R n A) := (rfl)

end Lift

end SeparatelyContinuousAdd

/-! ### Functoriality -/

section Map

variable {A' A'' : Type*} [AddCommGroup A'] [Module R A'] [TopologicalSpace A']
  [AddCommGroup A''] [Module R A''] [TopologicalSpace A'']

variable (n) in
/-- The continuous linear map between completed exterior powers induced by a continuous linear map
`f : A → A'`. No compactness is needed. -/
def map (f : A →L[R] A') : CompletedExteriorPower R n A →L[R] CompletedExteriorPower R n A' where
  toLinearMap := linearMapMk
    (fun U hU ↦ exteriorPower.map n (Submodule.mapQ (U.comap f.toLinearMap) U f.toLinearMap le_rfl)
      ∘ₗ proj _ (hU.preimage f.continuous)) fun U V hU hV h ↦ LinearMap.ext fun x ↦ by
    have hq : Submodule.factor h ∘ₗ Submodule.mapQ (U.comap f.toLinearMap) U f.toLinearMap le_rfl =
        Submodule.mapQ (V.comap f.toLinearMap) V f.toLinearMap le_rfl ∘ₗ
          Submodule.factor (Submodule.comap_mono h) :=
      Submodule.linearMap_qext _ (LinearMap.ext fun _ ↦ by simp)
    simp only [LinearMap.comp_apply]
    rw [exteriorPower.map_apply_map_of_comp_eq hq, map_factor_proj]
  cont := continuous_iff.2 fun U hU ↦ by
    simpa [Function.comp_def] using (isLocallyConstant_proj _ (hU.preimage f.continuous)).comp
      (exteriorPower.map n (Submodule.mapQ (U.comap f.toLinearMap) U f.toLinearMap le_rfl))

/-- The projection of `map n f x` at `U` is computed from the projection of `x` at the preimage of
`U`. -/
@[simp]
theorem proj_map (f : A →L[R] A') (U : Submodule R A') (hU : IsOpen (U : Set A'))
    (x : CompletedExteriorPower R n A) :
    proj U hU (map n f x) =
      exteriorPower.map n (Submodule.mapQ (U.comap f.toLinearMap) U f.toLinearMap le_rfl)
        (proj (U.comap f.toLinearMap) (hU.preimage f.continuous) x) := by
  simp only [map, ContinuousLinearMap.coe_mk', proj_linearMapMk, LinearMap.comp_apply]

/-- The canonical map from the algebraic exterior power is natural. -/
@[simp]
theorem map_ofExteriorPower (f : A →L[R] A') (x : ⋀[R]^n A) :
    map n f (ofExteriorPower R n A x) =
      ofExteriorPower R n A' (exteriorPower.map n f.toLinearMap x) := by
  refine ext fun U hU ↦ ?_
  simp only [proj_map, proj_ofExteriorPower]
  exact exteriorPower.map_apply_map_of_comp_eq (Submodule.mapQ_mkQ _ U f.toLinearMap) x

/-- The induced map takes the wedge of `v` to the wedge of `f ∘ v`. -/
@[simp]
theorem map_ιMulti [SeparatelyContinuousAdd A] [SeparatelyContinuousAdd A'] (f : A →L[R] A')
    (v : Fin n → A) :
    map n f (ιMulti R n A v) = ιMulti R n A' (f ∘ v) := by
  rw [← ofExteriorPower_ιMulti, map_ofExteriorPower, exteriorPower.map_apply_ιMulti,
    ← ofExteriorPower_ιMulti, ContinuousLinearMap.coe_coe]

/-- The identity induces the identity. -/
@[simp]
theorem map_id : map n (.id R A) = .id R (CompletedExteriorPower R n A) :=
  DFunLike.coe_injective <| denseRange_ofExteriorPower.equalizer (map n _).continuous continuous_id
    (funext fun x ↦ by simp)

/-- A composition induces the composition. -/
theorem map_comp (g : A' →L[R] A'') (f : A →L[R] A') : map n (g ∘L f) = map n g ∘L map n f :=
  DFunLike.coe_injective <| denseRange_ofExteriorPower.equalizer (map n _).continuous
    (map n g ∘L map n f).continuous (funext fun x ↦ by simp [exteriorPower.map_comp])

variable (n) in
/-- The continuous linear equivalence between completed exterior powers induced by a continuous
linear equivalence. -/
def mapEquiv (e : A ≃L[R] A') :
    CompletedExteriorPower R n A ≃L[R] CompletedExteriorPower R n A' :=
  .ofContinuousLinearMap (map n e.toContinuousLinearMap) (map n e.symm.toContinuousLinearMap)
    (by rw [← map_comp]; simp) (by rw [← map_comp]; simp)

@[simp]
theorem mapEquiv_apply (e : A ≃L[R] A') (x : CompletedExteriorPower R n A) :
    mapEquiv n e x = map n e.toContinuousLinearMap x := (rfl)

@[simp]
theorem mapEquiv_symm (e : A ≃L[R] A') : (mapEquiv n e).symm = mapEquiv n e.symm := (rfl)

/-- The induced maps `lift c` are natural in the source. -/
theorem lift_comp_map [SeparatelyContinuousAdd A] [SeparatelyContinuousAdd A'] [CompactSpace A]
    [CompactSpace A'] {N : Type*} [AddCommGroup N] [Module R N] [TopologicalSpace N]
    [IsTopologicalAddGroup N] [IsLinearTopology R N] [CompactSpace N] [T2Space N]
    (c : A' [⋀^Fin n]→L[R] N) (f : A →L[R] A') :
    lift c ∘L map n f = lift (c.compContinuousLinearMap f) := by
  ext v
  simp

end Map

/-! ### Discrete modules

If `A` is discrete then `0` is the smallest open submodule, so the inverse limit is its term
`⋀[R]^n (A ⧸ 0)`. -/

section Discrete

variable [DiscreteTopology A]

private theorem proj_bot_injective :
    Function.Injective (proj (R := R) (n := n) (A := A) ⊥ (isOpen_discrete _)) := fun x y hxy ↦ by
  ext U hU
  rw [← map_factor_proj bot_le (isOpen_discrete _), hxy, map_factor_proj]

/-- For discrete `A` the canonical map from the algebraic exterior power is bijective. -/
theorem ofExteriorPower_bijective : Function.Bijective (ofExteriorPower R n A) := by
  have h : proj ⊥ (isOpen_discrete _) ∘ ofExteriorPower R n A =
      exteriorPower.map n (⊥ : Submodule R A).mkQ :=
    funext fun x ↦ proj_ofExteriorPower _ _ x
  have hcomp : Function.Bijective (exteriorPower.map n (⊥ : Submodule R A).mkQ) := by
    rw [← Submodule.coe_quotEquivOfEqBot_symm ⊥ rfl]
    exact exteriorPower.map_bijective (LinearEquiv.bijective _)
  rw [← h] at hcomp
  exact ⟨hcomp.injective.of_comp, fun y ↦
    (hcomp.surjective (proj ⊥ (isOpen_discrete _) y)).imp fun _ hx ↦ proj_bot_injective hx⟩

/-- The completed exterior powers of a discrete module are discrete. -/
instance : DiscreteTopology (CompletedExteriorPower R n A) := by
  refine discreteTopology_iff_nhds.2 fun x ↦ le_antisymm (le_pure_iff.2 ?_) (pure_le_nhds x)
  exact mem_nhds_iff.2 ⟨⊥, isOpen_discrete _, fun _ hy ↦ proj_bot_injective hy⟩

variable (R n A) in
/-- For discrete `A`, for example a finite abelian group, the completed exterior power is the
algebraic one. -/
def equivOfDiscrete : ⋀[R]^n A ≃ₗ[R] CompletedExteriorPower R n A :=
  .ofBijective (ofExteriorPower R n A) ofExteriorPower_bijective

@[simp]
theorem equivOfDiscrete_apply (x : ⋀[R]^n A) :
    equivOfDiscrete R n A x = ofExteriorPower R n A x := (rfl)

@[simp]
theorem equivOfDiscrete_symm_ofExteriorPower (x : ⋀[R]^n A) :
    (equivOfDiscrete R n A).symm (ofExteriorPower R n A x) = x := by
  rw [← equivOfDiscrete_apply, LinearEquiv.symm_apply_apply]

/-- The inverse isomorphism sends the wedge of `v` to the wedge of `v`. -/
@[simp]
theorem equivOfDiscrete_symm_ιMulti (v : Fin n → A) :
    (equivOfDiscrete R n A).symm (ιMulti R n A v) = exteriorPower.ιMulti R n v := by
  rw [← ofExteriorPower_ιMulti, equivOfDiscrete_symm_ofExteriorPower]

end Discrete

end CompletedExteriorPower

end TauCeti
