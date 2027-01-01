/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Topology.Separation.Connected
import TauCeti.Algebra.Algebra.Pi
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Module.AutomaticContinuity
import TauCeti.Topology.Algebra.Module.Finite
import TauCeti.Topology.Algebra.Module.Submodule
import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.FiniteModule
import TauCeti.Topology.Maps.OpenQuotient

/-!
# Functions that are continuous into a finitely generated submodule

Let `R` be a topological ring and `M` an `R`-module without a topology. A finitely generated
submodule `N` of `M` has a natural topology, its `R`-module topology; for `R = ℤ_ℓ` this is the
`ℓ`-adic topology. A function `f` from a topological space `S` to `M` is *FG-continuous* if it takes
values in some finitely generated submodule `N` and is continuous as a function to `N`. Here `FG`
stands for "finitely generated", as in `Submodule.FG`.

This is the continuity condition of Fargues and Scholze for `ℓ`-adic coefficients. For a
`ℤ_ℓ`-algebra `A`, the FG-continuous functions `S → A` form the tensor product `A ⊗[ℤ_ℓ] C(S, ℤ_ℓ)`
(`TauCeti.tensorAlgEquivFGContinuous`). The condition uses neither a topology on `A` nor the
discrete topology alone: on a compact space, it gives the locally constant functions if `A` is
killed by `ℓ`, and all continuous functions if `A = ℚ_ℓ`.

The closure properties of FG-continuous functions are `fun_prop` lemmas. The tactic does not compose
FG-continuous functions with a linear or bilinear map that is a local variable; use
`TauCeti.FGContinuous.map` and `TauCeti.FGContinuous.map₂` for this.

## Main definitions

* `TauCeti.FGContinuous R f`: the function `f` is FG-continuous over `R`.
* `TauCeti.fgContinuousSubmodule`, `TauCeti.fgContinuousSubalgebra`: the module of FG-continuous
  functions to a module, and the algebra of those to an algebra.
* `TauCeti.fgContinuousComap`, `TauCeti.fgContinuousCompLeft`: functoriality in the space and in the
  algebra.
* `TauCeti.fgContinuousSubmoduleComap`, `TauCeti.constFGContinuousLinearMap`: functoriality in the
  space and the constant functions, for functions to a module.
* `TauCeti.constFGContinuous`, `TauCeti.ofContinuousMapFGContinuous`: the constant functions and the
  continuous functions to `R`, as FG-continuous functions to an algebra.
* `TauCeti.continuousMapAlgEquivFGContinuous`: the FG-continuous functions to `R` are the continuous
  ones.
* `TauCeti.instModuleFGContinuousSubmodule`: for an `R`-algebra `Λ`, the FG-continuous functions to
  a `Λ`-module form a module over the ring of those to `Λ`.

## Main results

* `TauCeti.FGContinuous.of_continuous`: a linear map applied to a continuous function into a
  finitely generated module with its module topology is FG-continuous.
* `TauCeti.FGContinuous.of_isScalarTower`: an FG-continuous function over `R` is FG-continuous over
  every topological `R`-algebra `A` that acts on the module.
* `Topology.IsQuotientMap.fgContinuous_iff`, `TauCeti.fgContinuous_sigma_iff`,
  `TauCeti.FGContinuous.of_forall_comp`: FG-continuity can be tested along quotient maps, on finite
  disjoint unions, and on finite jointly surjective families of continuous maps from compact spaces
  to a Hausdorff space.
* `TauCeti.FGContinuous.of_iUnion_isOpen`: FG-continuity can be tested on a finite open cover.
* `IsLocallyConstant.fgContinuous_apply_of_finite_range`: a locally constant choice, with finitely
  many values, among FG-continuous functions is FG-continuous. The case of a compact space is
  `IsLocallyConstant.fgContinuous_apply`.
* `TauCeti.exists_finite_subalgebra_forall_mem_of_fgContinuous`: a family of homomorphisms from an
  algebra of finite type to an integral algebra, FG-continuous at each element, has values in one
  finite subalgebra.
* `TauCeti.fgContinuous_pi_iff`: a function to a finite product of modules is FG-continuous exactly
  when its coordinates are.
* `TauCeti.fgContinuous_iff_continuous_and_exists_fg`: comparison with continuity for a Hausdorff
  topological `R`-module `M`, over a compact ring.
* `TauCeti.fgContinuous_iff_continuous_of_isOpen`: over a compact ring and on a compact space,
  FG-continuity agrees with continuity when the Hausdorff topological module `M` has a finitely
  generated open submodule.
* `IsAdic.fgContinuous_iff`: over an `I`-adic ring, the topology on the finitely generated submodule
  is the `I`-adic one.
* `IsAdic.fgContinuous_comp_iff_of_injective`: over a noetherian `I`-adic ring, FG-continuity can be
  tested after an injective linear map.
* `TauCeti.fgContinuous_iff_exists_sum_smul`: over a noetherian profinite ring, the FG-continuous
  functions are the finite sums `s ↦ ∑ i, c i s • m i` with `c i` continuous.
* `TauCeti.fgContinuous_comp_iff_of_injective`: over a noetherian profinite ring, FG-continuity can
  be tested after an injective linear map.
* `TauCeti.fgContinuous_linearMap_iff`: over a noetherian profinite ring, a family of linear maps on
  a finitely generated module is FG-continuous exactly when it is so at each element.
* `TauCeti.FGContinuous.isClosed_eq`: over a noetherian compact Hausdorff ring, two
  FG-continuous functions agree on a closed set.
* `TauCeti.span_range_constFGContinuousLinearMap`: over a noetherian profinite ring, the
  FG-continuous functions to a `Λ`-module are generated by the constant functions, over the ring of
  FG-continuous functions to `Λ`.
* `TauCeti.fgContinuous_iff_isLocallyConstant_of_isOpen_torsionOf`: on a compact space, the
  FG-continuous functions to a module whose elements have open annihilators are the locally constant
  functions.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.1.
-/

public section

open Topology
open scoped TensorProduct

namespace TauCeti

section Defs

variable (R : Type*) {S M : Type*} [Semiring R] [TopologicalSpace R] [TopologicalSpace S]
  [AddCommMonoid M] [Module R M]

/-- A function `f : S → M` from a topological space to a module over a topological ring `R` is
*FG-continuous* if it takes values in a finitely generated `R`-submodule `N` of `M` and is
continuous for the `R`-module topology of `N`. -/
@[fun_prop]
def FGContinuous (f : S → M) : Prop :=
  ∃ (N : Submodule R M) (h : ∀ s, f s ∈ N), N.FG ∧
    @Continuous S N _ (moduleTopology R N) fun s ↦ ⟨f s, h s⟩

variable {R} in
/-- A function is FG-continuous exactly when it takes values in a finitely generated submodule and
is continuous for the module topology of that submodule. -/
theorem fgContinuous_iff {f : S → M} : FGContinuous R f ↔
    ∃ (N : Submodule R M) (h : ∀ s, f s ∈ N), N.FG ∧
      @Continuous S N _ (moduleTopology R N) fun s ↦ ⟨f s, h s⟩ := .rfl

end Defs

namespace FGContinuous

section Semiring

variable {R S T M M' : Type*} [Semiring R] [TopologicalSpace R]
  [TopologicalSpace S] [TopologicalSpace T] [AddCommMonoid M] [Module R M]
  [AddCommMonoid M'] [Module R M'] {f : S → M}

/-- A linear map applied to a continuous function into a finitely generated module with its module
topology is FG-continuous. Every FG-continuous function has this form, for the inclusion of a
finitely generated submodule. -/
@[fun_prop]
theorem of_continuous {P : Type*} [AddCommMonoid P] [Module R P] [Module.Finite R P]
    [TopologicalSpace P] [IsModuleTopology R P] {g : S → P} (hg : Continuous g)
    (φ : P →ₗ[R] M) : FGContinuous R fun s ↦ φ (g s) := by
  let _ : TopologicalSpace (LinearMap.range φ) := moduleTopology R _
  have := ModuleTopology.continuousAdd R (LinearMap.range φ)
  have := ModuleTopology.continuousSMul R (LinearMap.range φ)
  exact ⟨LinearMap.range φ, fun s ↦ φ.mem_range_self (g s),
    (LinearMap.range_eq_map φ) ▸ Module.Finite.fg_top.map φ,
    (IsModuleTopology.continuous_of_linearMap φ.rangeRestrict).comp hg⟩

/-- FG-continuity is preserved by linear maps. -/
@[fun_prop]
theorem map (hf : FGContinuous R f) (φ : M →ₗ[R] M') :
    FGContinuous R fun s ↦ φ (f s) := by
  obtain ⟨N, _, hN, hf⟩ := hf
  let _ : TopologicalSpace N := moduleTopology R N
  have : Module.Finite R N := .of_fg hN
  exact of_continuous hf (φ ∘ₗ N.subtype)

/-- FG-continuity is preserved by continuous changes of the source. -/
@[fun_prop]
theorem comp (hf : FGContinuous R f) {π : T → S} (hπ : Continuous π) :
    FGContinuous R fun t ↦ f (π t) := by
  obtain ⟨N, h, hN, hf⟩ := hf
  let _ : TopologicalSpace N := moduleTopology R N
  exact ⟨N, fun t ↦ h (π t), hN, hf.comp hπ⟩

/-- FG-continuity can be tested after composition with a quotient map. -/
theorem _root_.Topology.IsQuotientMap.fgContinuous_iff {π : T → S}
    (hπ : IsQuotientMap π) :
    FGContinuous R f ↔ FGContinuous R fun t ↦ f (π t) := by
  refine ⟨fun hf ↦ hf.comp hπ.continuous, fun ⟨N, h, hN, hf⟩ ↦ ?_⟩
  let _ : TopologicalSpace N := moduleTopology R N
  exact ⟨N, hπ.surjective.forall.2 h, hN, hπ.continuous_iff.2 hf⟩

/-- Constant functions are FG-continuous. -/
@[fun_prop]
theorem const (m : M) : FGContinuous R fun _ : S ↦ m :=
  ⟨R ∙ m, fun _ ↦ Submodule.mem_span_singleton_self m, Submodule.fg_span_singleton m,
    @continuous_const _ _ _ (moduleTopology R _) _⟩

/-- The zero function is FG-continuous. -/
theorem zero : FGContinuous R fun _ : S ↦ (0 : M) := .const 0

/-- FG-continuity is preserved by multiplication with a scalar. -/
@[fun_prop]
theorem const_smul (hf : FGContinuous R f) (r : R) : FGContinuous R fun s ↦ r • f s := by
  obtain ⟨N, h, hN, hf⟩ := hf
  let _ : TopologicalSpace N := moduleTopology R N
  have := ModuleTopology.continuousSMul R N
  exact ⟨N, fun s ↦ N.smul_mem r (h s), hN, hf.const_smul r⟩

/-- The negative of an FG-continuous function is FG-continuous. -/
@[fun_prop]
theorem neg {M : Type*} [AddCommGroup M] [Module R M] {f : S → M} (hf : FGContinuous R f) :
    FGContinuous R fun s ↦ -f s := by
  simpa using hf.map (LinearEquiv.neg R).toLinearMap

/-- The sum of two FG-continuous functions is FG-continuous. -/
@[fun_prop]
theorem add {f' : S → M} (hf : FGContinuous R f) (hf' : FGContinuous R f') :
    FGContinuous R fun s ↦ f s + f' s := by
  obtain ⟨N, h, hN, hf⟩ := hf
  obtain ⟨N', h', hN', hf'⟩ := hf'
  let _ : TopologicalSpace N := moduleTopology R N
  let _ : TopologicalSpace N' := moduleTopology R N'
  let _ : TopologicalSpace ↥(N ⊔ N') := moduleTopology R _
  have := ModuleTopology.continuousAdd R ↥(N ⊔ N')
  exact ⟨N ⊔ N', fun s ↦ add_mem (Submodule.mem_sup_left (h s)) (Submodule.mem_sup_right (h' s)),
    hN.sup hN',
    ((IsModuleTopology.continuous_of_linearMap (Submodule.inclusion le_sup_left)).comp hf).add
      ((IsModuleTopology.continuous_of_linearMap (Submodule.inclusion le_sup_right)).comp hf')⟩

/-- The difference of two FG-continuous functions is FG-continuous. -/
@[fun_prop]
theorem sub {M : Type*} [AddCommGroup M] [Module R M] {f f' : S → M} (hf : FGContinuous R f)
    (hf' : FGContinuous R f') : FGContinuous R fun s ↦ f s - f' s := by
  simpa only [sub_eq_add_neg] using hf.add hf'.neg

/-- A finite sum of FG-continuous functions is FG-continuous. -/
@[fun_prop]
theorem sum {ι : Type*} {t : Finset ι} {f : ι → S → M} (hf : ∀ i ∈ t, FGContinuous R (f i)) :
    FGContinuous R fun s ↦ ∑ i ∈ t, f i s := by
  simpa only [Finset.sum_fn] using Finset.sum_induction f (FGContinuous R) (fun _ _ ↦ .add) .zero hf

/-- A function to a finite product of modules is FG-continuous if its coordinates are. -/
@[fun_prop]
theorem pi {ι : Type*} [Finite ι] {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    {f : S → ∀ i, M i} (hf : ∀ i, FGContinuous R fun s ↦ f s i) : FGContinuous R f := by
  classical
  cases nonempty_fintype ι
  simpa only [LinearMap.coe_single, LinearMap.sum_single_apply] using
    sum (t := .univ) fun i _ ↦ (hf i).map (LinearMap.single R M i)

/-- A function to a finite product of modules is FG-continuous exactly when its coordinates are. -/
theorem _root_.TauCeti.fgContinuous_pi_iff {ι : Type*} [Finite ι] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] {f : S → ∀ i, M i} :
    FGContinuous R f ↔ ∀ i, FGContinuous R fun s ↦ f s i :=
  ⟨fun hf i ↦ by simpa only [LinearMap.proj_apply] using hf.map (LinearMap.proj i), .pi⟩

/-- A function on a finite disjoint union is FG-continuous exactly when its restrictions to the
summands are. -/
@[simp]
theorem _root_.TauCeti.fgContinuous_sigma_iff {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {f : (Σ i, X i) → M} :
    FGContinuous R f ↔ ∀ i, FGContinuous R fun x : X i ↦ f ⟨i, x⟩ := by
  refine ⟨fun hf i ↦ hf.comp continuous_sigmaMk, fun hf ↦ ?_⟩
  choose N h hN hf using hf
  let _ (i : ι) : TopologicalSpace (N i) := moduleTopology R (N i)
  let _ : TopologicalSpace ↥(⨆ i, N i) := moduleTopology R _
  have := ModuleTopology.continuousAdd R ↥(⨆ i, N i)
  exact ⟨⨆ i, N i, fun x ↦ Submodule.mem_iSup_of_mem x.1 (h x.1 x.2), Submodule.fg_iSup N hN,
    continuous_sigma fun i ↦
      (IsModuleTopology.continuous_of_linearMap (Submodule.inclusion (le_iSup N i))).comp (hf i)⟩

/-- FG-continuity is local for finite jointly surjective families of maps from compact spaces to a
Hausdorff space. -/
theorem of_forall_comp {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [T2Space S] {π : ∀ i, X i → S}
    (hπ : ∀ i, Continuous (π i)) (hsurj : ∀ s, ∃ i x, π i x = s)
    (hf : ∀ i, FGContinuous R fun x ↦ f (π i x)) : FGContinuous R f :=
  have hq : IsQuotientMap fun x : Σ i, X i ↦ π x.1 x.2 :=
    .of_surjective_continuous (fun s ↦ let ⟨i, x, h⟩ := hsurj s; ⟨⟨i, x⟩, h⟩) (continuous_sigma hπ)
  hq.fgContinuous_iff.2 (fgContinuous_sigma_iff.2 hf)

/-- FG-continuity can be tested on the members of a finite open cover. -/
theorem of_iUnion_isOpen {ι : Type*} [Finite ι] {U : ι → Set S} (hU : ∀ i, IsOpen (U i))
    (hcov : ⋃ i, U i = Set.univ) (hf : ∀ i, FGContinuous R fun s : U i ↦ f s) :
    FGContinuous R f := by
  have hq : IsQuotientMap fun x : Σ i, U i ↦ (x.2 : S) :=
    (isOpenMap_sigma.2 fun i ↦ (hU i).isOpenMap_subtypeVal).isQuotientMap
      (continuous_sigma fun _ ↦ continuous_subtypeVal) fun s ↦
        let ⟨i, hi⟩ := Set.iUnion_eq_univ_iff.1 hcov s
        ⟨⟨i, s, hi⟩, rfl⟩
  exact hq.fgContinuous_iff.2 (fgContinuous_sigma_iff.2 hf)

/-- A function that is chosen among FG-continuous functions `F i` by a locally constant index `q`
with finitely many values is FG-continuous. -/
theorem _root_.IsLocallyConstant.fgContinuous_apply_of_finite_range {ι : Type*} {q : S → ι}
    (hq : IsLocallyConstant q) (hfin : (Set.range q).Finite) {F : ι → S → M}
    (hF : ∀ i, FGContinuous R (F i)) : FGContinuous R fun s ↦ F (q s) s := by
  have := hfin.to_subtype
  refine (isOpenQuotientMap_sigma_val_of_isOpen (U := fun i : Set.range q ↦ q ⁻¹' {i.val})
    (fun i ↦ hq.isOpen_fiber i) fun s ↦ ⟨⟨q s, s, rfl⟩, rfl⟩).isQuotientMap.fgContinuous_iff.2
      (fgContinuous_sigma_iff.2 fun i ↦ ?_)
  have h (s : q ⁻¹' {i.val}) : q s = i := s.property
  simpa only [h] using (hF i).comp continuous_subtypeVal

/-- On a compact space, a function that is chosen among FG-continuous functions `F i` by a locally
constant index `q` is FG-continuous. -/
theorem _root_.IsLocallyConstant.fgContinuous_apply [CompactSpace S] {ι : Type*} {q : S → ι}
    (hq : IsLocallyConstant q) {F : ι → S → M} (hF : ∀ i, FGContinuous R (F i)) :
    FGContinuous R fun s ↦ F (q s) s :=
  hq.fgContinuous_apply_of_finite_range hq.range_finite hF

/-- A locally constant function on a compact space is FG-continuous. -/
theorem of_isLocallyConstant [CompactSpace S] (hf : IsLocallyConstant f) :
    FGContinuous R f :=
  hf.fgContinuous_apply (F := fun m _ ↦ m) .const

/-- **Extension of the ring of scalars.** Let `M` be a module over a topological ring `A` on which
`R` acts continuously, compatibly with the actions on `M`. A function to `M` that is FG-continuous
over `R` is FG-continuous over `A`. -/
theorem of_isScalarTower {A : Type*} [Semiring A] [TopologicalSpace A] [Module R A]
    [ContinuousSMul R A] [Module A M] [IsScalarTower R A M] (hf : FGContinuous R f) :
    FGContinuous A f := by
  obtain ⟨_, h, ⟨t, rfl⟩, hf⟩ := hf
  let _ : TopologicalSpace (Submodule.span R (t : Set M)) := moduleTopology R _
  let _ : TopologicalSpace (Submodule.span A (t : Set M)) := moduleTopology A _
  have := ModuleTopology.continuousAdd A (Submodule.span A (t : Set M))
  have := ModuleTopology.continuousSMul A (Submodule.span A (t : Set M))
  have : ContinuousSMul R (Submodule.span A (t : Set M)) := IsScalarTower.continuousSMul A
  let φ : Submodule.span R (t : Set M) →ₗ[R] Submodule.span A (t : Set M) :=
    Submodule.inclusion (Submodule.span_le_restrictScalars R A (t : Set M))
  exact ⟨_, fun s ↦ (φ ⟨f s, h s⟩).property, ⟨t, rfl⟩,
    (IsModuleTopology.continuous_of_linearMap φ).comp hf⟩

/-- An FG-continuous function to a topological module is continuous. -/
protected theorem continuous [TopologicalSpace M] [ContinuousAdd M] [ContinuousSMul R M]
    (hf : FGContinuous R f) : Continuous f := by
  obtain ⟨N, _, -, hf⟩ := hf
  let _ : TopologicalSpace N := moduleTopology R N
  exact (IsModuleTopology.continuous_of_linearMap N.subtype).comp hf

/-- For a finitely generated module with its module topology, for instance for `R` itself, the
FG-continuous functions are the continuous ones. -/
theorem _root_.TauCeti.fgContinuous_iff_continuous [Module.Finite R M]
    [TopologicalSpace M] [IsModuleTopology R M] : FGContinuous R f ↔ Continuous f :=
  have := IsModuleTopology.toContinuousAdd R M
  ⟨fun hf ↦ hf.continuous, fun hf ↦ of_continuous hf LinearMap.id⟩

/-- If `R` is compact and `M` is a Hausdorff topological `R`-module, the FG-continuous functions are
the continuous ones with values in a finitely generated submodule. -/
theorem _root_.TauCeti.fgContinuous_iff_continuous_and_exists_fg [CompactSpace R]
    [TopologicalSpace M] [T2Space M] [ContinuousAdd M] [ContinuousSMul R M] :
    FGContinuous R f ↔
      Continuous f ∧ ∃ N : Submodule R M, N.FG ∧ ∀ s, f s ∈ N := by
  refine ⟨fun hf ↦ ⟨hf.continuous, ?_⟩, fun ⟨hf, N, hN, hfN⟩ ↦ ?_⟩
  · obtain ⟨N, h, hN, -⟩ := hf
    exact ⟨N, hN, h⟩
  · have : Module.Finite R N := .of_fg hN
    have := isModuleTopology_of_finite_of_compactSpace (R := R) (M := N)
    exact of_continuous (hf.subtype_mk hfN) N.subtype

/-- On a compact space, the FG-continuous functions to a discrete topological module are the locally
constant ones. -/
theorem _root_.TauCeti.fgContinuous_iff_isLocallyConstant [CompactSpace S]
    [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul R M] :
    FGContinuous R f ↔ IsLocallyConstant f :=
  ⟨fun hf ↦ (IsLocallyConstant.iff_continuous f).2 hf.continuous, of_isLocallyConstant⟩

end Semiring

section AddCommGroup

variable {R S M : Type*} [TopologicalSpace R] [TopologicalSpace S] [CompactSpace S]
  [AddCommGroup M] {f : S → M}

/-- Let `M` be a Hausdorff topological module over a compact semiring `R` that has a finitely
generated open submodule. On a compact space, the FG-continuous functions to `M` are the continuous
ones. -/
theorem _root_.TauCeti.fgContinuous_iff_continuous_of_isOpen [Semiring R] [CompactSpace R]
    [Module R M] [TopologicalSpace M] [T2Space M] [ContinuousAdd M] [ContinuousSMul R M]
    {N : Submodule R M} (hN : N.FG) (hNo : IsOpen (N : Set M)) :
    FGContinuous R f ↔ Continuous f := by
  refine ⟨fun hf ↦ hf.continuous,
    fun hf ↦ fgContinuous_iff_continuous_and_exists_fg.2 ⟨hf, ?_⟩⟩
  -- Finitely many translates `m + N` cover the image of `f`, so it lies in the submodule generated
  -- by `N` and the finitely many `m`.
  obtain ⟨T, hT⟩ := (isCompact_range hf).elim_finite_subcover (fun m : M ↦ (m + ·) '' (N : Set M))
    (fun m ↦ (Homeomorph.addLeft m).isOpenMap _ hNo)
    fun m _ ↦ Set.mem_iUnion.2 ⟨m, 0, N.zero_mem, add_zero m⟩
  refine ⟨N ⊔ .span R T, hN.sup (Submodule.fg_span T.finite_toSet), fun s ↦ ?_⟩
  obtain ⟨m, hm, n, hn, hs⟩ := Set.mem_iUnion₂.1 (hT ⟨s, rfl⟩)
  exact hs ▸ add_mem (Submodule.mem_sup_right (Submodule.subset_span hm))
    (Submodule.mem_sup_left hn)

/-- If every element of `M` has an open annihilator in `R`, for instance if `R = ℤ_ℓ` and `M` is an
`𝔽_ℓ`-vector space or `ℚ_ℓ / ℤ_ℓ`, then the FG-continuous functions from a compact space to `M` are
the locally constant ones. -/
theorem _root_.TauCeti.fgContinuous_iff_isLocallyConstant_of_isOpen_torsionOf [Ring R]
    [ContinuousAdd R] [Module R M] (h : ∀ m : M, IsOpen (Ideal.torsionOf R M m : Set R)) :
    FGContinuous R f ↔ IsLocallyConstant f := by
  let _ : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  have hker (m : M) : ((LinearMap.toSpanSingleton R M m).toAddMonoidHom.ker : Set R) =
      Ideal.torsionOf R M m := by
    ext
    simp
  have : ContinuousSMul R M := ⟨continuous_prod_of_discrete_right.2 fun m ↦
    AddMonoidHom.continuous_of_isOpen_ker (LinearMap.toSpanSingleton R M m).toAddMonoidHom
      (hker m ▸ h m)⟩
  exact fgContinuous_iff_isLocallyConstant

end AddCommGroup

section CommRing

variable {R S : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [TopologicalSpace S]

/-- A bilinear map applied to two FG-continuous functions is FG-continuous. -/
@[fun_prop]
theorem map₂ {M M' P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    [AddCommMonoid P] [Module R P] {f : S → M} {f' : S → M'} (hf : FGContinuous R f)
    (hf' : FGContinuous R f') (B : M →ₗ[R] M' →ₗ[R] P) :
    FGContinuous R fun s ↦ B (f s) (f' s) := by
  obtain ⟨N, _, hN, hf⟩ := hf
  obtain ⟨N', _, hN', hf'⟩ := hf'
  let _ : TopologicalSpace N := moduleTopology R N
  let _ : TopologicalSpace N' := moduleTopology R N'
  let _ : TopologicalSpace (N ⊗[R] N') := moduleTopology R _
  have : Module.Finite R N := .of_fg hN
  have : Module.Finite R N' := .of_fg hN'
  simpa [LinearMap.domRestrict₁₂_apply] using of_continuous
    ((IsModuleTopology.continuous_bilinear_of_finite_left (TensorProduct.mk R N N')).comp
      (hf.prodMk hf'))
    (TensorProduct.lift (B.domRestrict₁₂ N N'))

/-- The scalar product of an FG-continuous function to an `R`-algebra `A` with an FG-continuous
function to an `A`-module is FG-continuous. -/
@[fun_prop]
theorem smul {A M : Type*} [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] {c : S → A} {f : S → M} (hc : FGContinuous R c)
    (hf : FGContinuous R f) : FGContinuous R fun s ↦ c s • f s := by
  simpa using hc.map₂ hf (Algebra.lsmul R R M).toLinearMap

/-- Evaluation of an FG-continuous family of linear maps at an FG-continuous function. -/
@[fun_prop]
theorem linearMap_apply {Λ M N : Type*} [Semiring Λ] [SMul R Λ] [AddCommGroup M] [Module R M]
    [Module Λ M] [IsScalarTower R Λ M] [AddCommGroup N] [Module R N] [Module Λ N]
    [IsScalarTower R Λ N] [SMulCommClass Λ R N] {f : S → M →ₗ[Λ] N} {m : S → M}
    (hf : FGContinuous R f) (hm : FGContinuous R m) : FGContinuous R fun s ↦ f s (m s) := by
  simpa using hf.map₂ hm (LinearMap.restrictScalarsₗ R Λ M N R)

/-- Pointwise composition of FG-continuous families of linear maps. -/
@[fun_prop]
theorem linearMap_comp {Λ M N P : Type*} [Semiring Λ] [SMul R Λ] [AddCommMonoid M] [Module Λ M]
    [AddCommGroup N] [Module R N] [Module Λ N] [IsScalarTower R Λ N] [SMulCommClass Λ R N]
    [AddCommGroup P] [Module R P] [Module Λ P] [IsScalarTower R Λ P] [SMulCommClass Λ R P]
    {g : S → N →ₗ[Λ] P} {f : S → M →ₗ[Λ] N} (hg : FGContinuous R g) (hf : FGContinuous R f) :
    FGContinuous R fun s ↦ g s ∘ₗ f s :=
  hg.map₂ hf (LinearMap.mk₂ R (fun g f ↦ g ∘ₗ f) (fun _ _ _ ↦ LinearMap.add_comp ..)
    (fun _ _ _ ↦ LinearMap.smul_comp ..) (fun _ _ _ ↦ LinearMap.comp_add ..)
    fun _ _ _ ↦ LinearMap.comp_smul ..)

/-- The product of two FG-continuous functions is FG-continuous. -/
@[fun_prop]
theorem mul {A : Type*} [Ring A] [Algebra R A] {f f' : S → A} (hf : FGContinuous R f)
    (hf' : FGContinuous R f') : FGContinuous R fun s ↦ f s * f' s := by
  simpa only [smul_eq_mul] using hf.smul hf'

/-- A power of an FG-continuous function is FG-continuous. -/
@[fun_prop]
theorem pow {A : Type*} [Ring A] [Algebra R A] {f : S → A} (hf : FGContinuous R f) (n : ℕ) :
    FGContinuous R fun s ↦ f s ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using .const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

/-- A finite product of FG-continuous functions to a commutative algebra is FG-continuous. -/
@[fun_prop]
theorem prod {A ι : Type*} [CommRing A] [Algebra R A] {t : Finset ι} {f : ι → S → A}
    (hf : ∀ i ∈ t, FGContinuous R (f i)) : FGContinuous R fun s ↦ ∏ i ∈ t, f i s := by
  simpa only [Finset.prod_fn] using
    Finset.prod_induction f (FGContinuous R) (fun _ _ ↦ .mul) (.const 1) hf

/-- The values of a polynomial at an FG-continuous function to an algebra are FG-continuous. -/
@[fun_prop]
theorem polynomial_eval {A : Type*} [Ring A] [Algebra R A] {f : S → A} (hf : FGContinuous R f)
    (p : Polynomial A) : FGContinuous R fun s ↦ p.eval (f s) := by
  simp only [Polynomial.eval_eq_sum_range]
  fun_prop

end CommRing

end FGContinuous

/-- **Finite coefficients.** Let `B` be an algebra of finite type and `A` an integral algebra over
`R`. If a family of algebra homomorphisms `x t : B → A` is FG-continuous in `t` at each element of
`B`, then all its members have values in one finite subalgebra of `A`. -/
theorem exists_finite_subalgebra_forall_mem_of_fgContinuous {R S A B : Type*} [CommRing R]
    [TopologicalSpace R] [TopologicalSpace S] [CommRing A] [Algebra R A] [Algebra.IsIntegral R A]
    [Semiring B] [Algebra R B] [Algebra.FiniteType R B] {x : S → B →ₐ[R] A}
    (hx : ∀ b, FGContinuous R fun t ↦ x t b) :
    ∃ E : Subalgebra R A, Module.Finite R E ∧ ∀ t b, x t b ∈ E := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := B)
  choose N hmem hN _ using fun b ↦ fgContinuous_iff.1 (hx b)
  choose g hg using hN
  let T : Set A := ⋃ b ∈ s, (g b : Set A)
  refine ⟨Algebra.adjoin R T, Module.Finite.iff_fg.2 <| fg_adjoin_of_finite
    (s.finite_toSet.biUnion fun b _ ↦ (g b).finite_toSet)
    fun a _ ↦ Algebra.IsIntegral.isIntegral a, fun t b ↦ ?_⟩
  -- The elements with value in this subalgebra at `t` form a subalgebra containing `s`.
  suffices Algebra.adjoin R (s : Set B) ≤ (Algebra.adjoin R T).comap (x t) from
    this (hs ▸ Algebra.mem_top)
  refine Algebra.adjoin_le fun b hb ↦ ?_
  have hT : (g b : Set A) ⊆ T := Set.subset_biUnion_of_mem (u := fun b ↦ (g b : Set A)) hb
  exact Algebra.span_le_adjoin R T (Submodule.span_mono hT (hg b ▸ hmem b t))

/-- Over an `I`-adic ring, a function is FG-continuous exactly when it takes values in a finitely
generated submodule and is continuous for the `I`-adic topology of that submodule. -/
theorem _root_.IsAdic.fgContinuous_iff {R S M : Type*} [CommRing R] [TopologicalSpace R]
    [TopologicalSpace S] [AddCommGroup M] [Module R M] {I : Ideal R} (hI : IsAdic I) {f : S → M} :
    FGContinuous R f ↔ ∃ (N : Submodule R M) (h : ∀ s, f s ∈ N), N.FG ∧
      @Continuous S N _ (I.adicModuleTopology N) fun s ↦ ⟨f s, h s⟩ := by
  refine TauCeti.fgContinuous_iff.trans (exists₂_congr fun N _ ↦ and_congr_right fun hN ↦ ?_)
  have : Module.Finite R N := .of_fg hN
  rw [hI.adicModuleTopology_eq_moduleTopology]

/-- Over a noetherian `I`-adic ring, FG-continuity can be tested after an injective linear map. -/
theorem _root_.IsAdic.fgContinuous_comp_iff_of_injective {R S M M' : Type*} [CommRing R]
    [TopologicalSpace R] [IsNoetherianRing R] [TopologicalSpace S] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] {I : Ideal R} (hI : IsAdic I) {f : S → M} (φ : M →ₗ[R] M')
    (hφ : Function.Injective φ) :
    FGContinuous R (fun s ↦ φ (f s)) ↔ FGContinuous R f := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.map φ⟩
  obtain ⟨N, h, hN, hf⟩ := hI.fgContinuous_iff.1 hf
  have : Module.Finite R N := .of_fg hN
  -- `P` is the part of `N` in the range of `φ`; it is finitely generated because `R` is noetherian.
  let P : Submodule R N := (LinearMap.range φ).comap N.subtype
  let _ : TopologicalSpace N := I.adicModuleTopology N
  let _ : TopologicalSpace P := I.adicModuleTopology P
  have : IsModuleTopology R P := ⟨hI.adicModuleTopology_eq_moduleTopology⟩
  -- By the Artin–Rees lemma, the `I`-adic topology of `P` is the subspace topology.
  have hP : IsEmbedding P.subtype := P.isEmbedding_subtype_adicModuleTopology I
  have hfP (s : S) : (⟨φ (f s), h s⟩ : N) ∈ P := by simp [P]
  have hg : Continuous fun s ↦ (⟨_, hfP s⟩ : P) := hP.continuous_iff.2 hf
  let ψ : P →ₗ[R] M := (LinearEquiv.ofInjective φ hφ).symm ∘ₗ
    (N.subtype ∘ₗ P.subtype).codRestrict (LinearMap.range φ) fun x ↦
      Submodule.mem_comap.1 x.property
  have hψ (s : S) : ψ ⟨_, hfP s⟩ = f s := by
    simp [ψ, LinearEquiv.symm_apply_eq, Subtype.ext_iff]
  simpa only [hψ] using FGContinuous.of_continuous hg ψ

/-- Over a noetherian profinite ring, the FG-continuous functions are the finite linear combinations
of elements of the module with continuous coefficients. -/
theorem fgContinuous_iff_exists_sum_smul {R S M : Type*} [Ring R] [TopologicalSpace R]
    [IsTopologicalRing R] [CompactSpace R] [TotallyDisconnectedSpace R] [IsNoetherianRing R]
    [TopologicalSpace S] [AddCommGroup M] [Module R M] {f : S → M} : FGContinuous R f ↔
    ∃ (n : ℕ) (m : Fin n → M) (c : Fin n → C(S, R)), ∀ s, f s = ∑ i, c i s • m i := by
  constructor
  · intro hf
    obtain ⟨N, h, hN, hg⟩ := fgContinuous_iff.1 hf
    let _ : TopologicalSpace N := moduleTopology R N
    have := ModuleTopology.continuousAdd R N
    have : Module.Finite R N := .of_fg hN
    have : T2Space N := t2Space_of_isModuleTopology_of_isNoetherianRing R
    obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := R) (M := N)
    obtain ⟨c, hc⟩ := exists_continuousMap_sum_smul_eq hv ⟨_, hg⟩
    exact ⟨n, fun i ↦ v i, c, fun s ↦ by simpa using (congrArg Subtype.val (hc s)).symm⟩
  · rintro ⟨n, m, c, h⟩
    rw [funext h]
    simpa only [Fintype.linearCombination_apply] using
      FGContinuous.of_continuous (g := fun s i ↦ c i s) (by fun_prop)
        (Fintype.linearCombination R m)

section CompactT2

variable {R S : Type*} [TopologicalSpace R] [CompactSpace R] [T2Space R] [TopologicalSpace S]

/-- Over a noetherian profinite ring, FG-continuity can be tested after an injective linear map:
the topology of a finitely generated submodule is the one induced from any larger one. -/
theorem fgContinuous_comp_iff_of_injective {M M' : Type*} [Ring R] [IsTopologicalRing R]
    [IsNoetherianRing R] [AddCommMonoid M] [Module R M] [AddCommGroup M'] [Module R M'] {f : S → M}
    (φ : M →ₗ[R] M') (hφ : Function.Injective φ) :
    FGContinuous R (fun s ↦ φ (f s)) ↔ FGContinuous R f := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.map φ⟩
  -- A module over a ring is an additive group.
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup R
  obtain ⟨N, h, hN, hf⟩ := fgContinuous_iff.1 hf
  have : Module.Finite R N := .of_fg hN
  let ψ : N.comap φ →ₗ[R] N := φ.restrict fun _ ↦ id
  have hψ : Function.Injective ψ := fun x y hxy ↦ Subtype.ext (hφ (congrArg Subtype.val hxy))
  have : IsNoetherian R (N.comap φ) := isNoetherian_of_injective ψ hψ
  let _ : TopologicalSpace N := moduleTopology R N
  have : ContinuousAdd N := IsModuleTopology.toContinuousAdd R N
  have : ContinuousSMul R N := ModuleTopology.continuousSMul R N
  have : T2Space N := t2Space_of_isModuleTopology_of_isNoetherianRing R
  -- The topology induced by `ψ` is Hausdorff, so it is the module topology of `N.comap φ`.
  let _ : TopologicalSpace (N.comap φ) := .induced ψ inferInstance
  have : ContinuousAdd (N.comap φ) := continuousAdd_induced ψ
  have : ContinuousSMul R (N.comap φ) := continuousSMul_induced ψ
  have : T2Space (N.comap φ) := .of_injective_continuous hψ continuous_induced_dom
  have : IsModuleTopology R (N.comap φ) := isModuleTopology_of_finite_of_compactSpace
  exact .of_continuous (g := fun s ↦ ⟨f s, h s⟩) (continuous_induced_rng.2 hf) (N.comap φ).subtype

/-- Let `R` be a noetherian profinite ring and `M` a finitely generated module over a ring `Λ`. A
family of `Λ`-linear maps `M → N` is FG-continuous over `R` exactly when its values at each element
of `M` are. -/
theorem fgContinuous_linearMap_iff {Λ M N : Type*} [Ring R] [IsTopologicalRing R]
    [IsNoetherianRing R] [Semiring Λ] [AddCommMonoid M] [Module Λ M] [Module.Finite Λ M]
    [AddCommGroup N] [Module Λ N] [Module R N] [SMulCommClass Λ R N] {f : S → M →ₗ[Λ] N} :
    FGContinuous R f ↔ ∀ m, FGContinuous R fun s ↦ f s m := by
  refine ⟨fun hf m ↦ by simpa using hf.map (LinearMap.applyₗ' R m), fun hf ↦ ?_⟩
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := Λ) (M := M)
  -- Evaluation at finitely many generators embeds the linear maps into `Nⁿ`.
  refine (fgContinuous_comp_iff_of_injective (.pi fun i ↦ LinearMap.applyₗ' R (v i)) ?_).1
    (.pi fun i ↦ ?_)
  · exact fun g h hgh ↦ LinearMap.ext_on_range hv fun i ↦ by simpa using congrFun hgh i
  · simpa using hf (v i)

/-- Over a noetherian compact Hausdorff ring, two FG-continuous functions agree on a closed set. -/
protected theorem FGContinuous.isClosed_eq {M : Type*} [Ring R] [IsTopologicalRing R]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M] {f g : S → M} (hf : FGContinuous R f)
    (hg : FGContinuous R g) : IsClosed {s | f s = g s} := by
  obtain ⟨N, h, hN, hc⟩ := fgContinuous_iff.1 (hf.sub hg)
  let _ : TopologicalSpace N := moduleTopology R N
  have : Module.Finite R N := .of_fg hN
  have : T2Space N := t2Space_of_isModuleTopology_of_isNoetherianRing R
  convert (isClosed_singleton (x := (0 : N))).preimage hc using 1
  ext s
  simp [Subtype.ext_iff, sub_eq_zero]

end CompactT2

section Submodule

variable (R S : Type*) [Semiring R] [TopologicalSpace R] [TopologicalSpace S]

/-- The `R`-module of FG-continuous functions from `S` to `M`. -/
def fgContinuousSubmodule (M : Type*) [AddCommMonoid M] [Module R M] :
    Submodule R (S → M) where
  carrier := {f | FGContinuous R f}
  add_mem' hf hf' := hf.add hf'
  zero_mem' := .zero
  smul_mem' r _ hf := hf.const_smul r

variable {R S} in
@[simp]
theorem mem_fgContinuousSubmodule {M : Type*} [AddCommMonoid M] [Module R M] {f : S → M} :
    f ∈ fgContinuousSubmodule R S M ↔ FGContinuous R f := .rfl

variable {S}

/-- Composition with a continuous map `π : T → S`, as a linear map from the FG-continuous functions
on `S` to those on `T`. For functions to an algebra, see `TauCeti.fgContinuousComap`. -/
def fgContinuousSubmoduleComap (M : Type*) [AddCommMonoid M] [Module R M] {T : Type*}
    [TopologicalSpace T] (π : C(T, S)) :
    fgContinuousSubmodule R S M →ₗ[R] fgContinuousSubmodule R T M :=
  (LinearMap.funLeft R M π).restrict fun _ hf ↦
    mem_fgContinuousSubmodule.2 ((mem_fgContinuousSubmodule.1 hf).comp π.continuous)

@[simp]
theorem fgContinuousSubmoduleComap_apply {M : Type*} [AddCommMonoid M] [Module R M] {T : Type*}
    [TopologicalSpace T] (π : C(T, S)) (f : fgContinuousSubmodule R S M) (t : T) :
    (fgContinuousSubmoduleComap R M π f : T → M) t = (f : S → M) (π t) := (rfl)

@[simp]
theorem fgContinuousSubmoduleComap_id (M : Type*) [AddCommMonoid M] [Module R M] :
    fgContinuousSubmoduleComap R M (.id S) = .id := (rfl)

theorem fgContinuousSubmoduleComap_comp (M : Type*) [AddCommMonoid M] [Module R M] {T U : Type*}
    [TopologicalSpace T] [TopologicalSpace U] (π : C(T, S)) (ρ : C(U, T)) :
    fgContinuousSubmoduleComap R M (π.comp ρ) =
      fgContinuousSubmoduleComap R M ρ ∘ₗ fgContinuousSubmoduleComap R M π := (rfl)

variable (S) in
/-- Constant functions, as a linear map to the FG-continuous functions. For functions to an algebra,
see `TauCeti.constFGContinuous`. -/
def constFGContinuousLinearMap (M : Type*) [AddCommMonoid M] [Module R M] :
    M →ₗ[R] fgContinuousSubmodule R S M :=
  LinearMap.const.codRestrict _ fun m ↦ mem_fgContinuousSubmodule.2 (.const m)

@[simp]
theorem constFGContinuousLinearMap_apply {M : Type*} [AddCommMonoid M] [Module R M] (m : M)
    (s : S) : (constFGContinuousLinearMap R S M m : S → M) s = m := (rfl)

@[simp]
theorem fgContinuousSubmoduleComap_constFGContinuousLinearMap {M : Type*} [AddCommMonoid M]
    [Module R M] {T : Type*} [TopologicalSpace T] (π : C(T, S)) (m : M) :
    fgContinuousSubmoduleComap R M π (constFGContinuousLinearMap R S M m) =
      constFGContinuousLinearMap R T M m := (rfl)

end Submodule

section Subalgebra

variable (R S : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace S]

/-- The `R`-algebra of FG-continuous functions from `S` to an `R`-algebra `A`. -/
def fgContinuousSubalgebra (A : Type*) [Ring A] [Algebra R A] : Subalgebra R (S → A) where
  __ := fgContinuousSubmodule R S A
  mul_mem' hf hf' := hf.mul hf'
  algebraMap_mem' r := .const (algebraMap R A r)

variable {R S} in
@[simp]
theorem mem_fgContinuousSubalgebra {A : Type*} [Ring A] [Algebra R A] {f : S → A} :
    f ∈ fgContinuousSubalgebra R S A ↔ FGContinuous R f := .rfl

/-- The underlying module of the algebra of FG-continuous functions. -/
@[simp]
theorem fgContinuousSubalgebra_toSubmodule (A : Type*) [Ring A] [Algebra R A] :
    Subalgebra.toSubmodule (fgContinuousSubalgebra R S A) = fgContinuousSubmodule R S A := (rfl)

/-- Composition with a continuous map `π : T → S`, as an algebra homomorphism from the FG-continuous
functions on `S` to those on `T`. -/
noncomputable def fgContinuousComap (A : Type*) [Ring A] [Algebra R A] {S T : Type*}
    [TopologicalSpace S] [TopologicalSpace T] (π : C(T, S)) :
    fgContinuousSubalgebra R S A →ₐ[R] fgContinuousSubalgebra R T A :=
  ((AlgHom.funLeft R (fun _ : S ↦ A) π).comp
    (fgContinuousSubalgebra R S A).val).codRestrict _ fun f ↦ by
      rw [mem_fgContinuousSubalgebra]
      convert (mem_fgContinuousSubalgebra.1 f.property).comp π.continuous
      simp

@[simp]
theorem fgContinuousComap_apply {A : Type*} [Ring A] [Algebra R A] {S T : Type*}
    [TopologicalSpace S] [TopologicalSpace T] (π : C(T, S))
    (f : fgContinuousSubalgebra R S A) (t : T) :
    (fgContinuousComap R A π f : T → A) t = (f : S → A) (π t) := by
  simp [fgContinuousComap]

@[simp]
theorem fgContinuousComap_id (A : Type*) [Ring A] [Algebra R A] :
    fgContinuousComap R A (.id S) = .id R _ := by
  ext; simp

theorem fgContinuousComap_comp (A : Type*) [Ring A] [Algebra R A] {S T U : Type*}
    [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace U] (π : C(T, S)) (ρ : C(U, T)) :
    fgContinuousComap R A (π.comp ρ) =
      (fgContinuousComap R A ρ).comp (fgContinuousComap R A π) := by
  ext; simp

/-- Composition with an algebra homomorphism `φ : A → B`, as an algebra homomorphism from the
FG-continuous functions to `A` to those to `B`. -/
def fgContinuousCompLeft {A B : Type*} [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    (φ : A →ₐ[R] B) :
    fgContinuousSubalgebra R S A →ₐ[R] fgContinuousSubalgebra R S B :=
  ((φ.compLeft S).comp (fgContinuousSubalgebra R S A).val).codRestrict _ fun f ↦ by
    rw [mem_fgContinuousSubalgebra]
    convert (mem_fgContinuousSubalgebra.1 f.property).map φ.toLinearMap
    simp

@[simp]
theorem fgContinuousCompLeft_apply {A B : Type*} [Ring A] [Algebra R A] [Ring B]
    [Algebra R B] (φ : A →ₐ[R] B) (f : fgContinuousSubalgebra R S A) (s : S) :
    (fgContinuousCompLeft R S φ f : S → B) s = φ ((f : S → A) s) := (rfl)

@[simp]
theorem fgContinuousCompLeft_id (A : Type*) [Ring A] [Algebra R A] :
    fgContinuousCompLeft R S (.id R A) = .id R _ := (rfl)

theorem fgContinuousCompLeft_comp {A B C : Type*} [Ring A] [Algebra R A] [Ring B]
    [Algebra R B] [Ring C] [Algebra R C] (φ : A →ₐ[R] B) (ψ : B →ₐ[R] C) :
    fgContinuousCompLeft R S (ψ.comp φ) =
      (fgContinuousCompLeft R S ψ).comp (fgContinuousCompLeft R S φ) := (rfl)

/-- Changing the source and changing the target commute. -/
theorem fgContinuousCompLeft_comp_fgContinuousComap {A B : Type*} [Ring A] [Algebra R A] [Ring B]
    [Algebra R B] (φ : A →ₐ[R] B) {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
    (π : C(T, S)) :
    (fgContinuousCompLeft R T φ).comp (fgContinuousComap R A π) =
      (fgContinuousComap R B π).comp (fgContinuousCompLeft R S φ) := by
  ext; simp

section Inclusions

variable (A : Type*) [Ring A] [Algebra R A]

/-- Constant functions, as an algebra homomorphism to the FG-continuous functions. -/
def constFGContinuous : A →ₐ[R] fgContinuousSubalgebra R S A :=
  (Pi.constAlgHom R S A).codRestrict _ fun a ↦ by
    rw [mem_fgContinuousSubalgebra]
    convert FGContinuous.const a
    simp

/-- Continuous functions to `R`, as FG-continuous functions to an `R`-algebra `A`. -/
def ofContinuousMapFGContinuous : C(S, R) →ₐ[R] fgContinuousSubalgebra R S A :=
  (((Algebra.ofId R A).compLeft S).comp (FunLike.coeAlgHom R C(S, R))).codRestrict _ fun c ↦ by
    rw [mem_fgContinuousSubalgebra]
    convert FGContinuous.of_continuous c.continuous (Algebra.linearMap R A)
    simp

variable {R S A}

@[simp]
theorem constFGContinuous_apply (a : A) (s : S) :
    (constFGContinuous R S A a : S → A) s = a := (rfl)

@[simp]
theorem ofContinuousMapFGContinuous_apply (c : C(S, R)) (s : S) :
    (ofContinuousMapFGContinuous R S A c : S → A) s = algebraMap R A (c s) := (rfl)

/-- Restriction of constant functions along a continuous map. -/
@[simp]
theorem fgContinuousComap_comp_constFGContinuous {T : Type*} [TopologicalSpace T] (π : C(T, S)) :
    (fgContinuousComap R A π).comp (constFGContinuous R S A) =
      constFGContinuous R T A := by
  ext; simp

/-- Composition of constant functions with an algebra homomorphism. -/
@[simp]
theorem fgContinuousCompLeft_comp_constFGContinuous {B : Type*} [Ring B] [Algebra R B]
    (φ : A →ₐ[R] B) :
    (fgContinuousCompLeft R S φ).comp (constFGContinuous R S A) =
      (constFGContinuous R S B).comp φ := by
  ext; simp

/-- Restriction of the continuous functions to `R` along a continuous map. -/
@[simp]
theorem fgContinuousComap_comp_ofContinuousMapFGContinuous {T : Type*} [TopologicalSpace T]
    (π : C(T, S)) :
    (fgContinuousComap R A π).comp (ofContinuousMapFGContinuous R S A) =
      (ofContinuousMapFGContinuous R T A).comp (π.compRightAlgHom R R) := by
  ext; simp

/-- Composition of the continuous functions to `R` with an algebra homomorphism. -/
@[simp]
theorem fgContinuousCompLeft_comp_ofContinuousMapFGContinuous {B : Type*} [Ring B] [Algebra R B]
    (φ : A →ₐ[R] B) :
    (fgContinuousCompLeft R S φ).comp (ofContinuousMapFGContinuous R S A) =
      ofContinuousMapFGContinuous R S B := by
  ext; simp

variable (R S) in
/-- The continuous functions to `R` are the FG-continuous functions to `R`. -/
noncomputable def continuousMapAlgEquivFGContinuous :
    C(S, R) ≃ₐ[R] fgContinuousSubalgebra R S R :=
  .ofBijective (ofContinuousMapFGContinuous R S R)
    ⟨fun _ _ h ↦ ContinuousMap.ext fun s ↦ by simpa using congr_fun (congrArg Subtype.val h) s,
      fun f ↦ ⟨⟨f, fgContinuous_iff_continuous.1 (mem_fgContinuousSubalgebra.1 f.property)⟩,
        Subtype.ext (funext fun s ↦ by simp)⟩⟩

@[simp]
theorem coe_continuousMapAlgEquivFGContinuous :
    ⇑(continuousMapAlgEquivFGContinuous R S) =
      ofContinuousMapFGContinuous R S R := (rfl)

@[simp]
theorem continuousMapAlgEquivFGContinuous_toAlgHom :
    (continuousMapAlgEquivFGContinuous R S).toAlgHom = ofContinuousMapFGContinuous R S R :=
  AlgHom.ext fun c ↦ congr_fun coe_continuousMapAlgEquivFGContinuous c

@[simp]
theorem continuousMapAlgEquivFGContinuous_symm_ofContinuousMapFGContinuous (c : C(S, R)) :
    (continuousMapAlgEquivFGContinuous R S).symm (ofContinuousMapFGContinuous R S R c) = c := by
  rw [← coe_continuousMapAlgEquivFGContinuous, AlgEquiv.symm_apply_apply]

@[simp]
theorem ofContinuousMapFGContinuous_continuousMapAlgEquivFGContinuous_symm
    (f : fgContinuousSubalgebra R S R) :
    ofContinuousMapFGContinuous R S R ((continuousMapAlgEquivFGContinuous R S).symm f) = f := by
  rw [← coe_continuousMapAlgEquivFGContinuous, AlgEquiv.apply_symm_apply]

/-- The inverse returns the underlying function. -/
@[simp]
theorem continuousMapAlgEquivFGContinuous_symm_apply (f : fgContinuousSubalgebra R S R) (s : S) :
    (continuousMapAlgEquivFGContinuous R S).symm f s = (f : S → R) s := by
  obtain ⟨c, rfl⟩ := (continuousMapAlgEquivFGContinuous R S).surjective f
  simp

end Inclusions

end Subalgebra

/-! ### The module of FG-continuous functions over the ring of FG-continuous functions -/

section ModuleOverSubalgebra

variable {R S Λ M : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [TopologicalSpace S] [Ring Λ] [Algebra R Λ] [AddCommGroup M] [Module R M] [Module Λ M]
  [IsScalarTower R Λ M]

/-- FG-continuous functions to `Λ` act pointwise on those to a `Λ`-module. -/
instance instSMulFGContinuousSubmodule :
    SMul (fgContinuousSubalgebra R S Λ) (fgContinuousSubmodule R S M) where
  smul a m := ⟨fun s ↦ (a : S → Λ) s • (m : S → M) s, mem_fgContinuousSubmodule.2
    ((mem_fgContinuousSubalgebra.1 a.property).smul (mem_fgContinuousSubmodule.1 m.property))⟩

@[simp]
theorem fgContinuousSubmodule_smul_apply (a : fgContinuousSubalgebra R S Λ)
    (m : fgContinuousSubmodule R S M) (s : S) :
    ((a • m : fgContinuousSubmodule R S M) : S → M) s = (a : S → Λ) s • (m : S → M) s := (rfl)

/-- The FG-continuous functions to a `Λ`-module form a module over the ring of those to `Λ`. -/
instance instModuleFGContinuousSubmodule :
    Module (fgContinuousSubalgebra R S Λ) (fgContinuousSubmodule R S M) :=
  Subtype.val_injective.module _ (fgContinuousSubmodule R S M).subtype.toAddMonoidHom
    fun _ _ ↦ rfl

instance : IsScalarTower R (fgContinuousSubalgebra R S Λ) (fgContinuousSubmodule R S M) where
  smul_assoc _ _ _ := by ext; simp

/-- Restriction along a continuous map `π : T → S` is semilinear with respect to the restriction
map `TauCeti.fgContinuousComap R Λ π` on the FG-continuous functions to `Λ`. -/
-- Not a simp lemma: on its left-hand side `simp` also tries `map_smul`, and the search for an
-- action of the functions on `S` on those on `T` times out.
theorem fgContinuousSubmoduleComap_smul {T : Type*} [TopologicalSpace T] (π : C(T, S))
    (a : fgContinuousSubalgebra R S Λ) (m : fgContinuousSubmodule R S M) :
    fgContinuousSubmoduleComap R M π (a • m) =
      fgContinuousComap R Λ π a • fgContinuousSubmoduleComap R M π m := by
  ext
  simp only [fgContinuousSubmoduleComap_apply, fgContinuousSubmodule_smul_apply,
    fgContinuousComap_apply]

/-- The constant functions form a semilinear map for the constant functions to `Λ`. -/
@[simp]
theorem constFGContinuousLinearMap_smul (a : Λ) (m : M) :
    constFGContinuousLinearMap R S M (a • m) =
      constFGContinuous R S Λ a • constFGContinuousLinearMap R S M m := by
  ext; simp

/-- Over a noetherian profinite ring `R`, the FG-continuous functions to a `Λ`-module are generated
by the constant functions, over the ring of FG-continuous functions to `Λ`. -/
theorem span_range_constFGContinuousLinearMap [CompactSpace R] [TotallyDisconnectedSpace R]
    [IsNoetherianRing R] :
    Submodule.span (fgContinuousSubalgebra R S Λ)
      (Set.range (constFGContinuousLinearMap R S M)) = ⊤ := by
  refine eq_top_iff.2 fun f _ ↦ ?_
  obtain ⟨n, m, c, h⟩ := fgContinuous_iff_exists_sum_smul.1 (mem_fgContinuousSubmodule.1 f.property)
  have : f = ∑ i, ofContinuousMapFGContinuous R S Λ (c i) •
      constFGContinuousLinearMap R S M (m i) := by
    ext s
    simp [h]
  exact this ▸ sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨m i, rfl⟩)

end ModuleOverSubalgebra

end TauCeti
