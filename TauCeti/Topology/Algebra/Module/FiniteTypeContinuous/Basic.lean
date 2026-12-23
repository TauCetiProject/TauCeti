/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Topology.ContinuousMap.Defs
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.TensorProduct.Basic
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Module.AutomaticContinuity

/-!
# Functions that are continuous into a finitely generated submodule

Let `R` be a topological ring and `M` an `R`-module without a topology. A finitely generated
submodule `N` of `M` has a natural topology, its `R`-module topology; for `R = ℤ_ℓ` this is the
`ℓ`-adic topology. A function `f` from a topological space `S` to `M` is *finite-type continuous*
if it takes values in some finitely generated submodule `N` and is continuous as a function to `N`.

This is the continuity condition of Fargues and Scholze for `ℓ`-adic coefficients: over a
`ℤ_ℓ`-algebra `A`, the finite-type continuous functions are the sections of the condensed algebra
`A_disc ⊗_{ℤ_ℓ,disc} ℤ_ℓ`. It uses neither a topology on `A` nor the discrete topology alone: if
`A` is killed by `ℓ`, it gives the locally constant functions, and for `A = ℚ_ℓ` it gives, on a
compact space, all continuous functions.

## Main definitions

* `TauCeti.FiniteTypeContinuous R f`: the function `f` is finite-type continuous over `R`.
* `TauCeti.finiteTypeContinuousSubmodule`, `TauCeti.finiteTypeContinuousSubalgebra`: the module of
  finite-type continuous functions to a module, and the algebra of those to an algebra.
* `TauCeti.finiteTypeContinuousComap`, `TauCeti.finiteTypeContinuousMap`: functoriality in the
  space and in the algebra.

## Main results

* `TauCeti.FiniteTypeContinuous.of_continuous`: a linear map applied to a continuous function into
  a finitely generated module is finite-type continuous.
* `TauCeti.finiteTypeContinuous_comp_iff`, `TauCeti.finiteTypeContinuous_sigma_iff`,
  `TauCeti.FiniteTypeContinuous.of_forall_comp`: finite-type continuity can be tested along
  quotient maps, on finite disjoint unions, and on finite jointly surjective families of compact
  spaces.
* `TauCeti.finiteTypeContinuous_iff_continuous_and_exists_fg`: comparison with continuity for a
  Hausdorff module topology on `M`, over a compact ring.
* `TauCeti.finiteTypeContinuous_iff_continuous_of_isOpen`: on a compact space the two notions agree
  when `M` has a finitely generated open submodule.
* `TauCeti.finiteTypeContinuous_iff_isLocallyConstant_of_smul_eq_zero`: on a compact space, the
  finite-type continuous functions to a module that is killed by an open ideal are the locally
  constant functions.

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
*finite-type continuous* if it takes values in a finitely generated `R`-submodule `N` of `M` and is
continuous for the `R`-module topology of `N`. -/
def FiniteTypeContinuous (f : S → M) : Prop :=
  ∃ (N : Submodule R M) (h : ∀ s, f s ∈ N), N.FG ∧
    @Continuous S N _ (moduleTopology R N) fun s ↦ ⟨f s, h s⟩

variable {R} in
/-- A function is finite-type continuous exactly when it takes values in a finitely generated
submodule and is continuous for the module topology of that submodule. -/
theorem finiteTypeContinuous_iff {f : S → M} : FiniteTypeContinuous R f ↔
    ∃ (N : Submodule R M) (h : ∀ s, f s ∈ N), N.FG ∧
      @Continuous S N _ (moduleTopology R N) fun s ↦ ⟨f s, h s⟩ := .rfl

end Defs

namespace FiniteTypeContinuous

section Semiring

variable {R S T M M' : Type*} [Semiring R] [TopologicalSpace R]
  [TopologicalSpace S] [TopologicalSpace T] [AddCommMonoid M] [Module R M]
  [AddCommMonoid M'] [Module R M'] {f : S → M}

/-- A linear map applied to a continuous function into a finitely generated module with its module
topology is finite-type continuous. Every finite-type continuous function has this form, for the
inclusion of a finitely generated submodule. -/
theorem of_continuous {P : Type*} [AddCommMonoid P] [Module R P] [Module.Finite R P]
    [TopologicalSpace P] [IsModuleTopology R P] {g : S → P} (hg : Continuous g)
    (φ : P →ₗ[R] M) : FiniteTypeContinuous R fun s ↦ φ (g s) := by
  let _ : TopologicalSpace (LinearMap.range φ) := moduleTopology R _
  have := ModuleTopology.continuousAdd R (LinearMap.range φ)
  have := ModuleTopology.continuousSMul R (LinearMap.range φ)
  exact ⟨LinearMap.range φ, fun s ↦ φ.mem_range_self (g s),
    (LinearMap.range_eq_map φ) ▸ Module.Finite.fg_top.map φ,
    (IsModuleTopology.continuous_of_linearMap φ.rangeRestrict).comp hg⟩

/-- Finite-type continuity is preserved by linear maps. -/
theorem map (hf : FiniteTypeContinuous R f) (φ : M →ₗ[R] M') :
    FiniteTypeContinuous R fun s ↦ φ (f s) := by
  obtain ⟨N, _, hN, hf⟩ := hf
  let _ : TopologicalSpace N := moduleTopology R N
  have : Module.Finite R N := .of_fg hN
  exact of_continuous hf (φ ∘ₗ N.subtype)

/-- Finite-type continuity is preserved by continuous changes of the source. -/
theorem comp (hf : FiniteTypeContinuous R f) {π : T → S} (hπ : Continuous π) :
    FiniteTypeContinuous R fun t ↦ f (π t) := by
  obtain ⟨N, h, hN, hf⟩ := hf
  let _ : TopologicalSpace N := moduleTopology R N
  exact ⟨N, fun t ↦ h (π t), hN, hf.comp hπ⟩

/-- Finite-type continuity descends along quotient maps. -/
theorem of_comp {π : T → S} (hπ : IsQuotientMap π)
    (hf : FiniteTypeContinuous R fun t ↦ f (π t)) : FiniteTypeContinuous R f := by
  obtain ⟨N, h, hN, hf⟩ := hf
  let _ : TopologicalSpace N := moduleTopology R N
  exact ⟨N, hπ.surjective.forall.2 h, hN, hπ.continuous_iff.2 hf⟩

/-- Finite-type continuity can be tested after composition with a quotient map. -/
theorem _root_.TauCeti.finiteTypeContinuous_comp_iff {π : T → S} (hπ : IsQuotientMap π) :
    FiniteTypeContinuous R (fun t ↦ f (π t)) ↔ FiniteTypeContinuous R f :=
  ⟨of_comp hπ, fun hf ↦ hf.comp hπ.continuous⟩

/-- Constant functions are finite-type continuous. -/
theorem const (m : M) : FiniteTypeContinuous R fun _ : S ↦ m :=
  ⟨R ∙ m, fun _ ↦ Submodule.mem_span_singleton_self m, Submodule.fg_span_singleton m,
    @continuous_const _ _ _ (moduleTopology R _) _⟩

/-- The sum of two finite-type continuous functions is finite-type continuous. -/
theorem add {f' : S → M} (hf : FiniteTypeContinuous R f) (hf' : FiniteTypeContinuous R f') :
    FiniteTypeContinuous R fun s ↦ f s + f' s := by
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

/-- A function on a finite disjoint union is finite-type continuous exactly when its restrictions
to the summands are. -/
theorem _root_.TauCeti.finiteTypeContinuous_sigma_iff {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {f : (Σ i, X i) → M} :
    FiniteTypeContinuous R f ↔ ∀ i, FiniteTypeContinuous R fun x : X i ↦ f ⟨i, x⟩ := by
  refine ⟨fun hf i ↦ hf.comp continuous_sigmaMk, fun hf ↦ ?_⟩
  choose N h hN hf using hf
  let _ (i : ι) : TopologicalSpace (N i) := moduleTopology R (N i)
  let _ : TopologicalSpace ↥(⨆ i, N i) := moduleTopology R _
  have := ModuleTopology.continuousAdd R ↥(⨆ i, N i)
  exact ⟨⨆ i, N i, fun x ↦ Submodule.mem_iSup_of_mem x.1 (h x.1 x.2), Submodule.fg_iSup N hN,
    continuous_sigma fun i ↦
      (IsModuleTopology.continuous_of_linearMap (Submodule.inclusion (le_iSup N i))).comp (hf i)⟩

/-- Finite-type continuity is local for finite jointly surjective families of maps from compact
spaces to a Hausdorff space. -/
theorem of_forall_comp {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [T2Space S] {π : ∀ i, X i → S}
    (hπ : ∀ i, Continuous (π i)) (hsurj : ∀ s, ∃ i x, π i x = s)
    (hf : ∀ i, FiniteTypeContinuous R fun x ↦ f (π i x)) : FiniteTypeContinuous R f :=
  of_comp (π := fun x : Σ i, X i ↦ π x.1 x.2)
    (.of_surjective_continuous (fun s ↦ let ⟨i, x, h⟩ := hsurj s; ⟨⟨i, x⟩, h⟩)
      (continuous_sigma hπ))
    (finiteTypeContinuous_sigma_iff.2 hf)

/-- A locally constant function on a compact space is finite-type continuous. -/
theorem of_isLocallyConstant [CompactSpace S] (hf : IsLocallyConstant f) :
    FiniteTypeContinuous R f :=
  ⟨.span R (Set.range f), fun s ↦ Submodule.subset_span ⟨s, rfl⟩,
    Submodule.fg_span hf.range_finite,
    @IsLocallyConstant.continuous _ _ _ (moduleTopology R _) _
      (IsLocallyConstant.desc _ Subtype.val hf Subtype.val_injective)⟩

/-- A finite-type continuous function to a topological module is continuous. -/
protected theorem continuous [TopologicalSpace M] [ContinuousAdd M] [ContinuousSMul R M]
    (hf : FiniteTypeContinuous R f) : Continuous f := by
  obtain ⟨N, _, -, hf⟩ := hf
  let _ : TopologicalSpace N := moduleTopology R N
  exact (IsModuleTopology.continuous_of_linearMap N.subtype).comp hf

/-- For a finitely generated module with its module topology, for instance for `R` itself, the
finite-type continuous functions are the continuous ones. -/
theorem _root_.TauCeti.finiteTypeContinuous_iff_continuous [Module.Finite R M]
    [TopologicalSpace M] [IsModuleTopology R M] : FiniteTypeContinuous R f ↔ Continuous f :=
  have := IsModuleTopology.toContinuousAdd R M
  ⟨fun hf ↦ hf.continuous, fun hf ↦ of_continuous hf LinearMap.id⟩

/-- If `R` is compact and `M` is a Hausdorff topological `R`-module, the finite-type continuous
functions are the continuous ones with values in a finitely generated submodule. -/
theorem _root_.TauCeti.finiteTypeContinuous_iff_continuous_and_exists_fg [CompactSpace R]
    [TopologicalSpace M] [T2Space M] [ContinuousAdd M] [ContinuousSMul R M] :
    FiniteTypeContinuous R f ↔
      Continuous f ∧ ∃ N : Submodule R M, N.FG ∧ ∀ s, f s ∈ N := by
  refine ⟨fun hf ↦ ⟨hf.continuous, ?_⟩, fun ⟨hf, N, hN, hfN⟩ ↦ ?_⟩
  · obtain ⟨N, h, hN, -⟩ := hf
    exact ⟨N, hN, h⟩
  · have : Module.Finite R N := .of_fg hN
    have : ContinuousAdd N := inferInstanceAs (ContinuousAdd N.toAddSubmonoid)
    have := isModuleTopology_of_finite_of_compactSpace (R := R) (M := N)
    exact of_continuous (hf.subtype_mk hfN) N.subtype

/-- On a compact space, the finite-type continuous functions to a discrete topological module are
the locally constant ones. -/
theorem _root_.TauCeti.finiteTypeContinuous_iff_isLocallyConstant [CompactSpace S]
    [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul R M] :
    FiniteTypeContinuous R f ↔ IsLocallyConstant f :=
  ⟨fun hf ↦ (IsLocallyConstant.iff_continuous f).2 hf.continuous, of_isLocallyConstant⟩

end Semiring

section Ring

variable {R S M : Type*} [Ring R] [TopologicalSpace R] [TopologicalSpace S] [CompactSpace S]
  [AddCommGroup M] [Module R M] {f : S → M}

/-- Let `M` be a Hausdorff topological module over a compact ring `R` that has a finitely generated
open submodule. On a compact space, the finite-type continuous functions to `M` are the
continuous ones. -/
theorem _root_.TauCeti.finiteTypeContinuous_iff_continuous_of_isOpen [CompactSpace R]
    [TopologicalSpace M] [T2Space M] [ContinuousAdd M] [ContinuousSMul R M] {N : Submodule R M}
    (hN : N.FG) (hNo : IsOpen (N : Set M)) : FiniteTypeContinuous R f ↔ Continuous f := by
  refine ⟨fun hf ↦ hf.continuous,
    fun hf ↦ finiteTypeContinuous_iff_continuous_and_exists_fg.2 ⟨hf, ?_⟩⟩
  -- Finitely many translates `m + N` cover the image of `f`, so it lies in the submodule generated
  -- by `N` and the finitely many `m`.
  obtain ⟨T, hT⟩ := (isCompact_range hf).elim_finite_subcover (fun m : M ↦ (m + ·) '' (N : Set M))
    (fun m ↦ (Homeomorph.addLeft m).isOpenMap _ hNo)
    fun m _ ↦ Set.mem_iUnion.2 ⟨m, 0, N.zero_mem, add_zero m⟩
  refine ⟨N ⊔ .span R T, hN.sup (Submodule.fg_span T.finite_toSet), fun s ↦ ?_⟩
  obtain ⟨m, hm, n, hn, hs⟩ := Set.mem_iUnion₂.1 (hT ⟨s, rfl⟩)
  exact hs ▸ add_mem (Submodule.mem_sup_right (Submodule.subset_span hm))
    (Submodule.mem_sup_left hn)

end Ring

section CommRing

variable {R S : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [TopologicalSpace S]

/-- A bilinear map applied to two finite-type continuous functions is finite-type continuous. -/
theorem map₂ {M M' P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    [AddCommMonoid P] [Module R P] {f : S → M} {f' : S → M'} (hf : FiniteTypeContinuous R f)
    (hf' : FiniteTypeContinuous R f') (B : M →ₗ[R] M' →ₗ[R] P) :
    FiniteTypeContinuous R fun s ↦ B (f s) (f' s) := by
  obtain ⟨N, _, hN, hf⟩ := hf
  obtain ⟨N', _, hN', hf'⟩ := hf'
  let _ : TopologicalSpace N := moduleTopology R N
  let _ : TopologicalSpace N' := moduleTopology R N'
  let _ : TopologicalSpace (N ⊗[R] N') := moduleTopology R _
  have : Module.Finite R N := .of_fg hN
  have : Module.Finite R N' := .of_fg hN'
  exact of_continuous
    ((IsModuleTopology.continuous_bilinear_of_finite_left (TensorProduct.mk R N N')).comp
      (hf.prodMk hf'))
    (TensorProduct.lift (B.domRestrict₁₂ N N'))

/-- The product of two finite-type continuous functions is finite-type continuous. -/
theorem mul {A : Type*} [Ring A] [Algebra R A] {f f' : S → A} (hf : FiniteTypeContinuous R f)
    (hf' : FiniteTypeContinuous R f') : FiniteTypeContinuous R fun s ↦ f s * f' s :=
  hf.map₂ hf' (LinearMap.mul R A)

/-- If an open ideal of `R` annihilates `M`, for instance if `R = ℤ_ℓ` and `M` is an
`𝔽_ℓ`-vector space, then the finite-type continuous functions from a compact space to `M` are the
locally constant ones. -/
theorem _root_.TauCeti.finiteTypeContinuous_iff_isLocallyConstant_of_smul_eq_zero {M : Type*}
    [AddCommGroup M] [Module R M] [CompactSpace S] {f : S → M} {I : Ideal R}
    (hI : IsOpen (I : Set R)) (h : ∀ r ∈ I, ∀ m : M, r • m = 0) :
    FiniteTypeContinuous R f ↔ IsLocallyConstant f := by
  let _ : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  have : ContinuousSMul R M := ⟨continuous_prod_of_discrete_right.2 fun m ↦
    AddMonoidHom.continuous_of_isOpen_ker (LinearMap.toSpanSingleton R M m).toAddMonoidHom
      (AddSubgroup.isOpen_mono (H₁ := I.toAddSubgroup) (fun r hr ↦ h r hr m) hI)⟩
  exact finiteTypeContinuous_iff_isLocallyConstant

end CommRing

end FiniteTypeContinuous

section Submodule

variable (R S : Type*) [CommSemiring R] [TopologicalSpace R] [TopologicalSpace S]

/-- The `R`-module of finite-type continuous functions from `S` to `M`. -/
def finiteTypeContinuousSubmodule (M : Type*) [AddCommMonoid M] [Module R M] :
    Submodule R (S → M) where
  carrier := {f | FiniteTypeContinuous R f}
  add_mem' hf hf' := hf.add hf'
  zero_mem' := .const 0
  smul_mem' r _ hf := hf.map (LinearMap.lsmul R M r)

variable {R S} in
@[simp]
theorem mem_finiteTypeContinuousSubmodule {M : Type*} [AddCommMonoid M] [Module R M] {f : S → M} :
    f ∈ finiteTypeContinuousSubmodule R S M ↔ FiniteTypeContinuous R f := .rfl

end Submodule

section Subalgebra

variable (R S : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace S]

/-- The `R`-algebra of finite-type continuous functions from `S` to an `R`-algebra `A`. -/
def finiteTypeContinuousSubalgebra (A : Type*) [Ring A] [Algebra R A] : Subalgebra R (S → A) where
  __ := finiteTypeContinuousSubmodule R S A
  mul_mem' hf hf' := hf.mul hf'
  algebraMap_mem' r := .const (algebraMap R A r)

variable {R S} in
@[simp]
theorem mem_finiteTypeContinuousSubalgebra {A : Type*} [Ring A] [Algebra R A] {f : S → A} :
    f ∈ finiteTypeContinuousSubalgebra R S A ↔ FiniteTypeContinuous R f := .rfl

/-- Composition with a continuous map `π : T → S`, as an algebra homomorphism from the finite-type
continuous functions on `S` to those on `T`. -/
def finiteTypeContinuousComap (A : Type*) [Ring A] [Algebra R A] {S T : Type*} [TopologicalSpace S]
    [TopologicalSpace T] (π : C(T, S)) :
    finiteTypeContinuousSubalgebra R S A →ₐ[R] finiteTypeContinuousSubalgebra R T A :=
  ((AlgHom.pi fun t ↦ Pi.evalAlgHom R _ (π t)).comp
    (finiteTypeContinuousSubalgebra R S A).val).codRestrict _ fun f ↦
      (mem_finiteTypeContinuousSubalgebra.1 f.property).comp π.continuous

@[simp]
theorem finiteTypeContinuousComap_apply {A : Type*} [Ring A] [Algebra R A] {S T : Type*}
    [TopologicalSpace S] [TopologicalSpace T] (π : C(T, S))
    (f : finiteTypeContinuousSubalgebra R S A) (t : T) :
    (finiteTypeContinuousComap R A π f : T → A) t = (f : S → A) (π t) := (rfl)

@[simp]
theorem finiteTypeContinuousComap_id (A : Type*) [Ring A] [Algebra R A] :
    finiteTypeContinuousComap R A (.id S) = .id R _ := (rfl)

theorem finiteTypeContinuousComap_comp (A : Type*) [Ring A] [Algebra R A] {S T U : Type*}
    [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace U] (π : C(T, S)) (ρ : C(U, T)) :
    finiteTypeContinuousComap R A (π.comp ρ) =
      (finiteTypeContinuousComap R A ρ).comp (finiteTypeContinuousComap R A π) := (rfl)

/-- Composition with an algebra homomorphism `φ : A → B`, as an algebra homomorphism from the
finite-type continuous functions to `A` to those to `B`. -/
def finiteTypeContinuousMap {A B : Type*} [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    (φ : A →ₐ[R] B) :
    finiteTypeContinuousSubalgebra R S A →ₐ[R] finiteTypeContinuousSubalgebra R S B :=
  ((φ.compLeft S).comp (finiteTypeContinuousSubalgebra R S A).val).codRestrict _ fun f ↦
    (mem_finiteTypeContinuousSubalgebra.1 f.property).map φ.toLinearMap

@[simp]
theorem finiteTypeContinuousMap_apply {A B : Type*} [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    (φ : A →ₐ[R] B) (f : finiteTypeContinuousSubalgebra R S A) (s : S) :
    (finiteTypeContinuousMap R S φ f : S → B) s = φ ((f : S → A) s) := (rfl)

@[simp]
theorem finiteTypeContinuousMap_id (A : Type*) [Ring A] [Algebra R A] :
    finiteTypeContinuousMap R S (.id R A) = .id R _ := (rfl)

theorem finiteTypeContinuousMap_comp {A B C : Type*} [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    [Ring C] [Algebra R C] (φ : A →ₐ[R] B) (ψ : B →ₐ[R] C) :
    finiteTypeContinuousMap R S (ψ.comp φ) =
      (finiteTypeContinuousMap R S ψ).comp (finiteTypeContinuousMap R S φ) := (rfl)

/-- Changing the source and changing the target commute. -/
theorem finiteTypeContinuousMap_comp_comap {A B : Type*} [Ring A] [Algebra R A] [Ring B]
    [Algebra R B] (φ : A →ₐ[R] B) {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
    (π : C(T, S)) :
    (finiteTypeContinuousMap R T φ).comp (finiteTypeContinuousComap R A π) =
      (finiteTypeContinuousComap R B π).comp (finiteTypeContinuousMap R S φ) := (rfl)

end Subalgebra

end TauCeti
