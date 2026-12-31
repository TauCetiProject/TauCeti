/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Averaging
public import TauCeti.RepresentationTheory.Smooth.Hecke.Level
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Unit
import TauCeti.RepresentationTheory.Subrepresentation.Core
import TauCeti.RepresentationTheory.Subrepresentation.Quotient

/-!
# Hecke corners at a compact open level of invertible pro-order

Let `G` be a topological group, `U` a compact open subgroup and `A` a commutative ring in which `U`
has invertible pro-order (`TauCeti.HasUnitProOrder A U`), so that the averaging projector `e_U`
onto `U`-invariants (`Representation.smoothAverage`) acts on smooth representations. The functor
`V ↦ V^U` from smooth representations to right modules over the Hecke algebra
`H(G, U; A) = End_G(A[G ⧸ U])` has the left adjoint `M ↦ M ⊗_{H(G, U; A)} A[G ⧸ U]`
(`TauCeti.SmoothRep.heckeTensorAdjunction`). This file proves that the unit `m ↦ m ⊗ [U]` of this
adjunction is an isomorphism, where `[U]` is the basis vector of the coset `U`, so the left adjoint
is fully faithful. Over a field `k` it deduces the correspondence between irreducible smooth
representations with nonzero `U`-invariants and simple right `H(G, U; k)`-modules: the invariants
of an irreducible representation are zero or simple, every simple module arises, and the
invariants determine the representation.

The input is that the `U`-invariants of `A[G ⧸ U]` are the regular right module `H(G, U; A)`,
through `h ↦ h • [U]` (`TauCeti.HeckeAlgebraLevel.equivInvariantsOfMulAction`). So
`e_U x = averageCoeff x • [U]` for an element `averageCoeff x` of `H(G, U; A)` depending left
`H(G, U; A)`-linearly on `x`. Consequently `e_U (m ⊗ x) = (m * averageCoeff x) ⊗ [U]`, and the
average of `ρ g v` for a `U`-invariant vector `v` is the Hecke translate `v * averageCoeff [g U]`
(`TauCeti.HeckeAlgebraLevel.coe_rightAction_averageCoeff`).

## Main definitions

* `TauCeti.HeckeAlgebraLevel.averageCoeff hUo hU`: the map `A[G ⧸ U] → H(G, U; A)` with
  `averageCoeff x • [U] = e_U x`.
* `TauCeti.HeckeAlgebraLevel.tensorRepUnitEquiv hUo hU M`: the isomorphism of right
  `H(G, U; A)`-modules `M ≃ (M ⊗_{H(G, U; A)} A[G ⧸ U])^U`, `m ↦ m ⊗ [U]`.
* `TauCeti.SmoothRep.fullyFaithfulHeckeTensorFunctor A hUo hU`: the functor
  `M ↦ M ⊗_{H(G, U; A)} A[G ⧸ U]` into smooth representations is fully faithful.

## Main results

* `TauCeti.HeckeAlgebraLevel.tensorRepUnit_bijective`,
  `TauCeti.SmoothRep.isIso_heckeTensorAdjunction_unit`: the unit is an isomorphism.
* `TauCeti.HeckeAlgebraLevel.isSimpleModule_invariants`: nonzero `U`-invariants of an irreducible
  smooth representation form a simple right `H(G, U; k)`-module.
* `TauCeti.HeckeAlgebraLevel.exists_isIrreducible_invariants_equiv`: every simple right
  `H(G, U; k)`-module is the `U`-invariants of an irreducible smooth representation.
* `TauCeti.HeckeAlgebraLevel.nonempty_equiv_iff_nonempty_invariants_equiv`: two irreducible smooth
  representations with nonzero `U`-invariants are equivalent if and only if their `U`-invariants
  are isomorphic right `H(G, U; k)`-modules.
* `TauCeti.HeckeAlgebraLevel.forall_rank_invariants_le_iff`: a bound for the `U`-invariants of all
  irreducible smooth representations is the same as a bound for all simple right
  `H(G, U; k)`-modules.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §4.2, Lemma 7, p. 19.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §4.3, Proposition and Corollary, pp. 38–39.
-/

public section
noncomputable section

open CategoryTheory MulOpposite Representation

universe u v w

namespace TauCeti

namespace HeckeAlgebraLevel

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {U : Subgroup G} [FiniteStabilizerOrbits G (G ⧸ U)]
  [CompactSpace U]

section AverageCoeff

variable (hUo : IsOpen (U : Set G)) (hU : HasUnitProOrder A U)

/-- The Hecke coefficient of the average: `averageCoeff hUo hU x` is the element `h` of
`H(G, U; A)` with `h • [U] = e_U x`, where `[U]` is the basis vector of the coset `U` and `e_U` is
the averaging projector onto the `U`-invariants of `A[G ⧸ U]`. -/
def averageCoeff : MonoidAlgebra A (G ⧸ U) →ₗ[A] HeckeAlgebraLevel G U A :=
  have := isSmooth_ofMulAction_quotient (A := A) ⟨U, hUo⟩
  ((equivInvariantsOfMulAction G U A).symm.restrictScalars A).toLinearMap ∘ₗ
    (smoothAverage ((ofMulAction A G (G ⧸ U)).comp U.subtype) hU).codRestrict _
      (smoothAverage_apply_mem_invariants _ hU)

/-- **`averageCoeff` computes the average**: `averageCoeff hUo hU x • [U] = e_U x`, where `[U]` is
the basis vector of the coset `U` and `e_U` is the averaging projector onto the `U`-invariants of
`A[G ⧸ U]`. -/
theorem averageCoeff_smul_single_one_eq_smoothAverage
    [IsSmooth ((ofMulAction A G (G ⧸ U)).comp U.subtype)] (x : MonoidAlgebra A (G ⧸ U)) :
    averageCoeff hUo hU x • MonoidAlgebra.single ((1 : G) : G ⧸ U) 1 =
      smoothAverage ((ofMulAction A G (G ⧸ U)).comp U.subtype) hU x := by
  simp [averageCoeff]

/-- On `U`-invariant vectors, `averageCoeff` inverts `h ↦ h • [U]`. -/
theorem averageCoeff_smul_single_one {x : MonoidAlgebra A (G ⧸ U)}
    (hx : x ∈ invariants ((ofMulAction A G (G ⧸ U)).comp U.subtype)) :
    averageCoeff hUo hU x • MonoidAlgebra.single ((1 : G) : G ⧸ U) 1 = x := by
  have := isSmooth_ofMulAction_quotient (A := A) ⟨U, hUo⟩
  rw [averageCoeff_smul_single_one_eq_smoothAverage,
    smoothAverage_apply_of_mem_invariants _ hU hx]

/-- `averageCoeff` is a left inverse of `h ↦ h • [U]`. -/
@[simp]
theorem averageCoeff_smul_single_one_self (h : HeckeAlgebraLevel G U A) :
    averageCoeff hUo hU (h • MonoidAlgebra.single ((1 : G) : G ⧸ U) 1) = h := by
  have hx := (equivInvariantsOfMulAction G U A h).property
  rw [coe_equivInvariantsOfMulAction_apply] at hx
  refine (equivInvariantsOfMulAction G U A).injective (Subtype.ext ?_)
  rw [coe_equivInvariantsOfMulAction_apply, coe_equivInvariantsOfMulAction_apply,
    averageCoeff_smul_single_one hUo hU hx]

/-- The Hecke coefficient of the basis vector `[U]` is `1`. -/
@[simp]
theorem averageCoeff_single_one :
    averageCoeff hUo hU (MonoidAlgebra.single ((1 : G) : G ⧸ U) 1) = 1 := by
  simpa using averageCoeff_smul_single_one_self hUo hU 1

/-- `averageCoeff` is left `H(G, U; A)`-linear: `averageCoeff (h • x) = h * averageCoeff x`. -/
theorem averageCoeff_smul (h : HeckeAlgebraLevel G U A) (x : MonoidAlgebra A (G ⧸ U)) :
    averageCoeff hUo hU (h • x) = h * averageCoeff hUo hU x := by
  have := isSmooth_ofMulAction_quotient (A := A) ⟨U, hUo⟩
  refine (equivInvariantsOfMulAction G U A).injective (Subtype.ext ?_)
  rw [coe_equivInvariantsOfMulAction_apply, coe_equivInvariantsOfMulAction_apply,
    averageCoeff_smul_single_one_eq_smoothAverage, mul_smul,
    averageCoeff_smul_single_one_eq_smoothAverage,
    PermutationHecke.smul_def, PermutationHecke.smul_def]
  have := ((PermutationHecke.toIntertwiningMap G (G ⧸ U) A h).res U.subtype).map_smoothAverage
    _ hU x
  simpa only [IntertwiningMap.coe_res] using this.symm

/-- **The average of a translate of a `U`-invariant vector is a Hecke translate.** For `v ∈ V^U`,
with `φ_v : A[G ⧸ U] → V` the intertwining map sending `g U` to `ρ g v`, the average `e_U (φ_v x)`
is `v * averageCoeff x`. -/
theorem coe_rightAction_averageCoeff {V : Type*} [AddCommGroup V] [Module A V]
    {ρ : Representation A G V} [IsSmooth ρ] (v : invariants (ρ.comp U.subtype))
    (x : MonoidAlgebra A (G ⧸ U)) :
    (rightAction ρ (op (averageCoeff hUo hU x)) v : V) =
      smoothAverage (ρ.comp U.subtype) hU ((ρ.ofMulActionQuotientMapEquiv U).symm v x) := by
  have := isSmooth_ofMulAction_quotient (A := A) ⟨U, hUo⟩
  rw [coe_rightAction_apply_eq, ← PermutationHecke.smul_def,
    averageCoeff_smul_single_one_eq_smoothAverage]
  simpa only [IntertwiningMap.coe_res] using
    (((ρ.ofMulActionQuotientMapEquiv U).symm v).res U.subtype).map_smoothAverage _ hU x

end AverageCoeff

section Unit

variable (hUo : IsOpen (U : Set G)) (hU : HasUnitProOrder A U) (M : Type*) [AddCommGroup M]
  [Module A M] [Module (HeckeAlgebraLevel G U A)ᵐᵒᵖ M]
  [IsScalarTower A (HeckeAlgebraLevel G U A)ᵐᵒᵖ M]

/-- The retraction `m ⊗ x ↦ m * averageCoeff x` of `tensorRepUnit`. -/
private def tensorRepRetraction :
    BalancedTensorProduct A (HeckeAlgebraLevel G U A) M (MonoidAlgebra A (G ⧸ U)) →ₗ[A] M :=
  (BalancedTensorProduct.rid A (HeckeAlgebraLevel G U A) M).toLinearMap ∘ₗ
    BalancedTensorProduct.map LinearMap.id (averageCoeff hUo hU) (fun _ _ ↦ rfl)
      fun h x ↦ averageCoeff_smul hUo hU h x

private theorem tensorRepRetraction_tmul (m : M) (x : MonoidAlgebra A (G ⧸ U)) :
    tensorRepRetraction hUo hU M (BalancedTensorProduct.tmul A _ m x) =
      op (averageCoeff hUo hU x) • m := by
  simp [tensorRepRetraction]

private theorem tensorRepRetraction_tensorRepUnit (m : M) :
    tensorRepRetraction hUo hU M (tensorRepUnit A U M m) = m := by
  simp [tensorRepRetraction_tmul]

private theorem tensorRepUnit_tensorRepRetraction [IsSmooth (tensorRep A U M)]
    (z : BalancedTensorProduct A (HeckeAlgebraLevel G U A) M (MonoidAlgebra A (G ⧸ U))) :
    (tensorRepUnit A U M (tensorRepRetraction hUo hU M z) : _) =
      smoothAverage ((tensorRep A U M).comp U.subtype) hU z := by
  have := isSmooth_ofMulAction_quotient (A := A) ⟨U, hUo⟩
  induction z using BalancedTensorProduct.induction_on with
  | ht m x =>
    rw [tensorRepRetraction_tmul, coe_tensorRepUnit_apply, BalancedTensorProduct.balance,
      averageCoeff_smul_single_one_eq_smoothAverage]
    simpa only [IntertwiningMap.coe_res, tmulIntertwiningMap_apply] using
      ((tmulIntertwiningMap U m).res U.subtype).map_smoothAverage _ hU x
  | ha x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]

include hUo hU in
/-- **The unit is an isomorphism for a compact open level of invertible pro-order**: `m ↦ m ⊗ [U]`
is a bijection from `M` onto the `U`-invariants of `M ⊗_{H(G, U; A)} A[G ⧸ U]`. -/
theorem tensorRepUnit_bijective : Function.Bijective (tensorRepUnit A U M) := by
  have := isSmooth_tensorRep (A := A) hUo M
  refine ⟨fun m₁ m₂ h ↦ ?_, fun z ↦ ⟨tensorRepRetraction hUo hU M z, ?_⟩⟩
  · rw [← tensorRepRetraction_tensorRepUnit hUo hU M m₁,
      ← tensorRepRetraction_tensorRepUnit hUo hU M m₂, h]
  exact Subtype.ext ((tensorRepUnit_tensorRepRetraction hUo hU M z).trans
    (smoothAverage_apply_of_mem_invariants _ hU z.property))

/-- **`M ≅ (M ⊗_{H(G, U; A)} A[G ⧸ U])^U`** for a compact open level `U` of invertible pro-order, as
right `H(G, U; A)`-modules, by `m ↦ m ⊗ [U]`. -/
def tensorRepUnitEquiv :
    M ≃ₗ[(HeckeAlgebraLevel G U A)ᵐᵒᵖ] invariants ((tensorRep A U M).comp U.subtype) :=
  LinearEquiv.ofBijective (tensorRepUnit A U M) (tensorRepUnit_bijective hUo hU M)

/-- `tensorRepUnitEquiv hUo hU M` sends `m` to `m ⊗ [U]`. -/
@[simp]
theorem coe_tensorRepUnitEquiv_apply (m : M) :
    (tensorRepUnitEquiv hUo hU M m :
        BalancedTensorProduct A (HeckeAlgebraLevel G U A) M (MonoidAlgebra A (G ⧸ U))) =
      BalancedTensorProduct.tmul A _ m (MonoidAlgebra.single ((1 : G) : G ⧸ U) 1) :=
  coe_tensorRepUnit_apply m

end Unit

end HeckeAlgebraLevel

namespace SmoothRep

variable (A : Type u) [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {U : Subgroup G} [FiniteStabilizerOrbits G (G ⧸ U)] [CompactSpace U]
  (hUo : IsOpen (U : Set G)) (hU : HasUnitProOrder A U)

attribute [local instance] ModuleCat.moduleOfAlgebra ModuleCat.isScalarTower_moduleOfAlgebra

include hU in
/-- **The unit of the Hecke tensor adjunction is an isomorphism** for a compact open level `U` of
invertible pro-order: every right `H(G, U; A)`-module `M` is the `U`-invariants of
`M ⊗_{H(G, U; A)} A[G ⧸ U]`. -/
theorem isIso_heckeTensorAdjunction_unit :
    IsIso (heckeTensorAdjunction.{w} A hUo).unit := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun M ↦ ?_
  rw [ConcreteCategory.isIso_iff_bijective]
  have e : ⇑(ConcreteCategory.hom ((heckeTensorAdjunction A hUo).unit.app M)) =
      ⇑(HeckeAlgebraLevel.tensorRepUnit A U M) := funext fun m ↦
    Subtype.ext ((heckeTensorAdjunction_unit_app_hom_apply A hUo M m).trans
      (HeckeAlgebraLevel.coe_tensorRepUnit_apply m).symm)
  rw [e]
  exact HeckeAlgebraLevel.tensorRepUnit_bijective hUo hU M

/-- **`M ↦ M ⊗_{H(G, U; A)} A[G ⧸ U]` is fully faithful** for a compact open level `U` of invertible
pro-order, since the unit of `heckeTensorAdjunction A hUo` is an isomorphism. -/
def fullyFaithfulHeckeTensorFunctor : (heckeTensorFunctor.{w} A hUo).FullyFaithful :=
  have : IsIso (heckeTensorAdjunction.{w} A hUo).unit := isIso_heckeTensorAdjunction_unit A hUo hU
  (heckeTensorAdjunction A hUo).fullyFaithfulLOfIsIsoUnit

end SmoothRep

namespace HeckeAlgebraLevel

section Irreducible

variable {k : Type u} [Field k] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {U : Subgroup G} [FiniteStabilizerOrbits G (G ⧸ U)]
  [CompactSpace U] (hUo : IsOpen (U : Set G)) (hU : HasUnitProOrder k U)
  {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k G V} [IsSmooth ρ]

omit [FiniteStabilizerOrbits G (G ⧸ U)] in
variable (ρ) in
/-- The largest subrepresentation of `ρ` whose `U`-averages lie in `N`: the vectors `v` with
`e_U (ρ g v) ∈ N` for every `g`. -/
private def averageComap (N : Submodule k V) : Subrepresentation ρ :=
  Subrepresentation.core ρ (N.comap (smoothAverage (ρ.comp U.subtype) hU))

omit [FiniteStabilizerOrbits G (G ⧸ U)] in
private theorem mem_averageComap {N : Submodule k V} {v : V} :
    v ∈ averageComap hU ρ N ↔ ∀ g, smoothAverage (ρ.comp U.subtype) hU (ρ g v) ∈ N :=
  Subrepresentation.mem_core

omit [FiniteStabilizerOrbits G (G ⧸ U)] in
/-- A `U`-invariant vector of `averageComap hU ρ N` lies in `N`. -/
private theorem mem_of_mem_averageComap {N : Submodule k V} {v : V}
    (hv : v ∈ averageComap hU ρ N) (hvU : v ∈ invariants (ρ.comp U.subtype)) : v ∈ N := by
  simpa [smoothAverage_apply_of_mem_invariants _ hU hvU] using (mem_averageComap hU).1 hv 1

include hUo hU in
/-- **The invariants of an irreducible smooth representation are a simple Hecke module.** For a
compact open subgroup `U` of invertible pro-order, if the `U`-invariants of an irreducible smooth
representation are nonzero, they form a simple right `H(G, U; k)`-module. -/
theorem isSimpleModule_invariants [ρ.IsIrreducible] [Nontrivial (invariants (ρ.comp U.subtype))] :
    IsSimpleModule (HeckeAlgebraLevel G U k)ᵐᵒᵖ (invariants (ρ.comp U.subtype)) := by
  refine { eq_bot_or_eq_top := fun N ↦ (eq_or_ne N ⊥).imp_right fun hN ↦ ?_ }
  obtain ⟨n, hnN, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  let N' : Submodule k V := (N.restrictScalars k).map (invariants (ρ.comp U.subtype)).subtype
  have hN' {w : invariants (ρ.comp U.subtype)} : (w : V) ∈ N' ↔ w ∈ N := by simp [N']
  -- The largest subrepresentation whose averages lie in `N` contains `n`, so it is everything.
  have htop : averageComap hU ρ N' = ⊤ := by
    refine (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left fun hbot ↦ hn0 (Subtype.ext ?_)
    have hn : (n : V) ∈ averageComap hU ρ N' := (mem_averageComap hU).2 fun g ↦ by
      -- `e_U (ρ g n) = n * averageCoeff [g U]` lies in `N`.
      have h := coe_rightAction_averageCoeff hUo hU n (MonoidAlgebra.single (g : G ⧸ U) 1)
      rw [ofMulActionQuotientMapEquiv_symm_apply_single, one_smul, ← smul_def] at h
      exact h ▸ hN'.2 (N.smul_mem _ hnN)
    rwa [hbot, Subrepresentation.mem_bot] at hn
  refine eq_top_iff.2 fun w _ ↦ hN'.1 (mem_of_mem_averageComap hU ?_ w.property)
  rw [htop]
  exact Subrepresentation.mem_top

omit [TopologicalSpace G] [SeparatelyContinuousMul G] [CompactSpace U] [IsSmooth ρ] in
variable (ρ) in
/-- The `U`-invariant vectors lying in a subrepresentation `T`, as a right `H(G, U; k)`-submodule of
`V^U`: the right action is by finite sums of translates, which preserve `T`. -/
private def invariantsInf (T : Subrepresentation ρ) :
    Submodule (HeckeAlgebraLevel G U k)ᵐᵒᵖ (invariants (ρ.comp U.subtype)) where
  carrier := {w | (w : V) ∈ T}
  add_mem' hv hw := T.toSubmodule.add_mem hv hw
  zero_mem' := T.toSubmodule.zero_mem
  smul_mem' h w hw := by
    induction h using MulOpposite.rec' with | h h => ?_
    simp only [Set.mem_ofPred_eq, smul_def, coe_rightAction_apply]
    exact Submodule.finsuppSum_mem _ _ _ _ fun t _ ↦
      T.toSubmodule.smul_mem _ (T.apply_mem_toSubmodule _ hw)

omit [TopologicalSpace G] [SeparatelyContinuousMul G] [CompactSpace U] [IsSmooth ρ] in
private theorem mem_invariantsInf {T : Subrepresentation ρ} {w : invariants (ρ.comp U.subtype)} :
    w ∈ invariantsInf ρ T ↔ (w : V) ∈ T :=
  Iff.rfl

omit [FiniteStabilizerOrbits G (G ⧸ U)] in
/-- A vector `x` is killed by the quotient map by `averageComap hU τ ⊥` exactly when it lies in
`averageComap hU τ ⊥`. -/
private theorem mkQ_averageComap_eq_zero_iff {X : Type*} [AddCommGroup X] [Module k X]
    {τ : Representation k G X} [IsSmooth τ] {x : X} :
    (averageComap hU τ ⊥).mkQ x = 0 ↔ x ∈ averageComap hU τ ⊥ := by
  simp [Submodule.Quotient.mk_eq_zero]

/-- Quotienting a smooth representation by its largest subrepresentation without `U`-invariants
does not change the `U`-invariants. -/
private theorem bijective_invariantsMap_mkQ_averageComap {X : Type*} [AddCommGroup X] [Module k X]
    {τ : Representation k G X} [IsSmooth τ] :
    Function.Bijective (invariantsMap U (averageComap hU τ ⊥).mkQ) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ Subtype.ext ?_, fun w ↦ ?_⟩
  · refine (Submodule.mem_bot k).1 (mem_of_mem_averageComap hU ?_ x.property)
    exact (mkQ_averageComap_eq_zero_iff hU).1 (by simpa using congrArg Subtype.val hx)
  · obtain ⟨x, hx⟩ := ((averageComap hU τ ⊥).mkQ.res U.subtype).invariantsMap_surjective hU
      (by simpa only [IntertwiningMap.coe_res] using (averageComap hU τ ⊥).mkQ_surjective) w
    exact ⟨x, Subtype.ext (by simpa using congrArg Subtype.val hx)⟩

/-- The quotient of a smooth representation `τ` by its largest subrepresentation without
`U`-invariants is irreducible if `τ` is generated by `τ^U` and `τ^U` is a simple Hecke module. -/
private theorem isIrreducible_quotient_averageComap {X : Type*} [AddCommGroup X] [Module k X]
    {τ : Representation k G X} [IsSmooth τ]
    [IsSimpleModule (HeckeAlgebraLevel G U k)ᵐᵒᵖ (invariants (τ.comp U.subtype))]
    (hgen : τ.IsGeneratedByInvariants U) :
    (averageComap hU τ ⊥).quotient.IsIrreducible := by
  set Y := averageComap hU τ ⊥
  set q := Y.mkQ
  have hbij := bijective_invariantsMap_mkQ_averageComap (U := U) hU (τ := τ)
  let e := LinearEquiv.ofBijective (invariantsMap U q) hbij
  have : IsSimpleModule (HeckeAlgebraLevel G U k)ᵐᵒᵖ (invariants (Y.quotient.comp U.subtype)) :=
    IsSimpleModule.congr e.symm
  have : Nontrivial (X ⧸ Y.toSubmodule) := by
    have := IsSimpleModule.nontrivial (HeckeAlgebraLevel G U k)ᵐᵒᵖ
      (invariants (Y.quotient.comp U.subtype))
    obtain ⟨w, hw⟩ := exists_ne (0 : invariants (Y.quotient.comp U.subtype))
    exact ⟨w, 0, fun h ↦ hw (Subtype.ext h)⟩
  refine { eq_bot_or_eq_top := fun T ↦ ?_ }
  rcases IsSimpleOrder.eq_bot_or_eq_top (invariantsInf (U := U) Y.quotient T) with hT | hT
  · -- If `T` has no nonzero `U`-invariants, every vector of `T` lifts to `Y`.
    left
    refine eq_bot_iff.2 fun v hv ↦ ?_
    obtain ⟨x, rfl⟩ := Y.mkQ_surjective v
    refine (Submodule.mem_bot k).2
      ((mkQ_averageComap_eq_zero_iff hU).2 ((mem_averageComap hU).2 fun g ↦ ?_))
    set y := smoothAverage (τ.comp U.subtype) hU (τ g x)
    have hyU : y ∈ invariants (τ.comp U.subtype) := smoothAverage_apply_mem_invariants _ hU _
    have hqy : invariantsMap U q ⟨y, hyU⟩ ∈ invariantsInf Y.quotient T := by
      have : q y = smoothAverage (Y.quotient.comp U.subtype) hU (Y.quotient g (q x)) := by
        simpa only [IntertwiningMap.coe_res, IntertwiningMap.isIntertwining] using
          (q.res U.subtype).map_smoothAverage _ hU (τ g x)
      rw [mem_invariantsInf, coe_invariantsMap_apply]
      exact this ▸ smoothAverage_apply_mem _ hU (T.res U.subtype) (T.apply_mem_toSubmodule g hv)
    rw [hT, Submodule.mem_bot, ← map_zero (invariantsMap U q)] at hqy
    exact (Submodule.mem_bot k).2 (congrArg Subtype.val (hbij.1 hqy))
  · -- The quotient is generated by its `U`-invariants, so `T` is everything if it contains them.
    exact .inr ((hgen.of_surjective q Y.mkQ_surjective).eq_top fun w hw ↦
      (mem_invariantsInf (w := ⟨w, hw⟩)).1 (hT ▸ Submodule.mem_top))

include hUo hU in
/-- **Every simple Hecke module is the invariants of an irreducible smooth representation.** For a
compact open subgroup `U` of invertible pro-order and a simple right `H(G, U; k)`-module `M`, there
is an irreducible smooth representation whose `U`-invariants are isomorphic to `M`: the quotient of
`M ⊗_{H(G, U; k)} k[G ⧸ U]` by its largest subrepresentation without `U`-invariants. -/
theorem exists_isIrreducible_invariants_equiv (M : Type w) [AddCommGroup M] [Module k M]
    [Module (HeckeAlgebraLevel G U k)ᵐᵒᵖ M] [IsScalarTower k (HeckeAlgebraLevel G U k)ᵐᵒᵖ M]
    [IsSimpleModule (HeckeAlgebraLevel G U k)ᵐᵒᵖ M] :
    ∃ (W : Type (max u v w)) (_ : AddCommGroup W) (_ : Module k W) (σ : Representation k G W),
      IsSmooth σ ∧ σ.IsIrreducible ∧
        Nonempty (invariants (σ.comp U.subtype) ≃ₗ[(HeckeAlgebraLevel G U k)ᵐᵒᵖ] M) := by
  have := isSmooth_tensorRep (A := k) hUo M
  have : IsSimpleModule (HeckeAlgebraLevel G U k)ᵐᵒᵖ
      (invariants ((tensorRep k U M).comp U.subtype)) :=
    IsSimpleModule.congr (tensorRepUnitEquiv hUo hU M).symm
  have hirr := isIrreducible_quotient_averageComap hU (isGeneratedByInvariants_tensorRep k U M)
  exact ⟨_, _, _, _, inferInstance, hirr, ⟨((tensorRepUnitEquiv hUo hU M).trans
    (LinearEquiv.ofBijective _ (bijective_invariantsMap_mkQ_averageComap hU))).symm⟩⟩

omit [FiniteStabilizerOrbits G (G ⧸ U)] in
include hU in
/-- An intertwining map `f` into an irreducible smooth representation with nonzero `U`-invariants
kills the kernel of every intertwining map `h` that is injective on `U`-invariants: the image under
`f` of the kernel of `h` is a subrepresentation without nonzero `U`-invariants. -/
private theorem apply_eq_zero_of_apply_eq_zero [ρ.IsIrreducible]
    [Nontrivial (invariants (ρ.comp U.subtype))] {X W : Type*} [AddCommGroup X] [Module k X]
    [AddCommGroup W] [Module k W] {τ : Representation k G X} [IsSmooth τ]
    {σ : Representation k G W} [IsSmooth σ] (f : τ.IntertwiningMap ρ) (h : τ.IntertwiningMap σ)
    (hh : ∀ x ∈ invariants (τ.comp U.subtype), h x = 0 → x = 0) {x : X} (hx : h x = 0) :
    f x = 0 := by
  let S : Subrepresentation ρ :=
    ⟨(LinearMap.ker h.toLinearMap).map f.toLinearMap, fun g v ⟨z, hz, hzv⟩ ↦
      ⟨τ g z, by simp_all [IntertwiningMap.isIntertwining]⟩⟩
  have hS : S ≠ ⊤ := fun hS ↦ by
    obtain ⟨w, hw⟩ := exists_ne (0 : invariants (ρ.comp U.subtype))
    have hwS : (w : V) ∈ S := hS ▸ Subrepresentation.mem_top
    obtain ⟨z, hz, hzw⟩ := Submodule.mem_map.1 (Subrepresentation.mem_toSubmodule.2 hwS)
    rw [LinearMap.mem_ker, IntertwiningMap.toLinearMap_apply] at hz
    rw [IntertwiningMap.toLinearMap_apply] at hzw
    refine hw (Subtype.ext ?_)
    have hez : smoothAverage (τ.comp U.subtype) hU z = 0 := by
      refine hh _ (smoothAverage_apply_mem_invariants _ hU z) ?_
      simpa only [IntertwiningMap.coe_res, hz, map_zero] using
        (h.res U.subtype).map_smoothAverage _ hU z
    have := (f.res U.subtype).map_smoothAverage _ hU z
    simp only [IntertwiningMap.coe_res, hez, map_zero] at this
    rw [ZeroMemClass.coe_zero, ← smoothAverage_apply_of_mem_invariants _ hU w.property, ← hzw]
    exact this.symm
  have hx' : f x ∈ S := Subrepresentation.mem_toSubmodule.1 (Submodule.mem_map.2
    ⟨x, LinearMap.mem_ker.2 hx, IntertwiningMap.toLinearMap_apply _ _ f x⟩)
  rwa [(IsSimpleOrder.eq_bot_or_eq_top S).resolve_right hS, Subrepresentation.mem_bot] at hx'

include hUo hU in
/-- **Irreducible smooth representations are determined by their invariants.** For a compact open
subgroup `U` of invertible pro-order, two irreducible smooth representations with nonzero
`U`-invariants are equivalent if and only if their `U`-invariants are isomorphic right
`H(G, U; k)`-modules. -/
theorem nonempty_equiv_iff_nonempty_invariants_equiv [ρ.IsIrreducible]
    [Nontrivial (invariants (ρ.comp U.subtype))] {W : Type*} [AddCommGroup W] [Module k W]
    {σ : Representation k G W} [IsSmooth σ] [σ.IsIrreducible] :
    Nonempty (ρ.Equiv σ) ↔ Nonempty (invariants (ρ.comp U.subtype) ≃ₗ[(HeckeAlgebraLevel G U k)ᵐᵒᵖ]
      invariants (σ.comp U.subtype)) := by
  refine ⟨fun ⟨e⟩ ↦ ⟨LinearEquiv.ofLinearMap (invariantsMap U e.toIntertwiningMap)
    (invariantsMap U e.symm.toIntertwiningMap) (LinearMap.ext fun w ↦ Subtype.ext (by simp))
    (LinearMap.ext fun w ↦ Subtype.ext (by simp))⟩, fun ⟨φ⟩ ↦ ?_⟩
  -- Both representations are quotients of `X = V^U ⊗_{H(G, U; k)} k[G ⧸ U]` by the same kernel.
  have : Nontrivial (invariants (σ.comp U.subtype)) := φ.symm.toEquiv.nontrivial
  set M := invariants (ρ.comp U.subtype)
  have := isSmooth_tensorRep (A := k) hUo M
  let ψ := (tensorRepHomEquiv ρ).symm (LinearMap.id : M →ₗ[(HeckeAlgebraLevel G U k)ᵐᵒᵖ] M)
  let χ := (tensorRepHomEquiv σ).symm φ.toLinearMap
  have hψ (m : M) : ψ (tensorRepUnit k U M m) = m := by simp [ψ]
  have hχ (m : M) : χ (tensorRepUnit k U M m) = φ m := by simp [χ]
  -- Each of `ψ` and `χ` is injective on `U`-invariants, through `m ↦ m ⊗ [U]`.
  have hunit (x) (hx : x ∈ invariants ((tensorRep k U M).comp U.subtype)) :
      ∃ m, x = tensorRepUnit k U M m :=
    ((tensorRepUnit_bijective hUo hU M).2 ⟨x, hx⟩).imp fun _ hm ↦ congrArg Subtype.val hm.symm
  have hψinj (x) (hx : x ∈ invariants ((tensorRep k U M).comp U.subtype)) (h0 : ψ x = 0) :
      x = 0 := by
    obtain ⟨m, rfl⟩ := hunit x hx
    rw [hψ, ZeroMemClass.coe_eq_zero] at h0
    simp [h0]
  have hχinj (x) (hx : x ∈ invariants ((tensorRep k U M).comp U.subtype)) (h0 : χ x = 0) :
      x = 0 := by
    obtain ⟨m, rfl⟩ := hunit x hx
    rw [hχ, ZeroMemClass.coe_eq_zero, LinearEquiv.map_eq_zero_iff] at h0
    simp [h0]
  -- Both are nonzero maps onto irreducible representations, hence surjective, with equal kernels.
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  have hψs : Function.Surjective ψ := (IsIrreducible.surjective_or_eq_zero ψ).resolve_right
    fun h ↦ hm (Subtype.ext (by simpa [h] using (hψ m).symm))
  have hχs : Function.Surjective χ := (IsIrreducible.surjective_or_eq_zero χ).resolve_right
    fun h ↦ hm (φ.injective (Subtype.ext (by simpa [h] using (hχ m).symm)))
  have hker : ψ.ker = χ.ker := SetLike.ext fun x ↦ by
    rw [IntertwiningMap.mem_ker, IntertwiningMap.mem_ker]
    exact ⟨apply_eq_zero_of_apply_eq_zero hU χ ψ hψinj, apply_eq_zero_of_apply_eq_zero hU ψ χ hχinj⟩
  exact ⟨IntertwiningMap.equivOfSurjectiveOfKerEq ψ χ hψs hχs hker⟩

end Irreducible

/-- **Bounds for invariants and for simple Hecke modules.** Let `U` be a compact open subgroup of
pro-order invertible in the field `k`. A cardinal bounds the dimension of `V^U` for all irreducible
smooth representations `V` of `G` exactly when it bounds the dimension of all simple right modules
over the Hecke algebra `H(G, U; k)`. -/
theorem forall_rank_invariants_le_iff {k : Type u} [Field k] {G : Type v} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] {U : Subgroup G}
    [FiniteStabilizerOrbits G (G ⧸ U)] [CompactSpace U] (hUo : IsOpen (U : Set G))
    (hU : HasUnitProOrder k U) (C : Cardinal.{max u v w}) :
    (∀ (V : Type (max u v w)) [AddCommGroup V] [Module k V] (ρ : Representation k G V)
      [IsSmooth ρ] [ρ.IsIrreducible], Module.rank k (invariants (ρ.comp U.subtype)) ≤ C) ↔
    ∀ (M : Type (max u v w)) [AddCommGroup M] [Module k M] [Module (HeckeAlgebraLevel G U k)ᵐᵒᵖ M]
      [IsScalarTower k (HeckeAlgebraLevel G U k)ᵐᵒᵖ M]
      [IsSimpleModule (HeckeAlgebraLevel G U k)ᵐᵒᵖ M], Module.rank k M ≤ C := by
  refine ⟨fun h M _ _ _ _ _ ↦ ?_, fun h V _ _ ρ _ _ ↦ ?_⟩
  · obtain ⟨W, _, _, σ, _, _, ⟨e⟩⟩ :=
      exists_isIrreducible_invariants_equiv.{u, v, max u v w} hUo hU M
    exact (e.restrictScalars k).rank_eq ▸ h W σ
  · rcases subsingleton_or_nontrivial (invariants (ρ.comp U.subtype)) with hV | hV
    · simp [rank_subsingleton']
    · have := isSimpleModule_invariants hUo hU (ρ := ρ)
      exact h _

end HeckeAlgebraLevel

end TauCeti
