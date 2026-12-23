/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, Codex
-/
module

public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced

import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import TauCeti.Topology.Algebra.GroupAction.Discrete
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced

/-!
# The coinduced module with the discrete topology

For a topological group `G`, a subgroup `U` and a `U`-module `A`, the coinduced module
`Coind_U^G A` of `TauCeti.coind` is an additive subgroup of `G → A`. This file carries the same
additive group with the discrete topology imposed, as `TauCeti.DiscreteCoind G U A`; when `G` is
compact the right-translation action is then continuous, so that it is a discrete `G`-module
(`TauCeti.DiscreteCoind.instContinuousSMul`). It is the coefficient object of the explicit
low-degree continuous cohomology, and the one Shapiro's lemma is stated against.

## Main definitions

* `TauCeti.DiscreteCoind`: `Coind_U^G A` with the discrete topology, identified with
  `TauCeti.coind` by `TauCeti.DiscreteCoind.toCoind`; `TauCeti.DiscreteCoind.mk` builds an element
  from a locally constant `U`-equivariant function;
* `TauCeti.DiscreteCoind.eval` and `TauCeti.DiscreteCoind.evalLinear`: evaluation at `1`, the
  counit of coinduction;
* `TauCeti.DiscreteCoind.map`: the linear map induced by a `U`-equivariant linear map of
  coefficients, and `TauCeti.DiscreteCoind.mapHom`: the `G`-equivariant homomorphism induced by a
  `U`-equivariant additive one;
* `TauCeti.DiscreteCoind.toContinuousMap`: a coinduced function as a continuous map, for any
  topology on the coefficients;
* `TauCeti.DiscreteCoind.trace` and `TauCeti.DiscreteCoind.traceLinear`: for finite-index `U`, the
  trace `TauCeti.coindTrace` on the discrete carrier, as a `G`-equivariant additive map and as a
  linear map;
* `TauCeti.DiscreteCoind.unit`: for a discrete `G`-module `M`, the unit `M → Coind_U^G M` of
  coinduction, `m ↦ (g ↦ g • m)`, as a `G`-equivariant additive map;
* `TauCeti.DiscreteCoind.single`: for an open subgroup `U`, the coinduced function `single hU g a`
  supported on the right coset `U * g` with value `a` at `g`, additive in `a`; its values are
  `single_apply_mul` and `single_apply_of_notMem`, `single_mul` and `smul_single` move its
  base point along `U` and under the right-translation action of `G`, and
  `mapHom_single` computes its image under a map of coefficients;
* `TauCeti.DiscreteCoind.conj`: for `g : G` and `V ≤ gUg⁻¹`, the `G`-equivariant conjugation map
  `Coind_U^G M → Coind_V^G M`, `f ↦ (x ↦ g • f (g⁻¹ x))`.

## Main results

* `TauCeti.DiscreteCoind.instContinuousSMul`: for compact `G` the right-translation action on the
  discrete carrier is continuous, so `Coind_U^G A` is a discrete `G`-module;
* `TauCeti.DiscreteCoind.smul_eq_self_of_forall_smul_eq_self`: a normal subgroup `U` acting
  trivially on `A` acts trivially on `Coind_U^G A`;
* `TauCeti.DiscreteCoind.instContinuousSMulScalar`: for compact `G` and discrete coefficients,
  scalar multiplication is continuous;
* `TauCeti.DiscreteCoind.unit_injective`, `TauCeti.DiscreteCoind.map_unit` and
  `TauCeti.DiscreteCoind.mapHom_unit`: the unit is injective (a section of the counit) and natural
  in the coefficients;
* `TauCeti.DiscreteCoind.trace_apply`, `TauCeti.DiscreteCoind.trace_eq_sum_transversal` and
  `TauCeti.DiscreteCoind.trace_map`: the trace formula, along any transversal, and its naturality
  in the coefficients;
* `TauCeti.DiscreteCoind.eval_unit` and `TauCeti.DiscreteCoind.trace_unit`: evaluation at `1`
  retracts the unit, and the trace of the unit is multiplication by the index `[G : U]`;
* `TauCeti.DiscreteCoind.trace_conj`: for `V = gUg⁻¹`, conjugation commutes with the traces;
* `TauCeti.DiscreteCoind.ofContinuousMap`: a continuous map into a discrete group as an element of
  `Coind_1^G A`, inverse to `TauCeti.DiscreteCoind.toContinuousMap`, packaged as
  the additive equivalence `TauCeti.DiscreteCoind.addEquivContinuousMap : Coind_1^G A ≃+ C(G, A)`,
  with `TauCeti.DiscreteCoind.smul_ofContinuousMap` computing the translation action.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, Remark 0.11.
* L. Ribes and P. Zalesskii, *Profinite Groups*, Theorem 6.10.5.
* K. S. Brown, *Cohomology of Groups*, III §9 (the trace).
-/

public section

namespace TauCeti

section DiscreteCarrier

variable (G : Type*) [Group G] [TopologicalSpace G] (U : Subgroup G)
  (A : Type*) [AddCommGroup A] [DistribMulAction U A]

/-- `Coind_U^G A` **with the discrete topology**: the additive group `TauCeti.coind`, which is a
discrete `G`-module when `G` is compact.

The topology is imposed, not inherited. Viewed as an `AddSubgroup` of `G → A` the coinduced module
inherits the pointwise topology, in which a basic neighbourhood constrains only finitely many
values and so need not isolate a locally constant function; that is the same trap
`TauCeti.ContCohomology.DiscreteH1` records for the low-degree cohomology quotients. The
coefficients of continuous cohomology are *discrete* modules, and
`TauCeti.isOpen_stabilizer_coind` is exactly the statement that the right-translation action is
continuous for the discrete topology once `G` is compact
(`TauCeti.DiscreteCoind.instContinuousSMul`). `TauCeti.DiscreteCoind.toCoind` keeps the
computations on representatives available.

The body is `@[expose]`d because every carrier instance below transports one from
`TauCeti.coind` along it, and an exposed instance may only be built from exposed definitions. -/
@[expose] def DiscreteCoind : Type _ := coind G U A

namespace DiscreteCoind

instance : AddCommGroup (DiscreteCoind G U A) := inferInstanceAs (AddCommGroup (coind G U A))

instance : TopologicalSpace (DiscreteCoind G U A) := ⊥

instance : DiscreteTopology (DiscreteCoind G U A) := ⟨rfl⟩

/-- The additive equivalence between the discrete carrier and the coinduced subgroup: the identity
on elements, so that a computation performed on the underlying function transfers unchanged. The
body is `@[expose]`d because the coercion to a function below is defined through it. -/
@[expose] def toCoind : DiscreteCoind G U A ≃+ coind G U A := AddEquiv.refl _

variable {G U A}

instance instFunLike : FunLike (DiscreteCoind G U A) G A where
  coe f := ((toCoind G U A f : coind G U A) : G → A)
  coe_injective _ _ h := (toCoind G U A).injective (Subtype.ext h)

@[ext]
theorem ext {f f' : DiscreteCoind G U A} (h : ∀ g : G, f g = f' g) : f = f' :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_toCoind (f : DiscreteCoind G U A) :
    ((toCoind G U A f : coind G U A) : G → A) = ⇑f := rfl

@[simp]
theorem coe_toCoind_symm (f : coind G U A) :
    ⇑((toCoind G U A).symm f) = (f : G → A) := rfl

/-- The underlying function of an element of `Coind_U^G A` lies in `TauCeti.coind`. -/
theorem coe_mem (f : DiscreteCoind G U A) : ⇑f ∈ coind G U A := (toCoind G U A f).property

/-- An element of `Coind_U^G A` is locally constant. -/
theorem isLocallyConstant (f : DiscreteCoind G U A) : IsLocallyConstant ⇑f :=
  isLocallyConstant_of_mem_coind (coe_mem f)

/-- The defining equivariance `f (u * g) = u • f g`. -/
@[simp]
theorem apply_mul (f : DiscreteCoind G U A) (u : U) (g : G) : f ((u : G) * g) = u • f g :=
  apply_mul_of_mem_coind (coe_mem f) u g

/-- Equivariance at an element of `U`, in simp-normal form. -/
@[simp]
theorem apply_coe (f : DiscreteCoind G U A) (u : U) : f (u : G) = u • f 1 := by
  simpa using apply_mul f u 1

variable (G U A) in
/-- An element of `Coind_U^G A` from a locally constant `U`-equivariant function. The body is
`@[expose]`d so that `TauCeti.DiscreteCoind.coe_mk` recovers the function it was built from. -/
@[expose] def mk (f : G → A) (hlc : IsLocallyConstant f)
    (heq : ∀ (u : U) (g : G), f ((u : G) * g) = u • f g) : DiscreteCoind G U A :=
  (toCoind G U A).symm ⟨f, mem_coind_iff.2 ⟨hlc, heq⟩⟩

@[simp]
theorem coe_mk (f : G → A) (hlc : IsLocallyConstant f)
    (heq : ∀ (u : U) (g : G), f ((u : G) * g) = u • f g) : ⇑(mk G U A f hlc heq) = f := rfl

@[simp]
theorem mk_apply (f : G → A) (hlc : IsLocallyConstant f)
    (heq : ∀ (u : U) (g : G), f ((u : G) * g) = u • f g) (g : G) :
    mk G U A f hlc heq g = f g := rfl

@[simp]
theorem coe_zero : ⇑(0 : DiscreteCoind G U A) = 0 := rfl

@[simp]
theorem coe_add (f f' : DiscreteCoind G U A) : ⇑(f + f') = ⇑f + ⇑f' := rfl

@[simp]
theorem coe_neg (f : DiscreteCoind G U A) : ⇑(-f) = -⇑f := rfl

@[simp]
theorem coe_sub (f f' : DiscreteCoind G U A) : ⇑(f - f') = ⇑f - ⇑f' := rfl

/-- The zero is pointwise, so that Mathlib's `sum_apply` applies. -/
instance : IsZeroApply (DiscreteCoind G U A) where

/-- The addition is pointwise, so that Mathlib's `sum_apply` applies. -/
instance : IsAddApply (DiscreteCoind G U A) where

/-- The `ℕ`-action is pointwise, so that Mathlib's `FunLike.coe_smul` and `smul_apply` apply. -/
instance : IsSMulApply ℕ (DiscreteCoind G U A) where

/-- A natural number killing `A` kills `Coind_U^G A`. -/
theorem nsmul_eq_zero {n : ℕ} (hA : ∀ a : A, n • a = 0) (f : DiscreteCoind G U A) : n • f = 0 :=
  ext fun g => by rw [IsSMulApply.smul_apply, hA, coe_zero, Pi.zero_apply]

section Scalar

variable {R : Type*} [Semiring R] [Module R A] [SMulCommClass U R A]

instance instSMulScalar : SMul R (DiscreteCoind G U A) :=
  inferInstanceAs (SMul R (coind G U A))

@[simp]
theorem coe_smul_scalar (r : R) (f : DiscreteCoind G U A) (g : G) :
    (r • f) g = r • f g := rfl

/-- The scalar module structure on the discrete carrier. Its scalar action is `instSMulScalar`
itself, so that instances stated for that action, such as `instSMulCommClass`, apply to the module
structure at instance transparency. -/
instance instModuleScalar : Module R (DiscreteCoind G U A) where
  toSMul := instSMulScalar
  one_smul f := ext fun g => one_smul R (f g)
  mul_smul r s f := ext fun g => mul_smul r s (f g)
  smul_zero r := ext fun _ => smul_zero r
  smul_add r f f' := ext fun g => smul_add r (f g) (f' g)
  add_smul r s f := ext fun g => add_smul r s (f g)
  zero_smul f := ext fun g => zero_smul R (f g)

end Scalar

variable (G U A) in
/-- **Evaluation at `1`** on the discrete carrier, the counit of coinduction. -/
def eval : DiscreteCoind G U A →+ A := (coindEval G U).comp (toCoind G U A).toAddMonoidHom

@[simp]
theorem eval_apply (f : DiscreteCoind G U A) : eval G U A f = f 1 := (rfl)

/-- Evaluation at `1` is continuous, the source being discrete. -/
theorem continuous_eval [TopologicalSpace A] : Continuous (eval G U A) :=
  continuous_of_discreteTopology

variable (G U A) in
/-- Evaluation at a point is continuous, the source being discrete. -/
theorem continuous_apply [TopologicalSpace A] (x : G) :
    Continuous fun f : DiscreteCoind G U A => f x := continuous_of_discreteTopology

variable (G U A) in
/-- A coinduced function as a continuous map. Local constancy gives continuity for any topology
on the coefficients. -/
def toContinuousMap [TopologicalSpace A] (f : DiscreteCoind G U A) : C(G, A) :=
  ⟨f, f.isLocallyConstant.continuous⟩

@[simp]
theorem coe_toContinuousMap [TopologicalSpace A] (f : DiscreteCoind G U A) :
    ⇑(toContinuousMap G U A f) = ⇑f := (rfl)

section Action

variable [SeparatelyContinuousMul G]

instance instDistribMulAction : DistribMulAction G (DiscreteCoind G U A) :=
  inferInstanceAs (DistribMulAction G (coind G U A))

@[simp]
theorem coe_smul (g : G) (f : DiscreteCoind G U A) (x : G) : (g • f) x = f (x * g) := (rfl)

/-- A `G`-invariant element of `Coind_U^G A` is a constant function: its value at `x` is its value
at `1`, because `x • f = f` evaluated at `1` reads `f x = f 1`. -/
theorem apply_eq_apply_one_of_forall_smul_eq {f : DiscreteCoind G U A} (hf : ∀ g : G, g • f = f)
    (x : G) : f x = f 1 := by
  have h := congrArg (fun f' : DiscreteCoind G U A ↦ f' 1) (hf x)
  simpa only [coe_smul, one_mul] using h

/-- The counit is `U`-equivariant for the restriction of the right-translation action. This is the
compatible-pair hypothesis Shapiro's lemma is an instance of. -/
theorem eval_smul (u : U) (f : DiscreteCoind G U A) :
    eval G U A ((u : G) • f) = u • eval G U A f := by simp

/-- The `G`-stabilizer of an element of `Coind_U^G A` is its right-translation stabilizer. -/
theorem stabilizer_eq (f : DiscreteCoind G U A) :
    MulAction.stabilizer G f = rightTranslationStabilizer ⇑f :=
  stabilizer_coind_eq (toCoind G U A f)

/-- **A normal subgroup acting trivially on `A` acts trivially on `Coind_U^G A`**: for `u ∈ U` and
`x : G`, `(u • f) x = f ((x u x⁻¹) x) = (x u x⁻¹) • f x = f x`, since `x u x⁻¹ ∈ U`. -/
theorem smul_eq_self_of_forall_smul_eq_self [U.Normal] (htriv : ∀ (u : U) (a : A), u • a = a)
    {g : G} (hg : g ∈ U) (f : DiscreteCoind G U A) : g • f = f :=
  ext fun x ↦ by
    have hx : x * g = ((⟨x * g * x⁻¹, ‹U.Normal›.conj_mem g hg x⟩ : U) : G) * x := by simp
    rw [coe_smul, hx, apply_mul, htriv]

end Action

section ScalarAction

variable {R : Type*} [Semiring R] [Module R A] [SMulCommClass U R A]

variable [SeparatelyContinuousMul G] in
instance instSMulCommClass : SMulCommClass G R (DiscreteCoind G U A) :=
  ⟨fun g r f => ext fun x => by simp⟩

variable [TopologicalSpace R] [TopologicalSpace A] [DiscreteTopology A]
  [ContinuousSMul R A] [CompactSpace G]

/-- The scalar orbit map `r ↦ r • f` of a discrete coinduced element is continuous when the group
`G` is compact and the coefficient module is discrete. Together these orbit maps give the
`ContinuousSMul R (DiscreteCoind G U A)` instance below. -/
theorem continuous_smul_const (f : DiscreteCoind G U A) : Continuous fun r : R => r • f := by
  rw [continuous_discrete_rng]
  intro y
  by_cases h : (fun r : R => r • f) ⁻¹' {y} = ∅
  · rw [h]
    exact isOpen_empty
  · obtain ⟨r₀, hr₀⟩ := Set.ne_empty_iff_nonempty.mp h
    have hy : r₀ • f = y := hr₀
    rw [← hy]
    have hrange : (Set.range f).Finite := f.isLocallyConstant.range_finite
    have hopen : IsOpen (⋂ a ∈ Set.range f, (fun r : R => r • a) ⁻¹' {r₀ • a}) :=
      hrange.isOpen_biInter fun a _ =>
        (isOpen_discrete {r₀ • a}).preimage
          (continuous_smul.comp (continuous_id.prodMk continuous_const))
    convert hopen using 1
    ext r
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
    constructor
    · intro hr a ha
      obtain ⟨g, rfl⟩ := ha
      exact congrArg (· g) hr
    · intro hr
      exact ext fun g => hr (f g) ⟨g, rfl⟩

instance instContinuousSMulScalar : ContinuousSMul R (DiscreteCoind G U A) :=
  ⟨continuous_prod_of_discrete_right.2 continuous_smul_const⟩

end ScalarAction

section Map

variable {R : Type*} [Semiring R] {B C : Type*}
  [Module R A] [SMulCommClass U R A]
  [AddCommGroup B] [Module R B] [DistribMulAction U B] [SMulCommClass U R B]
  [AddCommGroup C] [Module R C] [DistribMulAction U C] [SMulCommClass U R C]

/-- Coinduction of a `U`-equivariant linear map, acting pointwise on locally constant functions. -/
def map (f : A →ₗ[R] B) (hf : ∀ (u : U) (a : A), f (u • a) = u • f a) :
    DiscreteCoind G U A →ₗ[R] DiscreteCoind G U B where
  toAddHom := ((toCoind G U B).symm.toAddMonoidHom.comp
    ((coindMap G U f.toAddMonoidHom hf).comp (toCoind G U A).toAddMonoidHom)).toAddHom
  map_smul' _ _ := ext fun _ => map_smul f _ _

@[simp]
theorem map_apply (f : A →ₗ[R] B) (hf) (a : DiscreteCoind G U A) (g : G) :
    map f hf a g = f (a g) := (rfl)

/-- Coinduction of a coefficient map commutes with the right-translation action. -/
theorem map_smul [SeparatelyContinuousMul G] (f : A →ₗ[R] B) (hf)
    (g : G) (a : DiscreteCoind G U A) : map f hf (g • a) = g • map f hf a := by
  ext x
  simp only [map_apply, coe_smul]

/-- Coinduction of a `U`-equivariant additive homomorphism, `TauCeti.DiscreteCoind.map` as a
`G`-equivariant homomorphism. -/
def mapHom [SeparatelyContinuousMul G] (φ : A →+ B)
    (hφ : ∀ (u : U) (a : A), φ (u • a) = u • φ a) : DiscreteCoind G U A →+[G] DiscreteCoind G U B :=
  { (map φ.toIntLinearMap hφ).toAddMonoidHom with map_smul' := map_smul φ.toIntLinearMap hφ }

@[simp]
theorem mapHom_apply [SeparatelyContinuousMul G] (φ : A →+ B)
    (hφ : ∀ (u : U) (a : A), φ (u • a) = u • φ a) (a : DiscreteCoind G U A) (g : G) :
    mapHom φ hφ a g = φ (a g) := (rfl)

/-- `TauCeti.DiscreteCoind.mapHom` is `TauCeti.DiscreteCoind.map` over `ℤ`. -/
theorem mapHom_eq_map [SeparatelyContinuousMul G] (φ : A →+ B)
    (hφ : ∀ (u : U) (a : A), φ (u • a) = u • φ a) (a : DiscreteCoind G U A) :
    mapHom φ hφ a = map φ.toIntLinearMap hφ a := (rfl)

@[simp]
theorem mapHom_id [SeparatelyContinuousMul G] :
    mapHom (G := G) (U := U) (AddMonoidHom.id A) (fun _ _ => rfl) = DistribMulActionHom.id G :=
  DistribMulActionHom.ext fun a => ext fun g => mapHom_apply _ _ a g

/-- Composing the maps of coinduced functions induced by two equivariant homomorphisms gives the
map induced by their composite. -/
@[simp]
theorem mapHom_comp_mapHom [SeparatelyContinuousMul G] (φ : A →+ B)
    (hφ : ∀ (u : U) (a : A), φ (u • a) = u • φ a) (ψ : B →+ C)
    (hψ : ∀ (u : U) (b : B), ψ (u • b) = u • ψ b) :
    (mapHom (G := G) ψ hψ).comp (mapHom φ hφ) =
      mapHom (ψ.comp φ) fun u a => by simp only [AddMonoidHom.comp_apply, hφ, hψ] := by
  ext a g
  simp only [DistribMulActionHom.comp_apply, mapHom_apply, AddMonoidHom.comp_apply]

@[simp]
theorem map_id :
    map (G := G) (U := U) (LinearMap.id (R := R) (M := A)) (fun _ _ => rfl) =
      LinearMap.id := by
  ext a g
  rfl

-- Hypotheses on the left-hand side: see the comment on `TauCeti.coindMap_comp_coindMap`.
/-- Composing the maps of coinduced functions induced by two equivariant linear maps gives the map
induced by their composite. -/
@[simp]
theorem map_comp_map (f : A →ₗ[R] B) (hf) (f' : B →ₗ[R] C) (hf') :
    (map (G := G) (U := U) f' hf').comp (map (G := G) (U := U) f hf) =
      map (G := G) (U := U) (f'.comp f)
        (fun u a => by rw [LinearMap.comp_apply, hf, hf']; rfl) := by
  ext a g
  rfl

variable (R G U A) in
/-- Evaluation at `1` as a linear map, the counit of linear coinduction. -/
def evalLinear : DiscreteCoind G U A →ₗ[R] A where
  toAddHom := (eval G U A).toAddHom
  map_smul' _ _ := rfl

@[simp]
theorem evalLinear_apply (f : DiscreteCoind G U A) : evalLinear (R := R) G U A f = f 1 := (rfl)

end Map

section Trace

variable [SeparatelyContinuousMul G] [U.FiniteIndex]
  {M : Type*} [AddCommGroup M] [DistribMulAction G M]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

variable (G U M) in
/-- The `G`-equivariant additive trace `DiscreteCoind G U M →+[G] M`. -/
noncomputable def trace : DiscreteCoind G U M →+[G] M where
  toFun f := coindTrace G U (toCoind G U M f)
  map_zero' := map_zero _
  map_add' _ _ := map_add _ _ _
  map_smul' g f := coindTrace_smul g (toCoind G U M f)

/-- The discrete-carrier trace is the unbundled trace after forgetting the discrete topology. -/
theorem coindTrace_toCoind (f : DiscreteCoind G U M) :
    coindTrace G U (toCoind G U M f) = trace G U M f := (rfl)

@[simp]
theorem trace_apply (f : DiscreteCoind G U M) :
    trace G U M f = ∑ x : G ⧸ U, x.out • f x.out⁻¹ :=
  (coindTrace_apply (toCoind G U M f)).trans
    (Finset.sum_congr rfl fun x _ => coindTraceTerm_out (toCoind G U M f) x)

/-- The discrete-carrier trace computed along an arbitrary transversal. -/
theorem trace_eq_sum_transversal (t : G ⧸ U → G)
    (ht : ∀ x : G ⧸ U, (QuotientGroup.mk (t x) : G ⧸ U) = x)
    (f : DiscreteCoind G U M) : trace G U M f = ∑ x : G ⧸ U, t x • f (t x)⁻¹ := by
  rw [← coindTrace_toCoind]
  simpa only [coe_toCoind] using
    coindTrace_eq_sum_transversal t ht (toCoind G U M f)

/-- The discrete-carrier trace is natural in `G`-equivariant linear coefficient maps. -/
theorem trace_map {R N : Type*} [Semiring R] [AddCommGroup N] [DistribMulAction G N]
    [Module R M] [SMulCommClass U R M] [Module R N] [SMulCommClass U R N]
    (φ : M →ₗ[R] N) (hφ : ∀ (g : G) (m : M), φ (g • m) = g • φ m)
    (f : DiscreteCoind G U M) :
    trace G U N (map φ (fun u m => hφ (u : G) m) f) = φ (trace G U M f) :=
  coindTrace_coindMap (G := G) (U := U) φ.toAddMonoidHom hφ (toCoind G U M f)

/-- The trace is continuous, the source being discrete. -/
theorem continuous_trace [TopologicalSpace M] : Continuous (trace G U M) :=
  continuous_of_discreteTopology

section Scalar

variable {R : Type*} [Semiring R] [Module R M] [SMulCommClass G R M]

variable (R G U M) in
/-- The trace on the discrete carrier as an `R`-linear map. -/
noncomputable def traceLinear : DiscreteCoind G U M →ₗ[R] M where
  toAddHom := (trace G U M).toAddHom
  map_smul' r f := by
    -- Expose the additive trace under the linear-map coercion before using its sum formula.
    change trace G U M (r • f) = r • trace G U M f
    rw [trace_apply, trace_apply, Finset.smul_sum]
    simp only [coe_smul_scalar]
    exact Finset.sum_congr rfl fun x _ => smul_comm x.out r (f x.out⁻¹)

@[simp]
theorem traceLinear_apply (f : DiscreteCoind G U M) :
    traceLinear (R := R) G U M f = trace G U M f := (rfl)

end Scalar

end Trace

section Unit

variable [SeparatelyContinuousMul G] {M : Type*} [AddCommGroup M] [TopologicalSpace M]
  [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M]

variable (G U M) in
/-- **The unit `M → Coind_U^G M` of coinduction**, sending `m` to its orbit map `g ↦ g • m`, which
is locally constant because the action is continuous and `M` is discrete. It is `G`-equivariant for
the right-translation action on `Coind_U^G M`, and evaluation at `1` retracts it
(`TauCeti.DiscreteCoind.eval_unit`). When `G` is compact, so that the carrier is a discrete
`G`-module, it is the unit of the adjunction between restriction to `U` and coinduction, whose
counit is `TauCeti.DiscreteCoind.eval`. -/
def unit : M →+[G] DiscreteCoind G U M where
  toFun m := mk G U M (fun g => g • m)
    ((IsLocallyConstant.iff_continuous _).2 (continuous_id.smul continuous_const))
    fun u g => by rw [mul_smul, Subgroup.smul_def]
  map_zero' := ext fun g => smul_zero g
  map_add' m m' := ext fun g => smul_add g m m'
  map_smul' g m := ext fun x => by rw [coe_smul, mk_apply, mk_apply, mul_smul, MonoidHom.id_apply]

/-- The unit sends `m` to its orbit map: `unit m g = g • m`. -/
@[simp]
theorem unit_apply (m : M) (g : G) : unit G U M m g = g • m := (rfl)

/-- Evaluation at `1` retracts the unit. -/
theorem eval_unit (m : M) : eval G U M (unit G U M m) = m := by
  rw [eval_apply, unit_apply, one_smul]

/-- The unit is injective, being retracted by evaluation at `1`. -/
theorem unit_injective : Function.Injective (unit G U M) := fun m m' h => by
  simpa using congrArg (eval G U M) h

section Naturality

variable {R : Type*} [Semiring R] [Module R M] [SMulCommClass U R M]
  {N : Type*} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N] [DistribMulAction G N]
  [ContinuousSMul G N] [Module R N] [SMulCommClass U R N]

/-- **The unit is natural in the coefficient module**: for a `G`-equivariant linear map
`f : M → N` of discrete `G`-modules, coinducing `f` carries the orbit map of `m` to the orbit map
of `f m`. The `U`-equivariance `TauCeti.DiscreteCoind.map` asks for is the restriction of the
`G`-equivariance `hf`. -/
@[simp]
theorem map_unit (f : M →ₗ[R] N) (hf : ∀ (g : G) (m : M), f (g • m) = g • f m) (m : M) :
    map f (fun u m => hf u m) (unit G U M m) = unit G U N (f m) := by
  ext x
  rw [map_apply, unit_apply, unit_apply, hf]

/-- `TauCeti.DiscreteCoind.map_unit` for a `G`-equivariant additive homomorphism. -/
@[simp]
theorem mapHom_unit (φ : M →+[G] N) (m : M) :
    mapHom (φ : M →+ N) (fun u => _root_.map_smul φ (u : G)) (unit G U M m) =
      unit G U N (φ m) :=
  (mapHom_eq_map _ _ _).trans (map_unit (φ : M →+ N).toIntLinearMap (_root_.map_smul φ) m)

end Naturality

section FiniteIndex

variable [U.FiniteIndex]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- **The trace of the unit is multiplication by the index**: `∑_{gU} g • g⁻¹ • m = [G : U] • m`. -/
theorem trace_unit (m : M) : trace G U M (unit G U M m) = U.index • m := by
  simp only [trace_apply, unit_apply, smul_inv_smul, Finset.sum_const, Finset.card_univ,
    U.index_eq_card, Nat.card_eq_fintype_card]

end FiniteIndex

end Unit

section Single

variable [SeparatelyContinuousMul G] [TopologicalSpace A] [DiscreteTopology A] [ContinuousSMul U A]
  (hU : IsOpen (U : Set G))

omit [TopologicalSpace G] [SeparatelyContinuousMul G] [TopologicalSpace A] [DiscreteTopology A]
  [ContinuousSMul U A] in
/-- The `U`-equivariance of the function underlying `single`: `u • a` on `u * g`, `0` off the right
coset `U * g`. -/
private theorem singleFun_mul [DecidablePred (· ∈ U)] (g : G) (a : A) (u : U) (x : G) :
    (if h : (u : G) * x * g⁻¹ ∈ U then (⟨(u : G) * x * g⁻¹, h⟩ : U) • a else 0) =
      u • if h : x * g⁻¹ ∈ U then (⟨x * g⁻¹, h⟩ : U) • a else 0 := by
  by_cases hx : x * g⁻¹ ∈ U
  · have hux : (u : G) * x * g⁻¹ ∈ U := by rw [mul_assoc]; exact U.mul_mem u.property hx
    simp only [hx, hux, dite_true, ← mul_smul]
    congr 1
    ext
    simp [mul_assoc]
  · have hux : (u : G) * x * g⁻¹ ∉ U := fun h =>
      hx (by simpa [mul_assoc] using U.mul_mem (U.inv_mem u.property) h)
    simp only [hx, hux, dite_false, smul_zero]

variable (G U A) in
open Classical in
/-- **The coinduced function supported on one right coset.** For an open subgroup `U`, `g : G` and
`a : A`, `single hU g a` is the element of `Coind_U^G A` that is `u • a` at `u * g` for `u : U`
and `0` off the right coset `U * g` (`single_apply_mul`, `single_apply_of_notMem`). It is
additive in `a`, and for a subgroup of finite index every coinduced function is the sum of its
singles over a right transversal (`TauCeti.DiscreteCoind.sum_single`): these are the functions
through which `Coind_U^G A` is a direct sum of `[G : U]` copies of `A`. -/
noncomputable def single (g : G) : A →+ DiscreteCoind G U A where
  toFun a := mk G U A (fun x => if h : x * g⁻¹ ∈ U then (⟨x * g⁻¹, h⟩ : U) • a else 0)
    (isLocallyConstant_of_apply_mul hU (singleFun_mul g a)) (singleFun_mul g a)
  map_zero' := ext fun x => by simp
  map_add' a b := ext fun x => by
    simp only [mk_apply, coe_add, Pi.add_apply, smul_add]
    split_ifs <;> simp

open Classical in
/-- The defining formula of `single`, used only to derive the two case lemmas below. -/
private theorem single_apply (g : G) (a : A) (x : G) :
    single G U A hU g a x = if h : x * g⁻¹ ∈ U then (⟨x * g⁻¹, h⟩ : U) • a else 0 := (rfl)

/-- `single hU g a` takes the value `u • a` at `u * g`. Not a `simp` lemma: `simp` already proves
it from `TauCeti.DiscreteCoind.apply_mul` and `TauCeti.DiscreteCoind.single_apply_self`. -/
theorem single_apply_mul (g : G) (a : A) (u : U) : single G U A hU g a ((u : G) * g) = u • a := by
  have h : (u : G) * g * g⁻¹ ∈ U := by simp
  simp only [single_apply, h, dite_true]
  congr 1
  ext
  simp

/-- `single hU g a` takes the value `a` at `g`. -/
@[simp]
theorem single_apply_self (g : G) (a : A) : single G U A hU g a g = a := by
  simpa using single_apply_mul hU g a 1

/-- `single hU g a` vanishes off the right coset `U * g`. -/
@[simp]
theorem single_apply_of_notMem {g x : G} (a : A) (hx : x * g⁻¹ ∉ U) :
    single G U A hU g a x = 0 := by
  simp only [single_apply, hx, dite_false]

/-- Moving the base point of a single along `U` twists its value: `single (u * g) a` is
`single g (u⁻¹ • a)`. -/
@[simp]
theorem single_mul (u : U) (g : G) (a : A) :
    single G U A hU ((u : G) * g) a = single G U A hU g (u⁻¹ • a) := by
  ext x
  by_cases hx : x * g⁻¹ ∈ U
  · obtain ⟨v, hv⟩ : ∃ v : U, x = (v : G) * g := ⟨⟨x * g⁻¹, hx⟩, by simp⟩
    subst hv
    have : (v : G) * g = ((v * u⁻¹ : U) : G) * ((u : G) * g) := by simp [mul_assoc]
    rw [this, single_apply_mul, ← this, single_apply_mul, mul_smul]
  · rw [single_apply_of_notMem hU _ hx, single_apply_of_notMem hU a]
    intro h
    apply hx
    have := U.mul_mem h u.property
    rwa [mul_inv_rev, ← mul_assoc, inv_mul_cancel_right] at this

/-- Right translation moves the support of a single: `g' • single g a = single (g * g'⁻¹) a`. -/
@[simp]
theorem smul_single (g' g : G) (a : A) :
    g' • single G U A hU g a = single G U A hU (g * g'⁻¹) a := by
  ext x
  rw [coe_smul]
  by_cases hx : x * g' * g⁻¹ ∈ U
  · obtain ⟨v, hv⟩ : ∃ v : U, x * g' = (v : G) * g := ⟨⟨x * g' * g⁻¹, hx⟩, by simp⟩
    have hx' : x = (v : G) * (g * g'⁻¹) := by rw [← mul_assoc, ← hv, mul_inv_cancel_right]
    rw [hv, hx', single_apply_mul, single_apply_mul]
  · rw [single_apply_of_notMem hU a hx, single_apply_of_notMem hU a]
    simpa [mul_assoc] using hx

/-- Coinduction of a coefficient map carries singles to singles. -/
@[simp]
theorem mapHom_single {B : Type*} [AddCommGroup B] [DistribMulAction U B] [TopologicalSpace B]
    [DiscreteTopology B] [ContinuousSMul U B] (φ : A →+ B)
    (hφ : ∀ (u : U) (a : A), φ (u • a) = u • φ a) (g : G) (a : A) :
    mapHom φ hφ (single G U A hU g a) = single G U B hU g (φ a) := by
  ext x
  rw [mapHom_apply]
  by_cases hx : x * g⁻¹ ∈ U
  · obtain ⟨u, rfl⟩ : ∃ u : U, x = (u : G) * g := ⟨⟨x * g⁻¹, hx⟩, by simp⟩
    rw [single_apply_mul, single_apply_mul, hφ]
  · rw [single_apply_of_notMem hU a hx, single_apply_of_notMem hU _ hx, _root_.map_zero]

end Single

/-- **`Coind_U^G A` is a discrete `G`-module over a compact group**: the right-translation action
on the discrete carrier is continuous, because a locally constant function on a compact group is
uniformly locally constant. -/
instance instContinuousSMul [IsTopologicalGroup G] [CompactSpace G] :
    ContinuousSMul G (DiscreteCoind G U A) :=
  continuousSMul_iff_stabilizer_isOpen.2 fun f => by
    rw [stabilizer_eq]
    exact isOpen_rightTranslationStabilizer (isLocallyConstant f)

end DiscreteCoind

end DiscreteCarrier

/-! ### Conjugation of coinduced modules -/

section Conjugation

namespace DiscreteCoind

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] {U V : Subgroup G}
  {M : Type*} [AddCommGroup M] [DistribMulAction G M]

variable (U V M) in
/-- **Conjugation of coinduced modules.** For `g : G` and a subgroup `V ≤ gUg⁻¹`, the map
`Coind_U^G M → Coind_V^G M` sending `f` to `x ↦ g • f (g⁻¹ x)`. It is `G`-equivariant for the
right-translation actions, and for `V = gUg⁻¹` it commutes with the traces (`trace_conj`). -/
def conj (g : G) (hVU : V ≤ U.map (MulAut.conj g).toMonoidHom) :
    DiscreteCoind G U M →+[G] DiscreteCoind G V M where
  toFun f := mk G V M (fun x => g • f (g⁻¹ * x))
    ((f.isLocallyConstant.comp_continuous (continuous_const_mul g⁻¹)).comp (g • ·))
    fun v x => by
      -- `g⁻¹ (v x) = (g⁻¹ v g) (g⁻¹ x)` with `g⁻¹ v g ∈ U`, and `g (g⁻¹ v g) = v g`.
      have hv := Subgroup.mem_map_equiv.1 (hVU v.property)
      rw [MulAut.conj_symm_apply] at hv
      have hx : g⁻¹ * ((v : G) * x) = ((⟨g⁻¹ * v * g, hv⟩ : U) : G) * (g⁻¹ * x) := by
        simp [mul_assoc]
      rw [hx, apply_mul, Subgroup.smul_def, Subgroup.smul_def, smul_smul, smul_smul]
      simp [mul_assoc]
  map_zero' := ext fun x => by simp
  map_add' f f' := ext fun x => by simp
  map_smul' h f := ext fun x => by simp [mul_assoc]

/-- The conjugation map sends `f` to `x ↦ g • f (g⁻¹ x)`. -/
@[simp]
theorem conj_apply (g : G) (hVU : V ≤ U.map (MulAut.conj g).toMonoidHom)
    (f : DiscreteCoind G U M) (x : G) : conj U V M g hVU f x = g • f (g⁻¹ * x) :=
  (rfl)

variable [U.FiniteIndex] [V.FiniteIndex]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- **Conjugation of coinduced modules commutes with the traces**: for `V = gUg⁻¹`, the trace of
`Coind_V^G M` after conjugation by `g` is the trace of `Coind_U^G M`. Right multiplication by
`g⁻¹` carries the cosets of `U` to those of `V`, and carries the term of the coset `xU` in one sum
to the term of the coset `x g⁻¹ V` in the other. -/
theorem trace_conj (g : G) (hVU : V = U.map (MulAut.conj g).toMonoidHom)
    (f : DiscreteCoind G U M) : trace G V M (conj U V M g hVU.le f) = trace G U M f := by
  have hmem (y : G) : y ∈ V ↔ g⁻¹ * y * g ∈ U := by
    rw [hVU, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  -- Conjugating the quotient `(a g⁻¹)⁻¹ (b g⁻¹)` back by `g` recovers `a⁻¹ b`.
  have hconj (a b : G) : g⁻¹ * ((a * g⁻¹)⁻¹ * (b * g⁻¹)) * g = a⁻¹ * b := by
    simp [mul_assoc]
  let E : G ⧸ U ≃ G ⧸ V := Quotient.congr (Equiv.mulRight g⁻¹) fun a b => by
    simp only [QuotientGroup.leftRel_apply, Equiv.coe_mulRight, hmem]
    rw [hconj]
  have hE (x : G) : E (x : G ⧸ U) = ((x * g⁻¹ : G) : G ⧸ V) := rfl
  rw [trace_eq_sum_transversal (fun q => (E.symm q).out * g⁻¹)
    (fun q => by rw [← hE, QuotientGroup.out_eq', Equiv.apply_symm_apply]), trace_apply]
  refine (E.symm.sum_comp (fun p : G ⧸ U => (p.out * g⁻¹) • conj U V M g hVU.le f
    (p.out * g⁻¹)⁻¹)).trans (Finset.sum_congr rfl fun p _ => ?_)
  simp [smul_smul]

end DiscreteCoind

end Conjugation

/-! ### The coinduced module of the trivial subgroup -/

section Bot

variable (G : Type*) [Group G] [TopologicalSpace G]
  (A : Type*) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction (⊥ : Subgroup G) A]

namespace DiscreteCoind

/-- A continuous map from `G` to a discrete group `A`, as an element of `Coind_1^G A`: it is
locally constant, and the equivariance condition for the trivial subgroup is empty. -/
def ofContinuousMap (f : C(G, A)) : DiscreteCoind G ⊥ A :=
  mk G ⊥ A f ((IsLocallyConstant.iff_continuous _).2 f.continuous) fun u g => by
    rw [Subsingleton.elim u 1, one_smul, OneMemClass.coe_one, one_mul]

@[simp]
theorem ofContinuousMap_apply (f : C(G, A)) (g : G) : ofContinuousMap G A f g = f g := (rfl)

@[simp]
theorem toContinuousMap_ofContinuousMap (f : C(G, A)) :
    toContinuousMap G ⊥ A (ofContinuousMap G A f) = f :=
  ContinuousMap.ext fun _ => rfl

@[simp]
theorem ofContinuousMap_toContinuousMap (f : DiscreteCoind G ⊥ A) :
    ofContinuousMap G A (toContinuousMap G ⊥ A f) = f :=
  ext fun _ => rfl

/-- **`Coind_1^G A` is the group of continuous maps `G → A`**: the locally constant maps into the
discrete group `A` are the continuous ones, and the equivariance condition for the trivial
subgroup is empty. -/
def addEquivContinuousMap : DiscreteCoind G ⊥ A ≃+ C(G, A) where
  toFun := toContinuousMap G ⊥ A
  invFun := ofContinuousMap G A
  left_inv := ofContinuousMap_toContinuousMap G A
  right_inv := toContinuousMap_ofContinuousMap G A
  map_add' _ _ := rfl

@[simp]
theorem addEquivContinuousMap_apply (f : DiscreteCoind G ⊥ A) :
    addEquivContinuousMap G A f = toContinuousMap G ⊥ A f :=
  (rfl)

@[simp]
theorem addEquivContinuousMap_symm_apply (f : C(G, A)) :
    (addEquivContinuousMap G A).symm f = ofContinuousMap G A f :=
  (rfl)

/-- Right translation on `Coind_1^G A` is precomposition with right multiplication. -/
@[simp]
theorem smul_ofContinuousMap [SeparatelyContinuousMul G] (g : G) (f : C(G, A)) :
    g • ofContinuousMap G A f = ofContinuousMap G A (f.comp (ContinuousMap.mulRight g)) :=
  ext fun _ => rfl

end DiscreteCoind

end Bot

end TauCeti
