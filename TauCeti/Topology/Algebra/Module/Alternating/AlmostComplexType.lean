/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Alternating.Derivation
public import TauCeti.LinearAlgebra.End.Aeval
public import TauCeti.Topology.Algebra.Module.Alternating.Basic
public import TauCeti.Topology.Algebra.Module.Alternating.Curry
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Finset.Sort
import TauCeti.Data.Fin.Tuple.Sort
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# The `(p,q)` type of complex-valued alternating forms

Let `J` be a continuous real-linear endomorphism of a real topological vector space `V` with
`J² = -1`, and let `F` be a complex topological vector space. A continuous real alternating map
`ω : V [⋀^Fin k]→L[ℝ] F` is a complex-valued `k`-form on `V`, and it decomposes uniquely into
components of type `(p,q)`, `p + q = k`. This file develops that decomposition directly on the
real alternating carrier, without passing to the complexification of `V`.

Every endomorphism `J` of `V` acts on forms as a derivation,
`J.alternatingDerivation ω v = ∑ i, ω (update v i (J (v i)))`. On a form of type `(p,q)` it acts by
`(p - q) * I`, and since `p + q = k` this eigenvalue determines `(p,q)`; this is the definition of
`ContinuousAlternatingMap.IsOfType`. A one-form `α` has type `(1,0)` exactly when
`α (J v) = I • α v`, and type `(0,1)` exactly when `α (J v) = -I • α v`.

When `J² = -1`, every polynomial vanishing at the numbers `(p - q) * I` with `p + q = k`
annihilates the derivation on `k`-forms. Since these numbers are distinct, the corresponding
Lagrange basis polynomials, evaluated at the derivation, are the type projections
`ContinuousLinearMap.typeProjection J p q`. They are complementary idempotents whose ranges are the
forms of each type. Types and type projections are compatible with pullback along maps
intertwining the complex structures and with complex-linear coefficient maps, and conjugate-linear
coefficient maps such as complex conjugation exchange the types `(p,q)` and `(q,p)`.

A form of type `(0,k)` is conjugate-linear in each argument: applying `J` to one argument
multiplies its value by `-I`. On the coordinate space `ι → ℂ` such a form is therefore determined by
its values on increasing families of coordinate vectors, and the forms
`d(conj z_(e 0)) ∧ ⋯ ∧ d(conj z_(e (k - 1)))` (`ContinuousAlternatingMap.conjCoordForm`) are
dual to these families.

These fibrewise statements are the linear algebra behind the type decomposition of complex-valued
differential forms on an almost complex manifold.

## Main declarations

* `ContinuousLinearMap.alternatingDerivation`: an endomorphism of `V` acting as a derivation on
  alternating maps.
* `ContinuousLinearMap.alternatingDerivation_alternatingDerivation_sub`: the commutator of two
  derivations is the derivation of the commutator.
* `ContinuousAlternatingMap.IsOfType`: a `k`-form has type `(p,q)`.
* `ContinuousAlternatingMap.IsOfType.alternatingDerivation_alternatingDerivation_of_anticomm`:
  the derivation of an endomorphism anticommuting with `J` shifts the type of a form.
* `ContinuousLinearMap.aeval_alternatingDerivation_eq_zero`: the polynomial identity satisfied by
  the derivation of an endomorphism with `J² = -1`.
* `ContinuousLinearMap.typeProjection`: for `J² = -1`, the projection onto the forms of type
  `(p,q)`.
* `ContinuousLinearMap.typePolynomial`, `ContinuousLinearMap.typeProjection_eq_aeval`: the
  polynomial, independent of `J`, whose value at the derivation is the type projection.
* `ContinuousLinearMap.sum_typeProjection`: a form is the sum of its components of each type.
* `ContinuousLinearMap.typeProjection_alternatingDerivation`: the type projections commute with
  the derivation.
* `ContinuousLinearMap.typeProjection_eq_zero_of_alternatingDerivation_eq_smul`: an eigenform of
  the derivation has no component of a type of another eigenvalue.
* `ContinuousLinearMap.isOfType_typeProjection`,
  `ContinuousAlternatingMap.IsOfType.typeProjection_self`: the projections land in, and fix, the
  forms of their type.
* `ContinuousLinearMap.typeProjection_eq_of_sum_eq`: uniqueness of the type decomposition.
* `ContinuousLinearMap.typeForms`, `ContinuousLinearMap.range_typeProjection`: the complex
  subspace of forms of type `(p,q)`, the range of the type projection for `J² = -1`.
* `ContinuousLinearMap.typeFormsCongr`: pullback along an isomorphism intertwining two
  endomorphisms identifies their forms of type `(p,q)`.
* `TauCeti.typeFormsFinrank`: the real dimension of the forms of type `(p,q)` on `ℂᵐ`, the model
  fibre of the bundle of forms of type `(p,q)` on an almost complex manifold.
* `ContinuousAlternatingMap.isOfType_one_zero_iff`,
  `ContinuousAlternatingMap.isOfType_zero_one_iff`, `ContinuousLinearMap.typeProjection_one_zero`
  and `ContinuousLinearMap.typeProjection_zero_one`: one-forms.
* `ContinuousLinearMap.typeProjection_zero_one_ofRealCLM_comp_eq_zero_iff`: the `(0,1)`-part of a
  real covector vanishes only for the zero covector.
* `ContinuousAlternatingMap.IsOfType.map_smul_complex` and
  `ContinuousAlternatingMap.IsOfType.map_smul_conj`: on a complex vector space, one-forms of type
  `(1,0)` are complex-linear and one-forms of type `(0,1)` are conjugate-linear.
* `ContinuousAlternatingMap.eq_zero_of_alternatingDerivation_eq_smul`: for `J² = -1`, the
  derivation has no eigenvalues other than the type eigenvalues.
* `ContinuousAlternatingMap.IsOfType.curryLeftTopological_sub_I_smul` and
  `ContinuousAlternatingMap.IsOfType.curryLeftTopological_add_I_smul`: inserting `2 v^(1,0)`,
  respectively `2 v^(0,1)`, in the complex-multilinear extension to the complexification of `V`
  lowers the holomorphic, respectively antiholomorphic, degree by one.
* `ContinuousAlternatingMap.IsOfType.apply_update_eq_neg_I_smul` and
  `ContinuousAlternatingMap.IsOfType.map_update_smul_conj`: forms of type `(0,k)` are
  conjugate-linear in each argument.
* `ContinuousAlternatingMap.IsOfType.apply_update_eq_I_smul`,
  `ContinuousAlternatingMap.isOfType_of_apply_update_eq_I_smul` and
  `ContinuousAlternatingMap.IsOfType.map_update_smul`: the forms of type `(k,0)` are those that are
  complex-linear in each argument.
* `ContinuousAlternatingMap.IsOfType.apply_eq_sum_prod_conj_smul` and
  `ContinuousAlternatingMap.IsOfType.eq_zero_of_forall_apply_orderEmbOfFin`: forms of type `(0,k)`
  on `ι → ℂ` are determined by their values on increasing families of coordinate vectors.
* `ContinuousAlternatingMap.conjCoordForm`: the form `d(conj z_(e 0)) ∧ ⋯ ∧ d(conj z_(e (k - 1)))`
  on `ι → ℂ`, of type `(0,k)`.
* `ContinuousLinearMap.typeProjection_two_zero_apply`,
  `ContinuousLinearMap.typeProjection_one_one_apply` and
  `ContinuousLinearMap.typeProjection_zero_two_apply`: the type components of two-forms, in terms
  of the values of the form with `J` applied to its arguments.
* `ContinuousAlternatingMap.isOfType_one_one_iff`: a two-form has type `(1,1)` exactly when it is
  invariant under `J`.

## Implementation notes

The polynomial identity is proved by induction on the degree. Inserting a vector `v` as the first
argument, the combinations `ι_v ∓ I • ι_{J v}` of interior products
(`ContinuousAlternatingMap.curryLeftTopologicalLinear`) intertwine the derivation on `(k+1)`-forms
with the derivation on `k`-forms shifted by `±I`. For a form of type `(0,k+1)`, the combination
`ι_v - I • ι_{J v}` is thus an eigenvector with eigenvalue `-(k + 2) * I`, which is not a type
eigenvalue on `k`-forms, so it vanishes: this is the conjugate-linearity in the first argument.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Section 1.2.
-/

public section

noncomputable section

open Complex Polynomial Function
open ContinuousAlternatingMap (curryLeftTopologicalLinear curryLeftTopologicalLinear_apply
  curryLeftTopologicalLinear_neg curryLeftTopological_apply_apply)
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  {F G : Type*} [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousConstSMul ℂ F]
  [AddCommGroup G] [Module ℂ G] [Module ℝ G] [IsScalarTower ℝ ℂ G]
  [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousConstSMul ℂ G]

namespace ContinuousLinearMap

section Derivation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The form obtained by applying `J` to the `i`-th argument. -/
private def compSlot (J : V →L[ℝ] V) (ω : V [⋀^ι]→L[ℝ] F) (i : ι) :
    ContinuousMultilinearMap ℝ (fun _ : ι ↦ V) F :=
  ω.toContinuousMultilinearMap.compContinuousLinearMap (update (fun _ ↦ .id ℝ V) i J)

omit [Module ℂ F] [IsScalarTower ℝ ℂ F] [IsTopologicalAddGroup F] [ContinuousConstSMul ℂ F]
  [Fintype ι] in
private lemma compSlot_apply (J : V →L[ℝ] V) (ω : V [⋀^ι]→L[ℝ] F) (i : ι) (v : ι → V) :
    compSlot J ω i v = ω (update v i (J (v i))) := by
  simp only [compSlot, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine congrArg ω (funext fun j ↦ ?_)
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [update_of_ne hj]

/-- An endomorphism `J` of `V` acts on alternating maps on `V` as a derivation: the result is the
sum, over all arguments, of the alternating map with `J` applied to that argument. -/
def alternatingDerivation (J : V →L[ℝ] V) :
    (V [⋀^ι]→L[ℝ] F) →ₗ[ℂ] V [⋀^ι]→L[ℝ] F where
  toFun ω := ⟨∑ i, compSlot J ω i, fun v _ _ hv hab ↦ by
    simpa [sum_apply, compSlot_apply] using
      ((J : V →ₗ[ℝ] V).alternatingDerivation ω.toAlternatingMap).map_eq_zero_of_eq v hv hab⟩
  map_add' ω ω' := by
    ext v
    simp [sum_apply, compSlot_apply, Finset.sum_add_distrib]
  map_smul' c ω := by
    ext v
    simp [sum_apply, compSlot_apply, Finset.smul_sum]

theorem alternatingDerivation_apply (J : V →L[ℝ] V) (ω : V [⋀^ι]→L[ℝ] F) (v : ι → V) :
    J.alternatingDerivation ω v = ∑ i, ω (update v i (J (v i))) := by
  simp [alternatingDerivation, sum_apply, compSlot_apply]

/-- The continuous derivation is the derivation `LinearMap.alternatingDerivation` of the
underlying linear endomorphism on the underlying alternating maps. -/
@[simp]
theorem toAlternatingMap_alternatingDerivation (J : V →L[ℝ] V) (ω : V [⋀^ι]→L[ℝ] F) :
    (J.alternatingDerivation ω).toAlternatingMap =
      (J : V →ₗ[ℝ] V).alternatingDerivation ω.toAlternatingMap := by
  ext v
  simp [alternatingDerivation_apply]

/-- On a one-form, the derivation is precomposition with `J`. -/
theorem alternatingDerivation_apply_vecCons_fin_one (J : V →L[ℝ] V) (α : V [⋀^Fin 1]→L[ℝ] F)
    (v : V) : J.alternatingDerivation α ![v] = α ![J v] := by
  rw [alternatingDerivation_apply, Fin.sum_univ_one]
  exact congrArg α (by ext i; fin_cases i; rfl)

/-- On a two-form, the derivation applies `J` to each argument in turn. -/
theorem alternatingDerivation_apply_vecCons_fin_two (J : V →L[ℝ] V) (β : V [⋀^Fin 2]→L[ℝ] F)
    (v w : V) : J.alternatingDerivation β ![v, w] = β ![J v, w] + β ![v, J w] := by
  rw [alternatingDerivation_apply, Fin.sum_univ_two]
  congr 2 <;> ext i <;> fin_cases i <;> rfl

/-- The derivation is natural for pullback along a map intertwining the endomorphisms. -/
theorem alternatingDerivation_compContinuousLinearMap {J : V →L[ℝ] V} {K : W →L[ℝ] W}
    {f : W →L[ℝ] V} (hf : ∀ w, J (f w) = f (K w)) (ω : V [⋀^ι]→L[ℝ] F) :
    K.alternatingDerivation (ω.compContinuousLinearMap f) =
      (J.alternatingDerivation ω).compContinuousLinearMap f := by
  ext v
  simp only [alternatingDerivation_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg ω ?_
  rw [comp_update]
  simp [hf]

/-- The derivation commutes with real-linear coefficient maps. -/
theorem alternatingDerivation_compContinuousAlternatingMap (J : V →L[ℝ] V) (L : F →L[ℝ] G)
    (ω : V [⋀^ι]→L[ℝ] F) :
    J.alternatingDerivation (L.compContinuousAlternatingMap ω) =
      L.compContinuousAlternatingMap (J.alternatingDerivation ω) := by
  ext v
  simp [alternatingDerivation_apply]

/-- The commutator of the derivations induced by two endomorphisms is induced by their commutator,
taken in the opposite order since the endomorphisms act on the arguments of a form. -/
theorem alternatingDerivation_alternatingDerivation_sub (J B : V →L[ℝ] V)
    (ω : V [⋀^ι]→L[ℝ] F) :
    J.alternatingDerivation (B.alternatingDerivation ω) -
        B.alternatingDerivation (J.alternatingDerivation ω) =
      (B ∘L J).alternatingDerivation ω - (J ∘L B).alternatingDerivation ω := by
  ext v
  simpa [alternatingDerivation_apply] using DFunLike.congr_fun
    ((J : V →ₗ[ℝ] V).alternatingDerivation_alternatingDerivation_sub B ω.toAlternatingMap) v

end Derivation

end ContinuousLinearMap

namespace ContinuousAlternatingMap

section IsOfType

variable {k : ℕ} {J : V →L[ℝ] V} {ω ω' : V [⋀^Fin k]→L[ℝ] F} {p q : ℕ}

/-- A complex-valued `k`-form `ω` has type `(p,q)` for `J` when `p + q = k` and the derivation
induced by `J` acts on `ω` as multiplication by `(p - q) * I`. For an almost complex structure
`J`, these are the forms whose complex-multilinear extension to the complexification vanishes
unless exactly `p` of its arguments are of type `(1,0)` and the other `q` of type `(0,1)`. -/
def IsOfType (ω : V [⋀^Fin k]→L[ℝ] F) (J : V →L[ℝ] V) (p q : ℕ) : Prop :=
  p + q = k ∧ J.alternatingDerivation ω = (((p : ℂ) - q) * I) • ω

theorem isOfType_iff : ω.IsOfType J p q ↔
    p + q = k ∧ J.alternatingDerivation ω = (((p : ℂ) - q) * I) • ω :=
  Iff.rfl

theorem IsOfType.add_eq (h : ω.IsOfType J p q) : p + q = k :=
  h.1

theorem IsOfType.alternatingDerivation_eq (h : ω.IsOfType J p q) :
    J.alternatingDerivation ω = (((p : ℂ) - q) * I) • ω :=
  h.2

/-- For a form `ω` of type `(p,q)` and an endomorphism `X` anticommuting with `J`, the derivation
of `J` acts on `X.alternatingDerivation ω` as `(p - q) * I` up to twice the derivation of `X ∘ J`.
Since `X ∘ J` also anticommutes with `J`, this is why `X` moves the type by `(±1,∓1)`. -/
theorem IsOfType.alternatingDerivation_alternatingDerivation_of_anticomm {X : V →L[ℝ] V}
    (hω : ω.IsOfType J p q) (hX : ∀ w, X (J w) = -J (X w)) :
    J.alternatingDerivation (X.alternatingDerivation ω) =
      (((p : ℂ) - q) * I) • X.alternatingDerivation ω +
        (2 : ℂ) • (X ∘L J).alternatingDerivation ω := by
  have h := ContinuousLinearMap.alternatingDerivation_alternatingDerivation_sub J X ω
  have hJX : (J ∘L X).alternatingDerivation ω = -(X ∘L J).alternatingDerivation ω := by
    ext v
    simp only [ContinuousLinearMap.alternatingDerivation_apply, neg_apply,
      ContinuousLinearMap.comp_apply, hX, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦
      neg_eq_iff_eq_neg.1 (ω.toAlternatingMap.map_update_neg v i (J (X (v i)))).symm
  rw [hω.alternatingDerivation_eq, map_smul, hJX] at h
  linear_combination (norm := module) h

@[simp]
theorem isOfType_zero_iff : (0 : V [⋀^Fin k]→L[ℝ] F).IsOfType J p q ↔ p + q = k := by
  simp [isOfType_iff]

theorem IsOfType.add (h : ω.IsOfType J p q) (h' : ω'.IsOfType J p q) :
    (ω + ω').IsOfType J p q :=
  ⟨h.1, by rw [map_add, h.2, h'.2, smul_add]⟩

theorem IsOfType.smul (h : ω.IsOfType J p q) (c : ℂ) : (c • ω).IsOfType J p q :=
  ⟨h.1, by rw [map_smul, h.2, smul_comm]⟩

/-- The continuous alternating maps of a fixed type form a closed set. -/
theorem isClosed_setOfPred_isOfType [ContinuousSMul ℝ V] [T2Space F] (J : V →L[ℝ] V) (p q k : ℕ) :
    IsClosed {η : V [⋀^Fin k]→L[ℝ] F | η.IsOfType J p q} := by
  by_cases h : p + q = k
  · have hset : {η : V [⋀^Fin k]→L[ℝ] F | η.IsOfType J p q} =
        ⋂ v : Fin k → V, {η | ∑ i, η (Function.update v i (J (v i))) =
          (((p : ℂ) - (q : ℂ)) * Complex.I) • η v} := by
      ext η
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, ContinuousAlternatingMap.isOfType_iff,
        h, true_and, DFunLike.ext_iff, ContinuousLinearMap.alternatingDerivation_apply,
        smul_apply]
    rw [hset]
    exact isClosed_iInter fun v ↦ isClosed_eq (by fun_prop) (by fun_prop)
  · convert isClosed_empty (X := V [⋀^Fin k]→L[ℝ] F) using 1
    ext η
    simp [ContinuousAlternatingMap.isOfType_iff, h]

/-- The continuous alternating maps of a fixed type form a convex set over the reals. -/
theorem convex_setOfPred_isOfType (J : V →L[ℝ] V) (p q k : ℕ) :
    Convex ℝ {η : V [⋀^Fin k]→L[ℝ] F | η.IsOfType J p q} := by
  intro η hη θ hθ a b _ _ _
  -- Membership in the displayed set is the type predicate for the convex combination.
  change (a • η + b • θ).IsOfType J p q
  rw [← IsScalarTower.algebraMap_smul ℂ a η, ← IsScalarTower.algebraMap_smul ℂ b θ]
  exact (hη.smul _).add (hθ.smul _)

theorem IsOfType.neg (h : ω.IsOfType J p q) : (-ω).IsOfType J p q :=
  ⟨h.1, by rw [map_neg, h.2, smul_neg]⟩

theorem IsOfType.sub (h : ω.IsOfType J p q) (h' : ω'.IsOfType J p q) :
    (ω - ω').IsOfType J p q :=
  ⟨h.1, by rw [map_sub, h.2, h'.2, smul_sub]⟩

/-- A finite sum of forms of type `(p,q)` has type `(p,q)`. -/
theorem IsOfType.sum {ι : Type*} {s : Finset ι} {ω : ι → V [⋀^Fin k]→L[ℝ] F} (hpq : p + q = k)
    (h : ∀ i ∈ s, (ω i).IsOfType J p q) : (∑ i ∈ s, ω i).IsOfType J p q :=
  ⟨hpq, by rw [_root_.map_sum, Finset.smul_sum]; exact Finset.sum_congr rfl fun i hi ↦ (h i hi).2⟩

/-- Every complex-valued function, as a `0`-form, has type `(0,0)`. -/
theorem isOfType_zero_zero (ω : V [⋀^Fin 0]→L[ℝ] F) (J : V →L[ℝ] V) : ω.IsOfType J 0 0 :=
  ⟨rfl, by ext v; simp [ContinuousLinearMap.alternatingDerivation_apply]⟩

/-- A one-form has type `(1,0)` exactly when it is complex-linear for `J`. -/
theorem isOfType_one_zero_iff (α : V [⋀^Fin 1]→L[ℝ] F) :
    α.IsOfType J 1 0 ↔ ∀ v, α ![J v] = I • α ![v] := by
  simp only [isOfType_iff, true_and, Nat.cast_one, Nat.cast_zero, sub_zero, one_mul]
  refine ⟨fun h v ↦ ?_, fun h ↦ ?_⟩
  · rw [← J.alternatingDerivation_apply_vecCons_fin_one, h, smul_apply]
  · ext w
    obtain ⟨v, rfl⟩ : ∃ v, w = ![v] := ⟨w 0, by ext i; fin_cases i; rfl⟩
    rw [J.alternatingDerivation_apply_vecCons_fin_one, h, smul_apply]

/-- A one-form has type `(0,1)` exactly when it is conjugate-linear for `J`. -/
theorem isOfType_zero_one_iff (α : V [⋀^Fin 1]→L[ℝ] F) :
    α.IsOfType J 0 1 ↔ ∀ v, α ![J v] = -I • α ![v] := by
  simp only [isOfType_iff, zero_add, true_and, Nat.cast_one, Nat.cast_zero, zero_sub, neg_mul,
    one_mul]
  refine ⟨fun h v ↦ ?_, fun h ↦ ?_⟩
  · rw [← J.alternatingDerivation_apply_vecCons_fin_one, h, smul_apply]
  · ext w
    obtain ⟨v, rfl⟩ : ∃ v, w = ![v] := ⟨w 0, by ext i; fin_cases i; rfl⟩
    rw [J.alternatingDerivation_apply_vecCons_fin_one, h, smul_apply]

/-- On a complex vector space, a one-form of type `(1,0)` for multiplication by `i` is
complex-linear. -/
theorem IsOfType.map_smul_complex {U : Type*} [AddCommGroup U] [Module ℂ U] [Module ℝ U]
    [IsScalarTower ℝ ℂ U] [TopologicalSpace U] [ContinuousConstSMul ℂ U] {α : U [⋀^Fin 1]→L[ℝ] F}
    (h : α.IsOfType (I • ContinuousLinearMap.id ℝ U) 1 0) (c : ℂ) (v : U) :
    α ![c • v] = c • α ![v] := by
  have hI : α ![I • v] = I • α ![v] := (isOfType_one_zero_iff α).1 h v
  rw [← Complex.re_smul_add_im_smul c v, ← Complex.re_smul_add_im_smul c (α ![v]), ← hI,
    ← ContinuousAlternatingMap.vecCons_smul, ← ContinuousAlternatingMap.vecCons_smul,
    ← ContinuousAlternatingMap.vecCons_add]

/-- On a complex vector space, a one-form of type `(0,1)` for multiplication by `i` is
conjugate-linear. -/
theorem IsOfType.map_smul_conj {U : Type*} [AddCommGroup U] [Module ℂ U] [Module ℝ U]
    [IsScalarTower ℝ ℂ U] [TopologicalSpace U] [ContinuousConstSMul ℂ U] {α : U [⋀^Fin 1]→L[ℝ] F}
    (h : α.IsOfType (I • ContinuousLinearMap.id ℝ U) 0 1) (c : ℂ) (v : U) :
    α ![c • v] = conj c • α ![v] := by
  have hI : α ![I • v] = -I • α ![v] := (isOfType_zero_one_iff α).1 h v
  rw [← Complex.re_smul_add_im_smul c v, ContinuousAlternatingMap.vecCons_add,
    ContinuousAlternatingMap.vecCons_smul, ContinuousAlternatingMap.vecCons_smul, hI]
  rw [← Complex.re_smul_add_im_smul (conj c) (α ![v])]
  simp only [conj_re, conj_im, neg_smul, smul_neg]

/-- On a one-dimensional complex vector space, a one-form of type `(1,0)` for multiplication by
`i` which vanishes on a nonzero vector is zero. -/
theorem IsOfType.eq_zero_of_apply_eq_zero {U : Type*} [AddCommGroup U] [Module ℂ U] [Module ℝ U]
    [IsScalarTower ℝ ℂ U] [TopologicalSpace U] [ContinuousConstSMul ℂ U] {α : U [⋀^Fin 1]→L[ℝ] F}
    (h : α.IsOfType (I • ContinuousLinearMap.id ℝ U) 1 0) (hU : Module.finrank ℂ U = 1) {w : U}
    (hw : w ≠ 0) (hα : α ![w] = 0) : α = 0 := by
  ext v
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' w hw).1 hU (v 0)
  have hv : v = ![c • w] := by ext i; fin_cases i; exact hc.symm
  rw [hv, h.map_smul_complex, hα, smul_zero]
  rfl

/-- Pullback along a map intertwining the endomorphisms preserves type. -/
theorem IsOfType.compContinuousLinearMap {K : W →L[ℝ] W} {f : W →L[ℝ] V}
    (hf : ∀ w, J (f w) = f (K w)) (h : ω.IsOfType J p q) :
    (ω.compContinuousLinearMap f).IsOfType K p q :=
  ⟨h.1, by
    ext v
    rw [ContinuousLinearMap.alternatingDerivation_compContinuousLinearMap hf, h.2]
    simp⟩

/-- A complex-linear coefficient map preserves type. -/
theorem IsOfType.compContinuousAlternatingMap {L : F →L[ℝ] G}
    (hL : ∀ (c : ℂ) x, L (c • x) = c • L x) (h : ω.IsOfType J p q) :
    (L.compContinuousAlternatingMap ω).IsOfType J p q :=
  ⟨h.1, by
    ext v
    rw [ContinuousLinearMap.alternatingDerivation_compContinuousAlternatingMap, h.2]
    simp [hL]⟩

/-- A conjugate-linear coefficient map, such as complex conjugation, exchanges the types
`(p,q)` and `(q,p)`. -/
theorem IsOfType.compContinuousAlternatingMap_of_map_smul_conj {L : F →L[ℝ] G}
    (hL : ∀ (c : ℂ) x, L (c • x) = conj c • L x) (h : ω.IsOfType J p q) :
    (L.compContinuousAlternatingMap ω).IsOfType J q p :=
  ⟨by rw [add_comm, h.1], by
    ext v
    rw [ContinuousLinearMap.alternatingDerivation_compContinuousAlternatingMap, h.2]
    simp only [ContinuousLinearMap.compContinuousAlternatingMap_coe, comp_apply, smul_apply, hL]
    congr 1
    simp only [map_mul, map_sub, map_natCast, conj_I]
    ring⟩

end IsOfType

end ContinuousAlternatingMap

namespace ContinuousLinearMap

section Polynomial

/-- The eigenvalue of the derivation on forms of type `(p,q)`. -/
private def typeEigenvalue (pq : ℕ × ℕ) : ℂ :=
  ((pq.1 : ℂ) - pq.2) * I

private lemma typeEigenvalue_mk (p q : ℕ) : typeEigenvalue (p, q) = ((p : ℂ) - q) * I :=
  (rfl)

private lemma typeEigenvalue_injOn (k : ℕ) :
    Set.InjOn typeEigenvalue (Finset.antidiagonal k : Set (ℕ × ℕ)) := by
  rintro ⟨p, q⟩ hpq ⟨p', q'⟩ hpq' h
  simp only [Finset.mem_coe, Finset.mem_antidiagonal] at hpq hpq'
  have h' : (p : ℤ) - q = p' - q' := by
    exact_mod_cast mul_right_cancel₀ I_ne_zero (h : ((p : ℂ) - q) * I = ((p' : ℂ) - q') * I)
  ext <;> simp only <;> omega

/-- A polynomial vanishing at every type eigenvalue of degree `k` is a multiple of the nodal
polynomial of these eigenvalues. -/
private lemma nodal_dvd {k : ℕ} {g : ℂ[X]}
    (hg : ∀ pq ∈ Finset.antidiagonal k, g.eval (typeEigenvalue pq) = 0) :
    Lagrange.nodal (Finset.antidiagonal k) typeEigenvalue ∣ g := by
  rw [Lagrange.nodal_eq]
  refine Finset.prod_dvd_of_coprime (fun i hi j hj hij ↦ ?_) fun i hi ↦ dvd_iff_isRoot.2 (hg i hi)
  exact isCoprime_X_sub_C_of_isUnit_sub
    (sub_ne_zero.2 ((typeEigenvalue_injOn k).ne hi hj hij)).isUnit

end Polynomial

variable {J : V →L[ℝ] V} {k : ℕ}

section TypeProjection

variable (J) in
/-- The Lagrange basis polynomial at `(p - q) * I` of the nodes `(p' - q') * I`, `p' + q' = k`,
evaluated at the derivation induced by `J` on complex-valued `k`-forms. For `J² = -1` this is the
projection onto the forms of type `(p,q)` for `J`, and it vanishes unless `p + q = k`. -/
def typeProjection (p q : ℕ) : Module.End ℂ (V [⋀^Fin k]→L[ℝ] F) :=
  aeval J.alternatingDerivation (Lagrange.basis (Finset.antidiagonal k) typeEigenvalue (p, q))

variable (k) in
/-- The polynomial defining the type projections: the Lagrange basis polynomial at `(p - q) * I`
of the nodes `(p' - q') * I`, `p' + q' = k`. It does not depend on `J`, so the type projections
of any endomorphism are this polynomial evaluated at its derivation. -/
def typePolynomial (p q : ℕ) : ℂ[X] :=
  Lagrange.basis (Finset.antidiagonal k) typeEigenvalue (p, q)

variable (J) in
/-- The type projection is the type polynomial evaluated at the derivation. -/
theorem typeProjection_eq_aeval (p q : ℕ) :
    (J.typeProjection p q : Module.End ℂ (V [⋀^Fin k]→L[ℝ] F)) =
      aeval J.alternatingDerivation (typePolynomial k p q) :=
  (rfl)

variable {ω : V [⋀^Fin k]→L[ℝ] F} {p q p' q' : ℕ}

private lemma aeval_apply_of_isOfType (h : ω.IsOfType J p q) (g : ℂ[X]) :
    aeval (J.alternatingDerivation : Module.End ℂ (V [⋀^Fin k]→L[ℝ] F)) g ω =
      g.eval (typeEigenvalue (p, q)) • ω :=
  Module.End.aeval_apply_of_mem_apply_eq_smul h.2

/-- The operators `J.typeProjection p q` with `p + q = k` sum to the identity on `k`-forms. For
`J² = -1`, this says that every complex-valued form is the sum of its components of each type. -/
theorem sum_typeProjection (J : V →L[ℝ] V) (ω : V [⋀^Fin k]→L[ℝ] F) :
    ∑ pq ∈ Finset.antidiagonal k, J.typeProjection pq.1 pq.2 ω = ω := by
  simp only [typeProjection, Prod.mk.eta]
  rw [← LinearMap.sum_apply, ← map_sum,
    Lagrange.sum_basis (typeEigenvalue_injOn k) ⟨(k, 0), by simp⟩, map_one, one_apply_eq_self]

/-- The projection onto type `(p,q)` fixes the forms of type `(p,q)`. -/
@[simp]
theorem _root_.ContinuousAlternatingMap.IsOfType.typeProjection_self (h : ω.IsOfType J p q) :
    J.typeProjection p q ω = ω := by
  rw [typeProjection, aeval_apply_of_isOfType h,
    Lagrange.eval_basis_self (typeEigenvalue_injOn k) (by simpa using h.1), one_smul]

/-- The projection onto any other type annihilates the forms of type `(p,q)`. -/
theorem _root_.ContinuousAlternatingMap.IsOfType.typeProjection_of_ne (h : ω.IsOfType J p q)
    (hne : (p', q') ≠ (p, q)) : J.typeProjection p' q' ω = 0 := by
  rw [typeProjection, aeval_apply_of_isOfType h,
    Lagrange.eval_basis_of_ne hne (by simpa using h.1), zero_smul]

/-- A form of two different types vanishes. -/
theorem _root_.ContinuousAlternatingMap.IsOfType.eq_zero_of_ne (h : ω.IsOfType J p q)
    (h' : ω.IsOfType J p' q') (hne : (p, q) ≠ (p', q')) : ω = 0 := by
  rw [← h.typeProjection_self, h'.typeProjection_of_ne hne]

/-- The components of a sum of forms of each type are its type components. -/
theorem typeProjection_eq_of_sum_eq {η : ℕ × ℕ → V [⋀^Fin k]→L[ℝ] F}
    (hη : ∀ pq ∈ Finset.antidiagonal k, (η pq).IsOfType J pq.1 pq.2)
    (hω : ∑ pq ∈ Finset.antidiagonal k, η pq = ω) (hpq : p + q = k) :
    J.typeProjection p q ω = η (p, q) := by
  rw [← hω, map_sum, Finset.sum_eq_single (p, q)]
  · exact (hη (p, q) (by simpa using hpq)).typeProjection_self
  · intro pq hpq' hne
    exact (hη pq hpq').typeProjection_of_ne (Ne.symm hne)
  · intro h
    exact absurd (by simpa using hpq) h

/-- On one-forms, `J.typeProjection 1 0` sends `α` to `(α - I • α ∘ J) / 2`. For `J² = -1`, this is
the type-`(1,0)` component of `α`. -/
theorem typeProjection_one_zero (J : V →L[ℝ] V) :
    (J.typeProjection 1 0 : Module.End ℂ (V [⋀^Fin 1]→L[ℝ] F)) =
      (2 : ℂ)⁻¹ • (1 - I • J.alternatingDerivation) := by
  have h : Finset.antidiagonal 1 = {(1, 0), (0, 1)} := by decide
  rw [typeProjection, h, Lagrange.basis_pair_left (by decide)]
  ext ω v
  simp only [Lagrange.basisDivisor, typeEigenvalue, Nat.cast_one, CharP.cast_eq_zero, sub_zero,
    one_mul, zero_sub, neg_mul, sub_neg_eq_add, map_neg, map_mul, aeval_C, map_add, aeval_X,
    mul_apply_eq_comp, LinearMap.add_apply, Module.algebraMap_end_apply,
    add_apply, FunLike.coe_smul, Pi.smul_apply,
    LinearMap.smul_apply, LinearMap.sub_apply, one_apply_eq_self,
    FunLike.coe_sub, Pi.sub_apply]
  rw [← two_mul, mul_inv, inv_I]
  match_scalars <;> ring_nf
  norm_num

/-- On one-forms, `J.typeProjection 0 1` sends `α` to `(α + I • α ∘ J) / 2`. For `J² = -1`, this is
the type-`(0,1)` component of `α`. -/
theorem typeProjection_zero_one (J : V →L[ℝ] V) :
    (J.typeProjection 0 1 : Module.End ℂ (V [⋀^Fin 1]→L[ℝ] F)) =
      (2 : ℂ)⁻¹ • (1 + I • J.alternatingDerivation) := by
  have h : Finset.antidiagonal 1 = {(1, 0), (0, 1)} := by decide
  rw [typeProjection, h, Lagrange.basis_pair_right (by decide)]
  ext ω v
  simp only [Lagrange.basisDivisor, typeEigenvalue, CharP.cast_eq_zero, Nat.cast_one, zero_sub,
    neg_mul, one_mul, sub_zero, map_mul, aeval_C, aeval_sub, aeval_X, mul_apply_eq_comp,
    LinearMap.sub_apply, Module.algebraMap_end_apply, FunLike.coe_smul,
    FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_add, LinearMap.add_apply,
    LinearMap.smul_apply, one_apply_eq_self, add_apply]
  rw [← neg_add', ← two_mul, inv_neg, mul_inv, inv_I]
  match_scalars <;> ring_nf
  norm_num

/-- The `(0,1)`-part of a real covector `ξ`, for an endomorphism `J` of the vector space, is
`v ↦ (ξ v + i ξ (J v)) / 2`. -/
theorem typeProjection_zero_one_ofRealCLM_comp_apply (J : V →L[ℝ] V) (ξ : V →L[ℝ] ℝ) (v : V) :
    J.typeProjection 0 1 (ContinuousAlternatingMap.ofSubsingleton ℝ V ℂ (0 : Fin 1)
      (Complex.ofRealCLM ∘L ξ)) ![v] = (2 : ℂ)⁻¹ * (ξ v + Complex.I * ξ (J v)) := by
  rw [typeProjection_zero_one]
  simp [alternatingDerivation_apply_vecCons_fin_one, mul_add]

/-- The `(0,1)`-part of a real covector `ξ` vanishes only for `ξ = 0`, since its real part is
`ξ / 2`. -/
@[simp]
theorem typeProjection_zero_one_ofRealCLM_comp_eq_zero_iff (J : V →L[ℝ] V) {ξ : V →L[ℝ] ℝ} :
    J.typeProjection 0 1 (ContinuousAlternatingMap.ofSubsingleton ℝ V ℂ (0 : Fin 1)
      (Complex.ofRealCLM ∘L ξ)) = 0 ↔ ξ = 0 := by
  refine ⟨fun h ↦ ext fun v ↦ ?_, fun h ↦ by
    rw [h, comp_zero, (ContinuousAlternatingMap.ofSubsingleton_eq_zero_iff _).2 rfl, map_zero]⟩
  have hv := J.typeProjection_zero_one_ofRealCLM_comp_apply ξ v
  rw [h] at hv
  simpa using (congrArg Complex.re hv).symm

/-- On two-forms, for `J² = -1`, the square of the derivation sends `β` to
`2 • (β ∘ (J × J) - β)`. -/
theorem alternatingDerivation_alternatingDerivation_apply_vecCons_fin_two
    (hJ : ∀ v, J (J v) = -v) (β : V [⋀^Fin 2]→L[ℝ] F) (v w : V) :
    J.alternatingDerivation (J.alternatingDerivation β) ![v, w] =
      (2 : ℂ) • (β ![J v, J w] - β ![v, w]) := by
  have h₁ : β ![-v, w] = -β ![v, w] := by
    have e : ![-v, w] = update ![v, w] 0 (-v) := by funext j; fin_cases j <;> rfl
    rw [e]
    conv_rhs => rw [← update_eq_self 0 ![v, w]]
    exact β.toAlternatingMap.map_update_neg _ _ _
  have h₂ : β ![v, -w] = -β ![v, w] := by
    have e : ![v, -w] = update ![v, w] 1 (-w) := by funext j; fin_cases j <;> rfl
    rw [e]
    conv_rhs => rw [← update_eq_self 1 ![v, w]]
    exact β.toAlternatingMap.map_update_neg _ _ _
  simp only [alternatingDerivation_apply_vecCons_fin_two, hJ, h₁, h₂]
  module

/-- On two-forms, for `J² = -1`, the type-`(2,0)` component of `β` is
`(β - β ∘ (J × J) - I • (β (J ·, ·) + β (·, J ·))) / 4`. -/
theorem typeProjection_two_zero_apply (hJ : ∀ v, J (J v) = -v) (β : V [⋀^Fin 2]→L[ℝ] F)
    (v w : V) :
    J.typeProjection 2 0 β ![v, w] =
      (4 : ℂ)⁻¹ • (β ![v, w] - β ![J v, J w] - I • (β ![J v, w] + β ![v, J w])) := by
  have h : (Finset.antidiagonal 2).erase (2, 0) = {(1, 1), (0, 2)} := by decide
  rw [typeProjection, Lagrange.basis, h, Finset.prod_pair (by decide)]
  simp only [Lagrange.basisDivisor, typeEigenvalue, Nat.cast_ofNat, CharP.cast_eq_zero, sub_zero,
    Nat.cast_one, sub_self, zero_mul, mul_inv_rev, inv_I, neg_mul, map_neg, map_mul, map_zero,
    zero_sub, sub_neg_eq_add, aeval_C, aeval_X, map_add, LinearMap.neg_apply,
    mul_apply_eq_comp, LinearMap.add_apply, Module.algebraMap_end_apply, map_smul, smul_add,
    neg_add_rev, add_apply, FunLike.coe_neg,
    FunLike.coe_smul, Pi.neg_apply, Pi.smul_apply,
    alternatingDerivation_apply_vecCons_fin_two,
    alternatingDerivation_alternatingDerivation_apply_vecCons_fin_two hJ]
  match_scalars <;> field_simp <;> ring_nf

/-- On two-forms, for `J² = -1`, the type-`(1,1)` component of `β` is
`(β + β ∘ (J × J)) / 2`. -/
theorem typeProjection_one_one_apply (hJ : ∀ v, J (J v) = -v) (β : V [⋀^Fin 2]→L[ℝ] F)
    (v w : V) :
    J.typeProjection 1 1 β ![v, w] = (2 : ℂ)⁻¹ • (β ![v, w] + β ![J v, J w]) := by
  have h : (Finset.antidiagonal 2).erase (1, 1) = {(2, 0), (0, 2)} := by decide
  rw [typeProjection, Lagrange.basis, h, Finset.prod_pair (by decide)]
  simp only [Lagrange.basisDivisor, typeEigenvalue, Nat.cast_one, sub_self, zero_mul,
    Nat.cast_ofNat, CharP.cast_eq_zero, sub_zero, zero_sub, inv_neg, mul_inv_rev, inv_I, neg_mul,
    neg_neg, map_mul, sub_neg_eq_add, zero_add, map_neg, mul_neg, aeval_C, aeval_sub,
    aeval_X, map_add, LinearMap.neg_apply, mul_apply_eq_comp, LinearMap.add_apply,
    Module.algebraMap_end_apply, map_smul, smul_add, LinearMap.sub_apply,
    FunLike.coe_neg, FunLike.coe_smul,
    FunLike.coe_sub, FunLike.coe_add, Pi.neg_apply, Pi.smul_apply,
    Pi.sub_apply, Pi.add_apply,
    alternatingDerivation_alternatingDerivation_apply_vecCons_fin_two hJ,
    alternatingDerivation_apply_vecCons_fin_two]
  match_scalars <;> field_simp <;> ring_nf <;> norm_num [I_pow_four]

/-- On two-forms, for `J² = -1`, the type-`(0,2)` component of `β` is
`(β - β ∘ (J × J) + I • (β (J ·, ·) + β (·, J ·))) / 4`. -/
theorem typeProjection_zero_two_apply (hJ : ∀ v, J (J v) = -v) (β : V [⋀^Fin 2]→L[ℝ] F)
    (v w : V) :
    J.typeProjection 0 2 β ![v, w] =
      (4 : ℂ)⁻¹ • (β ![v, w] - β ![J v, J w] + I • (β ![J v, w] + β ![v, J w])) := by
  have h : (Finset.antidiagonal 2).erase (0, 2) = {(2, 0), (1, 1)} := by decide
  rw [typeProjection, Lagrange.basis, h, Finset.prod_pair (by decide)]
  simp only [Lagrange.basisDivisor, typeEigenvalue, CharP.cast_eq_zero, Nat.cast_ofNat, zero_sub,
    neg_mul, sub_zero, map_mul, Nat.cast_one, sub_self, zero_mul, inv_neg, mul_inv_rev, inv_I,
    neg_neg, map_zero, aeval_C, aeval_sub, aeval_X, mul_apply_eq_comp,
    Module.algebraMap_end_apply, map_smul, LinearMap.sub_apply, FunLike.coe_smul,
    FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
    alternatingDerivation_alternatingDerivation_apply_vecCons_fin_two hJ,
    alternatingDerivation_apply_vecCons_fin_two, smul_add]
  match_scalars <;> field_simp <;> ring_nf

/-- A `σ`-semilinear coefficient map intertwines the polynomial defining a type projection with
its image under `σ`. -/
private lemma aeval_map_basis_compContinuousAlternatingMap {σ : ℂ →+* ℂ} {L : F →L[ℝ] G}
    (hL : ∀ (c : ℂ) x, L (c • x) = σ c • L x) (p q : ℕ) (ω : V [⋀^Fin k]→L[ℝ] F) :
    aeval J.alternatingDerivation
        ((Lagrange.basis (Finset.antidiagonal k) typeEigenvalue (p, q)).map σ)
        (L.compContinuousAlternatingMap ω) =
      L.compContinuousAlternatingMap (J.typeProjection p q ω) := by
  have h := LinearMap.congr_fun (Module.End.aeval_map_comp_of_comp_eq
    (f := L.compContinuousAlternatingMapSemilinear (M := V) (ι := Fin k) hL)
    (LinearMap.ext fun ω ↦ by
      simpa using alternatingDerivation_compContinuousAlternatingMap J L ω)
    (Lagrange.basis (Finset.antidiagonal k) typeEigenvalue (p, q))) ω
  simp only [LinearMap.comp_apply, compContinuousAlternatingMapSemilinear_apply] at h
  exact h

/-- Complex conjugation exchanges the type eigenvalues of `(p,q)` and `(q,p)`. -/
private lemma conj_typeEigenvalue (pq : ℕ × ℕ) :
    conj (typeEigenvalue pq) = typeEigenvalue pq.swap := by
  simp only [typeEigenvalue, map_mul, map_sub, map_natCast, conj_I, Prod.fst_swap, Prod.snd_swap]
  ring

/-- Complex conjugation exchanges the polynomials defining the type projections onto `(p,q)` and
`(q,p)`. -/
private lemma map_conj_basis (p q : ℕ) :
    (Lagrange.basis (Finset.antidiagonal k) typeEigenvalue (p, q)).map (starRingEnd ℂ) =
      Lagrange.basis (Finset.antidiagonal k) typeEigenvalue (q, p) := by
  simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.map_prod, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X, map_inv₀, map_sub,
    conj_typeEigenvalue, Prod.swap_prod_mk]
  refine Finset.prod_nbij' Prod.swap Prod.swap ?_ ?_ (by simp) (by simp) (by simp) <;>
  · rintro ⟨a, b⟩ h
    simp only [Finset.mem_erase, Finset.mem_antidiagonal, ne_eq, Prod.mk.injEq,
      Prod.swap_prod_mk] at h ⊢
    omega

/-- Pullback along a map intertwining the endomorphisms commutes with the type projections. -/
theorem typeProjection_compContinuousLinearMap {K : W →L[ℝ] W} {f : W →L[ℝ] V}
    (hf : ∀ w, J (f w) = f (K w)) (ω : V [⋀^Fin k]→L[ℝ] F) :
    K.typeProjection p q (ω.compContinuousLinearMap f) =
      (J.typeProjection p q ω).compContinuousLinearMap f := by
  have h := LinearMap.congr_fun (Module.End.aeval_comp_of_comp_eq
    (f := ContinuousAlternatingMap.compContinuousLinearMapLinear ℂ (N := F) (ι := Fin k) f)
    (LinearMap.ext fun ω ↦ by simpa using alternatingDerivation_compContinuousLinearMap hf ω)
    (Lagrange.basis (Finset.antidiagonal k) typeEigenvalue (p, q))) ω
  simp only [LinearMap.comp_apply, ContinuousAlternatingMap.compContinuousLinearMapLinear_apply]
    at h
  exact h

/-- A complex-linear coefficient map commutes with the type projections. -/
theorem typeProjection_compContinuousAlternatingMap {L : F →L[ℝ] G}
    (hL : ∀ (c : ℂ) x, L (c • x) = c • L x) (ω : V [⋀^Fin k]→L[ℝ] F) :
    J.typeProjection p q (L.compContinuousAlternatingMap ω) =
      L.compContinuousAlternatingMap (J.typeProjection p q ω) := by
  have h := aeval_map_basis_compContinuousAlternatingMap (σ := RingHom.id ℂ) (J := J) hL p q ω
  rwa [Polynomial.map_id] at h

/-- A conjugate-linear coefficient map, such as complex conjugation, sends the type-`(p,q)`
projection to the type-`(q,p)` projection. -/
theorem typeProjection_compContinuousAlternatingMap_of_map_smul_conj {L : F →L[ℝ] G}
    (hL : ∀ (c : ℂ) x, L (c • x) = conj c • L x) (ω : V [⋀^Fin k]→L[ℝ] F) :
    J.typeProjection q p (L.compContinuousAlternatingMap ω) =
      L.compContinuousAlternatingMap (J.typeProjection p q ω) := by
  rw [← aeval_map_basis_compContinuousAlternatingMap hL, map_conj_basis]
  rfl

end TypeProjection

section Decomposition

section Interior

variable [ContinuousConstSMul ℝ F] {n : ℕ}

/-- Inserting `v` into the derivation of a form. -/
private lemma interior_alternatingDerivation (J : V →L[ℝ] V) (v : V)
    (ω : V [⋀^Fin (n + 1)]→L[ℝ] F) :
    curryLeftTopologicalLinear ℂ v (J.alternatingDerivation ω) =
      J.alternatingDerivation (curryLeftTopologicalLinear ℂ v ω) +
        curryLeftTopologicalLinear ℂ (J v) ω := by
  ext w
  simp only [curryLeftTopologicalLinear_apply, curryLeftTopological_apply_apply,
    alternatingDerivation_apply, add_apply, Fin.sum_univ_succ,
    Matrix.vecCons, Fin.update_cons_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.cons_update]
  exact add_comm _ _

/-- The combination `ι_v - I • ι_{J v}` intertwines the derivation with the derivation
shifted by `I`. -/
private lemma interior_sub_comp_alternatingDerivation {J : V →L[ℝ] V} (hJ : ∀ v, J (J v) = -v)
    (v : V) :
    (curryLeftTopologicalLinear ℂ v - I • curryLeftTopologicalLinear ℂ (J v)) ∘ₗ
        (J.alternatingDerivation : Module.End ℂ (V [⋀^Fin (n + 1)]→L[ℝ] F)) =
      (J.alternatingDerivation + algebraMap ℂ _ I) ∘ₗ
        (curryLeftTopologicalLinear ℂ v - I • curryLeftTopologicalLinear ℂ (J v)) := by
  ext ω : 1
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    interior_alternatingDerivation, hJ, curryLeftTopologicalLinear_neg, LinearMap.neg_apply,
    LinearMap.add_apply, Module.algebraMap_end_apply, map_sub, map_smul]
  match_scalars <;> ring_nf
  simp

/-- The combination `ι_v + I • ι_{J v}` intertwines the derivation with the derivation
shifted by `-I`. -/
private lemma interior_add_comp_alternatingDerivation {J : V →L[ℝ] V} (hJ : ∀ v, J (J v) = -v)
    (v : V) :
    (curryLeftTopologicalLinear ℂ v + I • curryLeftTopologicalLinear ℂ (J v)) ∘ₗ
        (J.alternatingDerivation : Module.End ℂ (V [⋀^Fin (n + 1)]→L[ℝ] F)) =
      (J.alternatingDerivation - algebraMap ℂ _ I) ∘ₗ
        (curryLeftTopologicalLinear ℂ v + I • curryLeftTopologicalLinear ℂ (J v)) := by
  ext ω : 1
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    interior_alternatingDerivation, hJ, curryLeftTopologicalLinear_neg, LinearMap.neg_apply,
    LinearMap.sub_apply, Module.algebraMap_end_apply, map_add, map_smul]
  match_scalars <;> ring_nf
  simp

/-- The minus combination shifts a derivation eigenvalue by `-I`. -/
private lemma alternatingDerivation_interior_sub_of_eq_smul {J : V →L[ℝ] V}
    (hJ : ∀ v, J (J v) = -v) {ω : V [⋀^Fin (n + 1)]→L[ℝ] F} {c : ℂ}
    (hω : J.alternatingDerivation ω = c • ω) (v : V) :
    J.alternatingDerivation (ω.curryLeftTopological v - I • ω.curryLeftTopological (J v)) =
      (c - I) • (ω.curryLeftTopological v - I • ω.curryLeftTopological (J v)) := by
  have key := LinearMap.congr_fun
    (interior_sub_comp_alternatingDerivation (F := F) (n := n) hJ v) ω
  simp only [LinearMap.comp_apply, hω, map_smul, LinearMap.add_apply,
    Module.algebraMap_end_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    curryLeftTopologicalLinear_apply] at key
  rw [eq_sub_of_add_eq key.symm, ← sub_smul]

/-- The plus combination shifts a derivation eigenvalue by `+I`. -/
private lemma alternatingDerivation_interior_add_of_eq_smul {J : V →L[ℝ] V}
    (hJ : ∀ v, J (J v) = -v) {ω : V [⋀^Fin (n + 1)]→L[ℝ] F} {c : ℂ}
    (hω : J.alternatingDerivation ω = c • ω) (v : V) :
    J.alternatingDerivation (ω.curryLeftTopological v + I • ω.curryLeftTopological (J v)) =
      (c + I) • (ω.curryLeftTopological v + I • ω.curryLeftTopological (J v)) := by
  have key := LinearMap.congr_fun
    (interior_add_comp_alternatingDerivation (F := F) (n := n) hJ v) ω
  simp only [LinearMap.comp_apply, hω, map_smul, LinearMap.sub_apply,
    Module.algebraMap_end_apply, LinearMap.add_apply, LinearMap.smul_apply,
    curryLeftTopologicalLinear_apply] at key
  rw [eq_add_of_sub_eq key.symm, ← add_smul]

end Interior

section Nodal

variable [ContinuousConstSMul ℝ F]

/-- The derivation of an almost complex structure on `k`-forms is annihilated by the nodal
polynomial of the type eigenvalues. -/
private lemma aeval_alternatingDerivation_nodal (hJ : ∀ v, J (J v) = -v) (k : ℕ) :
    aeval (J.alternatingDerivation : Module.End ℂ (V [⋀^Fin k]→L[ℝ] F))
      (Lagrange.nodal (Finset.antidiagonal k) typeEigenvalue) = 0 := by
  induction k with
  | zero =>
    ext ω v
    simp [Lagrange.nodal_eq, typeEigenvalue, alternatingDerivation_apply]
  | succ n ih =>
    -- A polynomial of degree-`n` type vanishes on degree-`n` forms.
    have hvan : ∀ g : ℂ[X], (∀ pq ∈ Finset.antidiagonal n, g.eval (typeEigenvalue pq) = 0) →
        aeval (J.alternatingDerivation : Module.End ℂ (V [⋀^Fin n]→L[ℝ] F)) g = 0 := by
      intro g hg
      obtain ⟨h, rfl⟩ := nodal_dvd hg
      rw [map_mul, ih, zero_mul]
    set P := Lagrange.nodal (Finset.antidiagonal (n + 1)) typeEigenvalue
    have hP : ∀ pq ∈ Finset.antidiagonal (n + 1), P.eval (typeEigenvalue pq) = 0 :=
      fun pq hpq ↦ Lagrange.eval_nodal_at_node hpq
    -- Shifting the nodes by `±I` sends the degree-`n` eigenvalues to degree-`n + 1` ones, so `P`
    -- annihilates the shifted derivations on degree-`n` forms.
    have hshift (c : ℂ) (hc : ∀ pq ∈ Finset.antidiagonal n,
        P.eval (typeEigenvalue pq + c) = 0) : aeval (J.alternatingDerivation + algebraMap ℂ _ c :
          Module.End ℂ (V [⋀^Fin n]→L[ℝ] F)) P = 0 := by
      have h := hvan (P.comp (X + C c)) fun pq hpq ↦ by simpa using hc pq hpq
      simpa [aeval_comp] using h
    have hplus := hshift I fun ⟨p, q⟩ hpq ↦ by
      convert hP (p + 1, q) (by simpa [Finset.mem_antidiagonal, add_right_comm] using hpq) using 2
      simp [typeEigenvalue]
      ring
    have hminus : aeval (J.alternatingDerivation - algebraMap ℂ _ I :
        Module.End ℂ (V [⋀^Fin n]→L[ℝ] F)) P = 0 := by
      simpa [sub_eq_add_neg] using hshift (-I) fun ⟨p, q⟩ hpq ↦ by
        convert hP (p, q + 1) (by simpa [Finset.mem_antidiagonal, ← add_assoc] using hpq) using 2
        simp [typeEigenvalue]
        ring
    ext ω w
    set Ω := aeval (J.alternatingDerivation : Module.End ℂ (V [⋀^Fin (n + 1)]→L[ℝ] F)) P ω
    have hint : ∀ v, curryLeftTopologicalLinear ℂ v Ω = 0 := by
      intro v
      have h₁ := congrArg (fun T ↦ T ω) (Module.End.aeval_comp_of_comp_eq
        (interior_sub_comp_alternatingDerivation (F := F) hJ v).symm P)
      have h₂ := congrArg (fun T ↦ T ω) (Module.End.aeval_comp_of_comp_eq
        (interior_add_comp_alternatingDerivation (F := F) hJ v).symm P)
      simp only [LinearMap.comp_apply] at h₁ h₂
      rw [hplus] at h₁
      rw [hminus] at h₂
      simp only [LinearMap.zero_apply, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply] at h₁ h₂
      have h₃ : (2 : ℂ) • curryLeftTopologicalLinear ℂ v Ω = 0 := by
        linear_combination (norm := module) -h₁ - h₂
      exact (smul_eq_zero.1 h₃).resolve_left two_ne_zero
    rw [LinearMap.zero_apply, ← Fin.cons_self_tail w]
    simpa [Matrix.vecCons] using congrArg (fun T ↦ T (Fin.tail w)) (hint (w 0))

end Nodal

/-- For `J² = -1`, a polynomial vanishing at every eigenvalue `(p - q) * I` with `p + q = k`
annihilates the derivation induced by `J` on complex-valued `k`-forms. -/
theorem aeval_alternatingDerivation_eq_zero (hJ : ∀ v, J (J v) = -v) {g : ℂ[X]}
    (hg : ∀ p q, p + q = k → g.eval (((p : ℂ) - q) * I) = 0) :
    aeval (J.alternatingDerivation : Module.End ℂ (V [⋀^Fin k]→L[ℝ] F)) g = 0 := by
  have := IsScalarTower.continuousConstSMul ℝ ℂ F
  obtain ⟨h, rfl⟩ := nodal_dvd fun pq hpq ↦ hg pq.1 pq.2 (Finset.mem_antidiagonal.1 hpq)
  rw [map_mul, aeval_alternatingDerivation_nodal hJ, zero_mul]

variable {ω : V [⋀^Fin k]→L[ℝ] F} {p q p' q' : ℕ}

/-- The derivation acts on the type-`(p,q)` component by `(p - q) * I`. -/
theorem alternatingDerivation_typeProjection (hJ : ∀ v, J (J v) = -v)
    (ω : V [⋀^Fin k]→L[ℝ] F) :
    J.alternatingDerivation (J.typeProjection p q ω) =
      (((p : ℂ) - q) * I) • J.typeProjection p q ω := by
  have h := congrArg (fun T : Module.End ℂ (V [⋀^Fin k]→L[ℝ] F) ↦ T ω)
    (aeval_alternatingDerivation_eq_zero (F := F) hJ
      (g := (X - C (((p : ℂ) - q) * I)) *
        Lagrange.basis (Finset.antidiagonal k) typeEigenvalue (p, q)) fun p' q' hpq' ↦ by
      rcases eq_or_ne (p', q') (p, q) with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        simp
      · rw [eval_mul, ← typeEigenvalue_mk,
          Lagrange.eval_basis_of_ne (Ne.symm h) (by simpa using hpq'), mul_zero])
  rw [map_mul, mul_apply_eq_comp, map_sub, aeval_X, aeval_C, LinearMap.sub_apply,
    Module.algebraMap_end_apply, LinearMap.zero_apply, sub_eq_zero] at h
  exact h

/-- The derivation of `J` and the type projections commute, so the type-`(p,q)` projection turns
the derivation into multiplication by `(p - q) * I`. -/
theorem typeProjection_alternatingDerivation (hJ : ∀ v, J (J v) = -v) (ω : V [⋀^Fin k]→L[ℝ] F) :
    J.typeProjection p q (J.alternatingDerivation ω) =
      (((p : ℂ) - q) * I) • J.typeProjection p q ω := by
  rw [← alternatingDerivation_typeProjection hJ, typeProjection_eq_aeval]
  have h := ((commute_X (typePolynomial k p q)).map
    (aeval (J.alternatingDerivation : Module.End ℂ (V [⋀^Fin k]→L[ℝ] F)))).eq
  rw [aeval_X] at h
  exact (LinearMap.congr_fun h ω).symm

/-- The type-`(p,q)` component of an eigenform of the derivation of `J` vanishes unless its
eigenvalue is `(p - q) * I`, the eigenvalue on the forms of type `(p,q)`. -/
theorem typeProjection_eq_zero_of_alternatingDerivation_eq_smul (hJ : ∀ v, J (J v) = -v)
    {c : ℂ} (h : J.alternatingDerivation ω = c • ω) (hc : c ≠ ((p : ℂ) - q) * I) :
    J.typeProjection p q ω = 0 := by
  have h₁ := J.typeProjection_alternatingDerivation (p := p) (q := q) hJ ω
  rw [h, map_smul] at h₁
  have h₂ : (c - ((p : ℂ) - q) * I) • J.typeProjection p q ω = 0 := by
    rw [sub_smul, h₁, sub_self]
  exact (smul_eq_zero.1 h₂).resolve_left (sub_ne_zero.2 hc)

/-- The type-`(p,q)` component of a form has type `(p,q)`. -/
theorem isOfType_typeProjection (hJ : ∀ v, J (J v) = -v) (hpq : p + q = k)
    (ω : V [⋀^Fin k]→L[ℝ] F) : (J.typeProjection p q ω).IsOfType J p q :=
  ⟨hpq, alternatingDerivation_typeProjection hJ ω⟩

/-- The type-`(p,q)` projection of `k`-forms vanishes unless `p + q = k`. -/
@[simp]
theorem typeProjection_eq_zero (hJ : ∀ v, J (J v) = -v) (hpq : p + q ≠ k) :
    (J.typeProjection p q : Module.End ℂ (V [⋀^Fin k]→L[ℝ] F)) = 0 :=
  aeval_alternatingDerivation_eq_zero hJ fun p' q' hpq' ↦
    Lagrange.eval_basis_of_ne (s := Finset.antidiagonal k) (v := typeEigenvalue) (i := (p, q))
      (j := (p', q')) (fun h ↦ hpq (by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact hpq'))
      (Finset.mem_antidiagonal.2 hpq')

/-- A form has type `(p,q)` exactly when `p + q = k` and its type-`(p,q)` component is the whole
form. -/
theorem isOfType_iff_typeProjection_eq (hJ : ∀ v, J (J v) = -v) :
    ω.IsOfType J p q ↔ p + q = k ∧ J.typeProjection p q ω = ω :=
  ⟨fun h ↦ ⟨h.1, h.typeProjection_self⟩, fun ⟨hpq, h⟩ ↦ h ▸ isOfType_typeProjection hJ hpq ω⟩

/-- For `J² = -1`, a two-form has type `(1,1)` exactly when it is invariant under `J`. -/
theorem _root_.ContinuousAlternatingMap.isOfType_one_one_iff (hJ : ∀ v, J (J v) = -v)
    {β : V [⋀^Fin 2]→L[ℝ] F} : β.IsOfType J 1 1 ↔ ∀ v w, β ![J v, J w] = β ![v, w] := by
  rw [isOfType_iff_typeProjection_eq hJ]
  refine ⟨fun ⟨_, h⟩ v w ↦ ?_, fun h ↦ ⟨rfl, ?_⟩⟩
  · have hvw := typeProjection_one_one_apply hJ β v w
    rw [h, eq_inv_smul_iff₀ two_ne_zero, two_smul] at hvw
    exact (add_left_cancel hvw).symm
  · ext a
    obtain ⟨v, w, rfl⟩ : ∃ v w, a = ![v, w] := ⟨a 0, a 1, by ext i; fin_cases i <;> rfl⟩
    rw [typeProjection_one_one_apply hJ, h, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero]

/-- The type projections are complementary idempotents. -/
@[simp]
theorem typeProjection_typeProjection (hJ : ∀ v, J (J v) = -v) (ω : V [⋀^Fin k]→L[ℝ] F) :
    J.typeProjection p' q' (J.typeProjection p q ω) =
      if (p', q') = (p, q) then J.typeProjection p q ω else 0 := by
  by_cases hpq : p + q = k
  · split_ifs with h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact (isOfType_typeProjection hJ hpq ω).typeProjection_self
    · exact (isOfType_typeProjection hJ hpq ω).typeProjection_of_ne h
  · simp [typeProjection_eq_zero hJ hpq]

end Decomposition

section TypeForms

variable (J : V →L[ℝ] V) (p q : ℕ)

/-- The complex subspace of the complex-valued `(p + q)`-forms of type `(p,q)` for `J`: the
eigenspace of the derivation induced by `J` for the eigenvalue `(p - q) * I`. -/
def typeForms : Submodule ℂ (V [⋀^Fin (p + q)]→L[ℝ] F) :=
  Module.End.eigenspace J.alternatingDerivation (((p : ℂ) - q) * Complex.I)

variable {J p q} in
@[simp]
theorem mem_typeForms {ω : V [⋀^Fin (p + q)]→L[ℝ] F} :
    ω ∈ J.typeForms p q ↔ ω.IsOfType J p q := by
  simp [typeForms, ContinuousAlternatingMap.isOfType_iff]

/-- For a complex structure `J`, the forms of type `(p,q)` are the range of the type
projection. -/
theorem range_typeProjection (hJ : ∀ v, J (J v) = -v) :
    LinearMap.range (J.typeProjection (F := F) (k := p + q) p q) = J.typeForms p q := by
  ext ω
  rw [LinearMap.mem_range, mem_typeForms]
  exact ⟨fun ⟨η, hη⟩ ↦ hη ▸ isOfType_typeProjection hJ rfl η,
    fun h ↦ ⟨ω, h.typeProjection_self⟩⟩

variable {J} in
/-- Pullback along an isomorphism `f` with `J ∘ f = f ∘ K` identifies the forms of type `(p,q)`
for `J` with those for `K`. -/
def typeFormsCongr {K : W →L[ℝ] W} (f : W ≃L[ℝ] V) (hf : ∀ w, J (f w) = f (K w)) :
    J.typeForms (F := F) p q ≃ₗ[ℂ] K.typeForms (F := F) p q := by
  have hf' (v : V) : K (f.symm v) = f.symm (J v) := by
    apply f.injective
    rw [← hf, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  exact LinearEquiv.ofLinearMap
    ((ContinuousAlternatingMap.compContinuousLinearMapLinear ℂ (f : W →L[ℝ] V)).restrict
      fun ω hω ↦ by
        rw [mem_typeForms, ContinuousAlternatingMap.compContinuousLinearMapLinear_apply]
        exact (mem_typeForms.1 hω).compContinuousLinearMap hf)
    ((ContinuousAlternatingMap.compContinuousLinearMapLinear ℂ (f.symm : V →L[ℝ] W)).restrict
      fun ω hω ↦ by
        rw [mem_typeForms, ContinuousAlternatingMap.compContinuousLinearMapLinear_apply]
        exact (mem_typeForms.1 hω).compContinuousLinearMap hf')
    (LinearMap.ext fun ω ↦ Subtype.ext <| ContinuousAlternatingMap.ext fun v ↦ by simp)
    (LinearMap.ext fun ω ↦ Subtype.ext <| ContinuousAlternatingMap.ext fun v ↦ by simp)

variable {J} in
@[simp]
theorem coe_typeFormsCongr_apply {K : W →L[ℝ] W} (f : W ≃L[ℝ] V) (hf : ∀ w, J (f w) = f (K w))
    (ω : J.typeForms (F := F) p q) :
    (typeFormsCongr p q f hf ω : W [⋀^Fin (p + q)]→L[ℝ] F) =
      (ω : V [⋀^Fin (p + q)]→L[ℝ] F).compContinuousLinearMap f := by
  simp [typeFormsCongr]

variable {J} in
@[simp]
theorem coe_typeFormsCongr_symm_apply {K : W →L[ℝ] W} (f : W ≃L[ℝ] V)
    (hf : ∀ w, J (f w) = f (K w)) (ω : K.typeForms (F := F) p q) :
    ((typeFormsCongr p q f hf).symm ω : V [⋀^Fin (p + q)]→L[ℝ] F) =
      (ω : W [⋀^Fin (p + q)]→L[ℝ] F).compContinuousLinearMap (f.symm : V →L[ℝ] W) := by
  simp [typeFormsCongr]

end TypeForms

end ContinuousLinearMap

namespace TauCeti

/-- The real dimension of the complex-valued forms of type `(p,q)` on `ℂᵐ`, with values in `F`,
for the standard complex structure of `ℂᵐ`. -/
def typeFormsFinrank (m : ℕ) (F : Type*) [AddCommGroup F] [Module ℂ F] [Module ℝ F]
    [IsScalarTower ℝ ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousConstSMul ℂ F] (p q : ℕ) : ℕ :=
  Module.finrank ℝ ((I • ContinuousLinearMap.id ℝ (Fin m → ℂ)).typeForms (F := F) p q)

theorem typeFormsFinrank_def (m : ℕ) (p q : ℕ) :
    typeFormsFinrank m F p q =
      Module.finrank ℝ ((I • ContinuousLinearMap.id ℝ (Fin m → ℂ)).typeForms (F := F) p q) :=
  (rfl)

end TauCeti

namespace ContinuousAlternatingMap

section TypeZero

variable {J : V →L[ℝ] V} {k : ℕ}

/-- For `J² = -1`, a `k`-form on which the derivation of `J` acts by a scalar other than the type
eigenvalues `(p - q) * I`, `p + q = k`, vanishes. -/
theorem eq_zero_of_alternatingDerivation_eq_smul (hJ : ∀ v, J (J v) = -v)
    {ω : V [⋀^Fin k]→L[ℝ] F} {c : ℂ} (hc : ∀ p q, p + q = k → c ≠ ((p : ℂ) - q) * I)
    (h : J.alternatingDerivation ω = c • ω) : ω = 0 := by
  rw [← J.sum_typeProjection ω]
  exact Finset.sum_eq_zero fun pq hpq ↦ J.typeProjection_eq_zero_of_alternatingDerivation_eq_smul
    hJ h (hc _ _ (Finset.mem_antidiagonal.1 hpq))

omit [IsScalarTower ℝ ℂ F] [IsTopologicalAddGroup F] [ContinuousConstSMul ℂ F] in
/-- A scalar rule for applying `J` to the first argument of a form holds for every argument: a
transposition moves argument `i` to the first place and changes the sign on both sides. -/
private theorem apply_update_eq_smul_of_apply_update_zero_eq_smul {ω : V [⋀^Fin (k + 1)]→L[ℝ] F}
    {c : ℂ} (h : ∀ v : Fin (k + 1) → V, ω (Function.update v 0 (J (v 0))) = c • ω v)
    (v : Fin (k + 1) → V) (i : Fin (k + 1)) :
    ω (Function.update v i (J (v i))) = c • ω v := by
  have hswap (w : Fin (k + 1) → V) (hi : i ≠ 0) : ω (w ∘ Equiv.swap 0 i) = -ω w :=
    ω.toAlternatingMap.map_swap w hi.symm
  rcases eq_or_ne i 0 with rfl | hi
  · exact h v
  · have := h (v ∘ Equiv.swap 0 i)
    rw [hswap v hi, Function.comp_apply, Equiv.swap_apply_left, smul_neg] at this
    rw [← neg_inj, ← this, ← hswap _ hi, Function.update_comp_equiv]
    simp

/-- For `J² = -1`, a form of type `(0,k)` is conjugate-linear in each argument for `J`:
applying `J` to one argument multiplies the value by `-I`. -/
theorem IsOfType.apply_update_eq_neg_I_smul (hJ : ∀ v, J (J v) = -v)
    {ω : V [⋀^Fin k]→L[ℝ] F} (h : ω.IsOfType J 0 k) (v : Fin k → V) (i : Fin k) :
    ω (Function.update v i (J (v i))) = -I • ω v := by
  have := IsScalarTower.continuousConstSMul ℝ ℂ F
  obtain _ | n := k
  · exact i.elim0
  -- First the first argument: the interior product `ι_u ω - I • ι_{J u} ω` is an eigenvector
  -- of the derivation with eigenvalue `-(n + 2) * I`, which is not a type eigenvalue on
  -- `n`-forms, so it vanishes.
  have hfirst (u : Fin (n + 1) → V) : ω (Function.update u 0 (J (u 0))) = -I • ω u := by
    set γ := curryLeftTopological ω (u 0) - I • curryLeftTopological ω (J (u 0))
    have hγ : J.alternatingDerivation γ = (-((n : ℂ) + 2) * I) • γ := by
      convert ContinuousLinearMap.alternatingDerivation_interior_sub_of_eq_smul hJ
        h.alternatingDerivation_eq (u 0) using 1
      push_cast
      module
    have hγ0 : γ = 0 := eq_zero_of_alternatingDerivation_eq_smul hJ (fun p q hpq heq ↦ by
      have h₃ : ((p + n + 2 : ℕ) : ℂ) = (q : ℂ) := by
        push_cast
        linear_combination (mul_right_cancel₀ I_ne_zero heq.symm)
      have := Nat.cast_injective h₃
      omega) hγ
    have h₄ : ω (Fin.cons (u 0) (Fin.tail u)) = I • ω (Fin.cons (J (u 0)) (Fin.tail u)) := by
      simpa [γ, Matrix.vecCons, sub_eq_zero] using DFunLike.congr_fun hγ0 (Fin.tail u)
    rw [Fin.cons_self_tail] at h₄
    rw [h₄, smul_smul, ← Fin.update_cons_zero (u 0) (Fin.tail u) (J (u 0)), Fin.cons_self_tail]
    simp
  -- The other arguments are moved to the first place by a transposition.
  exact apply_update_eq_smul_of_apply_update_zero_eq_smul hfirst v i

/-- Replacing `J` by `-J` exchanges the types `(p,q)` and `(q,p)`. -/
theorem IsOfType.of_forall_apply_eq_neg {J' : V →L[ℝ] V} {ω : V [⋀^Fin k]→L[ℝ] F} {p q : ℕ}
    (hJ' : ∀ v, J' v = -J v) (h : ω.IsOfType J p q) : ω.IsOfType J' q p :=
  ⟨by rw [add_comm, h.add_eq], by
    ext w
    have hw := congrArg (fun φ ↦ φ w) h.alternatingDerivation_eq
    have hneg (i : Fin k) : ω (Function.update w i (-J (w i))) =
        -ω (Function.update w i (J (w i))) := ω.toAlternatingMap.map_update_neg w i _
    simp only [ContinuousLinearMap.alternatingDerivation_apply, smul_apply] at hw
    simp only [ContinuousLinearMap.alternatingDerivation_apply, smul_apply, hJ', hneg,
      Finset.sum_neg_distrib, hw]
    module⟩

/-- For `J² = -1`, a form of type `(k,0)` is complex-linear in each argument for `J`:
applying `J` to one argument multiplies the value by `I`. -/
theorem IsOfType.apply_update_eq_I_smul (hJ : ∀ v, J (J v) = -v)
    {ω : V [⋀^Fin k]→L[ℝ] F} (h : ω.IsOfType J k 0) (v : Fin k → V) (i : Fin k) :
    ω (Function.update v i (J (v i))) = I • ω v := by
  -- `J³` is a continuous linear map agreeing with `-J`, for which the form has type `(0,k)`, so
  -- it is conjugate-linear in each argument.
  have hJ' (w : V) : (J ∘L J ∘L J) w = -J w := hJ (J w)
  have := (h.of_forall_apply_eq_neg hJ').apply_update_eq_neg_I_smul
    (fun w ↦ by simp [hJ', hJ]) v i
  rw [hJ', ← coe_toAlternatingMap, AlternatingMap.map_update_neg, neg_smul, neg_inj] at this
  exact this

/-- A form on which applying `J` to any one argument multiplies the value by `I` has type
`(k,0)`. -/
theorem isOfType_of_apply_update_eq_I_smul {ω : V [⋀^Fin k]→L[ℝ] F}
    (h : ∀ (v : Fin k → V) (i : Fin k), ω (Function.update v i (J (v i))) = I • ω v) :
    ω.IsOfType J k 0 :=
  ⟨add_zero k, by
    ext v
    simp [ContinuousLinearMap.alternatingDerivation_apply, h, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]⟩

/-- A form of positive degree on which applying `J` to the first argument multiplies the value by
`I` has type `(k + 1, 0)`: by antisymmetry, the same then holds for every argument. -/
theorem isOfType_of_apply_update_zero_eq_I_smul {ω : V [⋀^Fin (k + 1)]→L[ℝ] F}
    (h : ∀ v : Fin (k + 1) → V, ω (Function.update v 0 (J (v 0))) = I • ω v) :
    ω.IsOfType J (k + 1) 0 :=
  isOfType_of_apply_update_eq_I_smul (apply_update_eq_smul_of_apply_update_zero_eq_smul h)

/-- Inserting a vector into a form of pure type `(k + 1, 0)` leaves a form of type `(k, 0)`. -/
theorem IsOfType.curryLeftTopological (hJ : ∀ v, J (J v) = -v)
    {ω : V [⋀^Fin (k + 1)]→L[ℝ] F} (h : ω.IsOfType J (k + 1) 0) (w : V) :
    (ω.curryLeftTopological w).IsOfType J k 0 := by
  apply isOfType_of_apply_update_eq_I_smul
  intro v i
  simp only [curryLeftTopological_apply_apply, Matrix.vecCons, Fin.cons_update]
  simpa only [Fin.cons_succ] using h.apply_update_eq_I_smul hJ (Fin.cons w v) i.succ

section ComplexSpace

variable {U : Type*} [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U]
  [TopologicalSpace U] [ContinuousConstSMul ℂ U] {ω : U [⋀^Fin k]→L[ℝ] F}

/-- On a complex vector space, a form of type `(0,k)` for multiplication by `i` is
conjugate-linear in each argument. -/
theorem IsOfType.map_update_smul_conj (h : ω.IsOfType (I • ContinuousLinearMap.id ℝ U) 0 k)
    (v : Fin k → U) (i : Fin k) (c : ℂ) :
    ω (Function.update v i (c • v i)) = conj c • ω v := by
  have hI : ω (Function.update v i (I • v i)) = -I • ω v := by
    simpa using h.apply_update_eq_neg_I_smul (fun w ↦ by simp [smul_smul]) v i
  rw [← Complex.re_smul_add_im_smul c (v i), ω.map_update_add, ω.map_update_smul,
    ω.map_update_smul, hI, Function.update_eq_self, ← Complex.re_smul_add_im_smul (conj c) (ω v)]
  simp only [conj_re, conj_im, neg_smul, smul_neg]

/-- On a complex vector space, a form of type `(k,0)` for multiplication by `i` is complex-linear
in each argument. -/
theorem IsOfType.map_update_smul (h : ω.IsOfType (I • ContinuousLinearMap.id ℝ U) k 0)
    (v : Fin k → U) (i : Fin k) (c : ℂ) :
    ω (Function.update v i (c • v i)) = c • ω v := by
  have hI : ω (Function.update v i (I • v i)) = I • ω v := by
    simpa using h.apply_update_eq_I_smul (fun w ↦ by simp [smul_smul]) v i
  rw [← Complex.re_smul_add_im_smul c (v i), ω.map_update_add, ω.map_update_smul,
    ω.map_update_smul, hI, Function.update_eq_self, ← Complex.re_smul_add_im_smul c (ω v)]

/-- On a complex vector space, a form of type `(0,k)` for multiplication by `i` is
conjugate-linear in all arguments at once. -/
theorem IsOfType.map_smul_univ_conj (h : ω.IsOfType (I • ContinuousLinearMap.id ℝ U) 0 k)
    (c : Fin k → ℂ) (v : Fin k → U) :
    ω (fun a ↦ c a • v a) = (∏ a, conj (c a)) • ω v :=
  (MultilinearMap.mk' (σ := starRingEnd ℂ) ω (fun m i x y ↦ ω.map_update_add m i x y)
    fun m i a x ↦ by
      simpa using h.map_update_smul_conj (Function.update m i x) i a).map_smul_univ c v

/-- On a complex vector space, a form of type `(k,0)` for multiplication by `i` is complex-linear
in all arguments at once. -/
theorem IsOfType.map_smul_univ (h : ω.IsOfType (I • ContinuousLinearMap.id ℝ U) k 0)
    (c : Fin k → ℂ) (v : Fin k → U) :
    ω (fun a ↦ c a • v a) = (∏ a, c a) • ω v :=
  (MultilinearMap.mk' (σ := RingHom.id ℂ) ω (fun m i x y ↦ ω.map_update_add m i x y)
    fun m i a x ↦ by
      simpa using h.map_update_smul (Function.update m i x) i a).map_smul_univ c v

/-- A form of type `(0,k)` on a finite complex coordinate space is determined by its values on
families of coordinate vectors: its value on `v` is the sum, over all families `f` of
coordinates, of its value on the coordinate vectors `e_(f a)`, weighted by the product of the
conjugates of the coordinates `v a (f a)`. -/
theorem IsOfType.apply_eq_sum_prod_conj_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ω : (ι → ℂ) [⋀^Fin k]→L[ℝ] F} (h : ω.IsOfType (I • ContinuousLinearMap.id ℝ (ι → ℂ)) 0 k)
    (v : Fin k → ι → ℂ) :
    ω v = ∑ f : Fin k → ι, (∏ a, conj (v a (f a))) • ω fun a ↦ Pi.single (f a) 1 := by
  have hv : v = fun a ↦ ∑ j, v a j • Pi.single j (1 : ℂ) := by
    ext a : 1
    simp [← Pi.single_smul, Finset.univ_sum_single]
  calc ω v = ω fun a ↦ ∑ j, v a j • Pi.single j (1 : ℂ) := congrArg ω hv
    _ = ∑ f : Fin k → ι, ω fun a ↦ v a (f a) • Pi.single (f a) (1 : ℂ) :=
      ω.toMultilinearMap.map_sum _
    _ = _ := Finset.sum_congr rfl fun f _ ↦ h.map_smul_univ_conj _ _

/-- A form of type `(0,k)` on `ι → ℂ`, for a linearly ordered finite `ι`, vanishes as soon as it
vanishes on every increasing family `(e_(j₁), …, e_(j_k))`, `j₁ < ⋯ < j_k`, of coordinate
vectors. -/
theorem IsOfType.eq_zero_of_forall_apply_orderEmbOfFin {ι : Type*} [LinearOrder ι] [Finite ι]
    {ω : (ι → ℂ) [⋀^Fin k]→L[ℝ] F} (h : ω.IsOfType (I • ContinuousLinearMap.id ℝ (ι → ℂ)) 0 k)
    (h₀ : ∀ (s : Finset ι) (hs : s.card = k), ω (fun a ↦ Pi.single (s.orderEmbOfFin hs a) 1) = 0) :
    ω = 0 := by
  cases nonempty_fintype ι
  ext v
  rw [h.apply_eq_sum_prod_conj_smul, FunLike.coe_zero, Pi.zero_apply]
  refine Finset.sum_eq_zero fun f _ ↦ ?_
  by_cases hf : Function.Injective f
  · -- Sorting the injective family `f` gives the increasing enumeration of its image.
    set σ := Tuple.sort f
    have hs : (Finset.univ.image f).card = k := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
    have hperm : (fun a ↦ Pi.single (f a) (1 : ℂ)) =
        (fun a ↦ Pi.single ((Finset.univ.image f).orderEmbOfFin hs a) (1 : ℂ)) ∘ ⇑σ⁻¹ := by
      ext a : 1
      simp [σ, ← Tuple.comp_sort_eq_orderEmbOfFin hf]
    have hσ := ω.toAlternatingMap.map_perm
      (fun a ↦ Pi.single ((Finset.univ.image f).orderEmbOfFin hs a) (1 : ℂ)) σ⁻¹
    rw [coe_toAlternatingMap, ← hperm, h₀] at hσ
    rw [hσ, smul_zero, smul_zero]
  · rw [ω.map_eq_zero_of_not_injective (fun a ↦ Pi.single (f a) (1 : ℂ)) fun h' ↦
      hf (Function.Injective.of_comp (f := fun j ↦ Pi.single j (1 : ℂ)) h'), smul_zero]

end ComplexSpace

section Coordinates

variable {ι : Type*}

/-- The `k`-form `d(conj z_(e 0)) ∧ ⋯ ∧ d(conj z_(e (k - 1)))` on `ι → ℂ`: its value on `v` is
the determinant of the matrix `(conj (v a (e b)))_(a,b)` (`conjCoordForm_apply`). It has type
`(0,k)`, and it takes the value `1` on the coordinate vectors `(e_(e 0), …, e_(e (k - 1)))` when
`e` is injective. -/
def conjCoordForm (e : Fin k → ι) : (ι → ℂ) [⋀^Fin k]→L[ℝ] ℂ :=
  ((AlternatingMap.toContinuousAlternatingMap (Matrix.detRowAlternating (R := ℂ))).restrictScalars
    ℝ).compContinuousLinearMap
    (ContinuousLinearMap.pi fun b ↦ (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (.proj (e b)))

/-- The value of `d(conj z_(e 0)) ∧ ⋯ ∧ d(conj z_(e (k - 1)))` on `v` is the determinant of the
matrix `(conj (v a (e b)))_(a,b)`. -/
theorem conjCoordForm_apply (e : Fin k → ι) (v : Fin k → ι → ℂ) :
    conjCoordForm e v = (Matrix.of fun a b ↦ conj (v a (e b))).det := by
  simp only [conjCoordForm, compContinuousLinearMap_apply, coe_restrictScalars,
    AlternatingMap.coe_toContinuousAlternatingMap]
  rfl

/-- The form `d(conj z_(e 0)) ∧ ⋯ ∧ d(conj z_(e (k - 1)))` has type `(0,k)`. -/
theorem isOfType_conjCoordForm (e : Fin k → ι) :
    (conjCoordForm e).IsOfType (I • ContinuousLinearMap.id ℝ (ι → ℂ)) 0 k := by
  classical
  refine ⟨zero_add k, ?_⟩
  ext v
  set M : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun a b ↦ conj (v a (e b))
  have hrow (i : Fin k) : (Matrix.of fun a b ↦
      conj (Function.update v i ((I • ContinuousLinearMap.id ℝ (ι → ℂ)) (v i)) a (e b))) =
      M.updateRow i (-I • M i) := by
    ext a b
    rcases eq_or_ne a i with rfl | ha
    · simp [M]
    · simp [M, Function.update_of_ne ha, Matrix.updateRow_ne ha]
  simp only [ContinuousLinearMap.alternatingDerivation_apply, conjCoordForm_apply, hrow,
    Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  simp [M, nsmul_eq_mul, conjCoordForm_apply]
  ring

/-- For injective `e`, the form `d(conj z_(e 0)) ∧ ⋯ ∧ d(conj z_(e (k - 1)))` takes the value `1`
on the coordinate vectors `(e_(e 0), …, e_(e (k - 1)))`. -/
@[simp]
theorem conjCoordForm_apply_single_self [DecidableEq ι] {e : Fin k → ι}
    (he : Function.Injective e) : conjCoordForm e (fun a ↦ Pi.single (e a) 1) = 1 := by
  rw [conjCoordForm_apply, ← Matrix.det_one (n := Fin k) (R := ℂ)]
  congr 1
  ext a b
  simp [Matrix.one_apply, Pi.single_apply, he.eq_iff, eq_comm]

/-- The form `d(conj z_(e 0)) ∧ ⋯ ∧ d(conj z_(e (k - 1)))` vanishes on the coordinate vectors
`(e_(f 0), …, e_(f (k - 1)))` as soon as some `f a` is not among the `e b`. -/
theorem conjCoordForm_apply_single_eq_zero [DecidableEq ι] (e : Fin k → ι) {f : Fin k → ι}
    {a : Fin k} (ha : f a ∉ Set.range e) : conjCoordForm e (fun a ↦ Pi.single (f a) 1) = 0 := by
  rw [conjCoordForm_apply]
  refine Matrix.det_eq_zero_of_row_eq_zero a fun b ↦ ?_
  have hb : e b ≠ f a := fun h ↦ ha ⟨b, h⟩
  simp [Pi.single_apply, hb]

end Coordinates

end TypeZero

section Contraction

variable [ContinuousConstSMul ℝ F] {J : V →L[ℝ] V} {n p q : ℕ} {ω : V [⋀^Fin (n + 1)]→L[ℝ] F}

/-- For `J² = -1`, inserting the vector `v` into a form of type `(p+1,q)` through the combination
`ι_v - I • ι_{J v}` gives a form of type `(p,q)`. For an almost complex structure this is the
interior product with `2 v^(1,0)` in the complex-multilinear extension of `ω` to
the complexification of `V`. In Lean, `I` acts on the output, not on `V`. -/
theorem IsOfType.curryLeftTopological_sub_I_smul (hJ : ∀ v, J (J v) = -v)
    (h : ω.IsOfType J (p + 1) q) (v : V) :
    (ω.curryLeftTopological v - I • ω.curryLeftTopological (J v)).IsOfType J p q := by
  refine ⟨by have := h.add_eq; omega, ?_⟩
  rw [ContinuousLinearMap.alternatingDerivation_interior_sub_of_eq_smul hJ
    h.alternatingDerivation_eq]
  congr 1
  push_cast
  ring

/-- For `J² = -1`, inserting the vector `v` into a form of type `(p,q+1)` through the combination
`ι_v + I • ι_{J v}` gives a form of type `(p,q)`. For an almost complex structure this is the
interior product with `2 v^(0,1)` in the complex-multilinear extension of `ω` to
the complexification of `V`. In Lean, `I` acts on the output, not on `V`. -/
theorem IsOfType.curryLeftTopological_add_I_smul (hJ : ∀ v, J (J v) = -v)
    (h : ω.IsOfType J p (q + 1)) (v : V) :
    (ω.curryLeftTopological v + I • ω.curryLeftTopological (J v)).IsOfType J p q := by
  refine ⟨by have := h.add_eq; omega, ?_⟩
  rw [ContinuousLinearMap.alternatingDerivation_interior_add_of_eq_smul hJ
    h.alternatingDerivation_eq]
  congr 1
  push_cast
  ring

end Contraction

end ContinuousAlternatingMap
