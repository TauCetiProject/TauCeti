/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Resolvent
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Continuous inverses of shifts of partial linear maps

For a partial linear map `A` on a module over a ring, `LinearPMap.IsResolventAt`
says that a continuous linear map inverts `lambda • I - A` on the domain of `A`. The inverse
is unique, and its existence defines `LinearPMap.continuousResolventSet` and the chosen map
`LinearPMap.resolvent` (defined to be `0` off the resolvent set, matching Mathlib's
`LinearPMap.resolventLM` and `resolvent`). Its complement is `LinearPMap.spectrum`. These notions
require only a topology on the module, with no norm or continuity assumptions on addition or scalar
multiplication.

Mathlib's `LinearPMap.resolventSet` asks only that `lambda • I - A` be bijective, and its
`LinearPMap.resolventLM` is the algebraic inverse. Without further structure on `X`, such an
inverse need not be continuous, so the continuous resolvent set can be strictly smaller. Over
commutative rings it is contained in Mathlib's set
(`LinearPMap.continuousResolventSet_subset_resolventSet`), and on it the continuous resolvent is
`LinearPMap.resolventLM` (`LinearPMap.toLinearMap_resolvent`).

Over a noncommutative ring, the scalar expression `x ↦ lambda • x - A x` need not be linear.
The predicate still requires its inverse to be linear over the full scalar ring; a parameter
whose shift is not linear therefore does not belong to the resolvent set.

This file gives the graph characterization, the two inverse identities, the injectivity of the
resolvent on the resolvent set (`LinearPMap.resolvent_injective`), the fact that a point of the
resolvent set is not an eigenvalue, and the fact that an operator has no proper extension sharing a
resolvent point. An approximate solution of `(lambda • I - A) x = y` determines the resolvent up to
the resolvent of its error (`LinearPMap.resolvent_apply_eq_sub_of_smul_sub_apply_eq`). Over rings,
the resolvent commutes with `A` on `D(A)` (`LinearPMap.resolvent_apply_comm`), the pointwise first
resolvent identity holds at any pair of resolvent points, and at any common resolvent point `z` the
second resolvent identity `R_B(z) - R_A(z) = R_B(z) (B - A) R_A(z)` holds whenever `dom A ⊆ dom B`
(`LinearPMap.resolvent_sub_resolvent_apply_of_domain_le`), with the perturbation form `R_{A+V}(z) -
R_A(z) = R_{A+V}(z) V R_A(z)` (`LinearPMap.resolvent_add_sub_apply`). The bundled first resolvent
identity for continuous linear maps (`LinearPMap.resolvent_sub_resolvent`) holds at any pair of
resolvent points over any ring with `[SMulCommClass 𝕜 𝕜 X]`, `[IsTopologicalAddGroup X]`, and
`[ContinuousConstSMul 𝕜 X]`. Over division rings, at a resolvent point `lambda`, the resolvent acts
on an eigenvector for the eigenvalue `c` as multiplication by `(lambda - c)⁻¹`, and an eigenvector
of the resolvent for an eigenvalue `c ≠ 0` is one of `A` for `lambda - c⁻¹`. For topological
additive groups and `lambda` in the resolvent set of `A`, `lambda` lies in the resolvent set of `B +
A` exactly when `1 - B R_A(lambda)` is invertible
(`ContinuousLinearMap.mem_continuousResolventSet_vadd_iff_isUnit`), and the resolvent is then
`R_A(lambda) (1 - B R_A(lambda))⁻¹` (`ContinuousLinearMap.resolvent_vadd`). Both resolvents are
related by the fixed-point identity `R_{B+A}(lambda) y = R_A(lambda) (y + B R_{B+A}(lambda) y)`
(`LinearMap.resolvent_vadd_apply_eq`), which needs no continuity of `B`. Over commutative rings with
continuous scalar multiplication by constants, the resolvent set, spectrum, and resolvent of an
everywhere defined continuous linear operator agree with Mathlib's algebraic ones.

On normed spaces over nontrivially normed fields the continuous linear inverse is bounded;
Neumann perturbations and openness of the resolvent set are developed in
`TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded`.

## References

Engel--Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Section IV.1;
Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
Chapter 1.
-/

public section

noncomputable section

namespace LinearPMap

section Basic

variable {𝕜 X : Type*} [Ring 𝕜] [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]
variable {A : X →ₗ.[𝕜] X} {lambda mu z : 𝕜} {R : X →L[𝕜] X}

/-! ## Inverting `lambda • I - A` -/

/-- `IsResolventAt A lambda R` says that the **continuous** operator `R : X →L[𝕜] X` inverts
`lambda • I - A : D(A) → X`: it takes its values in `D(A)`, is a right inverse of
`lambda • I - A` on all of `X`, and is a left inverse of it on `D(A)`.

For an unbounded `A` this replaces the algebraic condition
`IsUnit (algebraMap 𝕜 (X →L[𝕜] X) lambda - A)` behind Mathlib's `resolventSet`, which cannot be
formed because `A` is not an element of `X →L[𝕜] X`. The two conditions agree when `A` is a
continuous linear operator read as an everywhere defined `LinearPMap`; see
`ContinuousLinearMap.continuousResolventSet_toPMap_top`. -/
structure IsResolventAt (A : X →ₗ.[𝕜] X) (lambda : 𝕜) (R : X →L[𝕜] X) : Prop where
  /-- The inverse takes its values in the domain of `A`. -/
  mem_domain (y : X) : R y ∈ A.domain
  /-- `R` is a right inverse: `(lambda • I - A) (R y) = y` for every `y : X`. -/
  smul_sub_apply (y : X) : lambda • R y - A ⟨R y, mem_domain y⟩ = y
  /-- `R` is a left inverse: `R ((lambda • I - A) x) = x` for every `x ∈ D(A)`. -/
  apply_smul_sub (x : A.domain) : R (lambda • (x : X) - A x) = (x : X)

/-- An inverse of `lambda • I - A` is unique: a left inverse and a right inverse of the same
map agree. -/
theorem IsResolventAt.unique (h : IsResolventAt A lambda R) {R' : X →L[𝕜] X}
    (h' : IsResolventAt A lambda R') : R = R' := by
  ext y
  have hy : R (lambda • R' y - A ⟨R' y, h'.mem_domain y⟩) = R' y :=
    h.apply_smul_sub ⟨R' y, h'.mem_domain y⟩
  rwa [h'.smul_sub_apply y] at hy

/-- Over the zero module, every continuous linear map inverts every shift. -/
theorem IsResolventAt.of_subsingleton [Subsingleton X] : IsResolventAt A lambda R :=
  ⟨fun y => by rw [Subsingleton.elim (R y) 0]; exact zero_mem _, fun _ => Subsingleton.elim _ _,
    fun _ => Subsingleton.elim _ _⟩

/-- `lambda • I - A` is injective on `D(A)` whenever it has a left inverse. -/
theorem IsResolventAt.smul_sub_injective (h : IsResolventAt A lambda R) :
    Function.Injective fun x : A.domain => lambda • (x : X) - A x := by
  intro x y hxy
  dsimp only at hxy
  exact Subtype.ext (by rw [← h.apply_smul_sub x, ← h.apply_smul_sub y, hxy])

/-- `lambda • I - A` maps `D(A)` onto `X` whenever it has a right inverse. -/
theorem IsResolventAt.smul_sub_surjective (h : IsResolventAt A lambda R) :
    Function.Surjective fun x : A.domain => lambda • (x : X) - A x :=
  fun y => ⟨⟨R y, h.mem_domain y⟩, h.smul_sub_apply y⟩

/-- `lambda • I - A : D(A) → X` is a bijection at a point of the resolvent set. -/
theorem IsResolventAt.smul_sub_bijective (h : IsResolventAt A lambda R) :
    Function.Bijective fun x : A.domain => lambda • (x : X) - A x :=
  ⟨h.smul_sub_injective, h.smul_sub_surjective⟩

/-- An inverse `R` of `lambda • I - A` is injective: `lambda • I - A` recovers `y` from `R y`. -/
theorem IsResolventAt.injective (h : IsResolventAt A lambda R) : Function.Injective R := by
  intro y y' hy
  have hy' : (⟨R y, h.mem_domain y⟩ : A.domain) = ⟨R y', h.mem_domain y'⟩ := Subtype.ext hy
  rw [← h.smul_sub_apply y, hy', hy, h.smul_sub_apply y']

/-- The right-inverse identity solved for `A`: `A (R y) = lambda • R y - y`. -/
theorem IsResolventAt.apply_eq_smul_sub (h : IsResolventAt A lambda R) (y : X) :
    A ⟨R y, h.mem_domain y⟩ = lambda • R y - y :=
  (sub_eq_iff_comm.mp (h.smul_sub_apply y)).symm

/-- The graph form of `IsResolventAt`: `R` inverts `lambda • I - A` exactly when every
`(R y, lambda • R y - y)` lies on the graph of `A`, and `R (lambda • x - w) = x` for every point
`(x, w)` of that graph. This form transfers along any construction described by its graph. -/
theorem isResolventAt_iff_forall_mem_graph :
    IsResolventAt A lambda R ↔
      (∀ y : X, (R y, lambda • R y - y) ∈ A.graph) ∧
        ∀ p ∈ A.graph, R (lambda • p.1 - p.2) = p.1 := by
  constructor
  · intro h
    refine ⟨fun y => (A.exists_apply_eq_iff_mem_graph).mp ⟨h.mem_domain y, h.apply_eq_smul_sub y⟩,
      fun p hp => ?_⟩
    obtain ⟨u, hu, hAu⟩ := (A.mem_graph_iff).mp hp
    rw [← hu, ← hAu]
    exact h.apply_smul_sub u
  · rintro ⟨hgraph, hleft⟩
    have hgraph' (y : X) := (A.exists_apply_eq_iff_mem_graph).mpr (hgraph y)
    refine ⟨fun y => (hgraph' y).1, fun y => ?_, fun x => hleft _ (A.mem_graph x)⟩
    rw [(hgraph' y).2, sub_sub_cancel]

/-! ## The resolvent set and the resolvent -/

/-- The **resolvent set** of an unbounded operator `A : X →ₗ.[𝕜] X`: those `lambda : 𝕜` for which
`lambda • I - A : D(A) → X` is a bijection with continuous linear inverse.

Mathlib's `LinearPMap.resolventSet` drops the continuity requirement on the inverse. -/
def continuousResolventSet (A : X →ₗ.[𝕜] X) : Set 𝕜 :=
  {lambda | ∃ R : X →L[𝕜] X, IsResolventAt A lambda R}

/-- Membership in the resolvent set unfolds to the existence of a continuous linear inverse of
`lambda • I - A`. -/
theorem mem_continuousResolventSet_iff :
    lambda ∈ continuousResolventSet A ↔ ∃ R : X →L[𝕜] X, IsResolventAt A lambda R :=
  (Iff.rfl)

/-- The spectrum of a partial linear map consists of the scalars whose shifts do not admit
continuous linear two-sided inverses. -/
def spectrum (A : X →ₗ.[𝕜] X) : Set 𝕜 := A.continuousResolventSetᶜ

/-- Membership in the partial-operator spectrum is failure of resolvent membership. -/
@[simp]
theorem mem_spectrum_iff (A : X →ₗ.[𝕜] X) (z : 𝕜) :
    z ∈ A.spectrum ↔ z ∉ A.continuousResolventSet := (Iff.rfl)

/-- Exhibiting an inverse puts `lambda` in the resolvent set. -/
theorem IsResolventAt.mem_continuousResolventSet (h : IsResolventAt A lambda R) :
    lambda ∈ continuousResolventSet A :=
  ⟨R, h⟩

open Classical in
/-- The **resolvent** `R(lambda, A) = (lambda • I - A)⁻¹` of an unbounded operator, as a
continuous linear operator on `X`.

Off the resolvent set the value is `0` (`LinearPMap.resolvent_of_notMem_continuousResolventSet`),
matching Mathlib's `LinearPMap.resolventLM` and `resolvent`. Uniqueness of the inverse
(`LinearPMap.IsResolventAt.unique`) makes the choice immaterial on the resolvent set:
`LinearPMap.resolvent_eq_of_isResolventAt` identifies it with any inverse one can exhibit. -/
noncomputable def resolvent (A : X →ₗ.[𝕜] X) (lambda : 𝕜) : X →L[𝕜] X :=
  if h : lambda ∈ continuousResolventSet A then h.choose else 0

/-- On the resolvent set, `resolvent A lambda` really does invert `lambda • I - A`. -/
theorem isResolventAt_resolvent (h : lambda ∈ continuousResolventSet A) :
    IsResolventAt A lambda (resolvent A lambda) := by
  classical
  rw [resolvent, dite_eq_left h]
  exact h.choose_spec

/-- Off the resolvent set, the resolvent takes the value `0`. -/
@[simp, grind .]
theorem resolvent_of_notMem_continuousResolventSet (h : lambda ∉ A.continuousResolventSet) :
    A.resolvent lambda = 0 := by
  classical
  rw [resolvent, dite_eq_right h]

/-- Any exhibited inverse of `lambda • I - A` *is* the resolvent. -/
theorem resolvent_eq_of_isResolventAt (h : IsResolventAt A lambda R) :
    resolvent A lambda = R :=
  (isResolventAt_resolvent h.mem_continuousResolventSet).unique h

/-- The resolvent takes its values in `D(A)`. -/
@[simp]
theorem resolvent_mem_domain (A : X →ₗ.[𝕜] X) (lambda : 𝕜) (y : X) :
    A.resolvent lambda y ∈ A.domain := by
  by_cases h : lambda ∈ A.continuousResolventSet
  · exact (isResolventAt_resolvent h).mem_domain y
  · rw [resolvent_of_notMem_continuousResolventSet h, _root_.zero_apply]
    exact zero_mem _

/-- The right-inverse identity `(lambda • I - A) R(lambda) y = y`. -/
theorem smul_sub_apply_resolvent (h : lambda ∈ continuousResolventSet A) (y : X) :
    lambda • A.resolvent lambda y - A ⟨A.resolvent lambda y, A.resolvent_mem_domain lambda y⟩ = y :=
  (isResolventAt_resolvent h).smul_sub_apply y

/-- The left-inverse identity `R(lambda) (lambda • x - A x) = x` on `D(A)`. -/
@[simp] theorem resolvent_smul_sub_apply (h : lambda ∈ continuousResolventSet A) (x : A.domain) :
    resolvent A lambda (lambda • (x : X) - A x) = (x : X) :=
  (isResolventAt_resolvent h).apply_smul_sub x

/-- The right-inverse identity solved for `A`: `A R(lambda) y = lambda • R(lambda) y - y`. -/
@[simp] theorem apply_resolvent (h : lambda ∈ continuousResolventSet A) (y : X) :
    A ⟨A.resolvent lambda y, A.resolvent_mem_domain lambda y⟩ = lambda • A.resolvent lambda y - y :=
  (isResolventAt_resolvent h).apply_eq_smul_sub y

/-- The resolvent at a point of the resolvent set is injective. -/
theorem resolvent_injective (h : lambda ∈ continuousResolventSet A) :
    Function.Injective (A.resolvent lambda) :=
  (isResolventAt_resolvent h).injective

/-- The composite `y ↦ V (R(lambda, A) y)` of the resolvent with a partial semilinear map `V`
whose domain contains that of `A`, as a semilinear map. -/
def compResolvent {𝕜₂ G : Type*} [Ring 𝕜₂] {σ : 𝕜 →+* 𝕜₂} [AddCommGroup G] [Module 𝕜₂ G]
    {V : X →ₛₗ.[σ] G} (hV : A.domain ≤ V.domain) (lambda : 𝕜) :
    X →ₛₗ[σ] G :=
  V.toFun.comp ((A.resolvent lambda : X →ₗ[𝕜] X).codRestrict V.domain
    fun y => hV (A.resolvent_mem_domain lambda y))

/-- `compResolvent` evaluates `V` at the resolvent. -/
@[simp]
theorem compResolvent_apply {𝕜₂ G : Type*} [Ring 𝕜₂] {σ : 𝕜 →+* 𝕜₂} [AddCommGroup G]
    [Module 𝕜₂ G] {V : X →ₛₗ.[σ] G} (hV : A.domain ≤ V.domain) (lambda : 𝕜) (y : X) :
    compResolvent hV lambda y =
      V ⟨A.resolvent lambda y, hV (A.resolvent_mem_domain lambda y)⟩ := by
  rw [compResolvent, LinearMap.comp_apply, toFun_eq_coe]
  exact congrArg V (Subtype.ext (by rw [LinearMap.codRestrict_apply, ContinuousLinearMap.coe_coe]))

/-- Off the resolvent set, the composite of the resolvent with a partial semilinear map is `0`. -/
@[simp]
theorem compResolvent_of_notMem_continuousResolventSet {𝕜₂ G : Type*} [Ring 𝕜₂] {σ : 𝕜 →+* 𝕜₂}
    [AddCommGroup G] [Module 𝕜₂ G] {V : X →ₛₗ.[σ] G} (hV : A.domain ≤ V.domain)
    (h : lambda ∉ A.continuousResolventSet) : compResolvent hV lambda = 0 := by
  ext y
  have h0 : (⟨A.resolvent lambda y, hV (A.resolvent_mem_domain lambda y)⟩ : V.domain) = 0 :=
    Subtype.ext (by simp [h])
  rw [compResolvent_apply, h0, V.map_zero, LinearMap.zero_apply]

/-- At a point of the resolvent set, `lambda • I - A : D(A) → X` is a bijection. -/
theorem smul_sub_bijective (h : lambda ∈ continuousResolventSet A) :
    Function.Bijective fun x : A.domain => lambda • (x : X) - A x :=
  (isResolventAt_resolvent h).smul_sub_bijective

/-- A point of the resolvent set is not an eigenvalue: `A x = lambda • x` forces `x = 0`. -/
theorem eq_zero_of_apply_eq_smul (h : lambda ∈ continuousResolventSet A) (x : A.domain)
    (hx : A x = lambda • (x : X)) : x = 0 :=
  Subtype.ext <| by rw [ZeroMemClass.coe_zero, ← resolvent_smul_sub_apply h x, hx, sub_self,
    ContinuousLinearMap.map_zero]

/-- A point of the resolvent set differs from every eigenvalue: if `A x = c • x` for some
`x ≠ 0`, then `lambda - c ≠ 0`. -/
theorem sub_ne_zero_of_apply_eq_smul (h : lambda ∈ continuousResolventSet A) {c : 𝕜} (x : A.domain)
    (hx0 : (x : X) ≠ 0) (hx : A x = c • (x : X)) : lambda - c ≠ 0 := by
  intro hc
  rw [← sub_eq_zero.1 hc] at hx
  exact hx0 (congrArg Subtype.val (eq_zero_of_apply_eq_smul h x hx))

/-- **An operator has no proper extension sharing a resolvent point.** If `A ≤ B` and some
`lambda` lies in the resolvent set of both, then `A = B`.

This is the step that upgrades "`A` is a restriction of the generator" to "`A` *is* the
generator" in the generation theorems. -/
theorem eq_of_le_of_mem_continuousResolventSet {A B : X →ₗ.[𝕜] X} (hAB : A ≤ B)
    (hA : lambda ∈ continuousResolventSet A) (hB : lambda ∈ continuousResolventSet B) : A = B :=
  eq_of_le_of_smul_sub_surjective_of_injective hAB (smul_sub_bijective hA).surjective
    (smul_sub_bijective hB).injective

/-- **The resolvent from an approximate solution.** If `x ∈ D(A)` solves `(lambda • I - A) x = y`
up to an error `z`, that is `lambda • x - A x = y + z`, then `R(lambda) y = x - R(lambda) z`. For
an approximate inverse `B` of `lambda • I - A` with remainder `T`, this reads
`R(lambda) = B - R(lambda) T`. -/
theorem resolvent_apply_eq_sub_of_smul_sub_apply_eq (h : lambda ∈ continuousResolventSet A)
    (x : A.domain) {y z : X} (hx : lambda • (x : X) - A x = y + z) :
    resolvent A lambda y = x - resolvent A lambda z := by
  have hR := resolvent_smul_sub_apply h x
  rw [hx, ContinuousLinearMap.map_add] at hR
  exact eq_sub_of_add_eq hR

/-- The resolvent commutes with `A` on `D(A)`: `R(lambda) (A x) = A (R(lambda) x)`. -/
theorem resolvent_apply_comm (A : X →ₗ.[𝕜] X) (lambda : 𝕜) (x : A.domain) :
    A.resolvent lambda (A x) =
      A ⟨A.resolvent lambda (x : X), A.resolvent_mem_domain lambda (x : X)⟩ := by
  by_cases h : lambda ∈ A.continuousResolventSet
  · rw [apply_resolvent h (x : X)]
    have hx := resolvent_smul_sub_apply h x
    rw [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul] at hx
    exact (sub_eq_iff_comm.mp hx).symm
  · rw [← compResolvent_apply le_rfl, compResolvent_of_notMem_continuousResolventSet le_rfl h,
      resolvent_of_notMem_continuousResolventSet h, _root_.zero_apply, LinearMap.zero_apply]

/-! ## The resolvent identities -/

/-- **The second resolvent identity.** If `dom A ⊆ dom B` and `z` lies in the resolvent sets of
both `A` and `B`, then `R_B(z) - R_A(z) = R_B(z) (B - A) R_A(z)`. -/
theorem resolvent_sub_resolvent_apply_of_domain_le {A B : X →ₗ.[𝕜] X} (h : A.domain ≤ B.domain)
    (hzA : z ∈ A.continuousResolventSet) (hzB : z ∈ B.continuousResolventSet) (y : X) :
    B.resolvent z y - A.resolvent z y =
      B.resolvent z (B ⟨A.resolvent z y, h (A.resolvent_mem_domain z y)⟩ -
        A ⟨A.resolvent z y, A.resolvent_mem_domain z y⟩) := by
  set x := A.resolvent z y
  have hsolve := resolvent_smul_sub_apply hzB ⟨x, h (A.resolvent_mem_domain z y)⟩
  have hsplit : z • x - B ⟨x, h (A.resolvent_mem_domain z y)⟩ =
      y - (B ⟨x, h (A.resolvent_mem_domain z y)⟩ - A ⟨x, A.resolvent_mem_domain z y⟩) := by
    rw [apply_resolvent hzA]
    abel
  rw [hsplit, ContinuousLinearMap.map_sub] at hsolve
  exact sub_eq_iff_comm.mp hsolve

/-- **The second resolvent identity for a perturbation.** If `dom A ⊆ dom V` and `z` lies in the
resolvent sets of both `A` and `A + V`, then `R_{A+V}(z) - R_A(z) = R_{A+V}(z) V R_A(z)`. -/
theorem resolvent_add_sub_apply {V : X →ₗ.[𝕜] X} (h : A.domain ≤ V.domain)
    (hz : z ∈ A.continuousResolventSet) (hz' : z ∈ (A + V).continuousResolventSet) (y : X) :
    (A + V).resolvent z y - A.resolvent z y = (A + V).resolvent z (compResolvent h z y) := by
  have hdom : A.domain ≤ (A + V).domain := by
    rw [add_domain]
    exact le_inf le_rfl h
  rw [resolvent_sub_resolvent_apply_of_domain_le hdom hz hz' y, compResolvent_apply, add_apply,
    add_sub_cancel_left]

/-- Pointwise form of the **resolvent identity**
`R(lambda) - R(mu) = (mu - lambda) R(lambda) R(mu)`. -/
theorem resolvent_sub_resolvent_apply (hl : lambda ∈ A.continuousResolventSet)
    (hm : mu ∈ A.continuousResolventSet) (y : X) :
    A.resolvent lambda y - A.resolvent mu y
      = (mu - lambda) • A.resolvent lambda (A.resolvent mu y) := by
  have hsplit : y = (lambda • A.resolvent mu y - A ⟨A.resolvent mu y, A.resolvent_mem_domain mu y⟩)
      + (mu - lambda) • A.resolvent mu y := by
    rw [apply_resolvent hm, sub_smul]
    abel
  have hkey := congrArg (A.resolvent lambda) hsplit
  rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
    resolvent_smul_sub_apply hl ⟨A.resolvent mu y, A.resolvent_mem_domain mu y⟩] at hkey
  rw [hkey]
  abel

/-- The **resolvent identity** `R(lambda) - R(mu) = (mu - lambda) R(lambda) R(mu)`, as an
equality of continuous linear maps. -/
theorem resolvent_sub_resolvent [IsTopologicalAddGroup X] [SMulCommClass 𝕜 𝕜 X]
    [ContinuousConstSMul 𝕜 X]
    (hl : lambda ∈ A.continuousResolventSet) (hm : mu ∈ A.continuousResolventSet) :
    A.resolvent lambda - A.resolvent mu
      = (mu - lambda) • (A.resolvent lambda ∘L A.resolvent mu) := by
  ext y
  simpa using resolvent_sub_resolvent_apply hl hm y

end Basic

/-! ## Mathlib's algebraic resolvent -/

section CommRing

variable {𝕜 X : Type*} [CommRing 𝕜] [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]
variable {A : X →ₗ.[𝕜] X} {lambda : 𝕜}

/-- A point of the continuous resolvent set lies in Mathlib's algebraic resolvent set: a
continuous linear inverse makes `lambda • I - A` bijective. -/
theorem continuousResolventSet_subset_resolventSet (A : X →ₗ.[𝕜] X) :
    A.continuousResolventSet ⊆ A.resolventSet := by
  intro lambda h
  rw [mem_resolventSet_iff]
  convert smul_sub_bijective h using 1
  ext x
  simp [sub_eq_add_neg]

/-- At a point of the continuous resolvent set, the continuous resolvent agrees with Mathlib's
algebraic resolvent `LinearPMap.resolventLM`. -/
theorem toLinearMap_resolvent (h : lambda ∈ A.continuousResolventSet) :
    (A.resolvent lambda : X →ₗ[𝕜] X) = A.resolventLM lambda := by
  ext y
  rw [ContinuousLinearMap.coe_coe]
  exact (resolventLM_apply_eq (continuousResolventSet_subset_resolventSet A h)
    (A.resolvent_mem_domain lambda y) (smul_sub_apply_resolvent h y)).symm

end CommRing

section DivisionRing

variable {𝕜 X : Type*} [DivisionRing 𝕜] [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]
variable {A : X →ₗ.[𝕜] X} {lambda : 𝕜}

/-- The resolvent acts on an eigenvector of `A` for the eigenvalue `c` as multiplication by
`(lambda - c)⁻¹`. For `c = lambda` both sides vanish: a point of the resolvent set is not an
eigenvalue, so the eigenvector is zero. -/
theorem resolvent_apply_of_apply_eq_smul (h : lambda ∈ A.continuousResolventSet) {c : 𝕜}
    (x : A.domain) (hx : A x = c • (x : X)) : A.resolvent lambda x = (lambda - c)⁻¹ • (x : X) := by
  rcases eq_or_ne (lambda - c) 0 with hc | hc
  · rw [← sub_eq_zero.1 hc] at hx
    rw [eq_zero_of_apply_eq_smul h x hx, ZeroMemClass.coe_zero, ContinuousLinearMap.map_zero,
      smul_zero]
  · have hx' : (lambda - c) • A.resolvent lambda x = x := by
      rw [← ContinuousLinearMap.map_smul, sub_smul, ← hx, resolvent_smul_sub_apply h]
    calc A.resolvent lambda x = (lambda - c)⁻¹ • ((lambda - c) • A.resolvent lambda x) :=
          (inv_smul_smul₀ hc _).symm
      _ = (lambda - c)⁻¹ • (x : X) := by rw [hx']

/-- An eigenvector of the resolvent for a nonzero eigenvalue `c` lies in the domain of `A`, and is
an eigenvector of `A` for the eigenvalue `lambda - c⁻¹`. Off the resolvent set the resolvent is `0`,
so the eigenvector is zero. -/
theorem exists_apply_eq_smul_of_resolvent_apply_eq_smul {c : 𝕜} (hc : c ≠ 0) {x : X}
    (hx : A.resolvent lambda x = c • x) :
    ∃ hx' : x ∈ A.domain, A ⟨x, hx'⟩ = (lambda - c⁻¹) • x := by
  have hR : A.resolvent lambda (c⁻¹ • x) = x := by
    rw [ContinuousLinearMap.map_smul, hx, inv_smul_smul₀ hc]
  refine ⟨hR ▸ A.resolvent_mem_domain lambda _, ?_⟩
  by_cases h : lambda ∈ A.continuousResolventSet
  · simpa only [hR, sub_smul] using apply_resolvent h (c⁻¹ • x)
  · obtain rfl : x = 0 := by
      rw [← hR, resolvent_of_notMem_continuousResolventSet h, _root_.zero_apply]
    exact A.map_zero.trans (smul_zero _).symm

end DivisionRing

/-! ## Invertible perturbations -/

section Perturbation

variable {𝕜 X : Type*} [Ring 𝕜] [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]
variable {A : X →ₗ.[𝕜] X} {lambda : 𝕜}

/-- The resolvent of an everywhere defined perturbation `B + A` as a fixed point: at a common
resolvent point `lambda` of `A` and `B + A`,
`R(lambda, B + A) y = R(lambda, A) (y + B R(lambda, B + A) y)`. The linear map `B` need not be
continuous. -/
theorem _root_.LinearMap.resolvent_vadd_apply_eq (B : X →ₗ[𝕜] X)
    (h : lambda ∈ A.continuousResolventSet) (h' : lambda ∈ (B +ᵥ A).continuousResolventSet)
    (y : X) :
    (B +ᵥ A).resolvent lambda y = A.resolvent lambda (y + B ((B +ᵥ A).resolvent lambda y)) := by
  have hy := resolvent_sub_resolvent_apply_of_domain_le (vadd_domain B A).le h' h y
  rw [vadd_apply, sub_add_cancel_right, _root_.map_neg] at hy
  rw [ContinuousLinearMap.map_add, sub_eq_iff_eq_add.mp hy]
  abel

variable [IsTopologicalAddGroup X]

/-- **The common invertible perturbation witness.** If `lambda` lies in the resolvent set of `A`
and `I - B R(lambda, A)` is invertible, then
`R(lambda, A) (I - B R(lambda, A))⁻¹` inverts `lambda • I - (B + A)`.

This is the lower-level construction shared by bounded perturbations and perturbations of the
spectral parameter. -/
theorem _root_.ContinuousLinearMap.isResolventAt_vadd_of_isUnit_one_sub_mul_resolvent
    (B : X →L[𝕜] X)
    (h : lambda ∈ A.continuousResolventSet) (hB : IsUnit (1 - B * A.resolvent lambda)) :
    IsResolventAt ((B : X →ₗ[𝕜] X) +ᵥ A) lambda
      (A.resolvent lambda * Ring.inverse (1 - B * A.resolvent lambda)) := by
  set R := A.resolvent lambda
  rw [ContinuousLinearMap.mul_def]
  set U : X →L[𝕜] X := Ring.inverse (1 - B * R)
  have hcancel : ∀ y : X, U y - B (R (U y)) = y := fun y => by
    simpa using congrArg (fun S : X →L[𝕜] X => S y) (Ring.mul_inverse_cancel _ hB)
  have hsolve : ∀ y : X, U (y - B (R y)) = y := fun y => by
    simpa using congrArg (fun S : X →L[𝕜] X => S y) (Ring.inverse_mul_cancel _ hB)
  have hmem (y : X) : (R ∘L U) y ∈ ((B : X →ₗ[𝕜] X) +ᵥ A).domain := by
    rw [vadd_domain, ContinuousLinearMap.comp_apply]
    exact A.resolvent_mem_domain lambda (U y)
  refine ⟨hmem, fun y => ?_, fun x => ?_⟩
  · have hstep : lambda • (R ∘L U) y - ((B : X →ₗ[𝕜] X) +ᵥ A) ⟨(R ∘L U) y, hmem y⟩
        = (lambda • R (U y) - A ⟨R (U y), A.resolvent_mem_domain lambda (U y)⟩) - B (R (U y)) := by
      rw [LinearPMap.vadd_apply]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_coe]
      abel
    rw [hstep, smul_sub_apply_resolvent h (U y), hcancel y]
  · have hx : R (lambda • (x : X) - A x) = (x : X) :=
      resolvent_smul_sub_apply h ⟨(x : X), x.property⟩
    have hstep : lambda • (x : X) - ((B : X →ₗ[𝕜] X) +ᵥ A) x
        = (lambda • (x : X) - A x) - B (R (lambda • (x : X) - A x)) := by
      rw [LinearPMap.vadd_apply, hx]
      simp only [ContinuousLinearMap.coe_coe]
      abel
    rw [ContinuousLinearMap.comp_apply, hstep, hsolve, hx]

/-- **The exact criterion for a bounded perturbation.** At a resolvent point `lambda` of `A`,
`lambda` is a resolvent point of `B + A` exactly when `I - B R(lambda, A)` is invertible. -/
theorem _root_.ContinuousLinearMap.mem_continuousResolventSet_vadd_iff_isUnit (B : X →L[𝕜] X)
    (h : lambda ∈ A.continuousResolventSet) :
    lambda ∈ ((B : X →ₗ[𝕜] X) +ᵥ A).continuousResolventSet ↔
      IsUnit (1 - B * A.resolvent lambda) := by
  refine ⟨fun h' => ?_, fun hB =>
    (B.isResolventAt_vadd_of_isUnit_one_sub_mul_resolvent h hB).mem_continuousResolventSet⟩
  set S := ((B : X →ₗ[𝕜] X) +ᵥ A).resolvent lambda
  -- The inverse of `1 - B R(lambda, A)` is `1 + B S`, for the resolvent `S` of `B + A`.
  have hS (y : X) : A.resolvent lambda (y + B (S y)) = S y :=
    ((B : X →ₗ[𝕜] X).resolvent_vadd_apply_eq h h' y).symm
  have hR (y : X) : S (y - B (A.resolvent lambda y)) = A.resolvent lambda y := by
    have hy := resolvent_sub_resolvent_apply_of_domain_le
      (vadd_domain (B : X →ₗ[𝕜] X) A).ge h h' y
    rw [vadd_apply, ContinuousLinearMap.coe_coe, add_sub_cancel_right] at hy
    rw [ContinuousLinearMap.map_sub, ← hy, sub_sub_cancel]
  refine isUnit_iff_exists.mpr ⟨1 + B * S, ContinuousLinearMap.ext fun y => ?_,
    ContinuousLinearMap.ext fun y => ?_⟩
  · simp [sub_mul, hS]
  · simp [add_mul, hR]

/-- **The resolvent of a bounded perturbation.** At a resolvent point `lambda` of `A`,
`R(lambda, B + A) = R(lambda, A) (I - B R(lambda, A))⁻¹`. If `I - B R(lambda, A)` is not invertible,
then `lambda` is not a resolvent point of `B + A` and both sides are `0`. -/
theorem _root_.ContinuousLinearMap.resolvent_vadd (B : X →L[𝕜] X)
    (h : lambda ∈ A.continuousResolventSet) :
    ((B : X →ₗ[𝕜] X) +ᵥ A).resolvent lambda =
      A.resolvent lambda * Ring.inverse (1 - B * A.resolvent lambda) := by
  by_cases hB : IsUnit (1 - B * A.resolvent lambda)
  · exact resolvent_eq_of_isResolventAt (B.isResolventAt_vadd_of_isUnit_one_sub_mul_resolvent h hB)
  · rw [Ring.inverse_non_unit _ hB, mul_zero, resolvent_of_notMem_continuousResolventSet
      (mt (B.mem_continuousResolventSet_vadd_iff_isUnit h).mp hB)]

/-- At a common resolvent point `lambda` of `A` and `B + A`, the inverse of `I - B R(lambda, A)` is
`I + B R(lambda, B + A)`. -/
theorem _root_.ContinuousLinearMap.inverse_one_sub_mul_resolvent (B : X →L[𝕜] X)
    (h : lambda ∈ A.continuousResolventSet)
    (h' : lambda ∈ ((B : X →ₗ[𝕜] X) +ᵥ A).continuousResolventSet) :
    Ring.inverse (1 - B * A.resolvent lambda) =
      1 + B * ((B : X →ₗ[𝕜] X) +ᵥ A).resolvent lambda := by
  have hcancel :=
    Ring.mul_inverse_cancel _ ((B.mem_continuousResolventSet_vadd_iff_isUnit h).mp h')
  rw [sub_mul, one_mul, mul_assoc, ← B.resolvent_vadd h] at hcancel
  exact sub_eq_iff_eq_add.mp hcancel

end Perturbation

/-! ## The bridge to Mathlib's algebraic resolvent

A continuous linear operator `T : X →L[𝕜] X` becomes an everywhere defined partial linear map
`T.toLinearMap.toPMap ⊤`. Its resolvent set, spectrum, and resolvent agree with Mathlib's
`resolventSet 𝕜 T`, `spectrum 𝕜 T`, and `resolvent T`, computed in the algebra `X →L[𝕜] X`. -/

section ContinuousOperator

variable {𝕜 X : Type*} [CommRing 𝕜] [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]
  [IsTopologicalAddGroup X] [ContinuousConstSMul 𝕜 X]
variable {T R : X →L[𝕜] X} {lambda : 𝕜}

/-- An inverse of `lambda • I - T` in the partial-map sense is a two-sided inverse in the algebra
`X →L[𝕜] X`, so `lambda • I - T` is a unit there. -/
theorem IsResolventAt.isUnit_toPMap_top
    (h : IsResolventAt (T.toLinearMap.toPMap ⊤) lambda R) :
    IsUnit (algebraMap 𝕜 (X →L[𝕜] X) lambda - T) :=
  spectrum.mem_resolventSet_iff.mp <|
    spectrum.mem_resolventSet_of_left_right_inverse
      (ContinuousLinearMap.ext fun y => by simpa using h.smul_sub_apply y)
      (ContinuousLinearMap.ext fun y => by simpa using h.apply_smul_sub ⟨y, Submodule.mem_top⟩)

/-- A unit `lambda • I - T` of the algebra `X →L[𝕜] X` inverts `lambda • I - T` in the
partial-map sense, with the algebra inverse as the resolvent. -/
theorem _root_.IsUnit.isResolventAt_toPMap_top
    (h : IsUnit (algebraMap 𝕜 (X →L[𝕜] X) lambda - T)) :
    IsResolventAt (T.toLinearMap.toPMap ⊤) lambda
      ((h.unit⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) where
  mem_domain _ := by
    rw [LinearMap.toPMap_domain]
    exact Submodule.mem_top
  smul_sub_apply y := by
    have h1 : (algebraMap 𝕜 (X →L[𝕜] X) lambda - T)
        (((h.unit⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) y) = y := by
      rw [← mul_apply_eq_comp, h.mul_val_inv, one_apply_eq_self]
    rwa [_root_.sub_apply, ContinuousLinearMap.algebraMap_apply,
      ← ContinuousLinearMap.coe_coe T,
      ← LinearMap.toPMap_apply T.toLinearMap ⊤ ⟨_, Submodule.mem_top⟩] at h1
  apply_smul_sub x := by
    have h1 : ((h.unit⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X)
        ((algebraMap 𝕜 (X →L[𝕜] X) lambda - T) (x : X)) = (x : X) := by
      rw [← mul_apply_eq_comp, h.val_inv_mul, one_apply_eq_self]
    rwa [_root_.sub_apply, ContinuousLinearMap.algebraMap_apply,
      ← ContinuousLinearMap.coe_coe T, ← LinearMap.toPMap_apply T.toLinearMap ⊤ x] at h1

/-- **The continuous-operator bridge, resolvent set.** For a continuous linear operator `T`,
the partial-map resolvent set and Mathlib's algebraic resolvent set agree. -/
@[simp, grind .]
theorem _root_.ContinuousLinearMap.continuousResolventSet_toPMap_top (T : X →L[𝕜] X) :
    (T.toLinearMap.toPMap ⊤).continuousResolventSet = _root_.resolventSet 𝕜 T :=
  Set.ext fun _ =>
    (_root_.LinearPMap.mem_continuousResolventSet_iff).trans
      ⟨fun ⟨_, hR⟩ => spectrum.mem_resolventSet_iff.mpr hR.isUnit_toPMap_top,
        fun h => ⟨_, (spectrum.mem_resolventSet_iff.mp h).isResolventAt_toPMap_top⟩⟩

/-- For a continuous linear operator on the full domain, the partial-operator spectrum agrees
with Mathlib's algebraic spectrum in `X →L[𝕜] X`. -/
@[simp]
theorem _root_.ContinuousLinearMap.spectrum_toPMap_top (T : X →L[𝕜] X) :
    (T.toLinearMap.toPMap ⊤).spectrum = _root_.spectrum 𝕜 T := by
  ext z
  simp only [mem_spectrum_iff, ContinuousLinearMap.continuousResolventSet_toPMap_top,
    _root_.spectrum.mem_iff, _root_.spectrum.mem_resolventSet_iff]

/-- **The continuous-operator bridge, resolvent.** For a continuous linear operator, the
partial-map resolvent is Mathlib's algebraic resolvent. -/
@[simp]
theorem _root_.ContinuousLinearMap.resolvent_toPMap_top (T : X →L[𝕜] X) :
    (T.toLinearMap.toPMap ⊤).resolvent = _root_.resolvent T := by
  ext lambda : 1
  by_cases h : lambda ∈ _root_.resolventSet 𝕜 T
  · rw [resolvent_eq_of_isResolventAt
        (spectrum.mem_resolventSet_iff.mp h).isResolventAt_toPMap_top,
      spectrum.resolvent_eq h]
  · rw [resolvent_of_notMem_continuousResolventSet
        (by rwa [ContinuousLinearMap.continuousResolventSet_toPMap_top]),
      spectrum.resolvent_zero_of_mem_spectrum
        (spectrum.mem_iff.mpr (mt spectrum.mem_resolventSet_iff.mpr h))]

end ContinuousOperator

end LinearPMap

end
