/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Actions
public import TauCeti.GroupTheory.CrossedCocycle.Basic
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import Mathlib.Data.FunLike.Fintype

/-!
# Continuous nonabelian first cohomology

Let a group `G` with a topology act on a group `A` with a topology by group automorphisms
(`MulDistribMulAction G A`); `A` need not be commutative. A **continuous `1`-cocycle** is a
continuous map `f : G → A` with

`f (g * h) = f g * g • f h`,

and two cocycles `f, f'` are **cohomologous** when `f' g = a⁻¹ * f g * g • a` for one `a : A`
and all `g`. The quotient is the pointed set `H¹(G, A)`, whose base point is the class of the
trivial cocycle. For a commutative `A` the cocycles and the relation are the classical ones of
abelian first cohomology, written multiplicatively; for a general `A` the quotient carries no group
structure, and only its base point is distinguished.

This is the cohomology that classifies forms and twists: for a Galois extension with group `G`
and an object whose automorphism group is `A`, the twists of the object are classified by
`H¹(G, A)` (Serre, *Galois Cohomology*, III.1). For the twists of an elliptic curve, `G` is an
absolute Galois group and `A` the automorphism group of the curve over a separable closure, with
the discrete topology.

Forgetting continuity, a cocycle is a crossed cocycle `TauCeti.CrossedCocycle α` for any action
`α : G →* MulAut A` agreeing with `•`, and twisting by `a` is gauge by `a⁻¹`; the identities for
cocycles at `1` and at inverses, the trivial cocycle and the twist are obtained from those of
crossed cocycles.

The functoriality is that of *compatible pairs*: a continuous homomorphism `ψ : G' →ₜ* G` and a
continuous homomorphism `φ : A →ₜ* A'` with `φ (ψ g • a) = g • φ a` send cocycles to cocycles by
`f ↦ φ ∘ f ∘ ψ`, preserving cohomology. Taking `ψ` to be the inclusion of a subgroup gives
restriction. Inflation, the other named instance, is in
`TauCeti/RepresentationTheory/Homological/ContCohomology/Nonabelian/Inflation.lean`.

## Main definitions

* `TauCeti.NonabelianH1.Cocycle G A`: the continuous `1`-cocycles of `G` with values in `A`.
* `TauCeti.NonabelianH1.Cocycle.toCrossedCocycle`: the underlying crossed cocycle of a cocycle.
* `TauCeti.NonabelianH1.Cocycle.setoid`: the cohomology relation on cocycles.
* `TauCeti.NonabelianH1.Cocycle.twist`: the twist `g ↦ a⁻¹ * f g * g • a` of a cocycle by
  `a : A`; two cocycles are cohomologous exactly when one is a twist of the other
  (`TauCeti.NonabelianH1.Cocycle.equiv_iff_exists_twist_eq`). The left gauge action is
  `a • f = f.twist a⁻¹`, with orbit relation `TauCeti.NonabelianH1.Cocycle.setoid_eq_orbitRel`.
* `TauCeti.NonabelianH1.Cocycle.coboundary`: the cocycle `g ↦ u * (g • u)⁻¹`, obtained by
  twisting the trivial cocycle by `u⁻¹`. Its class is the base point
  (`TauCeti.NonabelianH1.mk_coboundary`).
* `TauCeti.NonabelianH1 G A`: the pointed set `H¹(G, A)` of cohomology classes, with
  `TauCeti.NonabelianH1.mk` the class of a cocycle and `TauCeti.NonabelianH1.lift` the descent of
  functions of cocycles constant on classes.
* `TauCeti.NonabelianH1.Cocycle.map` and `TauCeti.NonabelianH1.map`: the maps of cocycles and of
  classes induced by a compatible pair.
* `TauCeti.NonabelianH1.congr`: the bijection of classes induced by a bijection of cocycles that
  preserves and reflects the cohomology relation.
* `TauCeti.NonabelianH1.Cocycle.mapEquiv` and `TauCeti.NonabelianH1.mapEquiv`: the bijections of
  cocycles and of classes induced by an equivariant isomorphism of topological coefficient groups.
* `TauCeti.NonabelianH1.Cocycle.liftOfMemRange`: a cocycle with values in the range of an
  equivariant topological embedding, as a cocycle of its source.
* `TauCeti.NonabelianH1.res`: restriction to a subgroup.

## Main results

* `TauCeti.NonabelianH1.mk_eq_mk_iff`: two cocycles have the same class exactly when they are
  cohomologous.
* `TauCeti.NonabelianH1.mk_eq_one_iff`: the class of a cocycle is the base point exactly when the
  cocycle is a coboundary `g ↦ a⁻¹ * g • a`.
* `TauCeti.NonabelianH1.map_one`, `TauCeti.NonabelianH1.map_id` and
  `TauCeti.NonabelianH1.map_map`: the induced maps are maps of pointed sets, and the construction
  is functorial.
* `TauCeti.NonabelianH1.map_leftInverse`: a left inverse of a compatible pair induces a left
  inverse on classes.
* `TauCeti.NonabelianH1.Cocycle.apply_eq_of_equiv_of_mem_center`: cohomologous cocycles have the
  same value at an element that acts trivially, if this value is central.
* `TauCeti.NonabelianH1.Cocycle.apply_eq_one_of_res_eq_one`: a cocycle whose class restricts to
  the base point on `S` is `1` at each element of `S` that acts trivially.
* The instances `TauCeti.NonabelianH1.Cocycle.instFinite` and `TauCeti.NonabelianH1.instFinite`:
  for `G` and `A` finite there are finitely many cocycles and classes.
* `TauCeti.NonabelianH1.Cocycle.ext_of_topologicalClosure_closure_eq_top`: a continuous cocycle
  with values in a Hausdorff group is determined by its values on a topological generating set.
* `TauCeti.NonabelianH1.Cocycle.eq_inv_mul_mul_smul_of_topologicalClosure_closure_eq_top`: two
  cocycles with discrete coefficients that are cohomologous through `a` on a topological generating
  set are cohomologous through `a`, if the sets `{g | g • a = b}` are closed.
* `TauCeti.NonabelianH1.Cocycle.exists_forall_apply_pow_eq_one`: for `G` compact, finitely many
  cocycles with discrete coefficients are trivial on a common positive power of a given element.
  The group operations of `G` need not be continuous.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5 and III.1.
* M. Kim, *The motivic fundamental group of `P¹ ∖ {0, 1, ∞}` and the theorem of Siegel*,
  Invent. Math. 161 (2005), §1, gauge action.
-/

public section

namespace TauCeti

variable (G A : Type*) [Group G] [TopologicalSpace G] [Group A] [TopologicalSpace A]
  [MulDistribMulAction G A]

/-- A **continuous `1`-cocycle** of `G` with values in the `G`-group `A`: a continuous map
`f : G → A` with `f (g * h) = f g * g • f h`. -/
structure NonabelianH1.Cocycle where
  /-- The underlying function of a cocycle. -/
  toFun : G → A
  /-- A cocycle is continuous. -/
  continuous_toFun : Continuous toFun
  /-- The cocycle identity `f (g * h) = f g * g • f h`. -/
  map_mul' : ∀ g h : G, toFun (g * h) = toFun g * g • toFun h

namespace NonabelianH1

namespace Cocycle

variable {G A}

instance : FunLike (Cocycle G A) G A where
  coe := toFun
  coe_injective f f' h := by
    cases f
    cases f'
    congr

@[ext]
theorem ext {f f' : Cocycle G A} (h : ∀ g, f g = f' g) : f = f' :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_mk (f : G → A) (hf : Continuous f) (hmul : ∀ g h : G, f (g * h) = f g * g • f h) :
    ⇑(⟨f, hf, hmul⟩ : Cocycle G A) = f :=
  (rfl)

/-- A cocycle is continuous. -/
@[continuity, fun_prop]
theorem continuous (f : Cocycle G A) : Continuous f :=
  f.continuous_toFun

/-- The cocycle identity. -/
theorem apply_mul (f : Cocycle G A) (g h : G) : f (g * h) = f g * g • f h :=
  f.map_mul' g h

section CrossedCocycle

variable {α : G →* MulAut A} (hα : ∀ g a, α g a = g • a)

/-- The **underlying crossed cocycle** of a cocycle, for an action `α : G →* MulAut A` agreeing
with `•`. -/
def toCrossedCocycle (f : Cocycle G A) : CrossedCocycle α :=
  ⟨f, fun g h ↦ by rw [f.apply_mul, hα]⟩

@[simp]
theorem coe_toCrossedCocycle (f : Cocycle G A) : ⇑(f.toCrossedCocycle hα) = f :=
  (rfl)

theorem toCrossedCocycle_injective :
    Function.Injective (toCrossedCocycle (G := G) (A := A) hα) :=
  fun f f' h ↦ ext fun g ↦ by simpa using DFunLike.congr_fun h g

omit [TopologicalSpace G] [TopologicalSpace A] in
private theorem toMulAut_apply_eq_smul (g : G) (a : A) :
    MulDistribMulAction.toMulAut G A g a = g • a :=
  (rfl)

end CrossedCocycle

/-- A cocycle takes the value `1` at `1`. -/
@[simp]
theorem apply_one (f : Cocycle G A) : f 1 = 1 :=
  (f.toCrossedCocycle toMulAut_apply_eq_smul).apply_one

/-- The value of a cocycle at an inverse. -/
@[simp]
theorem apply_inv (f : Cocycle G A) (g : G) : f g⁻¹ = g⁻¹ • (f g)⁻¹ :=
  (f.toCrossedCocycle toMulAut_apply_eq_smul).apply_inv g

/-- **Cocycles are determined by their values on a topological generating set.** Two continuous
cocycles with values in a Hausdorff `G`-group that agree on a set `s` whose generated subgroup is
dense in `G` are equal. -/
theorem ext_of_topologicalClosure_closure_eq_top [IsTopologicalGroup G] [T2Space A] {s : Set G}
    (hs : (Subgroup.closure s).topologicalClosure = ⊤) {f f' : Cocycle G A}
    (h : Set.EqOn f f' s) : f = f' := by
  have hcl : Set.EqOn f f' (Subgroup.closure s) := fun g hg ↦ by
    induction hg using Subgroup.closure_induction with
    | mem g hg => exact h hg
    | one => simp
    | mul g k _ _ hg hk => rw [apply_mul, apply_mul, hg, hk]
    | inv g _ hg => rw [apply_inv, apply_inv, hg]
  have htop := hcl.closure f.continuous f'.continuous
  rw [← Subgroup.topologicalClosure_coe, hs] at htop
  exact ext fun g ↦ htop (Subgroup.mem_top g)

/-- **The coboundary relation on a topological generating set.** Let `s` generate `G` topologically,
let `A` be discrete, and let `a : A` be such that the sets `{g | g • a = b}` are closed. If two
continuous cocycles `f` and `f'` satisfy `f' g = a⁻¹ * f g * g • a` for `g ∈ s`, then they satisfy
it for all `g`. The action of `G` on `A` need not be continuous. -/
theorem eq_inv_mul_mul_smul_of_topologicalClosure_closure_eq_top [IsTopologicalGroup G]
    [DiscreteTopology A] {s : Set G} (hs : (Subgroup.closure s).topologicalClosure = ⊤) {a : A}
    (ha : ∀ b : A, IsClosed {g : G | g • a = b}) {f f' : Cocycle G A}
    (h : ∀ g ∈ s, f' g = a⁻¹ * f g * g • a) (g : G) : f' g = a⁻¹ * f g * g • a := by
  have hcl (g : G) (hg : g ∈ Subgroup.closure s) : f' g = a⁻¹ * f g * g • a := by
    induction hg using Subgroup.closure_induction with
    | mem g hg => exact h g hg
    | one => simp
    | mul g k _ _ hg hk => simp [apply_mul, hg, hk, mul_smul, mul_assoc]
    | inv g _ hg => simp [hg, mul_assoc]
  -- The relation is a closed condition, because `f` and `f'` are locally constant.
  have hclosed : IsClosed {g | f' g = a⁻¹ * f g * g • a} := by
    have hinter : {g | f' g = a⁻¹ * f g * g • a} = ⋂ x : A, ⋂ y : A,
        ({g | f g = x} ∩ {g | f' g = y})ᶜ ∪ {g | g • a = (a⁻¹ * x)⁻¹ * y} := by
      ext g
      simp only [Set.mem_iInter, Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff,
        Set.mem_ofPred_eq, eq_inv_mul_iff_mul_eq]
      exact ⟨fun hg x y ↦ or_iff_not_imp_left.mpr fun hxy ↦ by
        obtain ⟨rfl, rfl⟩ := not_not.mp hxy
        exact hg.symm, fun hg ↦ ((hg _ _).resolve_left (not_not.mpr ⟨rfl, rfl⟩)).symm⟩
    rw [hinter]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      (((isOpen_discrete {x}).preimage f.continuous).inter
        ((isOpen_discrete {y}).preimage f'.continuous)).isClosed_compl.union (ha _)
  have hg : g ∈ (Subgroup.closure s).topologicalClosure := hs ▸ Subgroup.mem_top g
  exact closure_minimal (t := {g | f' g = a⁻¹ * f g * g • a}) hcl hclosed hg

/-- For `G` compact, finitely many cocycles with discrete coefficients are all trivial on a common
positive power of a given `g : G`. The group operations of `G` need not be continuous. -/
theorem exists_forall_apply_pow_eq_one [CompactSpace G] {ι : Type*} [Finite ι]
    {B : ι → Type*} [∀ i, Group (B i)] [∀ i, TopologicalSpace (B i)] [∀ i, DiscreteTopology (B i)]
    [∀ i, MulDistribMulAction G (B i)] (f : ∀ i, Cocycle G (B i)) (g : G) :
    ∃ n ≠ 0, ∀ i, f i (g ^ n) = 1 := by
  -- The cocycles have finite image, so they agree at `g ^ m` and `g ^ n` for some `m < n`.
  obtain ⟨m, n, hmn, h⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun (n : ℕ) i ↦ f i (g ^ n)) (fun n i ↦ Set.mem_range_self (g ^ n))
    (Set.Finite.pi' fun i ↦ (isCompact_range (f i).continuous).finite_of_discrete)
  refine ⟨n - m, Nat.sub_ne_zero_of_lt hmn, fun i ↦ ?_⟩
  have hi : f i (g ^ m) = f i (g ^ m * g ^ (n - m)) := by
    rw [pow_mul_pow_sub g hmn.le]
    exact congrFun h i
  rw [(f i).apply_mul, left_eq_mul] at hi
  exact smul_left_cancel (g ^ m) (hi.trans (smul_one _).symm)

/-- The trivial cocycle `g ↦ 1`; its underlying crossed cocycle is the unit crossed cocycle
(`TauCeti.NonabelianH1.Cocycle.toCrossedCocycle_one`). -/
instance : One (Cocycle G A) :=
  ⟨⟨fun _ ↦ 1, continuous_const, fun g _ ↦ by simp⟩⟩

@[simp]
theorem one_apply (g : G) : (1 : Cocycle G A) g = 1 :=
  (rfl)

@[simp]
theorem toCrossedCocycle_one {α : G →* MulAut A} (hα : ∀ g a, α g a = g • a) :
    (1 : Cocycle G A).toCrossedCocycle hα = 1 :=
  CrossedCocycle.ext fun _ ↦ by simp

instance : Inhabited (Cocycle G A) :=
  ⟨1⟩

/-- The **cohomology relation** on cocycles: `f ≈ f'` when `f' g = a⁻¹ * f g * g • a` for one
`a : A` and all `g : G`. -/
instance setoid : Setoid (Cocycle G A) where
  r f f' := ∃ a : A, ∀ g, f' g = a⁻¹ * f g * g • a
  iseqv := by
    refine ⟨fun f ↦ ⟨1, fun g ↦ by simp⟩, ?_, ?_⟩
    · rintro f f' ⟨a, ha⟩
      exact ⟨a⁻¹, fun g ↦ by simp [ha, mul_assoc]⟩
    · rintro f f' f'' ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a * b, fun g ↦ by simp [ha, hb, mul_assoc, smul_mul']⟩

theorem equiv_iff {f f' : Cocycle G A} : f ≈ f' ↔ ∃ a : A, ∀ g, f' g = a⁻¹ * f g * g • a :=
  Iff.rfl

/-- If `n` acts trivially on `A` and the value at `n` of a cocycle is central, then each
cohomologous cocycle has the same value at `n`. -/
theorem apply_eq_of_equiv_of_mem_center {f f' : Cocycle G A} (h : f ≈ f') {n : G}
    (hn : ∀ a : A, n • a = a) (hf : f n ∈ Subgroup.center A) : f' n = f n := by
  obtain ⟨a, ha⟩ := equiv_iff.1 h
  rw [ha, hn, mul_assoc, ← Subgroup.mem_center_iff.1 hf a, inv_mul_cancel_left]

/-- If the value of a cocycle at `n` is central and the conjugate `w n w⁻¹` acts trivially, then the
value at `w n w⁻¹` is the translate by `w` of the value at `n`. -/
theorem apply_conj_of_mem_center (f : Cocycle G A) (w : G) {n : G}
    (hn : ∀ a : A, (w * n * w⁻¹) • a = a) (hf : f n ∈ Subgroup.center A) :
    f (w * n * w⁻¹) = w • f n := by
  have hc (b : A) : b * w • f n = w • f n * b := by
    simpa [smul_mul'] using congrArg (w • ·) (Subgroup.mem_center_iff.1 hf (w⁻¹ • b))
  refine mul_right_cancel (b := f w) ?_
  calc f (w * n * w⁻¹) * f w = f (w * n * w⁻¹ * w) := by rw [f.apply_mul (w * n * w⁻¹) w, hn]
    _ = f w * w • f n := by rw [inv_mul_cancel_right, f.apply_mul]
    _ = w • f n * f w := hc _

section Twist

variable [ContinuousMul A] [ContinuousSMul G A]

/-- The **twist** `g ↦ a⁻¹ * f g * g • a` of a cocycle `f` by `a : A`, the action of `A` on
cocycles whose orbits are the cohomology classes. Its underlying crossed cocycle is the gauge by
`a⁻¹` (`TauCeti.NonabelianH1.Cocycle.toCrossedCocycle_twist`). -/
def twist (f : Cocycle G A) (a : A) : Cocycle G A where
  toFun g := a⁻¹ * f g * g • a
  continuous_toFun := by fun_prop
  map_mul' g h := by
    -- The twist by `a` is pointwise the gauge by `a⁻¹`, whose crossed cocycle identity applies.
    have hgauge (x : G) : a⁻¹ * f x * x • a =
        (a⁻¹ • f.toCrossedCocycle toMulAut_apply_eq_smul) x := by
      rw [CrossedCocycle.smul_apply, coe_toCrossedCocycle, map_inv, inv_inv,
        toMulAut_apply_eq_smul]
    rw [hgauge, hgauge, hgauge, CrossedCocycle.apply_mul, toMulAut_apply_eq_smul]

@[simp]
theorem twist_apply (f : Cocycle G A) (a : A) (g : G) : f.twist a g = a⁻¹ * f g * g • a :=
  (rfl)

/-- The continuous coboundary `g ↦ u * (g • u)⁻¹` of `u : A`, obtained by twisting the
trivial cocycle by `u⁻¹`. Multiplication on `A` and the action of `G` are continuous. -/
def coboundary (u : A) : Cocycle G A :=
  (1 : Cocycle G A).twist u⁻¹

/-- The value of the coboundary of `u` at `g` is `u * (g • u)⁻¹`. -/
@[simp]
theorem coboundary_apply (u : A) (g : G) : coboundary u g = u * (g • u)⁻¹ := by
  calc
    coboundary u g = (u⁻¹)⁻¹ * (1 : Cocycle G A) g * g • u⁻¹ := by
      rw [coboundary, twist_apply]
    _ = u * (g • u)⁻¹ := by simp only [one_apply, inv_inv, mul_one, smul_inv']

/-- The crossed cocycle underlying a twist by `a` is the gauge by `a⁻¹`. -/
@[simp]
theorem toCrossedCocycle_twist {α : G →* MulAut A} (hα : ∀ g a, α g a = g • a)
    (f : Cocycle G A) (a : A) : (f.twist a).toCrossedCocycle hα = a⁻¹ • f.toCrossedCocycle hα :=
  CrossedCocycle.ext fun g ↦ by simp [hα, smul_inv']

@[simp]
theorem twist_one (f : Cocycle G A) : f.twist 1 = f :=
  toCrossedCocycle_injective toMulAut_apply_eq_smul <| by
    rw [toCrossedCocycle_twist, inv_one, one_smul]

theorem twist_twist (f : Cocycle G A) (a b : A) : (f.twist a).twist b = f.twist (a * b) :=
  toCrossedCocycle_injective toMulAut_apply_eq_smul <| by
    rw [toCrossedCocycle_twist, toCrossedCocycle_twist, toCrossedCocycle_twist, smul_smul,
      mul_inv_rev]

/-- Two cocycles are cohomologous exactly when one is a twist of the other. -/
theorem equiv_iff_exists_twist_eq {f f' : Cocycle G A} : f ≈ f' ↔ ∃ a : A, f.twist a = f' := by
  simp only [equiv_iff, Cocycle.ext_iff, twist_apply, eq_comm]

theorem equiv_twist (f : Cocycle G A) (a : A) : f ≈ f.twist a :=
  equiv_iff_exists_twist_eq.mpr ⟨a, rfl⟩

end Twist

end Cocycle

end NonabelianH1

/-- The **continuous nonabelian first cohomology** `H¹(G, A)`: continuous `1`-cocycles of `G` with
values in `A`, up to the cohomology relation. It is a pointed set, with base point the class of
the trivial cocycle. -/
def NonabelianH1 : Type _ :=
  Quotient (NonabelianH1.Cocycle.setoid (G := G) (A := A))

namespace NonabelianH1

variable {G A}

/-- The cohomology class of a cocycle. -/
def mk (f : Cocycle G A) : NonabelianH1 G A :=
  Quotient.mk _ f

theorem mk_surjective : Function.Surjective (mk : Cocycle G A → NonabelianH1 G A) :=
  Quotient.mk_surjective

/-- For `G` and `A` finite there are finitely many cocycles of `G` with values in `A`. -/
instance Cocycle.instFinite [Finite G] [Finite A] : Finite (Cocycle G A) :=
  FunLike.finite _

/-- For `G` and `A` finite, `H¹(G, A)` is finite. -/
instance instFinite [Finite G] [Finite A] : Finite (NonabelianH1 G A) :=
  Finite.of_surjective mk mk_surjective

@[elab_as_elim]
theorem induction_on {motive : NonabelianH1 G A → Prop} (c : NonabelianH1 G A)
    (mk : ∀ f : Cocycle G A, motive (mk f)) : motive c :=
  Quotient.inductionOn c mk

/-- Two cocycles have the same class exactly when they are cohomologous. -/
theorem mk_eq_mk_iff {f f' : Cocycle G A} :
    mk f = mk f' ↔ ∃ a : A, ∀ g, f' g = a⁻¹ * f g * g • a :=
  Quotient.eq

/-- Define a function on continuous nonabelian cohomology by a function on cocycles that is
constant on gauge classes. -/
def lift {B : Sort*} (f : Cocycle G A → B) (hf : ∀ c d, c ≈ d → f c = f d) :
    NonabelianH1 G A → B :=
  Quotient.lift f hf

@[simp]
theorem lift_mk {B : Sort*} (f : Cocycle G A → B) (hf : ∀ c d, c ≈ d → f c = f d)
    (c : Cocycle G A) : lift f hf (mk c) = f c :=
  (rfl)

/-- The base point of `H¹(G, A)`, the class of the trivial cocycle. -/
instance : One (NonabelianH1 G A) :=
  ⟨mk 1⟩

instance : Inhabited (NonabelianH1 G A) :=
  ⟨1⟩

theorem one_def : (1 : NonabelianH1 G A) = mk 1 :=
  (rfl)

@[simp]
theorem mk_one : mk (1 : Cocycle G A) = 1 :=
  (rfl)

/-- The class of a cocycle is the base point exactly when the cocycle is a **coboundary**
`g ↦ a⁻¹ * g • a`. -/
theorem mk_eq_one_iff {f : Cocycle G A} : mk f = 1 ↔ ∃ a : A, ∀ g, f g = a⁻¹ * g • a := by
  rw [one_def, eq_comm, mk_eq_mk_iff]
  simp only [Cocycle.one_apply, mul_one]

/-- A twisted cocycle has the same class. -/
@[simp]
theorem mk_twist [ContinuousMul A] [ContinuousSMul G A] (f : Cocycle G A) (a : A) :
    mk (f.twist a) = mk f :=
  (Quotient.sound (f.equiv_twist a)).symm

/-- The continuous coboundary of `u` represents the base point of `NonabelianH1 G A`. -/
@[simp]
theorem mk_coboundary [ContinuousMul A] [ContinuousSMul G A] (u : A) :
    mk (Cocycle.coboundary u : Cocycle G A) = 1 := by
  rw [Cocycle.coboundary, mk_twist, mk_one]

section Map

variable {G' A' : Type*} [Group G'] [TopologicalSpace G'] [Group A'] [TopologicalSpace A']
  [MulDistribMulAction G' A']

/-- The cocycle `φ ∘ f ∘ ψ` induced by a **compatible pair** `(ψ, φ)`: continuous homomorphisms
`ψ : G' →ₜ* G` and `φ : A →ₜ* A'` with `φ (ψ g • a) = g • φ a`. -/
def Cocycle.map (ψ : G' →ₜ* G) (φ : A →ₜ* A') (h : ∀ (g : G') (a : A), φ (ψ g • a) = g • φ a)
    (f : Cocycle G A) : Cocycle G' A' where
  toFun g := φ (f (ψ g))
  continuous_toFun := by fun_prop
  map_mul' g g' := by rw [_root_.map_mul, f.apply_mul, _root_.map_mul, h]

@[simp]
theorem Cocycle.map_apply (ψ : G' →ₜ* G) (φ : A →ₜ* A')
    (h : ∀ (g : G') (a : A), φ (ψ g • a) = g • φ a) (f : Cocycle G A) (g : G') :
    f.map ψ φ h g = φ (f (ψ g)) :=
  (rfl)

/-- A compatible pair sends the trivial cocycle to the trivial cocycle. -/
@[simp]
theorem Cocycle.map_one (ψ : G' →ₜ* G) (φ : A →ₜ* A')
    (h : ∀ (g : G') (a : A), φ (ψ g • a) = g • φ a) :
    (1 : Cocycle G A).map ψ φ h = 1 := by
  ext
  simp

/-- The identity pair preserves every cocycle. -/
@[simp]
theorem Cocycle.map_id (f : Cocycle G A) :
    f.map (ContinuousMonoidHom.id G) (ContinuousMonoidHom.id A) (fun _ _ ↦ rfl) = f :=
  Cocycle.ext fun _ ↦ rfl

/-- Mapping a cocycle twice agrees with mapping along the composite compatible pair. -/
theorem Cocycle.map_map {G'' A'' : Type*} [Group G''] [TopologicalSpace G''] [Group A'']
    [TopologicalSpace A''] [MulDistribMulAction G'' A''] (f : Cocycle G A)
    (ψ : G' →ₜ* G) (φ : A →ₜ* A') (h : ∀ (g : G') (a : A), φ (ψ g • a) = g • φ a)
    (ψ' : G'' →ₜ* G') (φ' : A' →ₜ* A'')
    (h' : ∀ (g : G'') (a : A'), φ' (ψ' g • a) = g • φ' a) :
    (f.map ψ φ h).map ψ' φ' h' =
      f.map (ψ.comp ψ') (φ'.comp φ) (fun g a ↦ by simp [h, h']) := by
  ext
  simp

/-- The map `H¹(G, A) → H¹(G', A')` induced by a compatible pair `(ψ, φ)`. -/
def map (ψ : G' →ₜ* G) (φ : A →ₜ* A') (h : ∀ (g : G') (a : A), φ (ψ g • a) = g • φ a) :
    NonabelianH1 G A → NonabelianH1 G' A' :=
  Quotient.map (Cocycle.map ψ φ h) fun _ _ ⟨a, ha⟩ ↦
    ⟨φ a, fun g ↦ by simp [ha, h]⟩

@[simp]
theorem map_mk (ψ : G' →ₜ* G) (φ : A →ₜ* A') (h : ∀ (g : G') (a : A), φ (ψ g • a) = g • φ a)
    (f : Cocycle G A) : map ψ φ h (mk f) = mk (f.map ψ φ h) :=
  (rfl)

/-- The map induced by a compatible pair preserves the base point. -/
@[simp]
theorem map_one (ψ : G' →ₜ* G) (φ : A →ₜ* A') (h : ∀ (g : G') (a : A), φ (ψ g • a) = g • φ a) :
    map ψ φ h 1 = 1 := by
  rw [one_def, map_mk, Cocycle.map_one, mk_one]

/-- The identity pair induces the identity. -/
@[simp]
theorem map_id :
    map (ContinuousMonoidHom.id G) (ContinuousMonoidHom.id A) (fun _ _ ↦ rfl) =
      (id : NonabelianH1 G A → NonabelianH1 G A) := by
  funext c
  induction c using induction_on with | mk f =>
  exact (map_mk _ _ _ f).trans (congrArg mk (Cocycle.map_id f))

/-- The maps induced by compatible pairs compose. -/
theorem map_map {G'' A'' : Type*} [Group G''] [TopologicalSpace G''] [Group A'']
    [TopologicalSpace A''] [MulDistribMulAction G'' A''] (ψ : G' →ₜ* G) (φ : A →ₜ* A')
    (h : ∀ (g : G') (a : A), φ (ψ g • a) = g • φ a) (ψ' : G'' →ₜ* G') (φ' : A' →ₜ* A'')
    (h' : ∀ (g : G'') (a : A'), φ' (ψ' g • a) = g • φ' a) (c : NonabelianH1 G A) :
    map ψ' φ' h' (map ψ φ h c) =
      map (ψ.comp ψ') (φ'.comp φ) (fun g a ↦ by simp [h, h']) c := by
  induction c using induction_on
  simpa only [map_mk] using congrArg mk (Cocycle.map_map _ ψ φ h ψ' φ' h')

/-- If `ψ ∘ ψ'` and `φ' ∘ φ` are identities, then the map induced by `(ψ', φ')` is a left inverse
of the map induced by `(ψ, φ)`. -/
theorem map_leftInverse {ψ : G' →ₜ* G} {φ : A →ₜ* A'}
    (h : ∀ (g : G') (a : A), φ (ψ g • a) = g • φ a) {ψ' : G →ₜ* G'} {φ' : A' →ₜ* A}
    (h' : ∀ (g : G) (a : A'), φ' (ψ' g • a) = g • φ' a) (hψ : Function.LeftInverse ψ ψ')
    (hφ : Function.LeftInverse φ' φ) :
    Function.LeftInverse (map ψ' φ' h') (map ψ φ h) := fun x ↦ by
  induction x using induction_on with | mk f =>
  simp only [map_mk]
  exact congrArg mk (Cocycle.ext fun g ↦ by simp [hψ g, hφ (f g)])

/-- The bijection `H¹(G, A) ≃ H¹(G', A')` induced by a bijection of cocycles that preserves and
reflects the cohomology relation. -/
def congr (e : Cocycle G A ≃ Cocycle G' A') (he : ∀ f f' : Cocycle G A, f ≈ f' ↔ e f ≈ e f') :
    NonabelianH1 G A ≃ NonabelianH1 G' A' :=
  Quotient.congr e he

@[simp]
theorem congr_mk (e : Cocycle G A ≃ Cocycle G' A') (he : ∀ f f' : Cocycle G A, f ≈ f' ↔ e f ≈ e f')
    (f : Cocycle G A) : congr e he (mk f) = mk (e f) :=
  (rfl)

@[simp]
theorem congr_symm_mk (e : Cocycle G A ≃ Cocycle G' A')
    (he : ∀ f f' : Cocycle G A, f ≈ f' ↔ e f ≈ e f') (f : Cocycle G' A') :
    (congr e he).symm (mk f) = mk (e.symm f) :=
  (rfl)

end Map

section Gauge

open _root_.MulAction

variable [ContinuousMul A] [ContinuousSMul G A]

/-- The left gauge action, with inverse parameter relative to `Cocycle.twist`. -/
instance : MulAction A (Cocycle G A) where
  smul a c := c.twist a⁻¹
  one_smul c := (congrArg c.twist inv_one).trans c.twist_one
  mul_smul a b c := (congrArg c.twist (mul_inv_rev a b)).trans (c.twist_twist b⁻¹ a⁻¹).symm

/-- The gauge by `a` is the twist by `a⁻¹`. -/
theorem Cocycle.smul_def (a : A) (c : Cocycle G A) : a • c = c.twist a⁻¹ :=
  (rfl)

@[simp]
theorem Cocycle.smul_apply (a : A) (c : Cocycle G A) (g : G) :
    (a • c) g = a * c g * (g • a)⁻¹ := by
  simp [smul_def, smul_inv']

/-- Two cocycles have the same class exactly when a gauge carries the first to the second. -/
theorem mk_eq_mk_iff_exists_smul_eq {c d : Cocycle G A} :
    mk c = mk d ↔ ∃ a : A, a • c = d := by
  rw [mk_eq_mk_iff, ← Cocycle.equiv_iff, Cocycle.equiv_iff_exists_twist_eq]
  simp only [Cocycle.smul_def]
  exact (Equiv.inv A).exists_congr_left

/-- The cohomology relation is the orbit relation of the gauge action. -/
theorem Cocycle.setoid_eq_orbitRel :
    (Cocycle.setoid (G := G) (A := A)) = orbitRel A (Cocycle G A) := by
  refine Setoid.ext fun c d ↦ ?_
  rw [orbitRel_apply, mem_orbit_iff, ← mk_eq_mk_iff_exists_smul_eq, eq_comm, mk_eq_mk_iff]
  exact Cocycle.equiv_iff

@[simp]
theorem mk_smul (a : A) (c : Cocycle G A) : mk (a • c) = mk c := by
  rw [Cocycle.smul_def, mk_twist]

/-- Compatible pairs carry gauges to gauges under the coefficient homomorphism. -/
@[simp]
theorem Cocycle.map_smul {G' B : Type*} [Group G'] [TopologicalSpace G'] [Group B]
    [TopologicalSpace B] [MulDistribMulAction G' B] [ContinuousMul B] [ContinuousSMul G' B]
    (ψ : G' →ₜ* G) (φ : A →ₜ* B) (h : ∀ (g : G') (a : A), φ (ψ g • a) = g • φ a)
    (a : A) (c : Cocycle G A) : (a • c).map ψ φ h = φ a • c.map ψ φ h := by
  ext
  simp [h]

end Gauge

/-- An ambient twist between kernel-valued cocycles projects to an invariant. The pointwise
hypothesis uses the parameter convention of `mk_eq_mk_iff` and needs no continuity of the
operations on `U`. -/
theorem apply_mem_fixedPoints_of_twist {U V : Type*} [Group U] [TopologicalSpace U]
    [MulDistribMulAction G U] [Group V] [MulDistribMulAction G V]
    {i : A →ₜ* U} {p : U →* V} {c d : Cocycle G A} {x : U}
    (hp : ∀ (g : G) (u : U), p (g • u) = g • p u)
    (hpi : ∀ a, p (i a) = 1) (hx : ∀ g, i (d g) = x⁻¹ * i (c g) * g • x) :
    p x ∈ FixedPoints.subgroup G V := by
  refine (FixedPoints.mem_subgroup _ _ _).mpr fun g ↦ ?_
  symm
  simpa [hp, hpi, inv_mul_eq_one] using (congrArg p (hx g)).symm

section MapEquiv

variable {A' : Type*} [Group A'] [TopologicalSpace A'] [MulDistribMulAction G A']
  (e : A ≃ₜ* A') (he : ∀ (g : G) (a : A), e (g • a) = g • e a)

/-- An equivariant isomorphism of topological coefficient groups `e : A ≃ₜ* A'` identifies the
cocycles with values in `A` with those with values in `A'`, by composition with `e`. -/
def Cocycle.mapEquiv : Cocycle G A ≃ Cocycle G A' where
  toFun := Cocycle.map (ContinuousMonoidHom.id G) e.toContinuousMonoidHom he
  invFun := Cocycle.map (ContinuousMonoidHom.id G) e.symm.toContinuousMonoidHom fun g a ↦
    e.injective (by simp [he])
  left_inv f := Cocycle.ext fun g ↦ e.symm_apply_apply (f g)
  right_inv f := Cocycle.ext fun g ↦ e.apply_symm_apply (f g)

@[simp]
theorem Cocycle.mapEquiv_apply (f : Cocycle G A) (g : G) :
    Cocycle.mapEquiv e he f g = e (f g) :=
  (rfl)

@[simp]
theorem Cocycle.mapEquiv_symm_apply (f : Cocycle G A') (g : G) :
    (Cocycle.mapEquiv e he).symm f g = e.symm (f g) :=
  (rfl)

/-- The bijection `H¹(G, A) ≃ H¹(G, A')` induced by an equivariant isomorphism of topological
coefficient groups `e : A ≃ₜ* A'`. -/
def mapEquiv : NonabelianH1 G A ≃ NonabelianH1 G A' :=
  congr (Cocycle.mapEquiv e he) fun _ _ ↦
    ⟨fun ⟨a, ha⟩ ↦ ⟨e a, fun g ↦ by simp [ha, he]⟩,
      fun ⟨a, ha⟩ ↦ ⟨e.symm a, fun g ↦ e.injective (by simpa [he] using ha g)⟩⟩

@[simp]
theorem mapEquiv_mk (f : Cocycle G A) : mapEquiv e he (mk f) = mk (Cocycle.mapEquiv e he f) :=
  (rfl)

@[simp]
theorem mapEquiv_symm_mk (f : Cocycle G A') :
    (mapEquiv e he).symm (mk f) = mk ((Cocycle.mapEquiv e he).symm f) :=
  (rfl)

/-- The bijection induced by a coefficient isomorphism preserves the base point. -/
@[simp]
theorem mapEquiv_one : mapEquiv e he 1 = 1 := by
  rw [one_def, mapEquiv_mk]
  exact congrArg mk (Cocycle.ext fun _ ↦ by simp)

@[simp]
theorem mapEquiv_symm_one : (mapEquiv e he).symm 1 = 1 :=
  (mapEquiv e he).symm_apply_eq.mpr (mapEquiv_one e he).symm

/-- A class is the base point exactly when its image under a coefficient isomorphism is. -/
@[simp]
theorem mapEquiv_eq_one_iff {c : NonabelianH1 G A} : mapEquiv e he c = 1 ↔ c = 1 := by
  rw [← mapEquiv_one e he, (mapEquiv e he).apply_eq_iff_eq]

end MapEquiv

section Lift

variable {A' : Type*} [Group A'] [TopologicalSpace A'] [MulDistribMulAction G A']

/-- **Lifting along an embedding**: a cocycle `f` of `A'` whose values lie in the range of a
`G`-equivariant topological embedding `φ : A →ₜ* A'` is the image under `φ` of a cocycle of `A`,
unique by `TauCeti.NonabelianH1.Cocycle.liftOfMemRange_map`. The equivariance of `φ` is stated as
the compatibility of the pair `(ContinuousMonoidHom.id G, φ)`, the form taken by
`TauCeti.NonabelianH1.Cocycle.map`. -/
noncomputable def Cocycle.liftOfMemRange (φ : A →ₜ* A') (hφ : Topology.IsEmbedding φ)
    (h : ∀ (g : G) (a : A), φ (ContinuousMonoidHom.id G g • a) = g • φ a) (f : Cocycle G A')
    (hf : ∀ g, f g ∈ Set.range φ) : Cocycle G A where
  toFun g := (Set.mem_range.mp (hf g)).choose
  continuous_toFun := hφ.continuous_iff.mpr <| by
    simpa only [Function.comp_def, fun g ↦ (Set.mem_range.mp (hf g)).choose_spec] using
      f.continuous
  map_mul' g g' := hφ.injective <| by
    have hspec (g : G) : φ (Set.mem_range.mp (hf g)).choose = f g :=
      (Set.mem_range.mp (hf g)).choose_spec
    have hφg : ∀ a, φ (g • a) = g • φ a := h g
    simp only [map_mul, hφg, hspec]
    exact f.apply_mul g g'

/-- The lift of a cocycle maps back to it pointwise. -/
@[simp]
theorem Cocycle.apply_liftOfMemRange (φ : A →ₜ* A') (hφ : Topology.IsEmbedding φ)
    (h : ∀ (g : G) (a : A), φ (ContinuousMonoidHom.id G g • a) = g • φ a) (f : Cocycle G A')
    (hf : ∀ g, f g ∈ Set.range φ) (g : G) : φ (f.liftOfMemRange φ hφ h hf g) = f g :=
  (Set.mem_range.mp (hf g)).choose_spec

/-- Mapping the lift of a cocycle along the embedding recovers the cocycle. -/
@[simp]
theorem Cocycle.map_liftOfMemRange (φ : A →ₜ* A') (hφ : Topology.IsEmbedding φ)
    (h : ∀ (g : G) (a : A), φ (ContinuousMonoidHom.id G g • a) = g • φ a) (f : Cocycle G A')
    (hf : ∀ g, f g ∈ Set.range φ) :
    (f.liftOfMemRange φ hφ h hf).map (ContinuousMonoidHom.id G) φ h = f :=
  ext fun g ↦ by simp

/-- Lifting the image of a cocycle along the embedding recovers the cocycle. -/
@[simp]
theorem Cocycle.liftOfMemRange_map (φ : A →ₜ* A') (hφ : Topology.IsEmbedding φ)
    (h : ∀ (g : G) (a : A), φ (ContinuousMonoidHom.id G g • a) = g • φ a) (f : Cocycle G A)
    (hf : ∀ g, f.map (ContinuousMonoidHom.id G) φ h g ∈ Set.range φ) :
    (f.map (ContinuousMonoidHom.id G) φ h).liftOfMemRange φ hφ h hf = f :=
  ext fun g ↦ hφ.injective (by simp)

end Lift

section Res

/-- **Restriction** `H¹(G, A) → H¹(S, A)` to a subgroup `S`, carrying the subspace topology: the
map induced by the inclusion of `S` and the identity of `A`. -/
def res (S : Subgroup G) : NonabelianH1 G A → NonabelianH1 S A :=
  map (ContinuousMonoidHom.subgroupSubtype S) (ContinuousMonoidHom.id A)
    (fun s a ↦ by simp [Subgroup.smul_def])

/-- Restriction restricts a representing cocycle. -/
theorem res_mk (S : Subgroup G) (f : Cocycle G A) :
    res S (mk f) =
      mk (f.map (ContinuousMonoidHom.subgroupSubtype S) (ContinuousMonoidHom.id A)
        (fun s a ↦ by simp [Subgroup.smul_def])) :=
  map_mk _ _ _ f

/-- If the class of `f` restricts to the base point of `H¹(S, A)`, then `f` takes the value `1`
at each element of `S` that acts trivially on `A`. -/
theorem Cocycle.apply_eq_one_of_res_eq_one {S : Subgroup G} {f : Cocycle G A}
    (h : res S (NonabelianH1.mk f) = 1) {s : G} (hs : s ∈ S) (hsA : ∀ a : A, s • a = a) :
    f s = 1 := by
  rw [res_mk, mk_eq_one_iff] at h
  obtain ⟨a, ha⟩ := h
  simpa [hsA] using ha ⟨s, hs⟩

/-- Restriction preserves the base point. -/
@[simp]
theorem res_one (S : Subgroup G) : res S (1 : NonabelianH1 G A) = 1 :=
  map_one _ _ _

end Res

end NonabelianH1

end TauCeti
