/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Identities of cocycles

Facts about cocycles in the sense of Mathlib's unbundled `groupCohomology.IsCocycle₁`,
`groupCohomology.IsCocycle₂` and `groupCohomology.IsMulCocycle₁`, which need no topology and no
representation:

* `groupCohomology.smul_apply_inv_mul_mul_of_isCocycle₁`: conjugating the argument by `k` and
  then acting by `k` adds `m • f k - f k` to the value at `m`, for any scalar multiplication of
  `G` on `M`: `k • f (k⁻¹ * m * k) = m • f k - f k + f m`.
* `groupCohomology.IsCocycle₁.apply_commutatorElement_of_apply_eq_zero`: the value at `⁅g, z⁆`
  for a `1`-cocycle vanishing at `z`.
* `groupCohomology.smul_zero_of_isCocycle₁`: an action admitting a `1`-cocycle fixes `0`.
* `groupCohomology.IsMulCocycle₁.pow`: pointwise powers of multiplicative `1`-cocycles are
  multiplicative `1`-cocycles.
* `TauCeti.GroupCohomology.d0`, `TauCeti.GroupCohomology.d1`, `TauCeti.GroupCohomology.d2`:
  the inhomogeneous differentials on unbundled cochains (`M →+ (G → M)`, `(G → M) →+ (G × G → M)`,
  `(G × G → M) →+ (G × G × G → M)`), together with `d1_comp_d0`, `d2_comp_d1`, and their
  identifications with `groupCohomology.IsCocycle₁` and `groupCohomology.IsCocycle₂`.
* `groupCohomology.IsCocycle₁.add` and `groupCohomology.IsCoboundary₁.isCocycle₁`: `1`-cocycles
  are closed under addition, and `1`-coboundaries are `1`-cocycles, for a distributive action.
* `groupCohomology.IsCocycle₂.add`, `groupCohomology.IsCocycle₂.neg`,
  `groupCohomology.IsCocycle₂.sub`, and `groupCohomology.IsCoboundary₂.isCocycle₂`: `2`-cocycles
  are closed under addition, negation, and subtraction, and `2`-coboundaries are `2`-cocycles, for
  a distributive scalar multiplication.
* `groupCohomology.zeroLocus`: the zero locus `{g | f g = 0}` is a subgroup of `G`, for any group
  action (not necessarily distributive) admitting the cocycle. As a set it is `f ⁻¹' {0}`
  (`groupCohomology.coe_zeroLocus`). `GroupCohomology/Cocycle/Topology.lean` shows it is closed
  when `f` is continuous into a `T1` space, and deduces that such an `f` vanishing on a
  topological generating set vanishes everywhere.
* `groupCohomology.IsCocycle₁.conj`: for a `G`-module `M`, a `1`-cocycle `c` on a subgroup `H`
  conjugates to the `1`-cocycle `x ↦ g • c (g⁻¹ * x * g)` on `g H g⁻¹`, and its zero locus is
  conjugated by `g` (`groupCohomology.map_subtype_zeroLocus_conj`).

* `TauCeti.isCocycle₁_ext_of_forall_mem_zpowers`: a one-cocycle on a cyclic group is
  determined by its value at a generator.
* `TauCeti.isCocycle₂_ext_of_forall_mem_zpowers`: a two-cocycle on a cyclic group is
  determined by its values with the generator as second argument.
* `TauCeti.sum_smul_apply_eq_zero_of_isCocycle₁`: on a finite group, the group norm kills
  every value of a one-cocycle.
* `TauCeti.smul_sum_apply_eq_of_isCocycle₂`: on a finite group, the sum `∑ x, f (x, g)` of a
  `2`-cocycle is `G`-invariant.
* `TauCeti.apply_mem_span_range_of_cocycle`: if `z (g * h) = z g + σ g (z h)` for `O`-linear
  endomorphisms `σ g`, each `σ g` sends the span of the values of `z` into itself.

For the bundled one-cocycles `groupCohomology.cocycles₁ A` of a representation `A`:

* `groupCohomology.cocycles₁_map_mul` and `groupCohomology.cocycles₁_apply_inv`: the cocycle
  identity `f (g * h) = ρ g (f h) + f g` and the inverse formula `f g⁻¹ = -ρ g⁻¹ (f g)`.
* `groupCohomology.cocycles₁_ext_of_closure_eq_top`: a one-cocycle is determined by its values
  on a generating set; `groupCohomology.cocycles₁_list_prod_eq_zero`: it vanishes on a product of
  elements at which it vanishes. Hence `Z¹(G, A)` is a finite module when `G` is finitely
  generated and `A` is a finite module over a Noetherian ring (an instance).
* `groupCohomology.cocycles₁_apply_inv_mul_inv_mul_mul`: the value of a one-cocycle at a
  commutator `a⁻¹ b⁻¹ a b`, given by the Fox derivatives of the commutator.
* `groupCohomology.cocycles₁_apply_mem_coinvariantsKer_of_mem_commutator`: modulo the coinvariant
  kernel a one-cocycle is a homomorphism, so it takes values in the coinvariant kernel on the
  commutator subgroup.
* `groupCohomology.exists_forall_apply_smul_eq_iff`: for a `G`-set `X`, a one-cocycle is the
  defect `F (g • x) - ρ g (F x)` of a function `F : X → A` iff it is a coboundary on every
  stabiliser. This is the cusp term of the boundary exact sequence of modular symbols.

Continuous cohomology uses the conjugation identity in the five-term sequence and in
transgression, and the cyclic-group facts in its first and second cohomology computations.
-/

public section

universe u v w

namespace TauCeti.GroupCohomology

section Degree0

/-! Degree `0` needs nothing of `G` but a distributive scalar action. -/

variable (G : Type u) (M : Type v) [AddCommGroup M] [DistribSMul G M]

/-- The degree-`0` differential `(d⁰ m) g = g • m - m`. -/
@[expose]
def d0 : M →+ (G → M) where
  toFun m := fun g => g • m - m
  map_zero' := by ext g; simp
  map_add' m m' := by ext g; simp only [Pi.add_apply, smul_add]; abel

variable {G M}

/-- The defining formula for `d⁰`. -/
@[simp]
theorem d0_apply (m : M) (g : G) : d0 G M m g = g • m - m := (rfl)

/-- An equivariant additive map commutes with the degree-`0` differential. -/
theorem map_d0_apply {N : Type w} [AddCommGroup N] [DistribSMul G N] (φ : M →+ N)
    (hφ : ∀ (g : G) (m : M), φ (g • m) = g • φ m) (m : M) (g : G) :
    φ (d0 G M m g) = d0 G N (φ m) g := by
  simp only [d0_apply, map_sub, hφ]

end Degree0

section CocycleConditions

/-! The higher differentials and the cocycle conditions they cut out need a multiplication on `G`
and no more, which is the level at which Mathlib states `groupCohomology.IsCocycle₁` and
`IsCocycle₂`. -/

variable (G : Type u) [Mul G] (M : Type v) [AddCommGroup M] [DistribSMul G M]

/-- The degree-`1` differential `(d¹ f) (g, h) = g • f h - f (g * h) + f g`. -/
@[expose]
def d1 : (G → M) →+ (G × G → M) where
  toFun f := fun q => q.1 • f q.2 - f (q.1 * q.2) + f q.1
  map_zero' := by ext q; simp
  map_add' f f' := by ext q; simp only [Pi.add_apply, smul_add]; abel

/-- The degree-`2` differential
`(d² f) (g, h, j) = g • f (h, j) - f (g * h, j) + f (g, h * j) - f (g, h)`. -/
@[expose]
def d2 : (G × G → M) →+ (G × G × G → M) where
  toFun f := fun q => q.1 • f (q.2.1, q.2.2) - f (q.1 * q.2.1, q.2.2) + f (q.1, q.2.1 * q.2.2)
    - f (q.1, q.2.1)
  map_zero' := by ext q; simp
  map_add' f f' := by ext q; simp only [Pi.add_apply, smul_add]; abel

variable {G M}

/-- The defining formula for `d¹`. -/
@[simp]
theorem d1_apply (f : G → M) (g h : G) : d1 G M f (g, h) = g • f h - f (g * h) + f g := (rfl)

/-- An equivariant additive map commutes with the degree-`1` differential. -/
theorem map_d1_apply {N : Type w} [AddCommGroup N] [DistribSMul G N] (φ : M →+ N)
    (hφ : ∀ (g : G) (m : M), φ (g • m) = g • φ m) (f : G → M) (g h : G) :
    φ (d1 G M f (g, h)) = d1 G N (fun x => φ (f x)) (g, h) := by
  simp only [d1_apply, map_add, map_sub, hφ]

/-- The defining formula for `d²`. -/
@[simp]
theorem d2_apply (f : G × G → M) (g h j : G) :
    d2 G M f (g, h, j) = g • f (h, j) - f (g * h, j) + f (g, h * j) - f (g, h) := (rfl)

/-- A `1`-cochain is killed by `d¹` exactly when it is a `1`-cocycle. -/
@[simp]
theorem d1_apply_eq_zero_iff {f : G → M} :
    d1 G M f = 0 ↔ _root_.groupCohomology.IsCocycle₁ f := by
  simp only [funext_iff, Prod.forall, _root_.groupCohomology.IsCocycle₁, d1_apply, Pi.zero_apply]
  exact forall₂_congr fun g h => by rw [sub_add_eq_add_sub, sub_eq_zero, eq_comm]

/-- A `2`-cochain is killed by `d²` exactly when it is a `2`-cocycle. -/
@[simp]
theorem d2_apply_eq_zero_iff {f : G × G → M} :
    d2 G M f = 0 ↔ _root_.groupCohomology.IsCocycle₂ f := by
  simp only [funext_iff, Prod.forall, _root_.groupCohomology.IsCocycle₂, d2_apply, Pi.zero_apply]
  refine forall₃_congr fun g h j => ?_
  rw [← sub_eq_zero (a := f (g * h, j) + f (g, h)), ← neg_eq_zero]
  exact Eq.congr_left (by abel)

end CocycleConditions

section ComplexDegreeZero

/-! `d¹ ∘ d⁰ = 0` needs only an associative scalar action, without a unit or associativity
of the multiplication on `G`. -/

variable (G : Type u) [Mul G] (M : Type v) [AddCommGroup M] [DistribSMul G M]
  [IsScalarTower G G M]

/-- `d¹ ∘ d⁰ = 0`. -/
theorem d1_comp_d0 : (d1 G M).comp (d0 G M) = 0 := by
  refine AddMonoidHom.ext fun m => funext fun q => ?_
  obtain ⟨g, h⟩ := q
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, d1_apply, d0_apply,
    AddMonoidHom.zero_apply, Pi.zero_apply, smul_sub, ← smul_assoc, smul_eq_mul]
  abel

variable {G M}

/-- `d¹ ∘ d⁰ = 0`, evaluated at a `0`-cochain. -/
@[simp]
theorem d1_comp_d0_apply (m : M) : d1 G M (d0 G M m) = 0 :=
  DFunLike.congr_fun (d1_comp_d0 G M) m

end ComplexDegreeZero

section ComplexDegreeOne

/-! `d² ∘ d¹ = 0` additionally needs associativity of the multiplication on `G`. -/

variable (G : Type u) [Semigroup G] (M : Type v) [AddCommGroup M] [DistribSMul G M]
  [IsScalarTower G G M]

/-- `d² ∘ d¹ = 0`. -/
theorem d2_comp_d1 : (d2 G M).comp (d1 G M) = 0 := by
  refine AddMonoidHom.ext fun f => funext fun q => ?_
  obtain ⟨g, h, j⟩ := q
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, d2_apply, d1_apply,
    AddMonoidHom.zero_apply, Pi.zero_apply, smul_sub, smul_add, ← smul_assoc, smul_eq_mul,
    mul_assoc]
  abel

variable {G M}

/-- `d² ∘ d¹ = 0`, evaluated at a `1`-cochain. -/
@[simp]
theorem d2_comp_d1_apply (f : G → M) : d2 G M (d1 G M f) = 0 :=
  DFunLike.congr_fun (d2_comp_d1 G M) f

end ComplexDegreeOne

end TauCeti.GroupCohomology

namespace groupCohomology

open scoped commutatorElement

/-- Conjugating the argument of a `1`-cocycle by `k` and then acting by `k` adds `m • c k - c k`
to its value at `m`: `k • c (k⁻¹ * m * k) = m • c k - c k + c m`. Only a scalar multiplication
of `G` on `M` is needed, not an action. -/
theorem smul_apply_inv_mul_mul_of_isCocycle₁ {G M : Type*} [Group G] [AddCommGroup M] [SMul G M]
    {c : G → M} (hc : IsCocycle₁ c) (k m : G) :
    k • c (k⁻¹ * m * k) = m • c k - c k + c m := by
  have hmul : k * (k⁻¹ * m * k) = m * k := by group
  have h := hc k (k⁻¹ * m * k)
  rw [hmul, hc m k] at h
  rw [eq_sub_of_add_eq h.symm]
  abel

/-- If `c z = 0`, the value of a one-cocycle at `⁅g, z⁆` is the difference between `c g` and
its translate by the conjugate `g * z * g⁻¹`. The scalar multiplication need only preserve zero. -/
theorem IsCocycle₁.apply_commutatorElement_of_apply_eq_zero {G M : Type*} [Group G] [AddCommGroup M]
    [SMulZeroClass G M] {c : G → M} (hc : IsCocycle₁ c) {z : G} (hz : c z = 0) (g : G) :
    c ⁅g, z⁆ = c g - (g * z * g⁻¹) • c g := by
  have hconj : c (g * z * g⁻¹) = c ⁅g, z⁆ := by
    simpa only [MulAut.conj_apply, hc ⁅g, z⁆ z, hz, smul_zero, zero_add] using
      congrArg c (conj_eq_commutatorElement_mul (g₁ := g) (g₂ := z))
  have h := hc (g * z * g⁻¹) g
  simp only [inv_mul_cancel_right, hc g z, hz, smul_zero, zero_add, hconj] at h
  exact eq_sub_of_add_eq ((add_comm _ _).trans h.symm)

/-- A monoid action on an additive group that admits a `1`-cocycle fixes `0`. -/
theorem smul_zero_of_isCocycle₁ {G M : Type*} [Monoid G] [AddCommGroup M] [MulAction G M]
    {f : G → M} (hf : IsCocycle₁ f) (g : G) : g • (0 : M) = 0 := by
  simpa only [mul_one, map_one_of_isCocycle₁ hf, right_eq_add] using hf g 1

/-- A pointwise power of a multiplicative `1`-cocycle is a multiplicative `1`-cocycle. -/
theorem IsMulCocycle₁.pow {G M : Type*} [Monoid G] [CommGroup M] [MulDistribMulAction G M]
    {f : G → M} (hf : IsMulCocycle₁ f) (n : ℕ) : IsMulCocycle₁ (f ^ n) := fun g h => by
  simp only [Pi.pow_apply, hf g h, mul_pow, smul_pow']

/-- The sum of two `1`-cocycles is a `1`-cocycle. -/
theorem IsCocycle₁.add {G M : Type*} [Mul G] [AddCommGroup M] [DistribSMul G M] {f f' : G → M}
    (hf : IsCocycle₁ f) (hf' : IsCocycle₁ f') : IsCocycle₁ (f + f') := fun g h => by
  simp only [Pi.add_apply, hf g h, hf' g h, smul_add]
  abel

/-- A `1`-coboundary `g ↦ g • x - x` is a `1`-cocycle. -/
theorem IsCoboundary₁.isCocycle₁ {G M : Type*} [Monoid G] [AddCommGroup M]
    [DistribMulAction G M] {f : G → M} (hf : IsCoboundary₁ f) : IsCocycle₁ f := by
  obtain ⟨x, hx⟩ := hf
  intro g h
  rw [← hx, ← hx, ← hx, smul_sub, mul_smul]
  abel

/-- The sum of two `2`-cocycles is a `2`-cocycle. -/
theorem IsCocycle₂.add {G M : Type*} [Mul G] [AddCommGroup M] [DistribSMul G M] {f f' : G × G → M}
    (hf : IsCocycle₂ f) (hf' : IsCocycle₂ f') : IsCocycle₂ (f + f') := by
  rw [← TauCeti.GroupCohomology.d2_apply_eq_zero_iff] at hf hf' ⊢
  rw [map_add, hf, hf', zero_add]

/-- The negation of a `2`-cocycle is a `2`-cocycle. -/
theorem IsCocycle₂.neg {G M : Type*} [Mul G] [AddCommGroup M] [DistribSMul G M] {f : G × G → M}
    (hf : IsCocycle₂ f) : IsCocycle₂ (-f) := by
  rw [← TauCeti.GroupCohomology.d2_apply_eq_zero_iff] at hf ⊢
  rw [map_neg, hf, neg_zero]

/-- The difference of two `2`-cocycles is a `2`-cocycle. -/
theorem IsCocycle₂.sub {G M : Type*} [Mul G] [AddCommGroup M] [DistribSMul G M] {f f' : G × G → M}
    (hf : IsCocycle₂ f) (hf' : IsCocycle₂ f') : IsCocycle₂ (f - f') := by
  rw [← TauCeti.GroupCohomology.d2_apply_eq_zero_iff] at hf hf' ⊢
  rw [map_sub, hf, hf', sub_zero]

/-- A `2`-coboundary `(g, h) ↦ g • c h - c (g * h) + c g` is a `2`-cocycle. -/
theorem IsCoboundary₂.isCocycle₂ {G M : Type*} [Semigroup G] [AddCommGroup M]
    [DistribSMul G M] [IsScalarTower G G M] {f : G × G → M} (hf : IsCoboundary₂ f) :
    IsCocycle₂ f := by
  obtain ⟨c, hc⟩ := hf
  have hcf : TauCeti.GroupCohomology.d1 G M c = f := funext fun ⟨g, h⟩ ↦ hc g h
  rw [← hcf]
  exact TauCeti.GroupCohomology.d2_apply_eq_zero_iff.1
    (TauCeti.GroupCohomology.d2_comp_d1_apply c)

variable {G M : Type*} [Group G] [AddCommGroup M] [MulAction G M]

/-- **The zero locus of a `1`-cocycle**, `{g | f g = 0}`, as a subgroup of `G`, for any group
action (not necessarily distributive). -/
def zeroLocus {f : G → M} (hf : IsCocycle₁ f) : Subgroup G where
  carrier := {g | f g = 0}
  one_mem' := map_one_of_isCocycle₁ hf
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq] at hg hh ⊢
    rw [hf g h, hg, hh, smul_zero_of_isCocycle₁ hf, add_zero]
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at hg ⊢
    have h := map_inv_of_isCocycle₁ hf g
    rwa [hg, neg_zero, ← smul_zero_of_isCocycle₁ hf g, smul_left_cancel_iff] at h

/-- An element lies in the zero locus of a `1`-cocycle exactly when the cocycle vanishes there. -/
@[simp]
theorem mem_zeroLocus {f : G → M} (hf : IsCocycle₁ f) {g : G} : g ∈ zeroLocus hf ↔ f g = 0 :=
  Iff.rfl

/-- The zero locus of a `1`-cocycle is the preimage of `0`. -/
@[simp]
theorem coe_zeroLocus {f : G → M} (hf : IsCocycle₁ f) : (zeroLocus hf : Set G) = f ⁻¹' {0} :=
  (rfl)

section Conj

open scoped Pointwise

variable {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M] {H : Subgroup G}

/-- Conjugating a `1`-cocycle `c` on a subgroup `H` by `g` gives a `1`-cocycle on `g H g⁻¹`,
namely `x ↦ g • c (g⁻¹ * x * g)`; the subgroups act on `M` by restriction. -/
theorem IsCocycle₁.conj {c : H → M} (hc : IsCocycle₁ c) (g : G) :
    IsCocycle₁ fun x : ↥(MulAut.conj g • H) =>
      g • c ((Subgroup.equivSMul (MulAut.conj g) H).symm x) := by
  intro x y
  dsimp only
  rw [map_mul, hc, smul_add, Subgroup.smul_def, Subgroup.smul_def, smul_smul, smul_smul,
    Subgroup.equivSMul_symm_apply_coe (MulAut.conj g) H x]
  simp only [MulAut.smul_def, MulAut.conj_inv_apply]
  group

/-- The zero locus of the conjugate `x ↦ g • c (g⁻¹ * x * g)` of a `1`-cocycle on `H`, viewed
in `G`, is the conjugate by `g` of the zero locus of `c`. -/
@[simp]
theorem map_subtype_zeroLocus_conj {c : H → M} (hc : IsCocycle₁ c) (g : G) :
    (zeroLocus (hc.conj g)).map (MulAut.conj g • H).subtype =
      MulAut.conj g • (zeroLocus hc).map H.subtype := by
  ext x
  simp only [Subgroup.mem_map, mem_zeroLocus, smul_eq_zero_iff_eq,
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.coe_subtype]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, hy, Subgroup.equivSMul_symm_apply_coe (MulAut.conj g) H y⟩
  · rintro ⟨z, hz, hzx⟩
    refine ⟨Subgroup.equivSMul _ H z, by simpa using hz, ?_⟩
    rw [Subgroup.equivSMul_apply_coe, hzx, smul_inv_smul]

end Conj

/-! ### One-cocycles of a representation -/

section Rep

variable {k G : Type u} [CommRing k] [Group G] {A : Rep.{w} k G}

/-- The cocycle identity `f (g * h) = ρ g (f h) + f g` of a one-cocycle of a representation. -/
theorem cocycles₁_map_mul (f : cocycles₁ A) (g h : G) : f (g * h) = A.ρ g (f h) + f g :=
  (mem_cocycles₁_iff (f : G → A)).1 f.property g h

/-- The value of a one-cocycle at an inverse, `f g⁻¹ = -ρ g⁻¹ (f g)`. -/
theorem cocycles₁_apply_inv (f : cocycles₁ A) (g : G) : f g⁻¹ = -A.ρ g⁻¹ (f g) := by
  rw [← map_neg, ← cocycles₁_map_inv f g, Representation.inv_self_apply]

/-- **A one-cocycle is determined by its values on a generating set.** -/
theorem cocycles₁_ext_of_closure_eq_top {s : Set G} (hs : Subgroup.closure s = ⊤)
    {f f' : cocycles₁ A} (h : ∀ g ∈ s, f g = f' g) : f = f' := by
  ext g
  induction hs.ge (Subgroup.mem_top g) using Subgroup.closure_induction with
  | mem g hg => exact h g hg
  | one => simp
  | mul g g' _ _ hg hg' => rw [cocycles₁_map_mul, cocycles₁_map_mul f', hg, hg']
  | inv g _ hg => rw [cocycles₁_apply_inv, cocycles₁_apply_inv f', hg]

/-- **The one-cocycles of a finitely generated group are finite.** For a finite module `A` over
a Noetherian ring, evaluation on a finite generating set `S` embeds `Z¹(G, A)` into `S → A`. -/
instance [IsNoetherianRing k] [Group.FG G] [Module.Finite k A] : Module.Finite k (cocycles₁ A) := by
  obtain ⟨S, hS, hfin⟩ := Group.fg_iff.1 ‹Group.FG G›
  have := hfin.to_subtype
  let ev : cocycles₁ A →ₗ[k] (S → A) :=
    { toFun f x := f x
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact Module.Finite.of_injective ev fun f f' h ↦
    cocycles₁_ext_of_closure_eq_top hS fun g hg ↦ congrFun h ⟨g, hg⟩

/-- A one-cocycle vanishing at every element of a list vanishes at its product. -/
theorem cocycles₁_list_prod_eq_zero (f : cocycles₁ A) {l : List G} (hl : ∀ x ∈ l, f x = 0) :
    f l.prod = 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.prod_cons, cocycles₁_map_mul, ih fun y hy ↦ hl y (List.mem_cons_of_mem x hy),
      hl x List.mem_cons_self, map_zero, add_zero]

/-- **The value of a one-cocycle at a commutator.** For the commutator `a⁻¹ * b⁻¹ * a * b`, the
cocycle identity gives
`f (a⁻¹ b⁻¹ a b) = (ρ (a⁻¹ b⁻¹) - ρ a⁻¹) (f a) + (ρ (a⁻¹ b⁻¹ a) - ρ (a⁻¹ b⁻¹)) (f b)`, the Fox
derivatives of the commutator applied to the values at `a` and `b`. -/
theorem cocycles₁_apply_inv_mul_inv_mul_mul (f : cocycles₁ A) (a b : G) :
    f (a⁻¹ * b⁻¹ * a * b) = A.ρ (a⁻¹ * b⁻¹) (f a) - A.ρ a⁻¹ (f a) +
      (A.ρ (a⁻¹ * b⁻¹ * a) (f b) - A.ρ (a⁻¹ * b⁻¹) (f b)) := by
  rw [cocycles₁_map_mul, cocycles₁_map_mul, cocycles₁_map_mul, cocycles₁_apply_inv f a,
    cocycles₁_apply_inv f b]
  simp only [map_neg, map_mul, mul_apply_eq_comp]
  abel

/-- **A one-cocycle takes values in the coinvariant kernel on the commutator subgroup.** Modulo
the coinvariant kernel the cocycle identity reads `f (g * h) = f h + f g`, so `f` becomes a
homomorphism to an abelian group, which kills commutators. -/
theorem cocycles₁_apply_mem_coinvariantsKer_of_mem_commutator (f : cocycles₁ A) {g : G}
    (hg : g ∈ commutator G) : f g ∈ Representation.Coinvariants.ker A.ρ := by
  let φ : G →* Multiplicative (Representation.Coinvariants A.ρ) :=
    { toFun g := .ofAdd (Representation.Coinvariants.mk A.ρ (f g))
      map_one' := by simp
      map_mul' g h := by
        rw [cocycles₁_map_mul]
        simp [← ofAdd_add, add_comm] }
  have hle : commutator G ≤ φ.ker := Group.Abelianization.commutator_le_ker φ
  have := hle hg
  rw [MonoidHom.mem_ker] at this
  exact (Representation.Coinvariants.mk_eq_zero _).1 (by simpa [φ] using this)

/-- **A one-cocycle is the defect of a function on a `G`-set exactly when it splits on every
stabiliser.** For a `G`-set `X`, a one-cocycle `f` satisfies `F (g • x) = ρ g (F x) + f g` for some
function `F : X → A` iff for every `x : X` the restriction of `f` to the stabiliser of `x` is a
coboundary `g ↦ ρ g v - v`. Given such `v`, the function `F` is built orbitwise from a chosen
representative `r` of each orbit: `F (g • r) = f g - ρ g v_r`. This is the cusp-term argument of
G. Wiese, *Computational arithmetic of modular forms*, Proposition 4.14. -/
theorem exists_forall_apply_smul_eq_iff {X : Type*} [MulAction G X] (f : cocycles₁ A) :
    (∃ F : X → A, ∀ (g : G) (x : X), F (g • x) = A.ρ g (F x) + f g) ↔
      ∀ x : X, ∃ v : A, ∀ g ∈ MulAction.stabilizer G x, A.ρ g v - v = f g := by
  constructor
  · -- On the stabiliser of `x` the defect equation reads `f g = ρ g (-F x) - (-F x)`.
    rintro ⟨F, hF⟩ x
    refine ⟨-F x, fun g hg ↦ ?_⟩
    have := hF g x
    rw [MulAction.mem_stabilizer_iff.1 hg] at this
    rw [map_neg, neg_sub_neg]
    exact sub_eq_of_eq_add' this
  · intro h
    choose v hv using h
    -- Two elements moving `y` to the same point give the same value of `g ↦ f g - ρ g v_y`.
    have key {a b : G} {y : X} (hab : a • y = b • y) :
        f b - A.ρ b (v y) = f a - A.ρ a (v y) := by
      have hmem : a⁻¹ * b ∈ MulAction.stabilizer G y := by
        rw [MulAction.mem_stabilizer_iff, mul_smul, ← hab, inv_smul_smul]
      have hb : f b = A.ρ a (f (a⁻¹ * b)) + f a := by
        rw [← cocycles₁_map_mul, mul_inv_cancel_left]
      rw [hb, ← hv y _ hmem, map_sub, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
      abel
    -- An element `γ x` moving the representative of the orbit of `x` to `x`.
    choose γ hγ using fun x : X ↦
      TauCeti.MulAction.exists_smul_out_eq (G := G) (y := x) rfl
    refine ⟨fun x ↦ f (γ x) - A.ρ (γ x) (v (⟦x⟧ : MulAction.orbitRel.Quotient G X).out),
      fun g x ↦ ?_⟩
    have hmove : (g * γ x) • (⟦g • x⟧ : MulAction.orbitRel.Quotient G X).out =
        γ (g • x) • (⟦g • x⟧ : MulAction.orbitRel.Quotient G X).out := by
      rw [hγ, MulAction.orbitRel.Quotient.quotient_smul_eq, mul_smul, hγ]
    beta_reduce
    rw [key hmove, MulAction.orbitRel.Quotient.quotient_smul_eq, cocycles₁_map_mul, map_mul,
      mul_apply_eq_comp, map_sub]
    abel

end Rep

end groupCohomology

namespace TauCeti

section Span

variable {G O M : Type*} [Mul G] [Ring O] [AddCommGroup M] [Module O M]

/-- **The span of the values of a cocycle is stable.** If `z : G → M` satisfies
`z (g * h) = z g + σ g (z h)` for linear maps `σ g`, then every `σ g` maps the span of the values
of `z` into itself, since `σ g (z h) = z (g * h) - z g`. -/
theorem apply_mem_span_range_of_cocycle {σ : G → Module.End O M} {z : G → M}
    (hz : ∀ g h, z (g * h) = z g + σ g (z h)) (g : G) {m : M}
    (hm : m ∈ Submodule.span O (Set.range z)) : σ g m ∈ Submodule.span O (Set.range z) := by
  induction hm using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨h, rfl⟩ := hx
    have : σ g (z h) = z (g * h) - z g := by
      rw [hz]
      abel
    rw [this]
    exact sub_mem (Submodule.subset_span (Set.mem_range_self _))
      (Submodule.subset_span (Set.mem_range_self _))
  | zero => simp
  | add _ _ _ _ hx hy => simpa using Submodule.add_mem _ hx hy
  | smul r _ _ hx => simpa using Submodule.smul_mem _ r hx

end Span

open _root_.groupCohomology

variable {G M : Type*} [Group G] [AddCommGroup M] [MulAction G M]

/-- Two one-cocycles on a cyclic group agree if they agree at a generator. No finiteness or
continuity hypothesis is needed, and the action need not be distributive. -/
theorem isCocycle₁_ext_of_forall_mem_zpowers {f f' : G → M} (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (hf : IsCocycle₁ f) (hf' : IsCocycle₁ f')
    (h : f g = f' g) : f = f' := by
  let S : Subgroup G :=
    { carrier := {x | f x = f' x}
      one_mem' := (map_one_of_isCocycle₁ hf).trans (map_one_of_isCocycle₁ hf').symm
      mul_mem' := by
        intro x y hx hy
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [hf x y, hf' x y, hx, hy]
      inv_mem' := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        rw [← smul_left_cancel_iff x]
        rw [map_inv_of_isCocycle₁ hf, map_inv_of_isCocycle₁ hf', hx] }
  have hle : Subgroup.zpowers g ≤ S := Subgroup.zpowers_le.mpr h
  funext x
  exact hle (hg x)

/-- Two `2`-cocycles on a cyclic group agree if they agree whenever the second argument is a
generator. No finiteness or continuity hypothesis is needed, and the action need not be
distributive. -/
theorem isCocycle₂_ext_of_forall_mem_zpowers {f f' : G × G → M} (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (hf : IsCocycle₂ f) (hf' : IsCocycle₂ f')
    (h : ∀ x : G, f (x, g) = f' (x, g)) : f = f' := by
  have h11 : f (1, 1) = f' (1, 1) := by
    rw [← map_one_fst_of_isCocycle₂ hf g, ← map_one_fst_of_isCocycle₂ hf' g]
    exact h 1
  have hone (x : G) : f (x, 1) = f' (x, 1) := by
    rw [map_one_snd_of_isCocycle₂ hf, map_one_snd_of_isCocycle₂ hf', h11]
  let S : Subgroup G :=
    { carrier := {y | ∀ x : G, f (x, y) = f' (x, y)}
      one_mem' := hone
      mul_mem' := by
        intro y z hy hz x
        have hmul := hf x y z
        rw [hz (x * y), hy x, hz y] at hmul
        exact add_left_cancel (hmul.symm.trans (hf' x y z))
      inv_mem' := by
        intro y hy x
        have hinv := hf x y⁻¹ y
        have hinv' := hf' x y⁻¹ y
        rw [inv_mul_cancel] at hinv hinv'
        rw [hy (x * y⁻¹), hy y⁻¹, hone x] at hinv
        exact add_left_cancel (hinv.trans hinv'.symm) }
  have hle : Subgroup.zpowers g ≤ S := Subgroup.zpowers_le.mpr h
  funext ⟨x, y⟩
  exact hle (hg y) x

omit [MulAction G M] in
/-- The value of a one-cocycle on a finite group lies in the kernel of the group norm.
This holds at every group element, not just at a cyclic generator. Even associativity and
distributivity of the scalar multiplication are unnecessary for this identity. -/
theorem sum_smul_apply_eq_zero_of_isCocycle₁ [SMul G M] [Fintype G] {f : G → M}
    (g : G) (hf : IsCocycle₁ f) : ∑ x : G, x • f g = 0 := by
  have hsum : (∑ x : G, f x) = (∑ x : G, x • f g) + ∑ x : G, f x := by
    calc
      (∑ x : G, f x) = ∑ x : G, f (x * g) :=
        (Fintype.sum_bijective _ (Group.mulRight_bijective g) _ _ (fun _ ↦ rfl)).symm
      _ = _ := by simp only [hf _ _, Finset.sum_add_distrib]
  exact (add_right_cancel (hsum.symm.trans (zero_add _).symm))

omit [MulAction G M] in
/-- The sum over the first argument of a `2`-cocycle on a finite group is `G`-invariant. -/
theorem smul_sum_apply_eq_of_isCocycle₂ [DistribSMul G M] [Fintype G] (g : G)
    {f : G × G → M} (hf : IsCocycle₂ f) (y : G) :
    y • ∑ x : G, f (x, g) = ∑ x : G, f (x, g) := by
  calc
    y • ∑ x : G, f (x, g) = ∑ x : G, y • f (x, g) := Finset.smul_sum
    _ = ∑ x : G, (f (y * x, g) + f (y, x) - f (y, x * g)) :=
      Finset.sum_congr rfl fun x _ ↦ (eq_sub_iff_add_eq.2 (hf y x g).symm)
    _ = (∑ x : G, f (y * x, g)) + (∑ x : G, f (y, x)) - ∑ x : G, f (y, x * g) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = ∑ x : G, f (x, g) := by
      have h1 : ∑ x : G, f (y * x, g) = ∑ x : G, f (x, g) :=
        Equiv.sum_comp (Equiv.mulLeft y) (fun x ↦ f (x, g))
      have h2 : ∑ x : G, f (y, x * g) = ∑ x : G, f (y, x) :=
        Equiv.sum_comp (Equiv.mulRight g) (fun x ↦ f (y, x))
      rw [h1, h2, add_sub_cancel_right]

end TauCeti
