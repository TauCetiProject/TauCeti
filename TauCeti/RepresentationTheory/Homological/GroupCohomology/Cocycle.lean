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
* `groupCohomology.IsCocycle₁.smul_apply_eq_self_of_apply_eq_zero`: a `1`-cocycle vanishing at
  `γ` and at `φ⁻¹ * γ * φ` takes a value at `φ` fixed by `γ`.
* `groupCohomology.IsCocycle₁.apply_eq_zero_of_apply_conj_eq_zero`: a `1`-cocycle vanishing at
  `s⁻¹ * g * s` vanishes at `g` when `g` fixes its value at `s`.
* `groupCohomology.IsCocycle₁.apply_commutatorElement_of_apply_eq_zero`: the value at `⁅g, z⁆`
  for a `1`-cocycle vanishing at `z`.
* `groupCohomology.smul_zero_of_isCocycle₁`: an action admitting a `1`-cocycle fixes `0`.
* `groupCohomology.IsMulCocycle₁.pow`: pointwise powers of multiplicative `1`-cocycles are
  multiplicative `1`-cocycles.
* `groupCohomology.IsCocycle₁.add`, `groupCohomology.IsCocycle₁.neg`,
  `groupCohomology.IsCocycle₁.sub` and `groupCohomology.IsCoboundary₁.isCocycle₁`: `1`-cocycles
  are closed under addition, negation and subtraction, and `1`-coboundaries are `1`-cocycles, for
  a distributive action.
* `groupCohomology.IsCocycle₁.apply_pow`: the value of a `1`-cocycle at `g ^ n` is
  `f g + g • f g + ⋯ + g ^ (n - 1) • f g`, for any monoid action.
* `groupCohomology.IsCocycle₁.comp_mulHom`: precomposing a `1`-cocycle with a multiplicative
  homomorphism compatible with the actions gives a `1`-cocycle.
* `groupCohomology.IsCoboundary₁.apply_eq_of_forall_smul_eq`: a `1`-coboundary takes the same
  value at two elements acting alike.
* `groupCohomology.IsCocycle₁.apply_inv_eq_neg_of_smul_eq_self`,
  `groupCohomology.IsCocycle₁.apply_inv_eq_neg_of_apply_eq` and
  `groupCohomology.IsCocycle₁.apply_inv_eq_of_apply_eq_neg`: inverse evaluation formulas at an
  element `g'` with `c g' = ± c g`.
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
* `TauCeti.isCoboundary₁_of_forall_mem_zpowers`: a one-cocycle on a cyclic group is a
  coboundary if its value at a generator `g` is `g • z - z`.
* `TauCeti.isCocycle₂_ext_of_forall_mem_zpowers`: a two-cocycle on a cyclic group is
  determined by its values with the generator as second argument.
* `TauCeti.sum_smul_apply_eq_zero_of_isCocycle₁`: on a finite group, the group norm kills
  every value of a one-cocycle.
* `TauCeti.apply_mem_span_range_of_cocycle`: if `z (g * h) = z g + σ g (z h)` for `O`-linear
  endomorphisms `σ g`, each `σ g` sends the span of the values of `z` into itself.
* `TauCeti.cocycleRangeAction`: if `z (g * h) = z g + ρ g • z h` for a map `ρ : G → A` to a ring,
  not necessarily multiplicative, with `ρ 1` acting trivially, then `g ↦ ρ g` is an action of `G`
  on the span of the values of `z` (`TauCeti.coe_smul_cocycleRangeAction`), as `ρ (g * h)` acts
  there as `ρ g` after `ρ h` (`TauCeti.mul_smul_of_mem_span_range_of_cocycle`).

For the bundled one-cocycles `groupCohomology.cocycles₁ A` of a representation `A`:

* `groupCohomology.cocycles₁_map_mul` and `groupCohomology.cocycles₁_apply_inv`: the cocycle
  identity `f (g * h) = ρ g (f h) + f g` and the inverse formula `f g⁻¹ = -ρ g⁻¹ (f g)`.
* `groupCohomology.cocycles₁_map_inv_mul_mul`: the conjugation identity
  `ρ k (f (k⁻¹ * m * k)) = ρ m (f k) - f k + f m`.
* `groupCohomology.cocycles₁_ext_of_closure_eq_top`: a one-cocycle is determined by its values
  on a generating set; `groupCohomology.cocycles₁_list_prod_eq_zero`: it vanishes on a product of
  elements at which it vanishes; `groupCohomology.cocycles₁_prod_ofFn`: its value at a finite
  product, by the product rule.
* If `G` is finitely generated and `A` is a Noetherian `k`-module, then `Z¹(G, A)` is
  Noetherian. Its quotient `H¹(G, A)` is Noetherian whenever `Z¹(G, A)` is. These instances
  also give finite generation over `k`.
* `groupCohomology.cocycles₁_apply_inv_mul_inv_mul_mul`: the value of a one-cocycle at a
  commutator `a⁻¹ b⁻¹ a b`, given by the Fox derivatives of the commutator.
* `groupCohomology.cocycles₁_apply_mem_coinvariantsKer_of_mem_commutator`: modulo the coinvariant
  kernel a one-cocycle is a homomorphism, so it takes values in the coinvariant kernel on the
  commutator subgroup.
* `groupCohomology.exists_forall_apply_smul_eq_iff`: for a `G`-set `X`, a one-cocycle is the
  defect `F (g • x) - ρ g (F x)` of a function `F : X → A` iff it is a coboundary on every
  stabiliser. This is the cusp term of the boundary exact sequence of modular symbols.
* `groupCohomology.cocycles₁.affinePerm`: the affine action `v ↦ ρ g v + f g` of a one-cocycle
  `f`, as a homomorphism to the permutations of the representation, and
  `groupCohomology.d₀₁ToCocycles₁`, the coboundary of a vector as a one-cocycle.
* `groupCohomology.H1π_d₀₁ToCocycles₁` and `groupCohomology.H1π_sub_d₀₁ToCocycles₁`: a coboundary
  has class `0`, so subtracting one does not change the class of a cocycle;
  `groupCohomology.H1π_eq_zero_iff_exists_forall`: a cocycle has class `0` exactly when it is
  `g ↦ ρ g v - v` for some `v`.

Continuous cohomology uses the conjugation identity in the five-term sequence and in
transgression, and the cyclic-group facts in its first and second cohomology computations.
-/

public section

universe u w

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

/-- If a `1`-cocycle vanishes at `γ` and at `φ⁻¹ * γ * φ`, then `γ` fixes `c φ`. The scalar
multiplication need only preserve zero. -/
theorem IsCocycle₁.smul_apply_eq_self_of_apply_eq_zero {G M : Type*} [Group G] [AddCommGroup M]
    [SMulZeroClass G M] {c : G → M} (hc : IsCocycle₁ c) {γ φ : G}
    (hγ : c γ = 0) (hconj : c (φ⁻¹ * γ * φ) = 0) :
    γ • c φ = c φ := by
  have h := smul_apply_inv_mul_mul_of_isCocycle₁ hc φ γ
  rw [hconj, smul_zero, hγ, add_zero] at h
  exact sub_eq_zero.mp h.symm

/-- If a `1`-cocycle vanishes at `s⁻¹ * g * s` and `g` fixes `c s`, then `c g = 0`: vanishing is
transported along a conjugation that fixes the value at the conjugating element. The scalar
multiplication need only preserve zero. -/
theorem IsCocycle₁.apply_eq_zero_of_apply_conj_eq_zero {G M : Type*} [Group G] [AddCommGroup M]
    [SMulZeroClass G M] {c : G → M} (hc : IsCocycle₁ c) {g s : G}
    (hconj : c (s⁻¹ * g * s) = 0) (hg : g • c s = c s) : c g = 0 := by
  have h := smul_apply_inv_mul_mul_of_isCocycle₁ hc s g
  rw [hconj, smul_zero, hg, sub_self, zero_add] at h
  exact h.symm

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

/-- The value of a `1`-cocycle at a power: `f (g ^ n) = f g + g • f g + ⋯ + g ^ (n - 1) • f g`.
Unlike `Representation.apply_pow_of_apply_mul`, the action need not be linear or distributive. -/
theorem IsCocycle₁.apply_pow {G M : Type*} [Monoid G] [AddCommGroup M] [MulAction G M]
    {f : G → M} (hf : IsCocycle₁ f) (g : G) (n : ℕ) :
    f (g ^ n) = ∑ i ∈ Finset.range n, g ^ i • f g := by
  induction n with
  | zero => simp [map_one_of_isCocycle₁ hf]
  | succ n ih => rw [pow_succ, hf, ih, Finset.sum_range_succ, add_comm]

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

/-- The negation of a `1`-cocycle is a `1`-cocycle. -/
theorem IsCocycle₁.neg {G M : Type*} [Mul G] [AddCommGroup M] [DistribSMul G M] {f : G → M}
    (hf : IsCocycle₁ f) : IsCocycle₁ (-f) := fun g h => by
  simp only [Pi.neg_apply, hf g h, smul_neg, neg_add]

/-- The difference of two `1`-cocycles is a `1`-cocycle. -/
theorem IsCocycle₁.sub {G M : Type*} [Mul G] [AddCommGroup M] [DistribSMul G M] {f f' : G → M}
    (hf : IsCocycle₁ f) (hf' : IsCocycle₁ f') : IsCocycle₁ (f - f') := by
  simpa only [sub_eq_add_neg] using hf.add hf'.neg

/-- A `1`-coboundary `g ↦ g • x - x` is a `1`-cocycle. -/
theorem IsCoboundary₁.isCocycle₁ {G M : Type*} [Monoid G] [AddCommGroup M]
    [DistribMulAction G M] {f : G → M} (hf : IsCoboundary₁ f) : IsCocycle₁ f := by
  obtain ⟨x, hx⟩ := hf
  intro g h
  rw [← hx, ← hx, ← hx, smul_sub, mul_smul]
  abel

/-!
The following precomposition, coboundary and evaluation identities are adapted from
`src/New/Congruences/FirstOrder/TateTwistCocycles.lean` and
`src/New/Congruences/FirstOrder/EvenClasses.lean` of https://github.com/lsernau/grh-lean
(commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized to arbitrary `IsCocycle₁` and `IsCoboundary₁`.
-/

/-- Precomposing a `1`-cocycle with a multiplicative homomorphism `σ : H →ₙ* G` compatible with the
scalar multiplications yields a `1`-cocycle. -/
theorem IsCocycle₁.comp_mulHom {H G M : Type*} [Mul H] [Mul G] [AddCommGroup M]
    [SMul H M] [SMul G M] {c : G → M} (hc : IsCocycle₁ c) (σ : H →ₙ* G)
    (hσ : ∀ (h : H) (x : M), σ h • x = h • x) :
    IsCocycle₁ (c ∘ σ) := fun g h ↦ by
  simp only [Function.comp_apply, map_mul, hc (σ g) (σ h), hσ]

/-- A `1`-coboundary takes the same value at two elements `g'` and `g` that act alike on `M`. -/
theorem IsCoboundary₁.apply_eq_of_forall_smul_eq {G M : Type*} [AddCommGroup M] [SMul G M]
    {c : G → M} (hc : IsCoboundary₁ c) {g g' : G}
    (h : ∀ x : M, g' • x = g • x) :
    c g' = c g := by
  obtain ⟨x, hx⟩ := hc
  rw [← hx g', ← hx g, h x]

/-- If `g` fixes `c g`, then a `1`-cocycle `c` satisfies `c g⁻¹ = -c g`. This is the variant of
`map_inv_of_isCocycle₁` for the case where `g` fixes `c g`, with no `g •` on the left. -/
theorem IsCocycle₁.apply_inv_eq_neg_of_smul_eq_self {G M : Type*} [Group G] [AddCommGroup M]
    [MulAction G M] {c : G → M} (hc : IsCocycle₁ c) {g : G} (hg : g • c g = c g) :
    c g⁻¹ = -c g := by
  have hinv : g⁻¹ • c g = c g := by
    simpa [inv_smul_smul] using congrArg (g⁻¹ • ·) hg.symm
  have h := map_inv_of_isCocycle₁ hc g⁻¹
  rw [inv_inv, hinv] at h
  exact neg_eq_iff_eq_neg.1 h.symm

/-- For a `1`-cocycle `c` with `c g' = c g`, if `g'` fixes `c g`, then `c g'⁻¹ = -c g`. -/
theorem IsCocycle₁.apply_inv_eq_neg_of_apply_eq {G M : Type*} [Group G] [AddCommGroup M]
    [MulAction G M] {c : G → M} (hc : IsCocycle₁ c) {g g' : G}
    (heq : c g' = c g) (hfix : g' • c g = c g) :
    c g'⁻¹ = -c g := by
  rw [hc.apply_inv_eq_neg_of_smul_eq_self (by rw [heq, hfix]), heq]

/-- For a `1`-cocycle `c` with `c g' = -c g`, if `g'` fixes `c g`, then `c g'⁻¹ = c g`. -/
theorem IsCocycle₁.apply_inv_eq_of_apply_eq_neg {G M : Type*} [Group G] [AddCommGroup M]
    [MulAction G M] {c : G → M} (hc : IsCocycle₁ c) {g g' : G}
    (hneg : c g' = -c g) (hfix : g' • c g = c g) :
    c g'⁻¹ = c g := by
  have h := map_inv_of_isCocycle₁ hc g'
  rw [hneg, neg_neg, ← hfix] at h
  exact MulAction.injective g' h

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

@[simp]
theorem cocycles₁.coe_zero : ((0 : cocycles₁ A) : G → A) = 0 := (rfl)

@[simp]
theorem cocycles₁.coe_add (f f' : cocycles₁ A) : ((f + f' : cocycles₁ A) : G → A) = f + f' :=
  (rfl)

@[simp]
theorem cocycles₁.coe_neg (f : cocycles₁ A) : ((-f : cocycles₁ A) : G → A) = -f :=
  (rfl)

@[simp]
theorem cocycles₁.coe_smul (r : k) (f : cocycles₁ A) : ((r • f : cocycles₁ A) : G → A) = r • f :=
  (rfl)

/-- The cocycle identity `f (g * h) = ρ g (f h) + f g` of a one-cocycle of a representation. -/
theorem cocycles₁_map_mul (f : cocycles₁ A) (g h : G) : f (g * h) = A.ρ g (f h) + f g :=
  (mem_cocycles₁_iff (f : G → A)).1 f.property g h

/-- If `f` satisfies the cocycle identity for `ρ`, then
`f (g ^ n) = (1 + ρ g + ⋯ + ρ g ^ (n - 1)) (f g)`. -/
theorem _root_.Representation.apply_pow_of_apply_mul {k G V : Type*} [Semiring k] [Monoid G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) {f : G → V}
    (hf : ∀ g h, f (g * h) = ρ g (f h) + f g) (g : G) (n : ℕ) :
    f (g ^ n) = (∑ i ∈ Finset.range n, ρ g ^ i) (f g) := by
  -- Let `G` act on `V` through `ρ`, so that `g • v = ρ g v`.
  let : MulAction G V := MulAction.compHom V ρ
  have hsmul (g : G) (v : V) : g • v = ρ g v := by
    rw [MulAction.compHom_smul_def, Module.End.smul_def]
  have hf' : IsCocycle₁ f := fun g h ↦ by rw [hsmul]; exact hf g h
  rw [hf'.apply_pow g n, LinearMap.sum_apply]
  simp_rw [hsmul, map_pow]

/-- The value of a one-cocycle at a power: `f (g ^ n) = (1 + g + ⋯ + g ^ (n - 1)) (f g)`. -/
theorem cocycles₁_map_pow (f : cocycles₁ A) (g : G) (n : ℕ) :
    f (g ^ n) = (∑ i ∈ Finset.range n, A.ρ g ^ i) (f g) :=
  A.ρ.apply_pow_of_apply_mul (cocycles₁_map_mul f) g n

/-- Conjugating the argument of a one-cocycle by `k` and then acting by `k` adds
`ρ m (f k) - f k` to the value at `m`: `ρ k (f (k⁻¹ * m * k)) = ρ m (f k) - f k + f m`. -/
theorem cocycles₁_map_inv_mul_mul (f : cocycles₁ A) (k m : G) :
    A.ρ k (f (k⁻¹ * m * k)) = A.ρ m (f k) - f k + f m :=
  -- With `g • a` defined as `A.ρ g a`, `IsCocycle₁` is `cocycles₁_map_mul` and the conclusion of
  -- `smul_apply_inv_mul_mul_of_isCocycle₁` is this statement, both by unfolding the instance.
  letI : SMul G A := ⟨fun g a ↦ A.ρ g a⟩
  smul_apply_inv_mul_mul_of_isCocycle₁ (cocycles₁_map_mul f) k m

/-- The value of a one-cocycle at an inverse, `f g⁻¹ = -ρ g⁻¹ (f g)`. -/
theorem cocycles₁_apply_inv (f : cocycles₁ A) (g : G) : f g⁻¹ = -A.ρ g⁻¹ (f g) := by
  rw [← map_neg, ← cocycles₁_map_inv f g, Representation.inv_self_apply]

/-- The affine action `v ↦ ρ g v + f g` of a one-cocycle `f`, as a group homomorphism to the
permutations of `A`. The cocycle identity is exactly what makes it multiplicative, and `f` is
its translation part `g ↦ cocycles₁.affinePerm f g 0`. -/
def cocycles₁.affinePerm (f : cocycles₁ A) : G →* Equiv.Perm A where
  toFun g :=
    { toFun v := A.ρ g v + f g
      invFun v := A.ρ g⁻¹ (v - f g)
      left_inv v := by simp
      right_inv v := by simp }
  map_one' := Equiv.ext fun v ↦ by simp
  map_mul' g g' := Equiv.ext fun v ↦ by
    simp [Equiv.Perm.mul_apply, cocycles₁_map_mul, add_assoc]

@[simp]
theorem cocycles₁.affinePerm_apply (f : cocycles₁ A) (g : G) (v : A) :
    cocycles₁.affinePerm f g v = A.ρ g v + f g :=
  (rfl)

/-- The coboundary `g ↦ ρ g v - v` of a vector `v`, as a one-cocycle: the differential
`groupCohomology.d₀₁` with its codomain restricted to the one-cocycles. -/
def d₀₁ToCocycles₁ (A : Rep.{u} k G) : A →ₗ[k] cocycles₁ A :=
  (d₀₁ A).hom.codRestrict (cocycles₁ A) d₀₁_apply_mem_cocycles₁

theorem coe_d₀₁ToCocycles₁ {A : Rep.{u} k G} (v : A) : ⇑(d₀₁ToCocycles₁ A v) = (d₀₁ A).hom v :=
  (rfl)

@[simp]
theorem d₀₁ToCocycles₁_apply {A : Rep.{u} k G} (v : A) (g : G) :
    d₀₁ToCocycles₁ A v g = A.ρ g v - v :=
  (rfl)

/-- The class of the coboundary `g ↦ ρ g v - v` is `0`. -/
@[simp]
theorem H1π_d₀₁ToCocycles₁ {A : Rep.{u} k G} (v : A) : H1π A (d₀₁ToCocycles₁ A v) = 0 :=
  (H1π_eq_zero_iff _).2 ⟨v, (coe_d₀₁ToCocycles₁ v).symm⟩

/-- A one-cocycle `c` has class `0` exactly when `c g = ρ g v - v` for one `v` and every `g`. -/
theorem H1π_eq_zero_iff_exists_forall {A : Rep.{u} k G} (c : cocycles₁ A) :
    H1π A c = 0 ↔ ∃ v : A, ∀ g, A.ρ g v - v = c g := by
  refine ⟨fun h ↦ ?_, fun ⟨v, hv⟩ ↦
    (H1π_eq_zero_iff c).2 ⟨v, funext fun g ↦ (d₀₁_hom_apply A v g).trans (hv g)⟩⟩
  obtain ⟨v, hv⟩ := (H1π_eq_zero_iff c).1 h
  exact ⟨v, fun g ↦ (d₀₁_hom_apply A v g).symm.trans (congrFun hv g)⟩

/-- Subtracting a coboundary does not change the class of a cocycle. -/
theorem H1π_sub_d₀₁ToCocycles₁ {A : Rep.{u} k G} (c : cocycles₁ A) (v : A) :
    H1π A (c - d₀₁ToCocycles₁ A v) = H1π A c := by
  rw [map_sub, H1π_d₀₁ToCocycles₁, sub_zero]

/-- **A one-cocycle is determined by its values on a generating set.** -/
theorem cocycles₁_ext_of_closure_eq_top {s : Set G} (hs : Subgroup.closure s = ⊤)
    {f f' : cocycles₁ A} (h : ∀ g ∈ s, f g = f' g) : f = f' := by
  ext g
  induction hs.ge (Subgroup.mem_top g) using Subgroup.closure_induction with
  | mem g hg => exact h g hg
  | one => simp
  | mul g g' _ _ hg hg' => rw [cocycles₁_map_mul, cocycles₁_map_mul f', hg, hg']
  | inv g _ hg => rw [cocycles₁_apply_inv, cocycles₁_apply_inv f', hg]

/-- **Noetherianity of one-cocycles.** If `A` is a Noetherian `k`-module, evaluation on a
finite generating set `S` of `G` embeds `Z¹(G, A)` into the Noetherian `k`-module `S → A`. -/
instance [Group.FG G] [IsNoetherian k A] : IsNoetherian k (cocycles₁ A) := by
  obtain ⟨S, hS, hfin⟩ := Group.fg_iff.1 ‹Group.FG G›
  have := hfin.to_subtype
  let ev : cocycles₁ A →ₗ[k] (S → A) :=
    { toFun f x := f x
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact isNoetherian_of_injective ev fun f f' h ↦
    cocycles₁_ext_of_closure_eq_top hS fun g hg ↦ congrFun h ⟨g, hg⟩

/-- Every class in `H¹(G, A)` is the class of a one-cocycle: the projection
`Z¹(G, A) → H¹(G, A)` is surjective. -/
theorem H1π_surjective (A : Rep.{u} k G) : Function.Surjective (H1π A).hom :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

/-- **Noetherianity of first cohomology.** If `Z¹(G, A)` is a Noetherian `k`-module, then so
is its quotient `H¹(G, A)`. -/
instance {A : Rep.{u} k G} [IsNoetherian k (cocycles₁ A)] : IsNoetherian k (H1 A) :=
  isNoetherian_of_surjective (H1π A).hom (LinearMap.range_eq_top.mpr (H1π_surjective A))

/-- A one-cocycle vanishing at every element of a list vanishes at its product. -/
theorem cocycles₁_list_prod_eq_zero (f : cocycles₁ A) {l : List G} (hl : ∀ x ∈ l, f x = 0) :
    f l.prod = 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.prod_cons, cocycles₁_map_mul, ih fun y hy ↦ hl y (List.mem_cons_of_mem x hy),
      hl x List.mem_cons_self, map_zero, add_zero]

/-- **The product rule for one-cocycles**: `f (r₀ ⋯ rₙ₋₁) = ∑ᵢ (r₀ ⋯ rᵢ₋₁) • f rᵢ`. -/
theorem cocycles₁_prod_ofFn (f : cocycles₁ A) {n : ℕ} (r : Fin n → G) :
    f (List.ofFn r).prod = ∑ i : Fin n, A.ρ ((List.ofFn r).take i).prod (f (r i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, cocycles₁_map_mul, ih, Fin.sum_univ_succ, map_sum,
      add_comm]
    simp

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

private theorem sum_apply_sub_eq {E G M : Type u} [CommRing E] [Group G] [Fintype G]
    [AddCommGroup M] [Module E M] (ρ : Representation E G M) {f : G → M}
    (hf : ∀ g h, f (g * h) = ρ g (f h) + f g) (g : G) :
    ρ g (∑ x : G, f x) - ∑ x : G, f x = -(Nat.card G : E) • f g := by
  have h1 : ρ g (∑ x : G, f x) =
      ∑ x : G, f (g * x) - (Fintype.card G : E) • f g := by
    have hmap : ρ g (∑ x : G, f x) = ∑ x : G, ρ g (f x) := by
      rw [map_sum]
    have hsplit : (∑ x : G, f (g * x)) =
        (∑ x : G, ρ g (f x)) + (Fintype.card G : E) • f g := by
      calc
        ∑ x : G, f (g * x) = ∑ x : G, (ρ g (f x) + f g) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hf]
        _ = (∑ x : G, ρ g (f x)) + ∑ _ : G, f g := Finset.sum_add_distrib
        _ = (∑ x : G, ρ g (f x)) + (Fintype.card G : E) • f g := by
          congr 1
          rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
          exact (Nat.cast_smul_eq_nsmul E (Nat.card G) (f g)).symm
    rw [hmap, hsplit]
    abel
  have hsum_bijective : (∑ x : G, f (g * x)) = ∑ x : G, f x :=
    Fintype.sum_bijective _ (Group.mulLeft_bijective g) _ _ (fun _ => rfl)
  rw [h1, hsum_bijective, Nat.card_eq_fintype_card, neg_smul]
  abel

/-- A one-cocycle of a finite group whose order is invertible in the field of coefficients is a
coboundary; moreover the primitive can be chosen in any submodule containing the values of the
cocycle. -/
theorem exists_sub_eq_of_isCocycle₁_of_mem {E G M : Type u} [CommRing E] [Group G] [Finite G]
    [AddCommGroup M] [Module E M] (ρ : Representation E G M)
    (hcard : IsUnit (Nat.card G : E)) (W : Submodule E M) {f : G → M}
    (hf : ∀ g h, f (g * h) = ρ g (f h) + f g) (hfW : ∀ g, f g ∈ W) :
    ∃ v ∈ W, ∀ g : G, ρ g v - v = f g := by
  have : Fintype G := Fintype.ofFinite G
  let u : Eˣ := hcard.unit
  have hu : (u : E) = (Nat.card G : E) := hcard.unit_spec
  let v : M := -(((u⁻¹ : Eˣ) : E)) • ∑ x : G, f x
  have hvW : v ∈ W := by
    dsimp only [v]
    exact Submodule.smul_mem W (-(((u⁻¹ : Eˣ) : E)))
      (Submodule.sum_mem W fun x _ => hfW x)
  refine ⟨v, hvW, fun g => ?_⟩
  calc
    ρ g v - v = (-(((u⁻¹ : Eˣ) : E))) • (ρ g (∑ x : G, f x) - ∑ x : G, f x) := by
      simp only [v, map_smul, smul_sub]
    _ = (-(((u⁻¹ : Eˣ) : E))) • (-(Nat.card G : E) • f g) := by rw [sum_apply_sub_eq ρ hf]
    _ = ((((u⁻¹ : Eˣ) : E)) * (Nat.card G : E)) • f g := by
      rw [smul_smul]
      congr 1
      ring
    _ = f g := by
      rw [show (((u⁻¹ : Eˣ) : E) * (Nat.card G : E)) = 1 by
        rw [← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one]]
      simp

end groupCohomology

namespace TauCeti

/-!
The following inverse commutation identity is adapted from
`New.Selmer.inv_sub_one_smul_eq` in `src/New/Congruences/Selmer/Untied.lean` of
https://github.com/lsernau/grh-lean (commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

section Commutation

variable {A V : Type*} [Ring A] [AddCommGroup V] [Module A V]

/-- If `c` is a `ρ`-cocycle on a group `G`, `ρ φ⁻¹` commutes with `ρ γ`, and
`(ρ φ - 1) • c γ = (ρ γ - 1) • c φ`, then `(ρ φ⁻¹ - 1) • c γ = (ρ γ - 1) • c φ⁻¹`. -/
theorem inv_sub_one_smul_eq_of_commute {G : Type*} [Group G] {ρ : G →* A} {c : G → V}
    (hc : ∀ g h : G, c (g * h) = c g + ρ g • c h) {φ γ : G} (hcomm : Commute (ρ φ⁻¹) (ρ γ))
    (hrel : (ρ φ - 1) • c γ = (ρ γ - 1) • c φ) :
    (ρ φ⁻¹ - 1) • c γ = (ρ γ - 1) • c φ⁻¹ := by
  have hinv : ρ φ⁻¹ * ρ φ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hc1 : c 1 = 0 := by simpa using hc 1 1
  have hcinv : c φ⁻¹ = -(ρ φ⁻¹ • c φ) := by
    have h0 : 0 = c φ⁻¹ + ρ φ⁻¹ • c φ := by simpa [hc1] using hc φ⁻¹ φ
    exact eq_neg_of_add_eq_zero_left h0.symm
  have hcomm_sub : ρ φ⁻¹ * (ρ γ - 1) = (ρ γ - 1) * ρ φ⁻¹ := by
    rw [mul_sub, sub_mul, mul_one, one_mul, hcomm.eq]
  calc (ρ φ⁻¹ - 1) • c γ
      = -(ρ φ⁻¹ • ((ρ φ - 1) • c γ)) := by simp [sub_smul, smul_sub, ← mul_smul, hinv]
    _ = -(ρ φ⁻¹ • ((ρ γ - 1) • c φ)) := by rw [hrel]
    _ = (ρ γ - 1) • c φ⁻¹ := by
        rw [hcinv, smul_neg, ← mul_smul, hcomm_sub, mul_smul]

end Commutation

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

section SpanAction

variable {G A B : Type*} [Monoid G] [Ring A] [AddCommGroup B] [Module A B] {ρ : G → A}
  {z : G → B}

/-- On the span of the values of `z : G → B` with `z (g * h) = z g + ρ g • z h`, the element
`ρ (g * h)` acts as `ρ g` after `ρ h`, even when `ρ` is not multiplicative: both are additive and
agree on the values `z k`. -/
theorem mul_smul_of_mem_span_range_of_cocycle (hz : ∀ g h, z (g * h) = z g + ρ g • z h)
    (g h : G) {w : B} (hw : w ∈ Submodule.span ℤ (Set.range z)) :
    ρ (g * h) • w = ρ g • ρ h • w := by
  let σ (x : A) : B →ₗ[ℤ] B := (DistribSMul.toAddMonoidHom B x).toIntLinearMap
  refine LinearMap.eqOn_span (f := σ (ρ (g * h))) (g := σ (ρ g) ∘ₗ σ (ρ h)) ?_ hw
  rintro _ ⟨k, rfl⟩
  have h₁ := hz (g * h) k
  rw [mul_assoc, hz g (h * k), hz h k, smul_add, hz g h, add_assoc] at h₁
  simp only [σ, LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap,
    DistribSMul.toAddMonoidHom_apply]
  exact add_left_cancel (add_left_cancel h₁).symm

variable (ρ z) in
/-- **The action on the span of the values of a cocycle.** For `z : G → B` with
`z (g * h) = z g + ρ g • z h`, where `ρ : G → A` need not be multiplicative but `ρ 1` acts
trivially, `g` acts on the span of the values of `z` as `ρ g`
(`TauCeti.coe_smul_cocycleRangeAction`). -/
@[instance_reducible]
noncomputable def cocycleRangeAction (hρ : ∀ b : B, ρ 1 • b = b)
    (hz : ∀ g h, z (g * h) = z g + ρ g • z h) :
    DistribMulAction G (Submodule.span ℤ (Set.range z)) where
  smul g w := ⟨ρ g • (w : B), apply_mem_span_range_of_cocycle
    (σ := fun g ↦ (DistribSMul.toAddMonoidHom B (ρ g)).toIntLinearMap) hz g w.property⟩
  one_smul w := Subtype.ext (hρ w)
  mul_smul g h w := Subtype.ext (mul_smul_of_mem_span_range_of_cocycle hz g h w.property)
  smul_zero g := Subtype.ext (smul_zero (ρ g))
  smul_add g w w' := Subtype.ext (smul_add (ρ g) (w : B) w')

/-- Under `TauCeti.cocycleRangeAction`, `g` acts on the span of the values of `z` as `ρ g`. -/
theorem coe_smul_cocycleRangeAction (hρ : ∀ b : B, ρ 1 • b = b)
    (hz : ∀ g h, z (g * h) = z g + ρ g • z h) (g : G) (w : Submodule.span ℤ (Set.range z)) :
    letI := cocycleRangeAction ρ z hρ hz
    ((g • w : Submodule.span ℤ (Set.range z)) : B) = ρ g • (w : B) :=
  (rfl)

end SpanAction

open groupCohomology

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
/-- A one-cocycle on a cyclic group generated by `g` is a coboundary as soon as its value at `g`
has the form `g • z - z`. -/
theorem isCoboundary₁_of_forall_mem_zpowers [DistribMulAction G M] {f : G → M} (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (hf : IsCocycle₁ f) {z : M} (hz : f g = g • z - z) :
    IsCoboundary₁ f :=
  ⟨z, congrFun (isCocycle₁_ext_of_forall_mem_zpowers g hg
    (IsCoboundary₁.isCocycle₁ ⟨z, fun _ ↦ rfl⟩) hf hz.symm)⟩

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

end TauCeti
