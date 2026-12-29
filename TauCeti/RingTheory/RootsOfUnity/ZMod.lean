/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import Mathlib.Topology.Instances.AddCircle.Defs
import TauCeti.Algebra.AddCircle
import TauCeti.Data.ZMod.OrderOf
import TauCeti.Data.ZMod.Pow
import TauCeti.LinearAlgebra.TensorProduct.Cyclic

/-!
# `ℤ/k` and the `k`-th roots of unity

A primitive `k`-th root of unity in a commutative monoid generates the group `μ_k` of all `k`-th
roots of unity as soon as that group is cyclic (as it is over any domain), so `μ_k` has exactly `k`
elements and Mathlib's `zmodAddEquivOfGenerator` identifies `ℤ/k` with the whole of `μ_k`.

Mathlib has `IsPrimitiveRoot.zmodEquivZPowers`, which identifies `ℤ/k` with the powers of a
primitive root in a commutative ring, and proves that the powers exhaust `μ_k` over a domain
(`IsPrimitiveRoot.zpowers_eq`), but not the composite, which is what a consumer phrased in terms of
`μ_k` rather than a chosen generator needs.

Independently of any primitive root, `μ_k` of any commutative monoid is killed by `k`, so written
additively it is a `ZMod k`-module.

Conversely, `ℤ/n` written multiplicatively is itself a group of `n`-th roots of unity: `ofAdd 1` is
a primitive `n`-th root of unity, and the group is cyclic, so `Multiplicative (ZMod n)` has enough
`n`-th roots of unity in the sense of Mathlib's duality theory for finite abelian groups. This is
what lets that theory serve the groups killed by `n`, whose characters with values in `ℤ/n` are
their additive homomorphisms to `ZMod n`.

## Main results

* `TauCeti.nsmul_additive_rootsOfUnity_eq_zero`: `k` kills `μ_k`, written additively, so that it
  is a `ZMod k`-module.
* `TauCeti.ZMod.isPrimitiveRoot_ofAdd_one`: `ofAdd 1` is a primitive `n`-th root of unity in
  `Multiplicative (ZMod n)`.
* `TauCeti.instHasEnoughRootsOfUnityMultiplicativeZMod`: `Multiplicative (ZMod n)` has enough
  `n`-th roots of unity.
* `TauCeti.hasEnoughRootsOfUnity_multiplicative_zmod_exponent`: `Multiplicative (ZMod n)` has
  enough `e`-th roots of unity for the exponent `e` of any additive monoid killed by `n`.
* `TauCeti.hasEnoughRootsOfUnity_multiplicative_pi_zmod_exponent`: enough `n`-th roots of
  unity suffice for the exponent of any finite product of `ZMod n`.
* `HasEnoughRootsOfUnity.two_of_two_lt`: above level two, enough roots of unity for the exponent
  of `(ℤ/n)ˣ` include the square roots of unity.
* `HasEnoughRootsOfUnity.neZero_two_of_two_lt`: hence `2 ≠ 0` in such a domain.
* `HasEnoughRootsOfUnity.exists_orderOf_eq_forall_exists_pow_val`: with enough `n`-th roots of
  unity, `μ_n` has a generator `g` of order `n` and every element is `g ^ k.val`, `k : ZMod n`.
* `IsPrimitiveRoot.natCard_rootsOfUnity_of_isCyclic`: a cyclic `μ_k` containing a primitive `k`-th
  root has `k` elements.
* `IsPrimitiveRoot.finite_rootsOfUnity_of_isCyclic`: a cyclic `μ_k` with a primitive `k`-th root is
  finite.
* `IsPrimitiveRoot.zpowers_eq_of_isCyclic`: a primitive `k`-th root generates `μ_k` once `μ_k` is
  cyclic.
* `IsPrimitiveRoot.mem_zmultiples_ofMul_of_isCyclic`: the same generation statement in
  `Additive (μ_k)`.
* `IsPrimitiveRoot.exists_toRootsOfUnity_tmul_eq`: if `μ_k` is cyclic and `ζ` is a primitive `k`-th
  root of unity, then every element of `μ_k ⊗ N` is of the form `ζ ⊗ a`.
* `IsPrimitiveRoot.mem_zpowers_rootsOfUnity`: the same generation statement for a primitive root
  that is given as an element of `μ_k`.
* `IsPrimitiveRoot.zmodEquivRootsOfUnity`: `ℤ/k ≃+ Additive (μ_k)`, given a primitive `k`-th root
  and a cyclic `μ_k`.
* `IsPrimitiveRoot.coe_zmodEquivRootsOfUnity_apply_intCast` and
  `IsPrimitiveRoot.coe_zmodEquivRootsOfUnity_apply_natCast`: it sends `i` to `ζ ^ i`.
* `IsPrimitiveRoot.zmodEquivRootsOfUnity_symm_apply_zpow` and
  `IsPrimitiveRoot.zmodEquivRootsOfUnity_symm_apply_pow`: its inverse sends `ζ ^ i` back to `i`.
* `IsPrimitiveRoot.rootHom`: the same map `i ↦ ζ ^ i`, for a cyclic `μ_k` (as over a domain), with
  values in all of `Additive Mˣ` (`IsPrimitiveRoot.coe_toMul_rootHom`: its value at `t` is
  `ζ ^ t.val`); it is injective (`IsPrimitiveRoot.rootHom_injective`), also
  after multiplying by a right-cancellable element (`IsPrimitiveRoot.injective_map_rootHom_mul`),
  with image the `k`-torsion (`IsPrimitiveRoot.exists_rootHom_eq`).
* `IsPrimitiveRoot.rootsOfUnityToRatAddCircle`: the injection `μ_k → ℚ/ℤ`, `ζ ^ i ↦ i / k`, and
  `IsPrimitiveRoot.rootsOfUnityToRatAddCircle_eq_iff`: it sends `η` to `i / k` exactly when
  `η = ζ ^ i`.
* `IsPrimitiveRoot.pow_eq_pow_iff_natCast_eq`: for a primitive `k`-th root of unity `ζ` in a
  monoid (`k ≠ 0`), `ζ ^ a = ζ ^ b ↔ (a : ZMod k) = (b : ZMod k)`.
* `IsPrimitiveRoot.zpow_eq_zpow_iff_intCast_eq`: the same for integer powers in a commutative
  division monoid.
* `IsPrimitiveRoot.zpow_eq_zpow_iff_ratAddCircle`: equivalently, `ζ ^ a = ζ ^ b` if and only if
  `a / k = b / k` in `ℚ/ℤ`.
* `IsPrimitiveRoot.exists_pow_eq_of_isUnit`: for `n ≠ 0`, every unit of `ZMod n` is a power of a
  primitive root modulo `n`.
* `IsPrimitiveRoot.coprime_of_natCast`: a primitive root `b` modulo `n ≠ 0` is prime to `n`.
* `IsPrimitiveRoot.exists_pow_modEq_of_coprime`: every `c` prime to `n` is congruent to a power of
  a primitive root modulo `n`.
* `IsPrimitiveRoot.pow_totient_div_two_eq_neg_one`: for `n ≠ 0`, a primitive root `b` modulo `n`
  satisfies `b ^ (φ(n) / 2) = -1`.

## Provenance

`IsPrimitiveRoot.zmodEquivRootsOfUnity` is ported from AINTLIB (`github.com/CBirkbeck/AINTLIB`,
Apache-2.0) @ `a302aeacd86053f9d5f991fbbf664e1cc1051d08`, source file
`projects/HasseWeil/HasseWeil/HasseBound/WeilPairing/RootsOfUnity.lean`, declaration
`rootsOfUnity_addEquiv_zmod`. Three changes: the direction is reversed to start from `ZMod k`, so
that it reads like `IsPrimitiveRoot.zmodEquivZPowers` which it extends; the base is generalised from
a field to any commutative monoid whose `k`-th roots of unity form a cyclic group, which is all
`zpowers_eq_of_isCyclic` asks for; and the four characterising lemmas below — the equivalence and
its inverse, each at an integer and at a natural exponent — are added, none of which the source
has. The additive generation step is factored out as `mem_zmultiples_ofMul_of_isCyclic`.
`IsPrimitiveRoot.rootHom` and its lemmas are adapted from
`src/Lib/Cyclotomic/Kolyvagin/DerivativeCocycles.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC).
The remaining declarations of this file — `natCard_rootsOfUnity_of_isCyclic`,
`zpowers_eq_of_isCyclic`, `finite_rootsOfUnity_of_isCyclic`, `mem_zpowers_rootsOfUnity`, the map
`rootsOfUnityToRatAddCircle` to `ℚ/ℤ` with its lemmas, the `ZMod k`-module structure on `μ_k`
written additively, the roots of unity of `Multiplicative (ZMod n)`, the square roots of unity
attached to `(ℤ/n)ˣ`, the generator of `μ_n` with exponents in `ZMod n` and the primitive roots
modulo `n` — have no counterpart in that source.
-/

public section

namespace TauCeti

variable {M : Type*} [CommMonoid M] (k : ℕ)

/-- **`μ_k` is killed by `k`**: written additively, `ζ ^ k = 1` reads `k • ζ = 0`. -/
@[simp]
theorem nsmul_additive_rootsOfUnity_eq_zero (x : Additive (rootsOfUnity k M)) : k • x = 0 :=
  Additive.toMul.injective <| Subtype.ext <| by
    simpa [toMul_nsmul] using (mem_rootsOfUnity k _).1 x.toMul.property

/-- `μ_k`, written additively, is a `ZMod k`-module, being killed by `k`. -/
instance instModuleZModAdditiveRootsOfUnity : Module (ZMod k) (Additive (rootsOfUnity k M)) :=
  AddCommGroup.zmodModule (nsmul_additive_rootsOfUnity_eq_zero k)

namespace ZMod

/-- **`ofAdd 1` is a primitive `n`-th root of unity in `ℤ/n` written multiplicatively**: its order
is the additive order of `1 : ZMod n`, which is `n`. -/
theorem isPrimitiveRoot_ofAdd_one (n : ℕ) :
    IsPrimitiveRoot (Multiplicative.ofAdd (1 : ZMod n)) n := by
  simpa using IsPrimitiveRoot.orderOf (Multiplicative.ofAdd (1 : ZMod n))

end ZMod

/-- **`ℤ/n` written multiplicatively has enough `n`-th roots of unity**: `ofAdd 1` is a primitive
one, and its roots of unity form a cyclic group, being a subgroup of the cyclic group of units of
`Multiplicative (ZMod n)`. -/
instance instHasEnoughRootsOfUnityMultiplicativeZMod (n : ℕ) :
    HasEnoughRootsOfUnity (Multiplicative (ZMod n)) n where
  prim := ⟨_, ZMod.isPrimitiveRoot_ofAdd_one n⟩
  cyc := by
    have : IsCyclic (Multiplicative (ZMod n))ˣ :=
      isCyclic_of_surjective toUnits toUnits.surjective
    infer_instance

/-- **`ℤ/n` written multiplicatively has enough roots of unity for every monoid killed by `n`**:
the exponent of such a monoid divides `n`. This is the hypothesis of Mathlib's duality theory for
finite abelian groups, `CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity` and
`CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity`, with the target `Multiplicative (ZMod n)`. -/
theorem hasEnoughRootsOfUnity_multiplicative_zmod_exponent {n : ℕ} [NeZero n] {M : Type*}
    [AddMonoid M] (hM : ∀ x : M, n • x = 0) :
    HasEnoughRootsOfUnity (Multiplicative (ZMod n)) (Monoid.exponent (Multiplicative M)) :=
  HasEnoughRootsOfUnity.of_dvd _ <|
    Monoid.exponent_multiplicative (G := M) ▸ AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero hM

/-- Enough `n`-th roots of unity suffice for character orthogonality on any finite product
of `ZMod n`, since the exponent of the product divides `n`. -/
theorem hasEnoughRootsOfUnity_multiplicative_pi_zmod_exponent (M : Type*) [CommMonoid M]
    (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity M n] {ι : Type*} [Finite ι] :
    HasEnoughRootsOfUnity M (Monoid.exponent (Multiplicative (ι → ZMod n))) := by
  let := Fintype.ofFinite ι
  exact HasEnoughRootsOfUnity.of_dvd M (n := n) (by
    rw [Monoid.exponent_multiplicative, AddMonoid.exponent_pi]
    exact Finset.lcm_dvd fun i _ ↦ by rw [ZMod.exponent])

end TauCeti

namespace HasEnoughRootsOfUnity

variable {n : ℕ}

/-- Above level two, enough roots of unity for the exponent of `(ℤ/n)ˣ` include the square roots
of unity: `-1` has order `2` in `(ℤ/n)ˣ`, so `2` divides that exponent. -/
theorem two_of_two_lt (M : Type*) [CommMonoid M]
    [HasEnoughRootsOfUnity M (Monoid.exponent (ZMod n)ˣ)] (hn : 2 < n) :
    HasEnoughRootsOfUnity M 2 :=
  .of_dvd M (ZMod.two_dvd_exponent_units (n := n) (by omega) (by omega))

/-- Above level two, `2` is nonzero in a domain with enough roots of unity for the exponent of
`(ℤ/n)ˣ`: the domain contains a primitive square root of unity. -/
theorem neZero_two_of_two_lt (R : Type*) [CommRing R] [IsDomain R]
    [HasEnoughRootsOfUnity R (Monoid.exponent (ZMod n)ˣ)] (hn : 2 < n) : NeZero (2 : R) := by
  have := two_of_two_lt R hn
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot R 2
  exact_mod_cast hζ.neZero'

/-- With enough `n`-th roots of unity, `μ_n` has a generator `g` of order `n`, and every element
of `μ_n` is `g ^ k.val` for some `k : ZMod n`. -/
theorem exists_orderOf_eq_forall_exists_pow_val (M : Type*) [CommMonoid M] (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity M n] :
    ∃ g : rootsOfUnity n M, orderOf g = n ∧ ∀ x, ∃ k : ZMod n, g ^ k.val = x := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := rootsOfUnity n M)
  have hord : orderOf g = n := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, natCard_rootsOfUnity]
  exact ⟨g, hord, fun x ↦ TauCeti.exists_pow_val_eq_of_mem_zpowers
    (orderOf_dvd_iff_pow_eq_one.1 hord.dvd) (hg x)⟩

end HasEnoughRootsOfUnity

namespace IsPrimitiveRoot

variable {M : Type*} [CommMonoid M] {k : ℕ} [NeZero k] [IsCyclic (rootsOfUnity k M)] {ζ : Mˣ}

/-- **`μ_k` has exactly `k` elements once it is cyclic and contains a primitive `k`-th root**.
This extends Mathlib's `IsPrimitiveRoot.card_rootsOfUnity'` from domains, where `μ_k` is always
cyclic, to any commutative monoid. -/
theorem natCard_rootsOfUnity_of_isCyclic (h : IsPrimitiveRoot ζ k) :
    Nat.card (rootsOfUnity k M) = k :=
  have : HasEnoughRootsOfUnity M k := ⟨⟨ζ, coe_units_iff.2 h⟩, ‹_›⟩
  HasEnoughRootsOfUnity.natCard_rootsOfUnity M k

/-- A cyclic `μ_k` with a primitive `k`-th root of unity, `k ≠ 0`, is finite. -/
theorem finite_rootsOfUnity_of_isCyclic (h : IsPrimitiveRoot ζ k) : Finite (rootsOfUnity k M) :=
  Nat.finite_of_card_ne_zero (h.natCard_rootsOfUnity_of_isCyclic.trans_ne (NeZero.ne k))

/-- **A primitive `k`-th root of unity generates `μ_k` once `μ_k` is cyclic**. This extends
Mathlib's `IsPrimitiveRoot.zpowers_eq` from domains, where `μ_k` is always cyclic, to any
commutative monoid. -/
theorem zpowers_eq_of_isCyclic (h : IsPrimitiveRoot ζ k) :
    Subgroup.zpowers ζ = rootsOfUnity k M := by
  have hcard := h.natCard_rootsOfUnity_of_isCyclic
  have := h.finite_rootsOfUnity_of_isCyclic
  refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le_of_mem h.pow_eq_one) ?_
  rw [hcard, Nat.card_zpowers, h.eq_orderOf]

/-- A primitive `k`-th root of unity, as an element of a cyclic `μ_k`, generates `μ_k`. -/
theorem mem_zpowers_rootsOfUnity {ζ : rootsOfUnity k M} (h : IsPrimitiveRoot ζ k)
    (x : rootsOfUnity k M) : x ∈ Subgroup.zpowers ζ := by
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1
    ((coe_submonoidClass_iff.2 h).zpowers_eq_of_isCyclic.ge x.property)
  exact Subgroup.mem_zpowers_iff.2 ⟨i, Subtype.ext hi⟩

/-- In a cyclic group of `k`-th roots of unity with `k ≠ 0`, written additively, every element
is an integer multiple of any primitive `k`-th root. -/
theorem mem_zmultiples_ofMul_of_isCyclic (h : IsPrimitiveRoot ζ k)
    (x : Additive (rootsOfUnity k M)) :
    x ∈ AddSubgroup.zmultiples (Additive.ofMul ⟨ζ, h.mem_rootsOfUnity⟩) := by
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1
    (IsPrimitiveRoot.mem_zpowers_rootsOfUnity (ζ := ⟨ζ, h.mem_rootsOfUnity⟩)
      (coe_submonoidClass_iff.1 h) x.toMul)
  exact AddSubgroup.mem_zmultiples_iff.2 ⟨i, congrArg Additive.ofMul hi⟩

open scoped TensorProduct in
/-- If `ζ` is a primitive `k`-th root of unity and `μ_k` is cyclic (as it is over a domain), then
every element of `μ_k ⊗ N` is of the form `ζ ⊗ a`. -/
theorem exists_toRootsOfUnity_tmul_eq {ζ : M} (hζ : IsPrimitiveRoot ζ k) {N : Type*}
    [AddCommGroup N] (t : Additive (rootsOfUnity k M) ⊗[ℤ] N) :
    ∃ a : N, .ofMul hζ.toRootsOfUnity ⊗ₜ a = t := by
  have h : IsPrimitiveRoot (hζ.toRootsOfUnity : Mˣ) k :=
    coe_units_iff.1 (by rwa [val_toRootsOfUnity_coe])
  have hgen : Submodule.span ℤ {Additive.ofMul hζ.toRootsOfUnity} = ⊤ :=
    (Submodule.span_singleton_eq_top_iff _ _).2 fun ξ ↦
      AddSubgroup.mem_zmultiples_iff.1 (h.mem_zmultiples_ofMul_of_isCyclic ξ)
  exact (TensorProduct.exists_eq_tmul_of_span_singleton_eq_top_left hgen t).imp fun _ ↦ .symm

/-- **`ℤ/k` is the group of `k`-th roots of unity**, written additively, once a primitive `k`-th
root of unity is chosen and `μ_k` is cyclic (as it is over a domain): that root then generates
`μ_k`, which therefore has `k` elements, so `zmodAddEquivOfGenerator` applies to it. -/
noncomputable def zmodEquivRootsOfUnity (h : IsPrimitiveRoot ζ k) :
    ZMod k ≃+ Additive (rootsOfUnity k M) :=
  zmodAddEquivOfGenerator h.mem_zmultiples_ofMul_of_isCyclic
    ((Nat.card_congr Additive.toMul).trans h.natCard_rootsOfUnity_of_isCyclic)

/-- **The equivalence sends the class of an integer `i` to `ζ ^ i`**, which determines it on all
of `ZMod k` since every class is the class of an integer. -/
@[simp]
theorem coe_zmodEquivRootsOfUnity_apply_intCast (h : IsPrimitiveRoot ζ k) (i : ℤ) :
    ((h.zmodEquivRootsOfUnity (i : ZMod k)).toMul : Mˣ) = ζ ^ i := by
  rw [zmodEquivRootsOfUnity, zmodAddEquivOfGenerator_apply_intCast, toMul_zsmul,
    Subgroup.coe_zpow, toMul_ofMul]

/-- **The equivalence sends the class of a natural number `i` to `ζ ^ i`**, the natural-exponent
reading of `coe_zmodEquivRootsOfUnity_apply_intCast`. -/
@[simp]
theorem coe_zmodEquivRootsOfUnity_apply_natCast (h : IsPrimitiveRoot ζ k) (i : ℕ) :
    ((h.zmodEquivRootsOfUnity (i : ZMod k)).toMul : Mˣ) = ζ ^ i := by
  simpa using coe_zmodEquivRootsOfUnity_apply_intCast h i

/-- **The inverse sends `ζ ^ i` back to the class of `i`**, for an integer exponent. -/
@[simp]
theorem zmodEquivRootsOfUnity_symm_apply_zpow (h : IsPrimitiveRoot ζ k) (i : ℤ)
    (hi : ζ ^ i ∈ rootsOfUnity k M) :
    h.zmodEquivRootsOfUnity.symm (Additive.ofMul ⟨ζ ^ i, hi⟩) = (i : ZMod k) :=
  (AddEquiv.symm_apply_eq _).2 (Additive.toMul.injective (Subtype.ext
    (coe_zmodEquivRootsOfUnity_apply_intCast h i).symm))

/-- **The inverse sends `ζ ^ i` back to the class of `i`**, for a natural exponent. -/
@[simp]
theorem zmodEquivRootsOfUnity_symm_apply_pow (h : IsPrimitiveRoot ζ k) (i : ℕ)
    (hi : ζ ^ i ∈ rootsOfUnity k M) :
    h.zmodEquivRootsOfUnity.symm (Additive.ofMul ⟨ζ ^ i, hi⟩) = (i : ZMod k) :=
  (AddEquiv.symm_apply_eq _).2 (Additive.toMul.injective (Subtype.ext
    (coe_zmodEquivRootsOfUnity_apply_natCast h i).symm))

/-- **The homomorphism `i ↦ ζ ^ i`** from `ℤ/k` to the units, written additively, for a primitive
`k`-th root of unity `ζ`, when `μ_k` is cyclic (as over a domain). -/
noncomputable def rootHom (h : IsPrimitiveRoot ζ k) : ZMod k →+ Additive Mˣ :=
  (rootsOfUnity k M).subtype.toAdditive.comp h.zmodEquivRootsOfUnity.toAddMonoidHom

/-- `rootHom` sends the class of an integer `i` to `ζ ^ i`. -/
@[simp]
theorem rootHom_intCast (h : IsPrimitiveRoot ζ k) (i : ℤ) :
    h.rootHom (i : ZMod k) = i • Additive.ofMul ζ := by
  simp [rootHom, h.coe_zmodEquivRootsOfUnity_apply_intCast]

/-- `rootHom` sends the class of a natural number `i` to `ζ ^ i`. -/
@[simp]
theorem rootHom_natCast (h : IsPrimitiveRoot ζ k) (i : ℕ) :
    h.rootHom (i : ZMod k) = i • Additive.ofMul ζ := by
  simpa using h.rootHom_intCast i

/-- The element of `M` underlying the value of `rootHom` at `t` is `ζ ^ t.val`. -/
theorem coe_toMul_rootHom (h : IsPrimitiveRoot ζ k) (t : ZMod k) :
    ((h.rootHom t).toMul : M) = (ζ : M) ^ t.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val t]
  rw [h.rootHom_natCast, toMul_nsmul, toMul_ofMul, Units.val_pow_eq_pow_val]

/-- `rootHom` sends the class of `1` to `ζ`. -/
@[simp]
theorem rootHom_one (h : IsPrimitiveRoot ζ k) : h.rootHom 1 = Additive.ofMul ζ := by
  simpa using h.rootHom_natCast 1

/-- Distinct residues give distinct powers of a primitive root of unity. -/
theorem rootHom_injective (h : IsPrimitiveRoot ζ k) : Function.Injective h.rootHom :=
  Subtype.val_injective.comp h.zmodEquivRootsOfUnity.injective

/-- For an injective map `f` from `M` and a right-cancellable `x`, the products `f (ζ ^ t) * x` are
distinct for distinct residues `t`. -/
theorem injective_map_rootHom_mul (h : IsPrimitiveRoot ζ k) {A : Type*} [Mul A] {f : M → A}
    (hf : Function.Injective f) {x : A} (hx : IsRightRegular x) :
    Function.Injective fun t ↦ f ((h.rootHom t).toMul : Mˣ) * x :=
  hx.comp <| hf.comp <| Units.val_injective.comp <| Additive.toMul.injective.comp
    h.rootHom_injective

/-- When `μ_k` is cyclic (as over a domain), every unit killed by `k`, written additively, is a
value of `rootHom`. -/
theorem exists_rootHom_eq (h : IsPrimitiveRoot ζ k) {u : Additive Mˣ} (hu : k • u = 0) :
    ∃ t, h.rootHom t = u := by
  have hmem : u.toMul ∈ rootsOfUnity k M := by
    rw [mem_rootsOfUnity, ← toMul_nsmul, hu, toMul_zero]
  obtain ⟨t, ht⟩ := h.zmodEquivRootsOfUnity.surjective (Additive.ofMul ⟨u.toMul, hmem⟩)
  exact ⟨t, by simp [rootHom, ht]⟩

/-- The values of `rootHom` are killed by `k`. -/
@[simp]
theorem nsmul_rootHom (h : IsPrimitiveRoot ζ k) (t : ZMod k) : k • h.rootHom t = 0 := by
  rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]

/-- **The logarithm `μ_k → ℚ/ℤ` to the base `ζ`**, `ζ ^ i ↦ i / k`, for a primitive `k`-th root of
unity `ζ` and a cyclic `μ_k`. -/
noncomputable def rootsOfUnityToRatAddCircle (h : IsPrimitiveRoot ζ k) :
    Additive (rootsOfUnity k M) →+ AddCircle (1 : ℚ) :=
  (ZMod.toRatAddCircle k).comp h.zmodEquivRootsOfUnity.symm.toAddMonoidHom

/-- The logarithm `μ_k → ℚ/ℤ` to the base `ζ` sends `ζ ^ i` to the class of `i / k`. -/
@[simp]
theorem rootsOfUnityToRatAddCircle_apply_zpow (h : IsPrimitiveRoot ζ k) (i : ℤ)
    (hi : ζ ^ i ∈ rootsOfUnity k M) :
    h.rootsOfUnityToRatAddCircle (Additive.ofMul ⟨ζ ^ i, hi⟩) =
      ((i / k : ℚ) : AddCircle (1 : ℚ)) := by
  simp [rootsOfUnityToRatAddCircle]

/-- The logarithm `μ_k → ℚ/ℤ` to the base `ζ` sends `ζ ^ i` to the class of `i / k`, for a natural
exponent. -/
@[simp]
theorem rootsOfUnityToRatAddCircle_apply_pow (h : IsPrimitiveRoot ζ k) (i : ℕ)
    (hi : ζ ^ i ∈ rootsOfUnity k M) :
    h.rootsOfUnityToRatAddCircle (Additive.ofMul ⟨ζ ^ i, hi⟩) =
      ((i / k : ℚ) : AddCircle (1 : ℚ)) := by
  simpa using h.rootsOfUnityToRatAddCircle_apply_zpow i (by simpa using hi)

/-- The logarithm `μ_k → ℚ/ℤ` to the base `ζ` sends `ζ` to the class of `1 / k`. -/
@[simp]
theorem rootsOfUnityToRatAddCircle_apply_self (h : IsPrimitiveRoot ζ k)
    (hζ : ζ ∈ rootsOfUnity k M) :
    h.rootsOfUnityToRatAddCircle (Additive.ofMul ⟨ζ, hζ⟩) =
      ((1 / k : ℚ) : AddCircle (1 : ℚ)) := by
  simpa using h.rootsOfUnityToRatAddCircle_apply_pow 1 (by simpa using hζ)

/-- The logarithm `μ_k → ℚ/ℤ` to the base `ζ` is injective. -/
theorem rootsOfUnityToRatAddCircle_injective (h : IsPrimitiveRoot ζ k) :
    Function.Injective h.rootsOfUnityToRatAddCircle :=
  (ZMod.toRatAddCircle_injective k).comp h.zmodEquivRootsOfUnity.symm.injective

/-- The logarithm of `η ∈ μ_k` to the base `ζ` is the class of `i / k` exactly when `η = ζ ^ i`. -/
theorem rootsOfUnityToRatAddCircle_eq_iff (h : IsPrimitiveRoot ζ k)
    (η : Additive (rootsOfUnity k M)) (i : ℤ) :
    h.rootsOfUnityToRatAddCircle η = ((i / k : ℚ) : AddCircle (1 : ℚ)) ↔
      (η.toMul : Mˣ) = ζ ^ i := by
  rw [← h.rootsOfUnityToRatAddCircle_apply_zpow i (zpow_mem h.mem_rootsOfUnity i),
    h.rootsOfUnityToRatAddCircle_injective.eq_iff, ← Additive.toMul.injective.eq_iff, toMul_ofMul,
    Subtype.ext_iff]

end IsPrimitiveRoot

namespace IsPrimitiveRoot

/-- For a primitive `k`-th root of unity `ζ` in a commutative monoid (`k ≠ 0`), `ζ ^ a = ζ ^ b`
holds if and only if `(a : ZMod k) = (b : ZMod k)`. -/
theorem pow_eq_pow_iff_natCast_eq {M : Type*} [CommMonoid M] {k : ℕ} {ζ : M}
    (hζ : IsPrimitiveRoot ζ k) (hk : k ≠ 0) (a b : ℕ) :
    ζ ^ a = ζ ^ b ↔ (a : ZMod k) = (b : ZMod k) := by
  rw [(hζ.isOfFinOrder hk).pow_eq_pow_iff_modEq, ← hζ.eq_orderOf, ZMod.natCast_eq_natCast_iff]

/-- For a primitive `k`-th root of unity `ζ` in a commutative division monoid (`k ≠ 0`), integer
powers satisfy `ζ ^ a = ζ ^ b` if and only if `(a : ZMod k) = (b : ZMod k)`. -/
theorem zpow_eq_zpow_iff_intCast_eq {M : Type*} [DivisionCommMonoid M] {k : ℕ} {ζ : M}
    (hζ : IsPrimitiveRoot ζ k) (hk : k ≠ 0) (a b : ℤ) :
    ζ ^ a = ζ ^ b ↔ (a : ZMod k) = (b : ZMod k) := by
  obtain ⟨u, rfl⟩ := hζ.isUnit hk
  rw [← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val, Units.val_inj,
    zpow_eq_zpow_iff_modEq, ← (IsPrimitiveRoot.coe_units_iff.1 hζ).eq_orderOf,
    ZMod.intCast_eq_intCast_iff]

/-- For a primitive `k`-th root of unity `ζ` in a commutative division monoid (`k ≠ 0`), integer
powers satisfy `ζ ^ a = ζ ^ b` if and only if `a / k = b / k` in `ℚ/ℤ`. -/
theorem zpow_eq_zpow_iff_ratAddCircle {M : Type*} [DivisionCommMonoid M] {k : ℕ} {ζ : M}
    (hζ : IsPrimitiveRoot ζ k) (hk : k ≠ 0) (a b : ℤ) :
    ζ ^ a = ζ ^ b ↔ ((a / k : ℚ) : AddCircle (1 : ℚ)) = ((b / k : ℚ) : AddCircle (1 : ℚ)) := by
  have : NeZero k := ⟨hk⟩
  rw [hζ.zpow_eq_zpow_iff_intCast_eq hk, ← (ZMod.toRatAddCircle_injective k).eq_iff,
    ZMod.toRatAddCircle_intCast, ZMod.toRatAddCircle_intCast]

/-- **A primitive root modulo `n` generates the units of `ZMod n`.** If `n ≠ 0` and `b` is a
primitive `φ(n)`-th root of unity in `ZMod n`, every unit `x` of `ZMod n` is a power `b ^ k`. -/
theorem exists_pow_eq_of_isUnit {n : ℕ} [NeZero n] {b x : ZMod n}
    (hb : IsPrimitiveRoot b n.totient) (hx : IsUnit x) : ∃ k : ℕ, b ^ k = x := by
  have hu := hb.isUnit (Nat.totient_pos.2 (NeZero.pos n)).ne'
  have htop : Subgroup.zpowers hu.unit = ⊤ :=
    ZMod.zpowers_eq_top_of_orderOf_eq_totient <| by
      rw [← orderOf_units, hu.unit_spec, ← hb.eq_orderOf]
  obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.2 (htop ▸ Subgroup.mem_top hx.unit)
  exact ⟨k, by simpa using congrArg Units.val hk⟩

/-- A primitive root modulo `n ≠ 0` is prime to `n`: if the class of `b` is a primitive
`φ(n)`-th root of unity in `ZMod n`, then `b` and `n` are coprime. -/
theorem coprime_of_natCast {n b : ℕ} [NeZero n] (hb : IsPrimitiveRoot (b : ZMod n) n.totient) :
    b.Coprime n :=
  (ZMod.isUnit_iff_coprime b n).1 (hb.isUnit (Nat.totient_pos.2 (NeZero.pos n)).ne')

/-- **A primitive root modulo `n` generates `(ℤ/n)ˣ`.** If the class of `b` is a primitive
`φ(n)`-th root of unity in `ZMod n`, every `c` prime to `n` is congruent to a power of `b`
modulo `n`. -/
theorem exists_pow_modEq_of_coprime {n b c : ℕ} (hb : IsPrimitiveRoot (b : ZMod n) n.totient)
    (hc : c.Coprime n) : ∃ k : ℕ, b ^ k ≡ c [MOD n] := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨0, by rw [(Nat.coprime_zero_right c).1 hc, pow_zero]⟩
  have : NeZero n := ⟨hn⟩
  obtain ⟨k, hk⟩ := exists_pow_eq_of_isUnit hb ((ZMod.isUnit_iff_coprime c n).2 hc)
  exact ⟨k, (ZMod.natCast_eq_natCast_iff _ _ _).1 (by push_cast; exact hk)⟩

/-- **Half the order of a primitive root modulo `n` gives `-1`.** If `n ≠ 0` and `b` is a
primitive `φ(n)`-th root of unity in `ZMod n`, then `b ^ (φ(n) / 2) = -1`. For `n ≤ 2` this is the
identity `1 = 1`, since then `-1 = 1` in `ZMod n` and `φ(n) / 2 = 0`. -/
theorem pow_totient_div_two_eq_neg_one {n : ℕ} [NeZero n] {b : ZMod n}
    (hb : IsPrimitiveRoot b n.totient) : b ^ (n.totient / 2) = -1 := by
  rcases le_or_gt n 2 with hn | hn
  · have := NeZero.pos n
    have h0 : n.totient / 2 = 0 := by interval_cases n <;> simp
    rw [h0, pow_zero]
    interval_cases n <;> decide
  -- For `2 < n` the unit `-1 ≠ 1` is a power `b ^ i` with `i < φ(n)`, and `b ^ (2 * i) = 1`
  -- forces `2 * i = φ(n)`.
  have : Fact (2 < n) := ⟨hn⟩
  have hφ : 0 < n.totient := Nat.totient_pos.2 (NeZero.pos n)
  obtain ⟨j, hj⟩ := exists_pow_eq_of_isUnit hb isUnit_one.neg
  obtain ⟨i, hi, hbi⟩ : ∃ i < n.totient, b ^ i = -1 :=
    ⟨j % n.totient, Nat.mod_lt _ hφ, by rw [hb.eq_orderOf, pow_mod_orderOf, hj]⟩
  obtain ⟨m, hm⟩ := hb.dvd_of_pow_eq_one (2 * i) (by rw [pow_mul', hbi, neg_one_sq])
  have hm2 : m < 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left n.totient h
    omega
  obtain ⟨r, hr⟩ := Nat.totient_even hn
  interval_cases m
  · exact absurd (by rwa [show i = 0 by omega, pow_zero, eq_comm] at hbi) ZMod.neg_one_ne_one
  · rwa [show n.totient / 2 = i by omega]

end IsPrimitiveRoot

end
