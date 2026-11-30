/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.RingTheory.Ideal.Inertia
import Mathlib.Algebra.Polynomial.Identities
import TauCeti.Algebra.Ring.Action.End
import TauCeti.RingTheory.LocalRing.Monogenic

/-!
# Inertia propagation on local rings

Let a group `G` act by ring automorphisms on a commutative local ring `S` with maximal ideal `𝔪`
and residue field `k`. This file records general propagation criteria for Mathlib's
`Ideal.inertia G I`:

* `TauCeti.IsLocalRing.mem_inertia_of_forall_mem_of_pow_mem`: congruence modulo `I` propagates
  from an ideal `J` to `S` when `σ ∈ J.inertia G` moves `J` into `I` and some power `σ ^ m` with
  `m` nonzero in `k` lies in `I.inertia G` (using
  `TauCeti.Ideal.pow_smul_sub_sub_nsmul_mem_of_inertia` from
  `TauCeti/RingTheory/Ideal/Inertia.lean`).
* `TauCeti.IsLocalRing.mem_inertia_of_forall_mem_maximalIdeal`: when `G` fixes a local subring
  `R` with separable residue extension `k / ResidueField R`, congruence modulo `I` propagates from
  `𝔪` to `S` for any `σ ∈ (maximalIdeal S).inertia G`. This is adapted from
  `TauCeti/FieldTheory/FunctionField/Place/Extension/TameInertia.lean` using the separable
  polynomial lift `TauCeti.IsLocalRing.exists_aeval_mem_maximalIdeal_isUnit_aeval_derivative` from
  `TauCeti/RingTheory/LocalRing/Monogenic.lean`.
* `TauCeti.IsLocalRing.smul_sub_mem_maximalIdeal_pow_succ_of_uniformizer`: propagation of
  `σ • y - y ∈ 𝔪 ^ m` on `S` to `σ • w - w ∈ 𝔪 ^ (m + 1)` on `𝔪` along a generator `π` of `𝔪`.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter IV, §2, Proposition 7.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Proposition 3.8.5.
-/

public section

open IsLocalRing Polynomial

namespace TauCeti.IsLocalRing

section

variable {G : Type*} [Group G] {S : Type*} [CommRing S] [IsLocalRing S] [MulSemiringAction G S]

/-- **Propagation from an ideal `J` when a coprime power acts trivially modulo `I`.** Let `G` act
on a commutative local ring `S`, and let `I J : Ideal S`. If `σ ∈ J.inertia G` moves every element
of `J` into `I`, and some power `σ ^ m` with `m` nonzero in `ResidueField S` lies in
`I.inertia G`, then `σ` lies in `I.inertia G`. -/
theorem mem_inertia_of_forall_mem_of_pow_mem {I J : Ideal S} {σ : G}
    (hσ : σ ∈ J.inertia G) (hJ : ∀ w ∈ J, σ • w - w ∈ I)
    {m : ℕ} (hm : (m : ResidueField S) ≠ 0) (hpow : σ ^ m ∈ I.inertia G) :
    σ ∈ I.inertia G := by
  rw [Ideal.mem_inertia] at hpow ⊢
  intro x
  have hrem := TauCeti.Ideal.pow_smul_sub_sub_nsmul_mem_of_inertia hσ hJ m x
  have hu : IsUnit (m : S) := by
    rwa [← residue_ne_zero_iff_isUnit, map_natCast]
  refine (Ideal.unit_mul_mem_iff_mem _ hu).mp ?_
  rw [← nsmul_eq_mul]
  simpa using sub_mem (hpow x) hrem

/-- Propagating congruence along a generator `π` of the maximal ideal: if `σ • π - π ∈ 𝔪 ^ (m + 1)`
and `σ • y - y ∈ 𝔪 ^ m` for every `y : S`, then `σ • w - w ∈ 𝔪 ^ (m + 1)` for every `w ∈ 𝔪`. -/
theorem smul_sub_mem_maximalIdeal_pow_succ_of_uniformizer {π : S}
    (hπ : maximalIdeal S = Ideal.span {π}) {m : ℕ} {σ : G}
    (hπm : σ • π - π ∈ maximalIdeal S ^ (m + 1)) (hS : ∀ y : S, σ • y - y ∈ maximalIdeal S ^ m)
    {w : S} (hw : w ∈ maximalIdeal S) :
    σ • w - w ∈ maximalIdeal S ^ (m + 1) := by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp (hπ ▸ hw)
  rw [TauCeti.smul_mul_sub_mul]
  refine add_mem (Ideal.mul_mem_right _ _ hπm) ?_
  rw [pow_succ']
  exact Ideal.mul_mem_mul (hπ ▸ Ideal.mem_span_singleton_self π) (hS y)

variable (R : Type*) [CommRing R] [IsLocalRing R] [Algebra R S] [IsLocalHom (algebraMap R S)]
  [SMulCommClass G R S] [Algebra.IsSeparable (ResidueField R) (ResidueField S)]
include R

/-- **Propagation from the maximal ideal under a separable residue extension.** Let `G` act on a
local ring `S` by `R`-algebra automorphisms over a local ring `R` such that
`ResidueField S / ResidueField R` is separable, and let `I : Ideal S`. If an inertia element
`σ ∈ (maximalIdeal S).inertia G` moves every element of `𝔪(S)` by an element of `I`, then `σ`
lies in `I.inertia G`. -/
theorem mem_inertia_of_forall_mem_maximalIdeal {I : Ideal S} {σ : G}
    (hσ : σ ∈ (maximalIdeal S).inertia G) (hmax : ∀ w ∈ maximalIdeal S, σ • w - w ∈ I) :
    σ ∈ I.inertia G := by
  rw [Ideal.mem_inertia]
  intro x
  -- The residue class of `x` is a simple root of the reduction of some `g : R[X]`, and Taylor
  -- expansion of `g` at `x` reads `σ (g x) - g x ≡ g' x (σ x - x)` modulo `𝔪(S) · (σ x - x)`.
  obtain ⟨g, hval, hder⟩ := exists_aeval_mem_maximalIdeal_isUnit_aeval_derivative (R := R) x
  obtain ⟨c, hc⟩ := binomExpansion (g.map (algebraMap R S)) x (σ • x - x)
  rw [add_sub_cancel, derivative_map] at hc
  simp only [eval_map, ← aeval_def, aeval_smul] at hc
  set u : S := aeval x (derivative g) + c * (σ • x - x)
  have hu : IsUnit u := by
    refine notMem_maximalIdeal.mp fun hu_mem ↦ notMem_maximalIdeal.mpr hder ?_
    simpa [u] using sub_mem hu_mem (Ideal.mul_mem_left _ c (Ideal.mem_inertia.mp hσ x))
  refine (Ideal.unit_mul_mem_iff_mem _ hu).mp ?_
  rw [(by rw [hc]; ring : u * (σ • x - x) = σ • aeval x g - aeval x g)]
  exact hmax _ hval

end

end TauCeti.IsLocalRing
