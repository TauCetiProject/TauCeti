/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Pointwise
public import Mathlib.RingTheory.Ideal.Span

/-!
# Testing the inertia subgroup of an ideal on algebra generators

Let `G` act by ring automorphisms on a ring `S`, and let `I` be a two-sided ideal of `S`.
Mathlib's `Ideal.inertia G I` collects the `σ` with `σ x - x ∈ I` for every `x`. That condition is
multiplicative and additive in `x` up to `I`, so the elements it holds for form a subalgebra over
any base ring `R` whose elements `G` fixes: it is enough to test it on a generating set of `S`
over `R`.

This is the ring-theoretic content of Serre's Lemme 1 in *Corps Locaux*, Chapter IV, §1, where it
is used for `I` a power of the maximal ideal of a discrete valuation ring and `s` a single
generator.

For the kernel of a ring homomorphism `c : S → T`, the inertia group is the stabilizer of `c`: it
consists of the `σ` with `c ∘ σ = c`. When `T` is an algebraically closed field, `c` is a geometric
point of `Spec S`, so the stabilizer of a geometric point is the inertia group, not the
decomposition group, of the prime underlying it.

The inertia group of a conjugate ideal `σ • Q` is the conjugate of that of `Q`, so a normal subgroup
contains one exactly when it contains the other.

## Main results

* `RingHom.mem_inertia_ker_iff`: the inertia group of the kernel of `c` is the stabilizer of `c`.
* `Subgroup.Normal.inertia_smul_le_iff`: a normal subgroup contains the inertia group of `σ • Q`
  exactly when it contains that of `Q`.
* `TauCeti.Ideal.mem_inertia_iff_of_adjoin_eq_top`: membership in `Ideal.inertia G I` is decided
  on a generating set.
* `TauCeti.smul_sub_dvd_smul_sub_of_adjoin_singleton_eq_top`: for a single generator `ξ`, every
  `σ • x - x` is a multiple of `σ • ξ - ξ`.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter IV, §1, Lemme 1.
-/

public section

/-- **The stabilizer of a point is the inertia group of its kernel.** An element `σ` lies in the
inertia group of the kernel of a ring homomorphism `c` exactly when `c ∘ σ = c`. -/
theorem RingHom.mem_inertia_ker_iff {G S T : Type*} [Group G] [Ring S] [MulSemiringAction G S]
    [Semiring T] (c : S →+* T) {σ : G} : σ ∈ (ker c).inertia G ↔ ∀ x, c (σ • x) = c x := by
  refine Ideal.mem_inertia.trans (forall_congr' fun x ↦ mem_ker.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩)
  · rw [← sub_add_cancel (σ • x) x, map_add, h, zero_add]
  · rw [sub_eq_add_neg, map_add, h, ← map_add, add_neg_cancel, map_zero]

open scoped Pointwise in
/-- **Conjugate ideals.** For a normal subgroup `N`, the inertia subgroup of a conjugate ideal
`σ • Q` lies in `N` exactly when that of `Q` does: it is the conjugate `σ (Q.inertia G) σ⁻¹`. -/
theorem Subgroup.Normal.inertia_smul_le_iff {G R : Type*} [Group G] [Ring R]
    [MulSemiringAction G R] {N : Subgroup G} (hN : N.Normal) (σ : G) (Q : Ideal R) :
    (σ • Q).inertia G ≤ N ↔ Q.inertia G ≤ N := by
  rw [Ideal.inertia_smul]
  conv_lhs => rw [← Subgroup.normal_iff_map_conj_eq.1 hN σ]
  exact Subgroup.map_le_map_iff_of_injective (f := (MulAut.conj σ : G →* G))
    (MulAut.conj σ).injective

namespace TauCeti.Ideal

variable {G : Type*} [Group G] {S : Type*} [Ring S] [MulSemiringAction G S]
variable {R : Type*} [CommSemiring R] [Algebra R S] [SMulCommClass G R S]

/-- **Serre's criterion.** When `S` is generated over `R` by a set `s` and `G` acts by `R`-algebra
automorphisms, membership in the inertia subgroup of a two-sided ideal `I` is decided on `s` alone:
the elements moved into `I` form an `R`-subalgebra. -/
theorem mem_inertia_iff_of_adjoin_eq_top {I : Ideal S} [I.IsTwoSided] {s : Set S}
    (hs : Algebra.adjoin R s = ⊤) {σ : G} :
    σ ∈ I.inertia G ↔ ∀ x ∈ s, σ • x - x ∈ I := by
  rw [Ideal.mem_inertia]
  refine ⟨fun h x _ ↦ h x, fun h x ↦ ?_⟩
  have hx : x ∈ Algebra.adjoin R s := hs ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact h y hy
  | algebraMap r => simp
  | add y z _ _ hy hz =>
      rw [smul_add, add_sub_add_comm]
      exact add_mem hy hz
  | mul y z _ _ hy hz =>
      rw [smul_mul']
      exact I.mul_sub_mul_mem hy hz

/-- The monogenic case of **Serre's criterion**: when `S` is generated over `R` by a single
element `ξ`, membership in the inertia subgroup of a two-sided ideal `I` is decided at `ξ`
alone. -/
theorem mem_inertia_iff_of_adjoin_singleton_eq_top {I : Ideal S} [I.IsTwoSided] {ξ : S}
    (hξ : Algebra.adjoin R {ξ} = ⊤) {σ : G} :
    σ ∈ I.inertia G ↔ σ • ξ - ξ ∈ I := by
  simp [mem_inertia_iff_of_adjoin_eq_top hξ]

end TauCeti.Ideal

namespace TauCeti

variable {G : Type*} [Group G] {S : Type*} [CommRing S] [MulSemiringAction G S]
variable {R : Type*} [CommSemiring R] [Algebra R S] [SMulCommClass G R S]

/-- When `S` is generated over `R` by a single element `ξ` and `G` acts by `R`-algebra
automorphisms, every displacement `σ • x - x` is a multiple of `σ • ξ - ξ`. This is the monogenic
case of Serre's criterion, applied to the principal ideal generated by `σ • ξ - ξ`. -/
theorem smul_sub_dvd_smul_sub_of_adjoin_singleton_eq_top {ξ : S}
    (hξ : Algebra.adjoin R {ξ} = ⊤) (σ : G) (x : S) : σ • ξ - ξ ∣ σ • x - x :=
  Ideal.mem_span_singleton.1 <| Ideal.mem_inertia.1
    ((Ideal.mem_inertia_iff_of_adjoin_singleton_eq_top hξ).2 (Ideal.mem_span_singleton_self _)) x

end TauCeti
