/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Ideal.Pointwise
public import Mathlib.RingTheory.Invariant.Defs
public import Mathlib.RingTheory.IsTensorProduct
public import TauCeti.Algebra.TensorProduct.BaseChange
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.RepresentationTheory.BaseChange
import TauCeti.RingTheory.Flat.NonZeroDivisors
import TauCeti.RingTheory.Invariant.Basic
import TauCeti.RingTheory.TensorProduct.Maps
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Invariants under base change

Let a finitely generated group act by algebra automorphisms on `B/R`. If every fixed element
comes from `R`, then after flat base change to `S` every fixed element of `S ⊗[R] B` comes
from `S`. This gives the fixed-ring condition for base change of Galois groups.
The same holds for every model `C` of the base change of `B` with an action of the group by
`S`-algebra automorphisms which extends that on `B` (`TauCeti.Algebra.IsInvariant.of_isPushout`).

For a group whose order is invertible in `S`, no flatness is needed: a fixed element of `S ⊗[R] B`
is a trace, and traces come from `S`. If moreover `R` is a subring of `B`, then `S` is a subring
of `S ⊗[R] B`.

The order of the group can be replaced by any trace, if `B` is commutative and faithfully flat over
`R`: it suffices that some trace `r = ∑ g, g • b` in `R` becomes a nonzerodivisor `t` in `S`.
Indeed, if `x` is fixed, then `t x` is the trace of `(1 ⊗ b) x`, so it is an element `c` of `S`.
Since `S ⊗[R] B` is faithfully flat over `S`, the element `c` is a multiple of `t` already in `S`,
and `t` can be cancelled. Such traces exist away from the fixed points: by the independence of
characters, a prime ideal of `B` with trivial inertia group does not contain all traces.

## Main results

* `TauCeti.Algebra.IsInvariant.baseChange`: invariants commute with flat base change.
* `TauCeti.Algebra.IsInvariant.of_isPushout`: the same for any model of the base change.
* `TauCeti.Algebra.IsInvariant.baseChange_of_isUnit_card`: invariants commute with base change to a
  ring in which the order of the group is invertible.
* `TauCeti.Algebra.IsInvariant.faithfulSMul_baseChange_of_isUnit_card`: in the latter case the base
  change of the inclusion of the ring of invariants is injective.
* `TauCeti.Algebra.IsInvariant.baseChange_of_sum_smul_eq`: invariants commute with base change to a
  ring in which some trace is a nonzerodivisor, if `B` is faithfully flat over `R`.
* `TauCeti.Algebra.IsInvariant.baseChange_of_forall_mem_inertia_smul_eq`: if `B` is flat over `R`,
  invariants commute with base change to a ring in which `r : R` is a nonzerodivisor, provided that
  the inertia groups of the primes of `B` not containing `r` act trivially on `B`.
* `Ideal.exists_sum_smul_notMem_of_inertia_eq_bot` and
  `TauCeti.Algebra.IsInvariant.exists_sum_smul_eq_algebraMap_pow`: the existence of traces outside
  primes with trivial inertia group.

## Implementation notes

We use `Algebra.TensorProduct.rightMulSemiringAction` on the second factor and
`Representation.mem_range_lTensor_subtype_iff_fixed_baseChange_of_fg`
for the underlying linear representation.
-/

public section

open TensorProduct

attribute [local instance] Algebra.TensorProduct.rightMulSemiringAction

section Flat

variable (G R B S : Type*) [Group G] [Monoid.FG G] [CommRing R] [Ring B] [Algebra R B]
  [CommRing S] [Algebra R S] [MulSemiringAction G B]

/-- Flat scalar extension preserves the property that every fixed element is a scalar. -/
theorem TauCeti.Algebra.IsInvariant.baseChange [SMulCommClass G R B] [Module.Flat R S]
    [Algebra.IsInvariant R B G] :
    Algebra.IsInvariant S (S ⊗[R] B) G := by
  let ρ := Representation.ofDistribMulAction R G B
  refine ⟨fun z hz ↦ ?_⟩
  have hbot (b : B) : b ∈ (⊥ : Subalgebra R B).toSubmodule ↔ ∀ g, ρ g b = b := by
    rw [Subalgebra.mem_toSubmodule, Algebra.mem_bot]
    refine ⟨?_, Algebra.IsInvariant.isInvariant b⟩
    rintro ⟨r, rfl⟩ g
    exact smul_algebraMap g r
  have hfix (g : G) : ρ.baseChange S g z = z := by
    have hg := hz g
    rw [Algebra.TensorProduct.rightMulSemiringAction_smul_def,
      AlgHom.coe_tensorProduct_map_id] at hg
    have hρ : ρ g = (MulSemiringAction.toAlgHom R B g).toLinearMap :=
      LinearMap.ext fun b ↦ by simp [ρ]
    rw [Representation.baseChange_apply, hρ]
    exact hg
  have h := (ρ.mem_range_lTensor_subtype_iff_fixed_baseChange_of_fg _ hbot).2 hfix
  apply Algebra.mem_bot.mp
  rw [← Subalgebra.baseChange_bot (R := R), ← Subalgebra.mem_toSubmodule,
    Subalgebra.toSubmodule_baseChange]
  simpa only [Submodule.baseChange, LinearMap.mem_range, LinearMap.baseChange_eq_lTensor] using h

/-- **Invariants of a flat base change.** Let `C` be the base change of the `R`-algebra `B` along a
flat map `R → S`, with an action of a finitely generated group `G` by `S`-algebra automorphisms
which extends that on `B`. If every fixed element of `B` comes from `R`, then every fixed element of
`C` comes from `S`. -/
theorem TauCeti.Algebra.IsInvariant.of_isPushout (R B : Type*) {G S C : Type*} [Group G]
    [Monoid.FG G] [CommRing R] [CommRing B] [CommRing S] [CommRing C] [Algebra R B] [Algebra R S]
    [Algebra S C] [Algebra B C] [Algebra R C] [IsScalarTower R S C] [IsScalarTower R B C]
    [Algebra.IsPushout R S B C] [Module.Flat R S] [MulSemiringAction G B] [SMulCommClass G R B]
    [MulSemiringAction G C] [SMulCommClass G S C] [Algebra.IsInvariant R B G]
    (h : ∀ (g : G) (b : B), algebraMap B C (g • b) = g • algebraMap B C b) :
    Algebra.IsInvariant S C G := by
  let e := Algebra.IsPushout.equiv R S B C
  have he (g : G) (z : S ⊗[R] B) : e (g • z) = g • e z := by
    induction z with
    | add x y hx hy => simp [hx, hy]
    | tmul s b =>
      simp [e, Algebra.IsPushout.equiv_tmul, smul_mul', h, smul_algebraMap]
  have := TauCeti.Algebra.IsInvariant.baseChange G R B S
  refine ⟨fun c hc ↦ ?_⟩
  obtain ⟨s, hs⟩ := Algebra.IsInvariant.isInvariant (A := S) (G := G) (e.symm c) fun g ↦
    e.injective (by rw [he, e.apply_symm_apply, hc])
  exact ⟨s, by rw [← e.commutes, hs, e.apply_symm_apply]⟩

end Flat

section Card

variable (G R B S : Type*) [Group G] [CommRing R] [CommRing S] [Algebra R S]

/-- Scalar extension to a ring in which the order of the group is invertible preserves the property
that every fixed element is a scalar. -/
theorem TauCeti.Algebra.IsInvariant.baseChange_of_isUnit_card [Ring B] [Algebra R B]
    [MulSemiringAction G B] [SMulCommClass G R B] [Algebra.IsInvariant R B G]
    (hG : IsUnit (Nat.card G : S)) : Algebra.IsInvariant S (S ⊗[R] B) G := by
  cases subsingleton_or_nontrivial S
  · have := Module.subsingleton S (S ⊗[R] B)
    exact ⟨fun _ _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  have := TauCeti.finite_of_natCast_card_ne_zero hG.ne_zero
  have := Fintype.ofFinite G
  obtain ⟨c, hc⟩ := TauCeti.MulSemiringAction.exists_sum_smul_eq_one_of_isUnit_card
    (B := S ⊗[R] B) hG
  refine TauCeti.Algebra.IsInvariant.of_sum_smul_eq_one hc fun z ↦ ?_
  induction z with
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by simp only [map_add, ha, hb, smul_add, Finset.sum_add_distrib]⟩
  | tmul s b =>
    obtain ⟨r, hr⟩ := Algebra.IsInvariant.isInvariant (A := R) (G := G) (∑ g : G, g • b)
      (smul_sum_smul (G := G) · b)
    exact ⟨r • s, by simp only [Algebra.TensorProduct.rightMulSemiringAction_smul_tmul,
      ← tmul_sum, ← hr, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, Algebra.algebraMap_eq_smul_one r, smul_tmul]⟩

include G in
/-- If `R` is the ring of invariants of a group acting on `B` whose order is invertible in `S`, then
`S` injects into `S ⊗[R] B`: the trace `B → R` maps `1` to the order of the group. -/
theorem TauCeti.Algebra.IsInvariant.faithfulSMul_baseChange_of_isUnit_card [Ring B] [Algebra R B]
    [MulSemiringAction G B] [SMulCommClass G R B] [Algebra.IsInvariant R B G] [FaithfulSMul R B]
    (hG : IsUnit (Nat.card G : S)) : FaithfulSMul S (S ⊗[R] B) := by
  rw [faithfulSMul_iff_algebraMap_injective]
  cases subsingleton_or_nontrivial S
  · exact Function.injective_of_subsingleton _
  have := TauCeti.finite_of_natCast_card_ne_zero hG.ne_zero
  have := Fintype.ofFinite G
  let t := TauCeti.MulSemiringAction.traceCoord (R := R) G (1 : B)
  have ht : t 1 = Nat.card G := FaithfulSMul.algebraMap_injective R B (by
    simp [t, TauCeti.MulSemiringAction.algebraMap_traceCoord])
  have h (s : S) : TensorProduct.rid R S (t.lTensor S (algebraMap S (S ⊗[R] B) s)) =
      Nat.card G * s := by
    simp [ht, Algebra.TensorProduct.algebraMap_apply, Algebra.smul_def]
  exact fun a b hab ↦ hG.mul_left_cancel (by rw [← h, ← h, hab])

end Card

section Trace

variable {G R B : Type*} [Group G] [CommRing R] [CommRing B] [Algebra R B] [MulSemiringAction G B]

/-- If a prime ideal has trivial inertia group in a finite group `G`, then it does not contain all
traces `∑ g, g • b`: modulo the ideal, the elements of `G` induce distinct homomorphisms, and these
are linearly independent. -/
theorem Ideal.exists_sum_smul_notMem_of_inertia_eq_bot [Fintype G] (Q : Ideal B) [Q.IsPrime]
    (hQ : Q.inertia G = ⊥) : ∃ b : B, ∑ g : G, g • b ∉ Q := by
  by_contra! h
  let φ (g : G) : B →* B ⧸ Q := (Ideal.Quotient.mk Q).comp (MulSemiringAction.toRingHom G B g)
  have hφ : Function.Injective φ := fun g h hgh ↦ by
    rw [← mul_inv_eq_one, ← Subgroup.mem_bot, ← hQ, Ideal.mem_inertia]
    intro b
    simpa [φ, Ideal.Quotient.eq, mul_smul] using DFunLike.congr_fun hgh (h⁻¹ • b)
  have hli := (linearIndependent_monoidHom B (B ⧸ Q)).comp φ hφ
  exact one_ne_zero <| Fintype.linearIndependent_iff.mp hli 1 (funext fun b ↦ by
    simpa [φ, ← map_sum] using Ideal.Quotient.eq_zero_iff_mem.mpr (h b)) 1

namespace TauCeti.Algebra.IsInvariant

variable [SMulCommClass G R B] [Algebra.IsInvariant R B G]

/-- Let a finite group `G` act on `B` with ring of invariants `R ⊆ B`. If every prime ideal of `B`
not containing `r : R` has trivial inertia group, then some power of `r` is a trace. -/
theorem exists_sum_smul_eq_algebraMap_pow [Fintype G] [FaithfulSMul R B] {r : R}
    (h : ∀ (Q : Ideal B) [Q.IsPrime], algebraMap R B r ∉ Q → Q.inertia G = ⊥) :
    ∃ (n : ℕ) (b : B), ∑ g : G, g • b = algebraMap R B (r ^ n) := by
  let t := MulSemiringAction.traceCoord (R := R) G (1 : B)
  have ht (b : B) : algebraMap R B (t b) = ∑ g : G, g • b := by
    simp [t, MulSemiringAction.algebraMap_traceCoord]
  -- the traces form an ideal of `R`, so it suffices that every prime containing them contains `r`
  suffices r ∈ Ideal.radical (LinearMap.range t) by
    obtain ⟨n, b, hb⟩ := this
    exact ⟨n, b, by rw [← ht, hb]⟩
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro p ⟨hp, _⟩
  have := Algebra.IsInvariant.isIntegral R B G
  obtain ⟨⟨Q, _, _⟩⟩ := p.nonempty_primesOver (S := B)
  by_contra hr
  obtain ⟨b, hb⟩ := Q.exists_sum_smul_notMem_of_inertia_eq_bot (G := G)
    (h Q (by rwa [← Ideal.mem_of_liesOver Q p r]))
  rw [← ht, ← Ideal.mem_of_liesOver Q p] at hb
  exact hb (hp ⟨b, rfl⟩)

variable (S : Type*) [CommRing S] [Algebra R S]

/-- **Invariants and base change, through a trace.** Let a finite group `G` act on `B` with ring of
invariants `R`, and let `B` be faithfully flat over `R`. If the image in `S` of some trace
`r = ∑ g, g • b` is a nonzerodivisor, then every fixed element of `S ⊗[R] B` comes from `S`. -/
theorem baseChange_of_sum_smul_eq [Fintype G] [Module.FaithfullyFlat R B] {r : R} {b : B}
    (hb : ∑ g : G, g • b = algebraMap R B r) (hr : algebraMap R S r ∈ nonZeroDivisors S) :
    Algebra.IsInvariant S (S ⊗[R] B) G := by
  let t := MulSemiringAction.traceCoord (R := R) G b
  -- the trace of `(1 ⊗ b) * z` comes from `S`
  have ht (z : S ⊗[R] B) : algebraMap S (S ⊗[R] B) (TensorProduct.rid R S (t.lTensor S z)) =
      ∑ g : G, g • ((1 ⊗ₜ b) * z) := by
    induction z with
    | add x y hx hy => simp only [map_add, hx, hy, mul_add, smul_add, Finset.sum_add_distrib]
    | tmul s c =>
      simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        Algebra.TensorProduct.rightMulSemiringAction_smul_tmul, ← tmul_sum, t,
        ← MulSemiringAction.algebraMap_traceCoord (R := R),
        Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        Algebra.algebraMap_eq_smul_one (R := R) (A := B), smul_tmul]
  refine ⟨fun x hx ↦ ?_⟩
  have hx' : algebraMap S (S ⊗[R] B) (TensorProduct.rid R S (t.lTensor S x)) =
      algebraMap S (S ⊗[R] B) (algebraMap R S r) * x := by
    rw [ht, ← IsScalarTower.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply', ← hb,
      tmul_sum, Finset.sum_mul]
    simp [smul_mul', hx]
  obtain ⟨c, hc⟩ : algebraMap R S r ∣ TensorProduct.rid R S (t.lTensor S x) := by
    rw [← Ideal.mem_span_singleton,
      ← Ideal.comap_map_eq_self_of_faithfullyFlat (B := S ⊗[R] B) (Ideal.span _), Ideal.mem_comap,
      Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
    exact ⟨x, hx'⟩
  rw [hc, map_mul] at hx'
  exact ⟨c, (mul_cancel_left_mem_nonZeroDivisors
    (Module.Flat.algebraMap_mem_nonZeroDivisors hr)).mp hx'⟩

/-- **Invariants and base change, away from the points with inertia.** Let a finite group `G` act on
`B` with ring of invariants `R ⊆ B`, and let `B` be flat over `R`. Let `r : R` be such that the
inertia group of every prime ideal of `B` not containing `r` acts trivially on `B`. If the image of
`r` in `S` is a nonzerodivisor, then every fixed element of `S ⊗[R] B` comes from `S`. The action
need not be faithful, and nothing is assumed about the order of `G`. -/
theorem baseChange_of_forall_mem_inertia_smul_eq [Finite G] [Module.Flat R B] [FaithfulSMul R B]
    {r : R} (h : ∀ (Q : Ideal B) [Q.IsPrime], algebraMap R B r ∉ Q →
      ∀ g ∈ Q.inertia G, ∀ b : B, g • b = b)
    (hr : algebraMap R S r ∈ nonZeroDivisors S) : Algebra.IsInvariant S (S ⊗[R] B) G := by
  have := Algebra.IsInvariant.isIntegral R B G
  have := Module.FaithfullyFlat.of_comap_surjective (Algebra.IsIntegral.comap_surjective R B)
  -- replace `G` by its image `G'` in the automorphism group of `B`, which acts faithfully
  let π := (MulSemiringAction.toRingAut G B).rangeRestrict
  let G' := (MulSemiringAction.toRingAut G B).range
  have hπ : Function.Surjective π := MonoidHom.rangeRestrict_surjective _
  -- the action of `G'` is evaluation, so this holds by definition of `toRingAut`
  have hsmul (g : G) (b : B) : π g • b = g • b := rfl
  have : Finite G' := .of_surjective _ hπ
  let := Fintype.ofFinite G'
  have : SMulCommClass G' R B := ⟨hπ.forall.mpr fun g s b ↦ by simp only [hsmul, smul_comm]⟩
  have : Algebra.IsInvariant R B G' :=
    ⟨fun b hb ↦ Algebra.IsInvariant.isInvariant (G := G) b fun g ↦ hb (π g)⟩
  obtain ⟨n, b, hb⟩ := exists_sum_smul_eq_algebraMap_pow (G := G') (r := r) fun Q _ hQ ↦
    (Subgroup.eq_bot_iff_forall _).mpr <| hπ.forall.mpr fun g hg ↦
      Subtype.ext (RingEquiv.ext (h Q hQ g hg))
  have := baseChange_of_sum_smul_eq (G := G') S hb (by rw [map_pow]; exact pow_mem hr n)
  exact ⟨fun x hx ↦ Algebra.IsInvariant.isInvariant (G := G') x (hπ.forall.mpr hx)⟩

end TauCeti.Algebra.IsInvariant

end Trace
