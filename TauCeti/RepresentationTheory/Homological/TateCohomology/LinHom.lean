/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic
public import Mathlib.GroupTheory.PGroup
import TauCeti.Algebra.GroupAction.TypeTags
import TauCeti.GroupTheory.FiniteAbelian.TorsionFree
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.RepresentationTheory.Homological.TateCohomology.LowDegree
import TauCeti.RepresentationTheory.Homological.TateCohomology.NakayamaRim
import TauCeti.RepresentationTheory.Homological.TateCohomology.TrivialityCriterion

/-!
# Homomorphisms from a lattice into a cohomologically trivial module

Let `G` be a finite group and `k` a principal ideal domain of characteristic zero in which every
prime number is a unit or generates a maximal ideal, for instance `ℤ`. A representation of `G` over
`k` is cohomologically trivial if its Tate cohomology vanishes in every degree on every subgroup.

Let `X` be a representation on a finite free `k`-module, and `A` a cohomologically trivial one. The
representation of `G` on the linear maps `X → A` by conjugation is `X^∨ ⊗ A`, so it is
cohomologically trivial by the theorem of Nakayama and Rim
(`Rep.isZero_res_tensor_of_isZero_res_of_flat_left`).

By Tate's criterion, `A` is cohomologically trivial as soon as the Tate cohomology of every subgroup
of prime-power order vanishes in degrees `0` and `1`. This says that every invariant element is a
norm and that every crossed homomorphism is principal. This file states the resulting vanishing of
`H¹(G, Hom(X, A))` with these elementary hypotheses and with explicit cocycles, for `ℤ`-modules
written additively or multiplicatively. The multiplicative form applies to the group `Hom(X, Lˣ)` of
points of a torus with character group `X`.

## Main results

* `Rep.isZero_res_linHom_of_isZero_res`: linear maps from a lattice into a cohomologically trivial
  module form a cohomologically trivial module.
* `Rep.isZero_res_ofDistribMulAction_of_forall_isPGroup`: Tate's criterion in degrees zero and one,
  with explicit norms and cocycles.
* `TauCeti.exists_addMonoidHom_eq_smul_sub_of_forall_isPGroup`,
  `TauCeti.exists_monoidHom_eq_inv_mul_smul_of_forall_isPGroup`: cocycles with values in the
  homomorphisms from a finitely generated torsion-free abelian group are coboundaries.

## References

* J.-P. Serre, *Local Fields*, Chapter IX, §§3–5.
* K. S. Brown, *Cohomology of Groups*, Chapter VI, §8.
-/

public section

open CategoryTheory Limits groupCohomology

universe u

namespace Rep

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

/-- **Linear maps from a lattice into a cohomologically trivial module.** Let `k` be a principal
ideal domain of characteristic zero in which every prime number is a unit or generates a maximal
ideal. If `A` is cohomologically trivial and `X` is finite and projective over `k`, then the
representation of `G` on the `k`-linear maps `X → A` by conjugation is cohomologically trivial: it
is the tensor product of the dual of `X` with `A`. -/
theorem isZero_res_linHom_of_isZero_res [IsDomain k] [IsPrincipalIdealRing k] [CharZero k]
    (hk : ∀ p : ℕ, p.Prime → IsUnit (p : k) ∨ (Ideal.span {(p : k)}).IsMaximal)
    (A : Rep k G)
    (hA : ∀ (S : Subgroup G) [Fintype S] (n : ℤ),
      IsZero (tateCohomology (res S.subtype A) n))
    (X : Rep k G) [Module.Finite k X.V] [Module.Projective k X.V]
    (S : Subgroup G) [Fintype S] (n : ℤ) :
    IsZero (tateCohomology (res S.subtype (of (Representation.linHom X.ρ A.ρ))) n) :=
  have : Module.Flat k (of X.ρ.dual).V := inferInstanceAs (Module.Flat k (Module.Dual k X.V))
  (isZero_res_tensor_of_isZero_res_of_flat_left hk A hA (of X.ρ.dual) S n).of_iso
    ((tateCohomologyFunctor n).mapIso ((resFunctor S.subtype).mapIso
      (mkIso (Representation.Equiv.dualTensorHom X.ρ A.ρ)).symm))

/-- **The triviality criterion in degrees zero and one, for explicit cocycles.** Let a finite group
`G` act on a `k`-module `M`. Suppose that for every subgroup `S` of prime-power order each
`S`-invariant element of `M` is a norm `∑ s • y`, and each crossed homomorphism `S → M` is
principal. Then the Tate cohomology of `M` vanishes in every degree on every subgroup of `G`. -/
theorem isZero_res_ofDistribMulAction_of_forall_isPGroup {M : Type u} [AddCommGroup M] [Module k M]
    [DistribMulAction G M] [SMulCommClass G k M]
    (h₀ : ∀ (p : ℕ) [Fact p.Prime] (S : Subgroup G) [Fintype S], IsPGroup p S →
      ∀ x : M, (∀ s : S, s • x = x) → ∃ y : M, ∑ s : S, s • y = x)
    (h₁ : ∀ (p : ℕ) [Fact p.Prime] (S : Subgroup G), IsPGroup p S →
      ∀ f : S → M, IsCocycle₁ f → IsCoboundary₁ f)
    (S : Subgroup G) [Fintype S] (n : ℤ) :
    IsZero (tateCohomology (res S.subtype (ofDistribMulAction k G M)) n) := by
  refine TauCeti.TateCohomology.isZero_of_forall_isPGroup _ (q := 0) (fun p _ S _ hS ↦ ?_)
    (fun p _ S _ hS ↦ ?_) S n
  · refine ModuleCat.isZero_iff_subsingleton.2 (subsingleton_of_forall_eq 0 fun x ↦ ?_)
    induction x using TauCeti.TateCohomology.H0_induction_on with | h y => ?_
    rw [TauCeti.TateCohomology.H0π_eq_zero_iff, Submodule.submoduleOf, Submodule.mem_comap]
    obtain ⟨z, hz⟩ := h₀ p S hS y.val y.property
    exact ⟨z, (LinearMap.sum_apply _ _ _).trans hz⟩
  · refine ((TateCohomology.isoGroupCohomology 1).app _).isZero_iff.2 ?_
    refine ModuleCat.isZero_iff_subsingleton.2 (subsingleton_of_forall_eq 0 fun x ↦ ?_)
    induction x using H1_induction_on with | h f => ?_
    rw [H1π_eq_zero_iff]
    obtain ⟨y, hy⟩ := h₁ p S hS f ((mem_cocycles₁_iff f.val).1 f.property)
    exact ⟨y, funext hy⟩

/-- **Cocycles of linear maps from a lattice.** Let a finite group `G` act on a `k`-module `M` and
on a finite projective `k`-module `X`. Suppose that for every subgroup `S` of prime-power order each
`S`-invariant element of `M` is a norm and each crossed homomorphism `S → M` is principal. Then
every `1`-cocycle of `G` in the linear maps `X → M`, on which `G` acts by conjugation, is a
coboundary. -/
theorem exists_linearMap_eq_smul_sub_of_forall_isPGroup [IsDomain k] [IsPrincipalIdealRing k]
    [CharZero k]
    (hk : ∀ p : ℕ, p.Prime → IsUnit (p : k) ∨ (Ideal.span {(p : k)}).IsMaximal)
    {M X : Type u} [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
    [AddCommGroup X] [Module k X] [DistribMulAction G X] [SMulCommClass G k X]
    [Module.Finite k X] [Module.Projective k X]
    (h₀ : ∀ (p : ℕ) [Fact p.Prime] (S : Subgroup G) [Fintype S], IsPGroup p S →
      ∀ x : M, (∀ s : S, s • x = x) → ∃ y : M, ∑ s : S, s • y = x)
    (h₁ : ∀ (p : ℕ) [Fact p.Prime] (S : Subgroup G), IsPGroup p S →
      ∀ f : S → M, IsCocycle₁ f → IsCoboundary₁ f)
    (c : G → X →ₗ[k] M) (hc : ∀ g h x, c (g * h) x = g • c h (g⁻¹ • x) + c g x) :
    ∃ b : X →ₗ[k] M, ∀ g x, c g x = g • b (g⁻¹ • x) - b x := by
  have := Fintype.ofFinite (⊤ : Subgroup G)
  have : Module.Finite k (ofDistribMulAction k G X).V := ‹Module.Finite k X›
  have : Module.Projective k (ofDistribMulAction k G X).V := ‹Module.Projective k X›
  have h := isZero_res_linHom_of_isZero_res hk (ofDistribMulAction k G M)
    (isZero_res_ofDistribMulAction_of_forall_isPGroup h₀ h₁) (ofDistribMulAction k G X) ⊤ 1
  replace h := ((TateCohomology.isoGroupCohomology 1).app _).isZero_iff.1 h
  have hf : (fun s : (⊤ : Subgroup G) ↦ c s) ∈ cocycles₁ (res (⊤ : Subgroup G).subtype
      (of (Representation.linHom (ofDistribMulAction k G X).ρ (ofDistribMulAction k G M).ρ))) := by
    refine (mem_cocycles₁_iff _).2 fun s t ↦ LinearMap.ext fun x ↦ ?_
    exact hc s t x
  obtain ⟨b, hb⟩ := (H1π_eq_zero_iff ⟨_, hf⟩).1 ((ModuleCat.isZero_iff_subsingleton.1 h).elim _ _)
  exact ⟨b, fun g x ↦ (LinearMap.congr_fun (congr_fun hb ⟨g, Subgroup.mem_top g⟩) x).symm⟩

end Rep

namespace TauCeti

/-- **Cocycles of homomorphisms from a lattice.** Let a finite group `G` act on an abelian group `M`
and on a finitely generated torsion-free abelian group `X`. Suppose that for every subgroup `S` of
prime-power order each `S`-invariant element of `M` is a norm `∑ s • y` and each crossed
homomorphism `S → M` is principal. Then every `1`-cocycle of `G` in the homomorphisms `X → M`, on
which `G` acts by conjugation, is a coboundary. -/
theorem exists_addMonoidHom_eq_smul_sub_of_forall_isPGroup {G X M : Type u} [Group G] [Finite G]
    [AddCommGroup X] [AddGroup.FG X] [IsAddTorsionFree X] [DistribMulAction G X] [AddCommGroup M]
    [DistribMulAction G M]
    (h₀ : ∀ (p : ℕ) [Fact p.Prime] (S : Subgroup G) [Fintype S], IsPGroup p S →
      ∀ x : M, (∀ s : S, s • x = x) → ∃ y : M, ∑ s : S, s • y = x)
    (h₁ : ∀ (p : ℕ) [Fact p.Prime] (S : Subgroup G), IsPGroup p S →
      ∀ f : S → M, IsCocycle₁ f → IsCoboundary₁ f)
    (c : G → X →+ M) (hc : ∀ g h x, c (g * h) x = g • c h (g⁻¹ • x) + c g x) :
    ∃ b : X →+ M, ∀ g x, c g x = g • b (g⁻¹ • x) - b x := by
  -- The cohomology of `G` is defined over a coefficient ring in the universe of `G`.
  let k := ULift.{u} ℤ
  let e : ℤ ≃+* k := ULift.ringEquiv.symm
  have : IsPrincipalIdealRing k := .of_surjective e.toRingHom e.surjective
  have : CharZero k := ⟨fun m n h ↦ Nat.cast_injective (R := ℤ) (congrArg ULift.down h)⟩
  have hk (p : ℕ) (hp : p.Prime) : IsUnit (p : k) ∨ (Ideal.span {(p : k)}).IsMaximal := by
    have h := (MulEquiv.prime_iff e).2 (Nat.prime_iff_prime_int.1 hp)
    rw [map_natCast] at h
    exact .inr (PrincipalIdealRing.isMaximal_of_irreducible h.irreducible)
  have : Module.Finite ℤ X := Module.Finite.iff_addGroup_fg.2 inferInstance
  have : Module.Finite k X := .of_restrictScalars_finite ℤ _ _
  have : Module.Free ℤ X := Module.free_int_of_isAddTorsionFree X
  have : Module.IsTorsionFree k X := ⟨fun n hn ↦
    smul_right_injective X (r := n.down) fun h ↦ hn.ne_zero (ULift.down_injective h)⟩
  have : SMulCommClass G k M := ⟨fun g n x ↦ smul_comm g n.down x⟩
  have : SMulCommClass G k X := ⟨fun g n x ↦ smul_comm g n.down x⟩
  let l (f : X →+ M) : X →ₗ[k] M := { f with map_smul' := fun n x ↦ map_zsmul f n.down x }
  obtain ⟨b, hb⟩ := Rep.exists_linearMap_eq_smul_sub_of_forall_isPGroup hk h₀ h₁
    (fun g ↦ l (c g)) hc
  exact ⟨b.toAddMonoidHom, hb⟩

/-- **Cocycles of homomorphisms from a lattice, written multiplicatively.** Let a finite group `G`
act on an abelian group `M` and on a finitely generated torsion-free abelian group `X`. Suppose that
for every subgroup `S` of prime-power order each `S`-invariant element of `M` is a norm `∏ s • y`
and each crossed homomorphism `S → M` is principal. Then every `1`-cocycle `c` of `G` in the
homomorphisms `X → M`, on which `G` acts by conjugation, has the form `c g = b⁻¹ * g(b)`. -/
theorem exists_monoidHom_eq_inv_mul_smul_of_forall_isPGroup {G X M : Type u} [Group G] [Finite G]
    [CommGroup X] [Group.FG X] [IsMulTorsionFree X] [MulDistribMulAction G X] [CommGroup M]
    [MulDistribMulAction G M]
    (h₀ : ∀ (p : ℕ) [Fact p.Prime] (S : Subgroup G) [Fintype S], IsPGroup p S →
      ∀ x : M, (∀ s : S, s • x = x) → ∃ y : M, ∏ s : S, s • y = x)
    (h₁ : ∀ (p : ℕ) [Fact p.Prime] (S : Subgroup G), IsPGroup p S →
      ∀ f : S → M, IsMulCocycle₁ f → IsMulCoboundary₁ f)
    (c : G → X →* M) (hc : ∀ g h x, c (g * h) x = c g x * g • c h (g⁻¹ • x)) :
    ∃ b : X →* M, ∀ g x, c g x = (b x)⁻¹ * g • b (g⁻¹ • x) := by
  have h₀' (p : ℕ) [Fact p.Prime] (S : Subgroup G) [Fintype S] (hS : IsPGroup p S)
      (x : Additive M) (hx : ∀ s : S, s • x = x) : ∃ y : Additive M, ∑ s : S, s • y = x := by
    obtain ⟨y, hy⟩ := h₀ p S hS x.toMul hx
    exact ⟨.ofMul y, by rw [← ofMul_toMul x, ← hy, ofMul_prod]; rfl⟩
  have h₁' (p : ℕ) [Fact p.Prime] (S : Subgroup G) (hS : IsPGroup p S) (f : S → Additive M)
      (hf : IsCocycle₁ f) : IsCoboundary₁ f := by
    obtain ⟨y, hy⟩ := h₁ p S hS f hf
    exact ⟨.ofMul y, hy⟩
  obtain ⟨b, hb⟩ := exists_addMonoidHom_eq_smul_sub_of_forall_isPGroup h₀' h₁'
    (fun g ↦ (c g).toAdditive) fun g h x ↦ (hc g h x.toMul).trans (mul_comm _ _)
  exact ⟨MonoidHom.toAdditive.symm b, fun g x ↦
    (congrArg Additive.toMul (hb g (.ofMul x))).trans (div_eq_inv_mul _ _)⟩

end TauCeti
