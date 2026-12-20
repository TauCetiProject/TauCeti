/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import TauCeti.GroupTheory.GraphOfGroups.Cyclic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.RepresentationTheory.ToMultiplicative

/-!
# The Euler characteristic of the tame group

Let `q` be a natural number. The tame group has two generators, a Frobenius element `F` and an
inertia element `τ`, and the one relation `F * τ * F⁻¹ = τ ^ q`. When `q` is the order of the
residue field of a local field, it is a dense discrete subgroup of the tame quotient of the Weil
group.

For a representation of this group on a module `M`, the relation gives the complex `M → M × M → M`
with the differentials `m ↦ (τ m - m, F m - m)` and
`(a, b) ↦ F a - (1 + τ + ⋯ + τ ^ (q - 1)) a + b - τ ^ q b`. The second map is the Fox derivative of
the relation: a pair `(a, b)` consists of the values of a one-cocycle at `τ` and `F` exactly when it
is in the kernel.

This file proves that the kernel of the second differential is the module of one-cocycles, and that
the kernel of the first one is the module of invariants. The ranks of the three terms have the
alternating sum zero, so over a field the dimension of `H¹` is the sum of the dimensions of `H⁰` and
of the cokernel of the second differential. The file does not identify this cokernel with `H²`.

The tame group is given by an isomorphism with the presented group of the Baumslag–Solitar relator,
so that the results apply to each group that has this presentation, in each universe.

## Main declarations

* `TauCeti.TameCohomology.d₀` and `TauCeti.TameCohomology.d₁`: the tame complex.
* `TauCeti.TameCohomology.d₁_comp_d₀`: it is a complex.
* `TauCeti.TameCohomology.finrank_ker_d₁`: its Euler characteristic is zero.
* `TauCeti.TameCohomology.cocyclesEquiv`: one-cocycles are the kernel of `d₁`.
* `TauCeti.TameCohomology.ker_d₀`: invariants are the kernel of `d₀`.
* `TauCeti.TameCohomology.finrank_H1`: the dimension of `H¹`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, proof of
  Theorem VIII.1.3 and Proposition VIII.2.2.
-/

public section

universe u

namespace TauCeti.TameCohomology

open groupCohomology GraphOfGroups Module

section Complex

variable {k M : Type*} [CommRing k] [AddCommGroup M] [Module k M]

/-- The first differential `m ↦ (τ m - m, F m - m)` of the tame complex. -/
def d₀ (F τ : End k M) : M →ₗ[k] M × M :=
  (τ - 1).prod (F - 1)

/-- The second differential `(a, b) ↦ F a - (1 + τ + ⋯ + τ ^ (q - 1)) a + b - τ ^ q b` of the tame
complex. -/
def d₁ (q : ℕ) (F τ : End k M) : M × M →ₗ[k] M :=
  (F - ∑ i ∈ Finset.range q, τ ^ i).coprod (1 - τ ^ q)

@[simp]
theorem d₀_apply (F τ : End k M) (m : M) : d₀ F τ m = (τ m - m, F m - m) :=
  (rfl)

@[simp]
theorem d₁_apply (q : ℕ) (F τ : End k M) (x : M × M) :
    d₁ q F τ x = F x.1 - (∑ i ∈ Finset.range q, τ ^ i) x.1 + (x.2 - (τ ^ q) x.2) :=
  (rfl)

/-- The composite of the two differentials is zero because of the tame relation. -/
theorem d₁_comp_d₀ {q : ℕ} {F τ : End k M} (h : F * τ = τ ^ q * F) : d₁ q F τ ∘ₗ d₀ F τ = 0 := by
  have h1 : (F - ∑ i ∈ Finset.range q, τ ^ i) * (τ - 1) + (1 - τ ^ q) * (F - 1) = 0 := by
    rw [sub_mul, geom_sum_mul, mul_sub, h]
    noncomm_ring
  ext m
  exact DFunLike.congr_fun h1 m

/-- **The Euler characteristic of the tame complex is zero.** -/
theorem finrank_ker_d₁ {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (q : ℕ) (F τ : End K V) :
    finrank K (LinearMap.ker (d₁ q F τ)) =
      finrank K (LinearMap.range (d₀ F τ)) + finrank K (LinearMap.ker (d₀ F τ)) +
        finrank K (V ⧸ LinearMap.range (d₁ q F τ)) := by
  have h0 := (d₀ F τ).finrank_range_add_finrank_ker
  have h1 := (d₁ q F τ).finrank_range_add_finrank_ker
  have h2 := (LinearMap.range (d₁ q F τ)).finrank_quotient_add_finrank
  rw [finrank_prod] at h1
  lia

end Complex

section Cocycles

variable {k Γ : Type u} [CommRing k] [Group Γ] {q : ℕ}
  (e : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} ≃* Γ)

/-- The tame relation in a group with the tame presentation. -/
theorem of_true_mul_of_false :
    e (.of true) * e (.of false) = e (.of false) ^ q * e (.of true) := by
  have h := baumslagSolitarRelator_relation (q : ℤ) 1
  rw [zpow_one, zpow_natCast, mul_inv_eq_iff_eq_mul] at h
  simpa using congrArg e h

variable (A : Rep k Γ)

private theorem cocycle_mul (c : cocycles₁ A) (g h : Γ) : c (g * h) = A.ρ g (c h) + c g :=
  (mem_cocycles₁_iff _).mp c.property g h

private theorem cocycle_pow (c : cocycles₁ A) (g : Γ) (n : ℕ) :
    c (g ^ n) = (∑ i ∈ Finset.range n, A.ρ g ^ i) (c g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, cocycle_mul, ih, Finset.sum_range_succ, LinearMap.add_apply,
      map_pow, add_comm]

/-- Evaluation of a one-cocycle on the two generators of the tame group. -/
def evalGenerators :
    cocycles₁ A →ₗ[k] LinearMap.ker (d₁ q (A.ρ (e (.of true))) (A.ρ (e (.of false)))) :=
  LinearMap.codRestrict _
    { toFun c := (c (e (.of false)), c (e (.of true)))
      map_add' _ _ := rfl
      map_smul' _ _ := rfl } fun c ↦ by
    have h := congrArg c (of_true_mul_of_false e)
    rw [cocycle_mul, cocycle_mul, cocycle_pow, map_pow] at h
    simp only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, d₁_apply]
    rw [sub_add_sub_comm, h, sub_eq_zero, add_comm]

@[simp]
theorem coe_evalGenerators (c : cocycles₁ A) :
    (evalGenerators e A c : A × A) = (c (e (.of false)), c (e (.of true))) :=
  (rfl)

theorem evalGenerators_injective : Function.Injective (evalGenerators e A) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have h0 := congrArg Subtype.val hc
  rw [coe_evalGenerators] at h0
  let S : Subgroup (PresentedGroup {baumslagSolitarRelator (q : ℤ) 1}) :=
    { carrier := {x | c (e x) = 0}
      one_mem' := by simp
      mul_mem' := fun {x y} hx hy ↦ by
        change c (e (x * y)) = 0
        rw [map_mul, cocycle_mul, show c (e x) = 0 from hx, show c (e y) = 0 from hy, map_zero,
          add_zero]
      inv_mem' := fun {x} hx ↦ by
        have h := cocycles₁_map_inv c (e x)
        rw [show c (e x) = 0 from hx, neg_zero] at h
        change c (e x⁻¹) = 0
        rw [map_inv]
        exact (A.ρ.apply_bijective (e x)).injective (h.trans (map_zero _).symm) }
  have hgen : Set.range (PresentedGroup.of (rels := {baumslagSolitarRelator (q : ℤ) 1})) ⊆ S := by
    rintro _ ⟨_ | _, rfl⟩
    · exact congrArg Prod.fst h0
    · exact congrArg Prod.snd h0
  have hS : S = ⊤ :=
    top_le_iff.mp (PresentedGroup.closure_range_of _ ▸ (Subgroup.closure_le S).mpr hgen)
  refine cocycles₁_ext fun g ↦ ?_
  have hg : e.symm g ∈ S := hS ▸ Subgroup.mem_top _
  have h : c (e (e.symm g)) = 0 := hg
  rw [e.apply_symm_apply] at h
  exact h

private theorem semidirect_pow (ρ : Representation k Γ A) (a : A) (g : Γ) (n : ℕ) :
    (⟨.ofAdd a, g⟩ : Multiplicative A ⋊[ρ.toMulAut] Γ) ^ n =
      ⟨.ofAdd ((∑ i ∈ Finset.range n, ρ g ^ i) a), g ^ n⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    refine SemidirectProduct.ext ?_ (pow_succ _ _).symm
    rw [SemidirectProduct.mul_left, Finset.sum_range_succ, LinearMap.add_apply, ofAdd_add,
      Representation.toMulAut_apply, map_pow]
    rfl

theorem evalGenerators_surjective : Function.Surjective (evalGenerators e A) := by
  rintro ⟨⟨a, b⟩, hab⟩
  let f : Bool → Multiplicative A ⋊[A.ρ.toMulAut] Γ :=
    fun x ↦ ⟨.ofAdd (cond x b a), e (.of x)⟩
  have hf : ∀ r ∈ ({baumslagSolitarRelator (q : ℤ) 1} : Set (FreeGroup Bool)),
      FreeGroup.lift f r = 1 := by
    rintro _ rfl
    have hp : f false ^ q = _ := semidirect_pow A A.ρ a (e (.of false)) q
    rw [LinearMap.mem_ker, d₁_apply, sub_add_sub_comm, sub_eq_zero] at hab
    rw [lift_baumslagSolitarRelator, zpow_one, zpow_natCast, mul_inv_eq_one, mul_inv_eq_iff_eq_mul,
      hp]
    refine SemidirectProduct.ext ?_ (of_true_mul_of_false e)
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, Representation.toMulAut_apply,
      Representation.toMulAut_apply, map_pow]
    exact congrArg Multiplicative.ofAdd ((add_comm _ _).trans hab)
  let s : Γ →* Multiplicative A ⋊[A.ρ.toMulAut] Γ := (PresentedGroup.toGroup hf).comp e.symm
  have hs (g : Γ) : (s g).right = g := by
    have h : (SemidirectProduct.rightHom.comp (PresentedGroup.toGroup hf)) = e.toMonoidHom :=
      PresentedGroup.ext fun x ↦ by simp [f]
    exact (DFunLike.congr_fun h (e.symm g)).trans (e.apply_symm_apply g)
  have hgen (x : Bool) : s (e (.of x)) = f x := by simp [s]
  refine ⟨⟨fun g ↦ (s g).left.toAdd, (mem_cocycles₁_iff _).mpr fun g h ↦ ?_⟩, ?_⟩
  · rw [map_mul, SemidirectProduct.mul_left, hs]
    simp [add_comm]
  · ext
    · simp [hgen, f]
    · simp [hgen, f]

/-- **One-cocycles of the tame group.** They are the kernel of the second differential of the tame
complex. -/
noncomputable def cocyclesEquiv :
    cocycles₁ A ≃ₗ[k] LinearMap.ker (d₁ q (A.ρ (e (.of true))) (A.ρ (e (.of false)))) :=
  .ofBijective (evalGenerators e A) ⟨evalGenerators_injective e A, evalGenerators_surjective e A⟩

end Cocycles

section Euler

variable {k Γ : Type u} [Field k] [Group Γ] {q : ℕ}
  (e : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} ≃* Γ) (A : Rep.{u} k Γ)

/-- The kernel of the first differential consists of the invariants. -/
theorem ker_d₀ :
    LinearMap.ker (d₀ (A.ρ (e (.of true))) (A.ρ (e (.of false)))) = A.ρ.invariants := by
  ext m
  rw [LinearMap.mem_ker, d₀_apply, Prod.mk_eq_zero, sub_eq_zero, sub_eq_zero,
    Representation.mem_invariants]
  refine ⟨fun h g ↦ ?_, fun h ↦ ⟨h _, h _⟩⟩
  let c : cocycles₁ A := ⟨d₀₁ A m, d₀₁_apply_mem_cocycles₁ m⟩
  have hc : c = 0 := evalGenerators_injective e A (Subtype.ext (Prod.ext
    (sub_eq_zero.mpr h.1) (sub_eq_zero.mpr h.2)))
  exact sub_eq_zero.mp (congrArg (fun x : cocycles₁ A ↦ x g) hc)

/-- **The Euler characteristic of the tame group is zero.** -/
theorem finrank_H1 [FiniteDimensional k A] :
    finrank k (H1 A) = finrank k A.ρ.invariants +
      finrank k (A ⧸ LinearMap.range (d₁ q (A.ρ (e (.of true))) (A.ρ (e (.of false))))) := by
  have : FiniteDimensional k (cocycles₁ A) := (cocyclesEquiv e A).symm.finiteDimensional
  have h1 := (H1π A).hom.finrank_range_add_finrank_ker
  have hsurj : LinearMap.range (H1π A).hom = ⊤ :=
    LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  have hker : finrank k (LinearMap.ker (H1π A).hom) = finrank k (coboundaries₁ A) := by
    have h : LinearMap.ker (H1π A).hom = LinearMap.range (coboundariesToCocycles₁ A) := by
      ext x
      rw [LinearMap.mem_ker, H1π_eq_zero_iff, Submodule.range_inclusion]
      rfl
    rw [h, LinearMap.finrank_range_of_inj (Submodule.inclusion_injective _)]
  have h2 := (d₀₁ A).hom.finrank_range_add_finrank_ker
  have h3 := (d₀ (A.ρ (e (.of true))) (A.ρ (e (.of false)))).finrank_range_add_finrank_ker
  have h4 := finrank_ker_d₁ q (A.ρ (e (.of true))) (A.ρ (e (.of false)))
  rw [hsurj, finrank_top, hker, (cocyclesEquiv e A).finrank_eq, h4, ker_d₀] at h1
  rw [d₀₁_ker_eq_invariants] at h2
  rw [ker_d₀] at h3
  change finrank k (coboundaries₁ A) + _ = finrank k A at h2
  lia

end Euler

end TauCeti.TameCohomology
