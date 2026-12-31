/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Dual.Basic
public import TauCeti.RepresentationTheory.Smooth.UOperator.Basic
public import TauCeti.Topology.Algebra.Group.ContractingLevel
import TauCeti.Algebra.Group.Subgroup.OrderedProduct
import TauCeti.RepresentationTheory.Smooth.Dual.Invariants

/-!
# The operators `U_t` at a contracting level

Let `ρ` be a smooth representation of `G` on `V`, let `φ : M → G` be a homomorphism, and let `K` be
a compact contracting level for subgroups `N`, `N'` of `G` and an element `a` of `M`
(`Subgroup.IsContractingLevel`), with pro-order invertible in the coefficient ring. This file
studies the powers of the operator `U = e_K ∘ ρ(φ a)` on `V^K`.

## Main results

* `Representation.invariantsUOperator_pow_of_isContractingLevel`: `U ^ k` is the operator of
  `φ(a) ^ k`.
* `Representation.eventually_exists_invariantsUOperator_pow_apply_eq_of_isContractingLevel`: for
  every vector `v` and all large `k`, the average of `ρ(φ(a) ^ k) v` over `K` lies in the range of
  a given power of `U`.
* `Representation.invariantsUOperator_smoothDual_pow_apply_eq_zero`: a `K`-invariant smooth linear
  form `l` is killed by the `k`-th power of the operator of `φ(a⁻¹)` on the smooth dual if
  `l ∘ ρ(φ(a) ^ k)` vanishes on `V^K`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §4.1–4.2.
-/

public section

open Filter Module TauCeti

namespace Representation

variable {A G M V : Type*} [CommRing A] [Group G] [Group M] [AddCommGroup V] [Module A V]
  (ρ : Representation A G V) {φ : M →* G} [TopologicalSpace G] [SeparatelyContinuousMul G]
  [IsSmooth ρ] {N N' : Subgroup G} {a : M}

section Compact

variable {K : Subgroup G} [CompactSpace K]

/-- Let `K` be a contracting level for `N`, `N'` and `a`, and let conjugation by `a` map `φ⁻¹(K)`
into itself. The powers of `U = e_K ∘ ρ(φ a)` on `V^K` are the operators of the powers of `φ a`. -/
theorem invariantsUOperator_pow_of_isContractingLevel (hK : HasUnitProOrder A K)
    (hl : K.IsContractingLevel N N' φ a) (ha : ∀ m ∈ K.comap φ, a * m * a⁻¹ ∈ K.comap φ) (k : ℕ) :
    ρ.invariantsUOperator K hK (φ a) ^ k = ρ.invariantsUOperator K hK (φ a ^ k) :=
  ρ.invariantsUOperator_pow K hK (fun c hc ↦
    let ⟨n, hn, m, hm, n', hn', h⟩ := hl.exists_eq_mul c hc
    ⟨n * φ m, n', h, by simpa using hl.pow_conj_mul_mem ha 1 hn hm,
      fun j ↦ (Subgroup.mem_inf.1 (hl.inv_pow_conj_mem j hn')).1⟩) k

/-- Let `K` be a contracting level for `N`, `N'` and `a`, and let conjugation by `a` map `φ⁻¹(K)`
into itself. For every vector `v` and all large `k`, the average of `ρ (φ(a) ^ k) v` over `K` lies
in the range of any given power of `U = e_K ∘ ρ(φ a)` on `V^K`. -/
theorem eventually_exists_invariantsUOperator_pow_apply_eq_of_isContractingLevel
    (hK : HasUnitProOrder A K) (hl : K.IsContractingLevel N N' φ a)
    (ha : ∀ m ∈ K.comap φ, a * m * a⁻¹ ∈ K.comap φ) (j : ℕ) (v : V) :
    ∀ᶠ k : ℕ in atTop, ∃ y : invariants (ρ.comp K.subtype),
      ((ρ.invariantsUOperator K hK (φ a) ^ j) y : V) = ρ.uOperator K hK (φ a ^ k) v := by
  obtain ⟨i, hi⟩ := eventually_atTop.1
    (IsSmooth.eventually_forall_apply_apply_eq (ρ := ρ) (L := (K ⊓ N' : Subgroup G))
      (fun _ ↦ hl.eventually_forall_inv_pow_conj_mem) v)
  filter_upwards [eventually_ge_atTop (j + i)] with k hk
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  -- `ρ (φ(a) ^ j)` does not see the average of `ρ (φ(a) ^ (i + r)) v` over `K`.
  have hfac : ∀ c ∈ K, ∃ x y : G, c = x * y ∧ φ a ^ j * x * (φ a ^ j)⁻¹ ∈ K ∧
      ρ y (ρ (φ a ^ (i + r)) v) = ρ (φ a ^ (i + r)) v := fun c hc ↦ by
    obtain ⟨n, hn, m, hm, n', hn', h⟩ := hl.exists_eq_mul c hc
    exact ⟨n * φ m, n', h, hl.pow_conj_mul_mem ha j hn hm, hi _ (Nat.le_add_right i r) n' hn'⟩
  refine ⟨⟨_, ρ.uOperator_apply_mem_invariants K hK (φ a ^ (i + r)) v⟩, ?_⟩
  calc ((ρ.invariantsUOperator K hK (φ a) ^ j) ⟨_, _⟩ : V)
      = ρ.uOperator K hK (φ a ^ j) (ρ.uOperator K hK (φ a ^ (i + r)) v) := by
        rw [ρ.invariantsUOperator_pow_of_isContractingLevel hK hl ha, coe_invariantsUOperator_apply]
    _ = smoothAverage (ρ.comp K.subtype) hK (ρ (φ a ^ j) (ρ (φ a ^ (i + r)) v)) := by
        rw [uOperator_apply, uOperator_apply]
        exact map_apply_smoothAverage_of_factor ρ K hK (smoothAverage (ρ.comp K.subtype) hK)
          (fun c hc w ↦ smoothAverage_apply_apply (ρ.comp K.subtype) hK ⟨c, hc⟩ w) hfac
    _ = ρ.uOperator K hK (φ a ^ (j + i + r)) v := by
        rw [uOperator_apply, add_assoc, pow_add (φ a) j, map_mul, mul_apply_eq_comp]

/-- Let `K` be a compact contracting level for `N`, `N'` and `a` of invertible pro-order, let
conjugation by `a` map `φ⁻¹(K)` into itself, and let `l` be a smooth linear form that is invariant
under `K`. If `l ∘ ρ(φ(a) ^ k)` vanishes on `V^K`, then the `k`-th power of `e_K ∘ ρ^∨(φ a⁻¹)` kills
`l`. -/
theorem invariantsUOperator_smoothDual_pow_apply_eq_zero (hK : HasUnitProOrder A K)
    (hl : K.IsContractingLevel N N' φ a) (ha : ∀ m ∈ K.comap φ, a * m * a⁻¹ ∈ K.comap φ)
    {l : ρ.dual.smoothVectors.toSubmodule}
    (hlK : l ∈ invariants (V := ρ.dual.smoothVectors.toSubmodule)
      (ρ.smoothDual.comp K.subtype)) {k : ℕ}
    (hk : ∀ x ∈ invariants (ρ.comp K.subtype), (l : Dual A V) (ρ (φ (a ^ k)) x) = 0) :
    (ρ.smoothDual.invariantsUOperator K hK (φ a⁻¹) ^ k) ⟨l, hlK⟩ = 0 := by
  -- The `k`-th power of the operator of `φ a⁻¹` is the operator of `φ a⁻¹ ^ k`.
  rw [invariantsUOperator_pow (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual K hK
    (Subgroup.exists_eq_mul_forall_inv_pow_conj_mem (N := N')
      (L := (K ⊓ N : Subgroup G)) (fun _ ↦ hl.exists_eq_mul_symm)
      (fun _ h ↦ (Subgroup.mem_inf.1 h).1)
      (by simpa using ha) (by simpa using fun n' hn' hN' ↦
        (Subgroup.mem_inf.1 (hl.inv_conj_mem n' (Subgroup.mem_inf.2 ⟨hn', hN'⟩))).1)
      (by simpa using hl.conj_mem)) k]
  refine Subtype.ext ?_
  rw [coe_invariantsUOperator_apply, ZeroMemClass.coe_zero]
  have hmem := ρ.smoothDual.uOperator_apply_mem_invariants K hK (φ a⁻¹ ^ k) l
  -- A form fixed by `K` is zero if it vanishes on `V^K`, where averaging does not change it.
  refine ρ.smoothDual_ext_of_invariants K hK
    (fun u hu ↦ mem_stabilizer_smoothDual_iff.1 (mem_invariants_comp_subtype_iff.1 hmem hu))
    (fun _ _ _ ↦ by simp only [ZeroMemClass.coe_zero, LinearMap.zero_apply]) fun v hv ↦ ?_
  have havg := map_smoothAverage_of_forall_apply_eq (ρ.smoothDual.comp K.subtype) hK
    (Dual.eval A V v ∘ₗ ρ.dual.smoothVectors.toSubmodule.subtype)
    (v := ρ.smoothDual (φ a⁻¹ ^ k) l) fun c ↦ by
      simp only [LinearMap.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype,
        Submodule.subtype_apply, Dual.eval_apply]
      rw [smoothDual_apply_coe, hv _ (inv_mem c.property)]
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, Dual.eval_apply] at havg
  rw [uOperator_apply, havg, ZeroMemClass.coe_zero, LinearMap.zero_apply]
  rw [smoothDual_apply_coe, map_inv φ, inv_pow, inv_inv, ← map_pow φ]
  exact hk v (mem_invariants_comp_subtype_iff.2 fun u hu ↦ mem_stabilizer.2 (hv u hu))

end Compact

end Representation
