/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Subgroup.IwahoriFactorization
public import TauCeti.RepresentationTheory.Smooth.Dual.Basic
public import TauCeti.RepresentationTheory.Smooth.UOperator.Basic
import TauCeti.RepresentationTheory.Smooth.UOperator.Adjoint

/-!
# The operators `U_a` of positive elements

Let `ρ` be a smooth representation of `G` on `V`, let `φ : M → G` be a homomorphism, and let `K` be
a compact subgroup of `G`, of pro-order invertible in the coefficients, with an Iwahori
factorization `K = (K ∩ N) φ(K_M) (K ∩ N')`, where `K_M = φ⁻¹(K)`
(`Subgroup.HasIwahoriFactorization`). Then the operators `U_a = e_K ∘ ρ(φ a)` on `V^K` are
multiplicative on the positive elements `a` of `M` with `a⁻¹ K_M a ⊆ K_M`. Products of the double
coset operators `[K φ(a) K]`, for which `K` need not be compact, are in
`TauCeti.RepresentationTheory.HeckeOperator.Positive`.

## Main results

* `Representation.invariantsUOperator_mul_of_mem_positiveSubmonoid`,
  `Representation.invariantsUOperator_pow_of_mem_positiveSubmonoid`: products and powers of the
  operators `U_a`.
* `Representation.invariantsUOperator_pow_of_forall_mul_mul_inv_mem`: the powers of `U_a` for a
  positive `a` with `a K_M a⁻¹ ⊆ K_M`.
* `Representation.eventually_exists_invariantsUOperator_pow_apply_eq_of_mem_positiveSubmonoid`: for
  positive `a` with `a K_M a⁻¹ ⊆ K_M` such that the powers of `φ(a)⁻¹` contract `K ∩ N'` uniformly
  to the identity, and for each fixed exponent `j` and vector `v`, the average of `ρ(φ(a) ^ k) v`
  over `K` lies in the range of `U_a ^ j` for all large `k` (depending on `j` and `v`).
* `Representation.invariantsUOperator_smoothDual_pow_apply_eq_zero_of_mem_positiveSubmonoid`: for
  positive `a` with `a K_M a⁻¹ ⊆ K_M`, a `K`-invariant smooth linear form `l` is killed by the
  `k`-th power of the operator of `φ(a)⁻¹` on the smooth dual if `l ∘ ρ(φ(a) ^ k)` vanishes on
  `V^K`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §4.1–4.2.
* J. Bernstein, *Second adjointness for representations of reductive `p`-adic groups* (1987),
  §5.1–5.3.
-/

public section

open Filter Topology

namespace Representation

variable {A G M V : Type*} [CommRing A] [Group G] [Group M] [AddCommGroup V] [Module A V]
  [TopologicalSpace G] [SeparatelyContinuousMul G] {φ : M →* G} {N N' K : Subgroup G} {a b : M}

section HasIwahoriFactorization

variable (ρ : Representation A G V) [IsSmooth ρ] [CompactSpace K]
  (hK : TauCeti.HasUnitProOrder A K) (hf : K.HasIwahoriFactorization N N' φ)
  (ha : a ∈ K.positiveSubmonoid N N' φ) (hb : b ∈ K.positiveSubmonoid N N' φ)

include hf ha hb in
/-- Let `ρ` be smooth and `K` compact, of pro-order invertible in `A`. If `K` has an Iwahori
factorization, then `U_a U_b = U_{ab}` on `V^K` for positive elements `a` and `b`, where `b⁻¹`
conjugates `φ⁻¹(K)` into itself. -/
theorem invariantsUOperator_mul_of_mem_positiveSubmonoid
    (hbK : ∀ m ∈ K.comap φ, b⁻¹ * m * b ∈ K.comap φ) :
    ρ.invariantsUOperator K hK (φ a) * ρ.invariantsUOperator K hK (φ b) =
      ρ.invariantsUOperator K hK (φ (a * b)) := by
  ext v
  simp only [mul_apply_eq_comp, coe_invariantsUOperator_apply, map_mul]
  exact ρ.uOperator_uOperator_apply K hK
    (fun c hc ↦ hf.exists_eq_mul_of_mem_positiveSubmonoid ha hb hbK hc) v.property

include hf ha in
/-- Let `ρ` be smooth and `K` compact, of pro-order invertible in `A`. If `K` has an Iwahori
factorization, then `U_a ^ n = U_{a ^ n}` on `V^K` for a positive element `a` such that `a⁻¹`
conjugates `φ⁻¹(K)` into itself. -/
theorem invariantsUOperator_pow_of_mem_positiveSubmonoid
    (haK : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ) (n : ℕ) :
    ρ.invariantsUOperator K hK (φ a) ^ n = ρ.invariantsUOperator K hK (φ (a ^ n)) := by
  rw [map_pow]
  refine ρ.invariantsUOperator_pow K hK (fun c hc ↦ ?_) n
  obtain ⟨x, hx, y, hcy, hy⟩ := hf.exists_eq_mul_forall_inv_pow_mul_mul_mem ha haK hc
  exact ⟨x, y, hcy, ((Subgroup.mem_positiveSubmonoid_iff.1 ha).1 x hx).1, hy⟩

end HasIwahoriFactorization

/-! ### Positive elements that conjugate `φ⁻¹(K)` into itself -/

section Conj

variable (ρ : Representation A G V) [IsSmooth ρ] [CompactSpace K]

/-- Let `K` factor as `(K ∩ N) φ(φ⁻¹(K)) (K ∩ N')`, not necessarily with unique factors, and let `a`
be a positive element that conjugates `φ⁻¹(K)` into itself. Then `U_a ^ k = U_{a ^ k}` on `V^K`. In
`Representation.invariantsUOperator_pow_of_mem_positiveSubmonoid` it is `a⁻¹` that conjugates
`φ⁻¹(K)` into itself. -/
theorem invariantsUOperator_pow_of_forall_mul_mul_inv_mem (hK : TauCeti.HasUnitProOrder A K)
    (hdec : ∀ c ∈ K, ∃ n ∈ K ⊓ N, ∃ m ∈ K.comap φ, ∃ n' ∈ K ⊓ N', c = n * φ m * n')
    (ha : a ∈ K.positiveSubmonoid N N' φ) (haK : ∀ m ∈ K.comap φ, a * m * a⁻¹ ∈ K.comap φ) (k : ℕ) :
    ρ.invariantsUOperator K hK (φ a) ^ k = ρ.invariantsUOperator K hK (φ a ^ k) :=
  ρ.invariantsUOperator_pow K hK (fun c hc ↦
    let ⟨n, hn, m, hm, n', hn', h⟩ := hdec c hc
    ⟨n * φ m, n', h,
      by simpa using Subgroup.pow_mul_mul_map_mul_inv_mem_of_mem_positiveSubmonoid ha haK 1 hn hm,
      fun j ↦
        (Subgroup.mem_inf.1 (Subgroup.inv_pow_mul_mul_mem_of_mem_positiveSubmonoid ha j hn')).1⟩) k

/-- Let `K` factor as `(K ∩ N) φ(φ⁻¹(K)) (K ∩ N')`, and let `a` be a positive element that
conjugates `φ⁻¹(K)` into itself, such that the powers of `φ(a)⁻¹` contract `K ∩ N'` uniformly to the
identity. A strictly positive element contracts in this way
(`Subgroup.IsStrictlyPositive.eventually_forall_inv_pow_mul_mul_mem`), but that it conjugates
`φ⁻¹(K)` into itself is a separate condition. Let `U = e_K ∘ ρ(φ a)` on `V^K`. For each fixed
exponent `j` and vector `v`, the average of `ρ (φ(a) ^ k) v` over `K` lies in the range of `U ^ j`
for all large `k` (depending on `j` and `v`). -/
theorem eventually_exists_invariantsUOperator_pow_apply_eq_of_mem_positiveSubmonoid
    (hK : TauCeti.HasUnitProOrder A K)
    (hdec : ∀ c ∈ K, ∃ n ∈ K ⊓ N, ∃ m ∈ K.comap φ, ∃ n' ∈ K ⊓ N', c = n * φ m * n')
    (ha : a ∈ K.positiveSubmonoid N N' φ) (haK : ∀ m ∈ K.comap φ, a * m * a⁻¹ ∈ K.comap φ)
    (hcon : ∀ U ∈ 𝓝 (1 : G), ∀ᶠ k : ℕ in atTop, ∀ n' ∈ K ⊓ N', (φ a ^ k)⁻¹ * n' * φ a ^ k ∈ U)
    (j : ℕ) (v : V) :
    ∀ᶠ k : ℕ in atTop, ∃ y : invariants (ρ.comp K.subtype),
      ((ρ.invariantsUOperator K hK (φ a) ^ j) y : V) = ρ.uOperator K hK (φ a ^ k) v := by
  obtain ⟨i, hi⟩ := eventually_atTop.1
    (eventually_forall_apply_apply_eq (IsSmooth.isOpen_stabilizer (ρ := ρ) v)
      (L := (K ⊓ N' : Subgroup G)) hcon)
  filter_upwards [eventually_ge_atTop (j + i)] with k hk
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  -- `e_K ∘ ρ (φ(a) ^ j)` has the same value at `ρ (φ(a) ^ (i + r)) v` and at its average over `K`.
  have hfac : ∀ c ∈ K, ∃ x y : G, c = x * y ∧ φ a ^ j * x * (φ a ^ j)⁻¹ ∈ K ∧
      ρ y (ρ (φ a ^ (i + r)) v) = ρ (φ a ^ (i + r)) v := fun c hc ↦ by
    obtain ⟨n, hn, m, hm, n', hn', h⟩ := hdec c hc
    exact ⟨n * φ m, n', h, Subgroup.pow_mul_mul_map_mul_inv_mem_of_mem_positiveSubmonoid
      ha haK j hn hm, hi _ (Nat.le_add_right i r) n' hn'⟩
  refine ⟨⟨_, ρ.uOperator_apply_mem_invariants K hK (φ a ^ (i + r)) v⟩, ?_⟩
  calc ((ρ.invariantsUOperator K hK (φ a) ^ j) ⟨_, _⟩ : V)
      = ρ.uOperator K hK (φ a ^ j) (ρ.uOperator K hK (φ a ^ (i + r)) v) := by
        rw [ρ.invariantsUOperator_pow_of_forall_mul_mul_inv_mem hK hdec ha haK,
          coe_invariantsUOperator_apply]
    _ = smoothAverage (ρ.comp K.subtype) hK (ρ (φ a ^ j) (ρ (φ a ^ (i + r)) v)) := by
        rw [uOperator_apply, uOperator_apply]
        exact map_apply_smoothAverage_of_factor ρ K hK (smoothAverage (ρ.comp K.subtype) hK)
          (fun c hc w ↦ smoothAverage_apply_apply (ρ.comp K.subtype) hK ⟨c, hc⟩ w) hfac
    _ = ρ.uOperator K hK (φ a ^ (j + i + r)) v := by
        rw [uOperator_apply, add_assoc, pow_add (φ a) j, map_mul, mul_apply_eq_comp]

omit [IsSmooth ρ] in
/-- Let `K` factor as `(K ∩ N) φ(φ⁻¹(K)) (K ∩ N')`, let `a` be a positive element that conjugates
`φ⁻¹(K)` into itself, let `ρ` be smooth on `K`, and let `l` be a smooth linear form that is
invariant under `K`. If `l ∘ ρ(φ(a) ^ k)` vanishes on `V^K`, then the `k`-th power of
`e_K ∘ ρ^∨(φ a⁻¹)` kills `l`. -/
theorem invariantsUOperator_smoothDual_pow_apply_eq_zero_of_mem_positiveSubmonoid
    [IsSmooth (ρ.comp K.subtype)] (hK : TauCeti.HasUnitProOrder A K)
    (hdec : ∀ c ∈ K, ∃ n ∈ K ⊓ N, ∃ m ∈ K.comap φ, ∃ n' ∈ K ⊓ N', c = n * φ m * n')
    (ha : a ∈ K.positiveSubmonoid N N' φ) (haK : ∀ m ∈ K.comap φ, a * m * a⁻¹ ∈ K.comap φ)
    {l : ρ.dual.smoothVectors.toSubmodule}
    (hlK : l ∈ invariants (V := ρ.dual.smoothVectors.toSubmodule) (ρ.smoothDual.comp K.subtype))
    {k : ℕ} (hk : ∀ x ∈ invariants (ρ.comp K.subtype), (l : Module.Dual A V) (ρ (φ a ^ k) x) = 0) :
    (ρ.smoothDual.invariantsUOperator K hK (φ a)⁻¹ ^ k) ⟨l, hlK⟩ = 0 :=
  have haN := Subgroup.mem_positiveSubmonoid_iff.1 ha
  ρ.invariantsUOperator_smoothDual_pow_apply_eq_zero K hK (fun c hc ↦ by
    -- `K` splits for `a⁻¹`, by its factorization in the opposite order.
    obtain ⟨n', hn', y, hcy, hy⟩ := Subgroup.exists_eq_mul_forall_inv_pow_mul_mul_mem (a := a⁻¹)
      (L := (K ⊓ N : Subgroup G)) (Subgroup.exists_eq_mul_symm hdec)
      (fun _ h ↦ (Subgroup.mem_inf.1 h).1) (by simpa using haK) (by simpa using haN.1) hc
    exact ⟨n', y, hcy, (Subgroup.mem_inf.1 (haN.2 n' hn')).1, by simpa using hy⟩) hlK hk

end Conj

end Representation
