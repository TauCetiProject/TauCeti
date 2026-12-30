/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinvariants
public import TauCeti.GroupTheory.Subgroup.IwahoriFactorization
public import TauCeti.RepresentationTheory.HeckeOperator.Basic
public import TauCeti.RepresentationTheory.Invariants

/-!
# Double coset operators and the projection to the Jacquet module

Let `ρ` be a representation of `G` on an `A`-module `V`, let `φ : M → G` be a homomorphism, and let
`pr : V → W` be an `M`-equivariant map that kills the vectors `n v - v` for `n` in a subgroup `N` of
`G`, for instance the projection onto the Jacquet module `V_N`. Let `K` be a subgroup of `G` with an
Iwahori factorization `K = (K ∩ N) φ(K_M) (K ∩ N')`, where `K_M = φ⁻¹(K)`
(`Subgroup.HasIwahoriFactorization`), and let `b` be a positive element of `M` with
`b⁻¹ K_M b ⊆ K_M`. Then
`pr ([K φ(b) K] v) = [K : K ∩ b K b⁻¹] • b (pr v)` for `v ∈ V^K`. This needs no topology and no
condition on the coefficients.

## Main results

* `Representation.IntertwiningMap.apply_mul_apply_of_forall_apply_eq`: the image under `pr` of a
  translate `ρ (c φ(a)) v`, for `c ∈ N φ(K_M) L`.
* `Representation.IntertwiningMap.map_invariantsDoubleCosetOperator`: the projection intertwines
  `[K φ(b) K]` with `[K : K ∩ b K b⁻¹] • b` if `K = N φ(K_M) L` with `φ(b)⁻¹ L φ(b) ⊆ K`.
* `Representation.IntertwiningMap.map_invariantsDoubleCosetOperator_of_mem_positiveSubmonoid`: the
  case of an Iwahori factorization and a positive element `b`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §4.1.
* J. Bernstein, *Second adjointness for representations of reductive `p`-adic groups* (1987),
  §5.1–5.3.
-/

public section

open scoped Pointwise

namespace Representation.IntertwiningMap

variable {A G M V W : Type*} [CommRing A] [Group G] [Group M] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W] {ρ : Representation A G V} {φ : M →* G} {J : Representation A M W}
  {N N' K : Subgroup G} {L : Set G} {a b : M} (pr : IntertwiningMap (ρ.comp φ) J)

/-- Let `c` factor as `n φ(m) l` with `n ∈ N`, `m ∈ φ⁻¹(K)` and `l ∈ L`, let `a⁻¹` conjugate
`φ⁻¹(K)` into itself, and let `pr` kill the vectors `n v - v` with `n ∈ N`. If `v` is fixed by
`φ(a)⁻¹ L φ(a)` and `pr v` is fixed by `φ⁻¹(K)`, then `pr (ρ (c φ(a)) v) = J a (pr v)`. -/
theorem apply_mul_apply_of_forall_apply_eq
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap) {c : G}
    (hc : ∃ n ∈ N, ∃ m ∈ K.comap φ, ∃ l ∈ L, c = n * φ m * l)
    (ha : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ) {v : V}
    (hv : pr v ∈ invariants (J.comp (K.comap φ).subtype))
    (hL : ∀ l ∈ L, ρ ((φ a)⁻¹ * l * φ a) v = v) :
    pr (ρ (c * φ a) v) = J a (pr v) := by
  obtain ⟨n, hn, m, hm, l, hl, rfl⟩ := hc
  have hfac : n * φ m * l * φ a = n * (φ (a * (a⁻¹ * m * a)) * ((φ a)⁻¹ * l * φ a)) := by
    simp [mul_assoc]
  have hker : pr (ρ n (ρ (φ (a * (a⁻¹ * m * a))) v)) = pr (ρ (φ (a * (a⁻¹ * m * a))) v) := by
    rw [← sub_eq_zero, ← map_sub]
    exact hN (Coinvariants.sub_mem_ker (ρ := ρ.comp N.subtype) ⟨n, hn⟩ _)
  have hpr : pr (ρ (φ (a * (a⁻¹ * m * a))) v) = J (a * (a⁻¹ * m * a)) (pr v) :=
    IntertwiningMap.isIntertwining _ _ pr _ v
  calc pr (ρ (n * φ m * l * φ a) v)
      = pr (ρ n (ρ (φ (a * (a⁻¹ * m * a))) (ρ ((φ a)⁻¹ * l * φ a) v))) := by
        rw [hfac, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
    _ = pr (ρ (φ (a * (a⁻¹ * m * a))) v) := by rw [hL l hl, hker]
    _ = J a (J (a⁻¹ * m * a) (pr v)) := by rw [hpr, map_mul, mul_apply_eq_comp]
    _ = J a (pr v) := congrArg (J a) (hv ⟨_, ha m hm⟩)

/-- **The projection intertwines `[K b K]` with a multiple of `b`.** Let `pr` kill the vectors
`n v - v` with `n ∈ N`, let `K` factor as `N φ(φ⁻¹(K)) L`, let `b⁻¹` conjugate `φ⁻¹(K)` into itself,
and let `φ(b)⁻¹` conjugate `L` into `K`. Then `pr ([K b K] v) = [K : K ∩ b K b⁻¹] • b (pr v)` for
`v ∈ V^K`. -/
theorem map_invariantsDoubleCosetOperator
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap)
    (hdec : ∀ c ∈ K, ∃ n ∈ N, ∃ m ∈ K.comap φ, ∃ l ∈ L, c = n * φ m * l)
    (hbK : ∀ m ∈ K.comap φ, b⁻¹ * m * b ∈ K.comap φ) (hL : ∀ l ∈ L, (φ b)⁻¹ * l * φ b ∈ K)
    (v : invariants (ρ.comp K.subtype)) :
    pr (ρ.invariantsDoubleCosetOperator K (φ b) v) =
      ((ConjAct.toConjAct (φ b) • K).relIndex K : A) • J b (pr v) := by
  have hpr : pr (ρ (φ b) v) = J b (pr v) := IntertwiningMap.isIntertwining _ _ pr b v
  have hv := (pr.invariantsComap K v).property
  rw [coe_invariantsComap_apply] at hv
  -- `pr` is constant on the `K`-orbit of `ρ(b) v`.
  have hK : ∀ k ∈ K, pr (ρ k (ρ (φ b) v)) = pr (ρ (φ b) v) := fun k hk ↦ by
    rw [← mul_apply_eq_comp, ← map_mul, hpr]
    exact pr.apply_mul_apply_of_forall_apply_eq hN (hdec k hk) hbK hv fun l hl ↦
      v.property ⟨_, hL l hl⟩
  rw [coe_invariantsDoubleCosetOperator_apply, Nat.cast_smul_eq_nsmul, ← hpr]
  exact map_doubleCosetOperator_apply pr.toLinearMap.toAddMonoidHom hK
    (by simpa only [weightSpace_one] using v.property)

/-- The case of `Representation.IntertwiningMap.map_invariantsDoubleCosetOperator` in which `K` has
an Iwahori factorization and `b` is positive with `b⁻¹ φ⁻¹(K) b ⊆ φ⁻¹(K)`. -/
theorem map_invariantsDoubleCosetOperator_of_mem_positiveSubmonoid
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap)
    (hf : K.HasIwahoriFactorization N N' φ) (hb : b ∈ K.positiveSubmonoid N N' φ)
    (hbK : ∀ m ∈ K.comap φ, b⁻¹ * m * b ∈ K.comap φ) (v : invariants (ρ.comp K.subtype)) :
    pr (ρ.invariantsDoubleCosetOperator K (φ b) v) =
      ((ConjAct.toConjAct (φ b) • K).relIndex K : A) • J b (pr v) :=
  pr.map_invariantsDoubleCosetOperator hN
    (fun c hc ↦
      let ⟨n, hn, h⟩ := hf.exists_eq_mul c hc
      ⟨n, hn.2, h⟩)
    hbK (fun l hl ↦ ((Subgroup.mem_positiveSubmonoid_iff.1 hb).2 l hl).1) v

end Representation.IntertwiningMap
