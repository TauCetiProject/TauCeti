/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import TauCeti.Algebra.Algebra.Pi
import Mathlib.RingTheory.Ideal.Operations

/-!
# Invariants of a finite group separate orbits of rational points

Let a finite group `G` act on a commutative algebra `S` over a field `K` by `K`-algebra
automorphisms. The `K`-points of `S`, the `K`-algebra homomorphisms `χ : S →ₐ[K] K`, are permuted
by `G` through precomposition: `g` sends `χ` to `χ ∘ (g • ·)`. Two points in the same orbit agree
on every invariant. Conversely, two points in distinct orbits are separated by an invariant taking
the values `0` and `1` on them.

To construct it, interpolate on the finitely many points of the two orbits
(`AlgHom.surjective_pi_of_injective`): some `q : S` vanishes on the first orbit and equals `1` on
the second. The product `∏ g, g • q` of the translates of `q` is invariant and still takes the
values `0` and `1` on the two points. No hypothesis on the characteristic of `K` is needed, since
the separating invariant is a product of translates rather than an average.

For the action of a finite linear group on polynomial functions, this is the statement that the
invariant polynomials separate the orbits of points, which identifies the fibres of the quotient
map by the invariant ring.

## Main results

* `FixedPoints.exists_mem_subalgebra_eq_zero_and_eq_one`: points in distinct orbits are separated
  by an invariant with values `0` and `1`.
* `FixedPoints.forall_mem_subalgebra_eq_iff`: two points agree on every invariant exactly when
  they lie in the same orbit. This holds over an integral domain, where interpolation is not
  available; prime avoidance gives an element that vanishes at one point and on no translate of the
  other.

The construction is the one used for dot orbits of weights in
`TauCeti.exists_mem_dotInvariants_lift_eq_zero_one`, stated here for an arbitrary finite action.

## References

* H. Derksen, G. Kemper, *Computational Invariant Theory*, Springer (2002), Chapter 2.
-/

public section

namespace FixedPoints

variable {K S G : Type*} [Field K] [CommSemiring S] [Algebra K S] [Group G] [Finite G]
  [MulSemiringAction G S] [SMulCommClass G K S]

/-- **Invariants separate orbits of points.** If no translate `χ ∘ (g • ·)` of the point `χ` is
the point `ψ`, then some invariant takes the value `0` at `χ` and `1` at `ψ`. -/
theorem exists_mem_subalgebra_eq_zero_and_eq_one {χ ψ : S →ₐ[K] K}
    (h : ∀ g : G, χ.comp (MulSemiringAction.toAlgHom K S g) ≠ ψ) :
    ∃ p ∈ FixedPoints.subalgebra K S G, χ p = 0 ∧ ψ p = 1 := by
  classical
  let := Fintype.ofFinite G
  let t (φ : S →ₐ[K] K) (g : G) : S →ₐ[K] K := φ.comp (MulSemiringAction.toAlgHom K S g)
  -- Interpolate on both entire orbits before taking the product of the translates.
  let s : Finset (S →ₐ[K] K) := Finset.univ.image (t χ) ∪ Finset.univ.image (t ψ)
  obtain ⟨q, hq⟩ := AlgHom.surjective_pi_of_injective (fun φ : s ↦ (φ : S →ₐ[K] K))
    Subtype.val_injective (fun φ ↦ if ∃ g, t χ g = φ then 0 else 1)
  have hq' (φ : S →ₐ[K] K) (hφ : φ ∈ s) : φ q = if ∃ g, t χ g = φ then 0 else 1 :=
    congrFun hq ⟨φ, hφ⟩
  have hχ : χ q = 0 := by
    have h1 : t χ 1 = χ := AlgHom.ext fun x ↦ by simp [t]
    rw [← h1, hq' _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ 1)))]
    exact ite_eq_left ⟨1, rfl⟩
  have hψ (g : G) : ψ (g • q) = 1 := by
    have := hq' (t ψ g) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ g)))
    refine this.trans (ite_eq_right ?_)
    -- A coincidence `χ ∘ g' = ψ ∘ g` of translates would put `ψ` in the orbit of `χ`.
    rintro ⟨g', hg'⟩
    refine h (g' * g⁻¹) (AlgHom.ext fun x ↦ ?_)
    have := DFunLike.congr_fun hg' (g⁻¹ • x)
    simpa [t, mul_smul] using this
  refine ⟨∏ g : G, g • q, fun g' ↦ ?_, ?_, ?_⟩
  · -- Left multiplication by `g'` permutes the factors.
    rw [Finset.smul_prod']
    exact Fintype.prod_equiv (Equiv.mulLeft g') _ _ fun g ↦ by simp [mul_smul]
  · rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ 1) (by rw [one_smul, hχ])
  · rw [map_prod]
    exact Finset.prod_eq_one fun g _ ↦ hψ g

/-- **Invariants detect orbits of points.** Two points of `S` with values in an integral domain
agree on every invariant exactly when one is a translate of the other. -/
theorem forall_mem_subalgebra_eq_iff {R S G : Type*} [CommRing R] [IsDomain R] [CommSemiring S]
    [Algebra R S] [Group G] [Finite G] [MulSemiringAction G S] [SMulCommClass G R S]
    {χ ψ : S →ₐ[R] R} :
    (∀ p ∈ FixedPoints.subalgebra R S G, χ p = ψ p) ↔
      ∃ g : G, χ.comp (MulSemiringAction.toAlgHom R S g) = ψ := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · by_contra! h
    let := Fintype.ofFinite G
    let : CommRing S := (algebraMap R S).commSemiringToCommRing
    -- By prime avoidance, some `q` vanishes at `χ` and at no translate of `ψ`.
    obtain ⟨q, hχ, hψ⟩ : ∃ q, χ q = 0 ∧ ∀ g : G, ψ (g • q) ≠ 0 := by
      by_contra! H
      have hprime := Ideal.subset_union_prime (s := Finset.univ) (I := RingHom.ker χ.toRingHom)
        (f := fun g : G ↦ RingHom.ker (ψ.comp (MulSemiringAction.toAlgHom R S g)).toRingHom) 1 1
        fun g _ _ _ ↦ RingHom.ker_isPrime _
      obtain ⟨g, -, hg⟩ := hprime.mp fun q hq ↦ by simpa using H q hq
      refine h g⁻¹ (AlgHom.ext fun x ↦ ?_)
      have := @hg (g⁻¹ • x - algebraMap R S (χ (g⁻¹ • x))) (by simp)
      exact (sub_eq_zero.mp (by simpa [smul_sub] using this)).symm
    have := heq (∏ g : G, g • q) fun g ↦ Finset.smul_prod_perm q g
    rw [map_prod, map_prod, Finset.prod_eq_zero (Finset.mem_univ 1) (by rw [one_smul, hχ])] at this
    exact Finset.prod_ne_zero_iff.mpr (fun g _ ↦ hψ g) this.symm
  · rintro ⟨g, rfl⟩ p hp
    simp [(FixedPoints.mem_subalgebra.mp hp) g]

end FixedPoints
